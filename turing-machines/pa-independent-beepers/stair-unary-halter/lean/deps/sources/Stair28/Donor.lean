import Stair28.Iteration
import BeeperPA.Worm.Greedy

namespace Stair28
open BeeperPA.Worm

theorem plan_core (c : Nat) (ds B older : List Nat)
    (p : plan c [c] (ds++[0]) = some (B,older++[0])) :
    ∃ highs, ds = highs++older ∧ B = highs.reverse++[c] ∧
      (∀ x ∈ highs, c+1 ≤ x) ∧
      (match older with | [] => True | b::_ => b ≤ c) := by
  obtain ⟨hs,b,rs,hh,hr,hb,hl,hB⟩ :=
    plan_nearest c [c] (ds++[0]) B (older++[0]) p
  have split : ds = hs++older := by
    apply List.append_cancel_right (bs:=[0])
    simpa only [List.append_assoc,← hr] using hh
  refine ⟨hs,split,hB,?_,?_⟩
  · intro x hx
    exact hl x hx
  · cases older with
    | nil => trivial
    | cons x xs =>
      have eq : x=b := List.cons.inj hr |>.1
      exact eq ▸ hb

theorem scan_no_lower (c idx best : Nat) (word : List Nat)
    (all : ∀ x ∈ word, c ≤ x) : rScan c idx best word = best := by
  induction word generalizing idx best with
  | nil => rfl
  | cons x xs ih =>
    have h : ¬ x < c := by have := all x (by simp); omega
    simp only [rScan,h,if_false]
    apply ih
    intro y hy
    exact all _ (List.mem_cons_of_mem _ hy)

theorem plan_public_B (c : Nat) (ds B₀ older : List Nat)
    (p : plan c [c] (ds++[0]) = some (B₀,older++[0])) :
    let Y := ds.reverse++[c+1]
    isStripped Y = true ∧ BeeperPA.Worm.B Y = B₀ ∧ wormPred Y = older.reverse++B₀ := by
  obtain ⟨highs,hds,hB,hl,ho⟩ := plan_core c ds B₀ older p
  let Y := ds.reverse++[c+1]
  have hY : Y=(older.reverse++highs.reverse)++[c+1] := by simp [Y,hds,List.reverse_append]
  have last : lastVal Y = c+1 := lastVal_append_nonempty ds.reverse [c+1] (List.cons_ne_nil _ _)
  have st : isStripped Y = true := isStripped_iff.mpr ⟨by simp [Y],by omega⟩
  have hp : wormPred Y = older.reverse++B₀ := by
    rw [hY,wormPred_append_nonempty _ [c+1] (List.cons_ne_nil _ _),hB]
    simp only [wormPred_singleton,Nat.add_sub_cancel,List.append_assoc]
  have endOk : ∀ x ∈ highs.reverse++[c+1], c+1≤x := by
    intro x hx
    rcases List.mem_append.mp hx with hi|hi
    · exact hl x (by simpa using hi)
    · have hh : x=c+1 := by simpa using hi
      omega
  have hr : r Y=older.length := by
    unfold r
    rw [last,hY,List.append_assoc,rScan_append,scan_no_lower _ _ _ _ endOk]
    cases older with
    | nil => rfl
    | cons b bs =>
      have hb : b<c+1 := by simp at ho; omega
      rw [List.reverse_cons,rScan_append]
      simp [rScan,hb,Nat.add_comm]
  change isStripped Y = true ∧ BeeperPA.Worm.B Y = B₀ ∧ wormPred Y = older.reverse++B₀
  refine ⟨st,?_,hp⟩
  rw [BeeperPA.Worm.B,hp,hr,← (List.length_reverse (as := older)),List.drop_append_length]

theorem blocks_size (w : List Nat) : (blocks w).length = wormSize w := by
  induction w with
  | nil => rfl
  | cons n ns ih => simp [blocks,ih,wormSize_cons]; omega

theorem extend_concat (xs ys : List Ink) (w : List Nat) :
    extendRev (xs++ys) w = extendRev ys (extendRev xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x=X
    · cases w <;> simp [extendRev,hx,ih]
    · simp [extendRev,hx,ih]

theorem extend_run (n d : Nat) (w : List Nat) :
    extendRev (run X n) (d::w) = (d+n)::w := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [run_succ,extendRev,if_true,ih]
    rw [show d+1+n=d+(n+1) by omega]

theorem take_run (x : Ink) (n j : Nat) (h : j≤n) : (run x n).take j = run x j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n => simp [ih n (by omega)]

/-- Proof that the physically clipped block stream has precisely the public
truncStream arithmetic meaning, for any sufficiently long exact stock. -/
theorem clipping (f : Nat → Nat) (L : List Nat) (i j : Nat) (old : List Nat)
    (room : j < wormSize L) (match_ : ∀ t < L.length, f (i+t) = L.getD t 0) :
    (extendRev ((blocks L).take j) (0::old)).reverse =
      old.reverse ++ truncStream f i j := by
  induction L generalizing i j old with
  | nil => simp [wormSize] at room
  | cons x xs ih =>
    have hx : f i = x := by simpa using match_ 0 (by simp)
    by_cases small : j ≤ x
    · rw [blocks,List.take_append_of_le_length (by simpa using small),take_run X x j small,
        extend_run,truncStream,if_pos (by simpa [hx] using small)]
      simp
    · have le : x+1 ≤ j := by omega
      have cap : j-(x+1) < wormSize xs := by simp [wormSize_cons] at room; omega
      have nxt : ∀ t < xs.length, f (i+1+t) = xs.getD t 0 := by
        intro t ht
        rw [show i+1+t=i+(t+1) by omega]
        exact match_ (t+1) (by simp; omega)
      have w : blocks (x::xs) = (run X x ++ [P]) ++ blocks xs := by simp [blocks,List.append_assoc]
      have tlen : (run X x ++ [P]).length=x+1 := by simp
      have tfull : (run X x ++ [P]).take j = run X x ++ [P] := by
        apply List.take_of_length_le
        simpa [tlen] using le
      rw [w,List.take_append,tfull,tlen,extend_concat,extend_concat,extend_run]
      simp only [Nat.zero_add,show extendRev [P] (x::old) = 0::x::old by rfl]
      change (extendRev ((blocks xs).take (j-(x+1))) (0::x::old)).reverse = _
      have term : truncStream f i j = x::truncStream f (i+1) (j-(x+1)) := by
        rw [truncStream,hx,if_neg small]
      rw [ih (i+1) (j-(x+1)) (x::old) cap nxt,term]
      simp [List.append_assoc]

theorem tile_eq_blocks (B₀ : List Nat) (n : Nat) :
    tile (blocks B₀) n = blocks (repeatWorm B₀ n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tile,repeatWorm,blocks_append,ih]

theorem tile_snoc (q : List Ink) (n : Nat) : tile q (n+1)=tile q n++q := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    change q++tile q (n+1)=(q++tile q n)++q
    rw [ih,List.append_assoc]

theorem periodic_clip (B₀ old : List Nat) (n : Nat) (ne : B₀ ≠ []) :
    (extendRev ((tile (blocks B₀) n).take n) (0::old)).reverse =
      old.reverse++truncStream (periodic B₀) 0 n := by
  have wn : 1 ≤ wormSize B₀ := by
    cases B₀ with
    | nil => exact False.elim (ne rfl)
    | cons x xs => simp [wormSize_cons]; omega
  have le : n ≤ (tile (blocks B₀) n).length := by
    rw [tile_len,blocks_size]
    simpa using Nat.mul_le_mul_left n wn
  have eq : (tile (blocks B₀) n).take n = (tile (blocks B₀) (n+1)).take n := by
    rw [tile_snoc,List.take_append_of_le_length le]
  rw [eq,tile_eq_blocks]
  apply clipping
  · rw [wormSize_repeatWorm]
    have := Nat.mul_le_mul_left (n+1) wn
    simp at this
    omega
  · intro t ht
    simpa using periodic_matches_repeatWorm B₀ ne (n+1) t ht


open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

theorem action_cand (w : List Nat) (z c : Nat) (ds : List Nat)
    (he : splitWord w = .inr (z,c,ds)) :
    let Y := ds.reverse++[c+1]
    w.reverse=Y++List.replicate z 0 ∧ isStripped Y = true ∧
      (action w).word.reverse=cand Y (z+1)++List.replicate (BeeperPA.Worm.B Y).sum 0 := by
  let Y := ds.reverse++[c+1]
  obtain ⟨e,ee⟩ := exit_some c 0 [] ds
  obtain ⟨B₀,older,V,pp,vv,vn,m,eq⟩ := positive_canonical z c ds e ee
  obtain ⟨strip,denote,pred⟩ := plan_public_B c ds B₀ older pp
  change isStripped Y = true at strip
  change BeeperPA.Worm.B Y = B₀ at denote
  change wormPred Y = older.reverse++B₀ at pred
  have ne : B₀ ≠ [] := denote ▸ B_ne_nil (Y:=Y) (by simp [Y])
  have v : V.reverse = cand Y (z+1) := by
    rw [vv]
    simp only [List.cons_append]
    rw [periodic_clip B₀ (B₀.reverse++older) (z+1) ne,cand,pred,denote]
    simp [List.reverse_append]
  have decomposition : w.reverse=Y++List.replicate z 0 := by
    rw [split_pos w z c ds he]
    simp [Y,List.reverse_append,List.reverse_cons]
  refine ⟨decomposition,strip,?_⟩
  have drop : (older++[0]).dropLast=older := by simp
  change (action w).word.reverse=cand Y (z+1)++List.replicate (BeeperPA.Worm.B Y).sum 0
  simp only [action,he,ee,pp,Option.getD_some,drop,←vv,List.reverse_append,
    List.reverse_replicate,m,v,denote]

theorem action_decreases (w : List Nat) (z c : Nat) (ds : List Nat)
    (he : splitWord w = .inr (z,c,ds)) : o (action w).word.reverse < o w.reverse := by
  let Y := ds.reverse++[c+1]
  obtain ⟨decompose,hstripped,hn⟩ := action_cand w z c ds he
  change w.reverse=Y++List.replicate z 0 at decompose
  rw [hn,decompose,o_append_replicate_zero,o_append_replicate_zero]
  have less := add_ofNat_lt_of_isLimit (isLimit_o_of_isStripped hstripped)
    (o_cand_lt hstripped (z+1)) (BeeperPA.Worm.B Y).sum
  exact lt_of_lt_of_le less (le_add_right _ _)

theorem action_normal (w : List Nat) (nf : isNF w.reverse = true) :
    isNF (action w).word.reverse = true := by
  cases he : splitWord w with
  | inl z =>
    simpa [action,he] using isNF_snoc_zero (isNF_singleton (z+1))
  | inr a =>
    obtain ⟨z,c,ds⟩ := a
    let Y := ds.reverse++[c+1]
    obtain ⟨hw,hst,hn⟩ := action_cand w z c ds he
    change w.reverse = Y++List.replicate z 0 at hw
    have y_nf : isNF Y = true := isNF_prefix _ (by rwa [← hw])
    rw [hn]
    exact isNF_append_replicate_zero (isNF_cand y_nf hst _) _

theorem every_site_normal (k : Nat) : isNF (siteWord k).reverse=true := by
  induction k with
  | zero => decide
  | succ k ih => exact action_normal _ ih

theorem word_recurs_true : WordRecurs := by
  have hit (a : E0) : ∀ k, o (siteWord k).reverse=a →
      ∃ j ≥ k, ∃ z, splitWord (siteWord j) = .inl z := by
    induction a using wf_lt.induction with
    | h a ih =>
      intro k eq
      cases h : splitWord (siteWord k) with
      | inl z => exact ⟨k,Nat.le_refl _,z,h⟩
      | inr p =>
        obtain ⟨z,c,ds⟩ := p
        have lt : o (siteWord (k+1)).reverse < a := by
          change o (action (siteWord k)).word.reverse < a
          rw [← eq]
          exact action_decreases _ _ _ _ h
        obtain ⟨j,hn,z,hz⟩ := ih _ lt (k+1) rfl
        exact ⟨j,by omega,z,hz⟩
  intro n
  exact hit _ n rfl

/-- External truth for the literal 33 chart, with standard ordinal
well-foundedness, not a derivation in the first-order object theory PA. -/
theorem true_native_recurrence : NativeRecurs :=
  native_iff_word.mpr word_recurs_true

end Stair28
