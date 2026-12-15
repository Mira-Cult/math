import Stair28.Donor
import BeeperPA.Worm.Plays

namespace Stair28
open BeeperPA.Worm BeeperPA.Ordinal BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

def width (w : List Nat) : Nat := wormSize w.reverse

theorem xcount_le_length (q : List Ink) : xcount q ≤ q.length := by
  induction q with
  | nil => simp
  | cons x xs ih => simp only [xcount,List.length_cons]; split <;> omega

theorem loan_bound (k units n M : Nat) (h : n+units+k ≤ M) :
    testedCost k units n ≤ n*(4*M+4) := by
  induction n generalizing k with
  | zero => simp [testedCost]
  | succ n ih =>
    have hb := ih (k+1) (by omega)
    simp only [testedCost,Nat.add_mul,Nat.one_mul]
    omega

def compareBudget (M : Nat) : Nat := M*(4*M+4)+8*M+8

theorem exit_cost (c k M : Nat) (past : List Ink) (ds : List Nat) (e : Exit)
    (size : k+c+past.length+wormSize ds ≤ M)
    (computed : exit c k past ds = some e) :
    e.ticks ≤ ds.length*compareBudget M := by
  induction ds generalizing k past e with
  | nil => simp [exit] at computed
  | cons d ds ih =>
    have hn : k+c+past.length+d+1+wormSize ds ≤ M := by
      simp only [wormSize_cons] at size
      omega
    by_cases ok : d ≤ c
    · simp only [exit,ok,if_true,Option.some.injEq] at computed
      subst e
      have hb := loan_bound k 0 d M (by omega)
      have hm := Nat.mul_le_mul_right (4*M+4) (show d ≤ M by omega)
      simp only [List.length_append,run_len,List.length_cons,Nat.add_mul,Nat.one_mul,compareBudget]
      omega
    · let t := d-c-1
      let old := P :: run X (k+c) ++ past
      let newPast := run X (t+1) ++ old
      cases hit : exit c 0 newPast ds with
      | none =>
        simp only [exit,ok,if_false,← show t=d-c-1 by rfl,
          ← show old=P::run X (k+c)++past by rfl,
          ← show newPast=run X (t+1)++old by rfl,hit,Option.map] at computed
        cases computed
      | some f =>
        have step : e = ⟨(d:Int)+1+f.shift,
            (d+1)+testedCost k (t+1) c+(2*(t+old.length)+c+4)+f.ticks,f.queue,f.rest⟩ := by
          simpa only [exit,ok,if_false,← show t=d-c-1 by rfl,
            ← show old=P::run X (k+c)++past by rfl,← show newPast=run X (t+1)++old by rfl,
            hit,Option.map,Option.some.injEq,eq_comm] using computed
        subst e
        have hOld : old.length=k+c+past.length+1 := by simp [old,List.cons_append,Nat.add_assoc]
        have slide : 0+c+newPast.length+wormSize ds ≤ M := by
          simp only [newPast,List.length_append,run_len,hOld]
          dsimp [t]
          omega
        have ht := ih 0 newPast f slide hit
        have l := loan_bound k (t+1) c M (by dsimp [t]; omega)
        have mon := Nat.mul_le_mul_right (4*M+4) (show c ≤ M by omega)
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul,compareBudget] at ⊢ ht
        dsimp [t] at *
        omega

theorem zeroTail_bound (n K : Nat) (h : n≤K) :
    zeroTailCost n ≤ n*(2*K+3) := by
  induction n with
  | zero => simp [zeroTailCost]
  | succ n ih =>
    have hd := ih (by omega)
    simp only [zeroTailCost,Nat.add_mul,Nat.one_mul]
    omega

theorem tail_bound (q : List Ink) (m K : Nat) (h : q.length+m≤K) :
    unpaidCost q m ≤ (q.length+m+xcount q)*(2*K+3) := by
  induction q generalizing m with
  | nil => simpa [unpaidCost] using zeroTail_bound m K (by simpa using h)
  | cons x xs ih =>
    let d := if x=X then 1 else 0
    have hd : d≤1 := by dsimp [d]; split <;> omega
    have hn : xs.length+(m+d)≤K := by simp only [List.length_cons] at h; omega
    have nt := ih (m+d) hn
    have eq : (x::xs).length+m+xcount (x::xs) =
        (xs.length+(m+d)+xcount xs)+1 := by simp only [List.length_cons,xcount,←show d=(if x=X then 1 else 0) by rfl]; omega
    rw [eq,Nat.add_mul,Nat.one_mul]
    change (2*(xs.length+m)+3) + unpaidCost xs (m+d) ≤ _
    omega

theorem tail_lower (q : List Ink) (m : Nat) : q.length ≤ unpaidCost q m := by
  induction q generalizing m with
  | nil => simp
  | cons x xs ih =>
    have h := ih (m+if x=X then 1 else 0)
    simp only [List.length_cons,unpaidCost]
    omega

theorem wormSize_len_le (w : List Nat) : w.length ≤ wormSize w := by
  induction w with
  | nil => simp [wormSize]
  | cons x xs ih => simp [wormSize_cons]; omega

theorem wormSize_drop_le (w : List Nat) (n : Nat) : wormSize (w.drop n) ≤ wormSize w := by
  induction w generalizing n with
  | nil => simp [wormSize]
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h := ih n
      simp [wormSize_cons]
      omega

theorem publicB_bound (Y : List Nat) (h : isStripped Y=true) :
    wormSize (BeeperPA.Worm.B Y) + 1 ≤ wormSize Y := by
  have hh := wormSize_drop_le (wormPred Y) (r Y)
  have sz := wormSize_wormPred h
  change wormSize (BeeperPA.Worm.B Y) ≤ wormSize (wormPred Y) at hh
  omega

theorem widths_exact (w : List Nat) :
    match splitWord w with
    | .inl z => width w=z ∧ width (action w).word=z+3
    | .inr (_z,c,ds) =>
        let Y := ds.reverse++[c+1]
        width (action w).word=width w+1+(BeeperPA.Worm.B Y).sum := by
  cases he : splitWord w with
  | inl _z =>
    have hw := split_zero w _z he
    refine ⟨?_,?_⟩
    · simp [width,hw,wormSize_replicate_zero]
    · simp [width,action,he]
  | inr p =>
    obtain ⟨z,c,ds⟩ := p
    obtain ⟨hw,strip,eq⟩ := action_cand w z c ds he
    change wormSize (action w).word.reverse = wormSize w.reverse+1+(BeeperPA.Worm.B (ds.reverse++[c+1])).sum
    rw [hw,eq,wormSize_append,wormSize_append,wormSize_cand strip,
      wormSize_replicate_zero,wormSize_replicate_zero]
    omega

theorem width_bumps (w : List Nat) : width w+1 ≤ width (action w).word := by
  have h := widths_exact w
  cases he : splitWord w with
  | inl z => simp only [he] at h; omega
  | inr p => obtain ⟨z,c,ds⟩ := p; simp only [he] at h; omega

theorem tick_covers_growth (w : List Nat) :
    width (action w).word ≤ width w + (action w).ticks := by
  have h := widths_exact w
  cases he : splitWord w with
  | inl z => simp only [he,action] at h ⊢; omega
  | inr p =>
    obtain ⟨z,c,ds⟩ := p
    obtain ⟨e,ee⟩ := exit_some c 0 [] ds
    obtain ⟨B₀,older,V,pp,vv,vn,hq,eq⟩ := positive_canonical z c ds e ee
    have pub := (plan_public_B c ds B₀ older pp).2.1
    have hc := xcount_le_length e.queue
    have ht := tail_lower (paid (z+1) e.queue).1 0
    rw [paid_len] at ht
    simp only [he] at h
    rw [pub,←hq] at h
    rw [h]
    simp only [action,he,ee,Option.getD_some,positiveTicks]
    omega


theorem wormSize_reverse (w : List Nat) : wormSize w.reverse = wormSize w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [List.reverse_cons,wormSize_append,wormSize_cons,ih]; omega

theorem per_compare_poly (M : Nat) (h : 1≤M) : compareBudget M ≤ 24*(M*M) := by
  have ab := Nat.mul_le_mul_left M (show 4*M+4≤8*M by omega)
  have id : M*(8*M)=8*(M*M) := by simp [Nat.mul_comm,Nat.mul_assoc]
  rw [id] at ab
  have m2 : M ≤ M*M := by simpa using Nat.mul_le_mul_right M h
  unfold compareBudget
  omega

/-- Exact all-width polynomial upper on the chronological native cost.
The bound includes all comparisons, lender restitution, full paid bank,
and every original and newly appended unpaid queue cell. -/
theorem action_ticks_poly (w : List Nat) : (action w).ticks ≤ 128*(width w+3)^3 := by
  let M := width w+3
  have hm : 1≤M := by dsimp [M]; omega
  have m2 : M ≤ M*M := by simpa using Nat.mul_le_mul_right M hm
  have m3 : M*M ≤ M^3 := by
    have h := Nat.mul_le_mul_left (M*M) hm
    simpa only [Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using h
  change (action w).ticks ≤ 128*M^3
  cases he : splitWord w with
  | inl z =>
    have h := widths_exact w
    simp only [he] at h
    simp only [action,he]
    dsimp [M] at *
    omega
  | inr p =>
    obtain ⟨z,c,ds⟩ := p
    let Y := ds.reverse++[c+1]
    obtain ⟨e,ee⟩ := exit_some c 0 [] ds
    obtain ⟨B₀,older,V,pp,vv,vn,hq,eq⟩ := positive_canonical z c ds e ee
    have hB := plan_public_B c ds B₀ older pp
    obtain ⟨B₁,rem,bp,_,keys,_,_⟩ := positive_tape_word z c ds e ee
    obtain ⟨hw,strip,_⟩ := action_cand w z c ds he
    change w.reverse=Y++List.replicate z 0 at hw
    have W : width w=wormSize Y+z := by
      rw [width,hw,wormSize_append,wormSize_replicate_zero]
    have sh : wormSize Y=wormSize ds+c+2 := by
      simp [Y,wormSize_append,wormSize_reverse]; omega
    have total : 0+c+([] : List Ink).length+wormSize (ds++[0]) ≤ M := by
      simp only [List.length_nil,Nat.zero_add,Nat.add_zero,wormSize_append,wormSize_singleton]
      dsimp [M]
      omega
    have ec := exit_cost c 0 M [] (ds++[0]) e total ee
    have lc := wormSize_len_le (ds++[0])
    have comp := Nat.mul_le_mul (show (ds++[0]).length≤M by omega) (per_compare_poly M hm)
    have nc : M*(24*(M*M)) = 24*M^3 := by
      simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm]
    rw [nc] at comp
    have trim := publicB_bound Y strip
    have zc : z+c+3≤M := by dsimp [M]; omega
    -- Authenticated donor stocks agree: both are obtained by the same plan.
    have same : B₁=B₀ := by
      rw [pp,Option.some.injEq,Prod.mk.injEq] at bp
      exact bp.1.symm
    have pub : BeeperPA.Worm.B Y=B₀ := hB.2.1
    have qLen : e.queue.length ≤ M := by
      rw [keys,same,blocks_size,← pub]
      dsimp [M]
      omega
    have pLen : (paid (z+1) e.queue).1.length≤M := by simpa only [paid_len] using qLen
    have count := xcount_le_length (paid (z+1) e.queue).1
    have up := tail_bound (paid (z+1) e.queue).1 0 M (by simpa using pLen)
    have u2 := Nat.mul_le_mul
      (show (paid (z+1) e.queue).1.length+0+xcount (paid (z+1) e.queue).1≤2*M by omega)
      (show 2*M+3≤5*M by omega)
    have u3 : (2*M)*(5*M)=10*(M*M) := calc
      (2*M)*(5*M) = (2*5)*(M*M) := by ac_rfl
      _ = _ := rfl
    rw [u3] at u2
    have p2 := Nat.mul_le_mul (show z+1≤M by omega) (show 2*e.queue.length+1≤3*M by omega)
    have p3 : M*(3*M)=3*(M*M) := by ac_rfl
    rw [p3] at p2
    simp only [action,he,ee,Option.getD_some,positiveTicks]
    omega

theorem site_width_clock (k : Nat) : width (siteWord k) ≤ siteTime k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := tick_covers_growth (siteWord k)
    change width (action (siteWord k)).word ≤ siteTime (k+1)
    rw [site_step]
    omega

theorem zero_site_semantics (w : List Nat) :
    isAllZero w.reverse = true ↔ ∃ z, splitWord w = .inl z := by
  cases he : splitWord w with
  | inl z =>
    have hw := split_zero w z he
    simp [hw,isAllZero_iff_replicate]
  | inr p =>
    obtain ⟨z,c,ds⟩ := p
    obtain ⟨hw,hs,_⟩ := action_cand w z c ds he
    rw [hw]
    have shr := splitTrailingZeros_stripped hs z
    have spec := splitTrailingZeros_spec ((ds.reverse ++ [c+1]) ++ List.replicate z 0)
    rw [shr] at spec
    rcases spec.2 with ⟨ne,_,_⟩|⟨_,no⟩
    · simp at ne
    · have nz : isAllZero (ds.reverse ++ (c+1)::List.replicate z 0)=false := by
        simpa only [List.append_assoc,List.singleton_append] using no
      simp [nz]

theorem literal_padded_step (k : Nat) (pos : isAllZero (siteWord k).reverse = false) :
    let (Y,z) := splitTrailingZeros (siteWord k).reverse
    isStripped Y=true ∧ ∃ m p, z+1≤m ∧
      (siteWord (k+1)).reverse=cand Y m ++ List.replicate p 0 := by
  cases he : splitWord (siteWord k) with
  | inl z =>
    have h := (zero_site_semantics _).mpr ⟨z,he⟩
    simp [pos] at h
  | inr p =>
    obtain ⟨z,c,ds⟩ := p
    obtain ⟨hw,hs,act⟩ := action_cand (siteWord k) z c ds he
    rw [hw,splitTrailingZeros_stripped hs z]
    exact ⟨hs,z+1,(BeeperPA.Worm.B (ds.reverse++[c+1])).sum,Nat.le_refl _,act⟩

end Stair28
