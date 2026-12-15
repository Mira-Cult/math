import Stair28.Confinement

namespace Stair28

theorem blocks_append (xs ys : List Nat) : blocks (xs++ys) = blocks xs ++ blocks ys := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [blocks,ih,List.append_assoc,List.cons_append]

theorem blocks_reverse (xs : List Nat) (r : List Ink) :
    (blocks xs).reverse ++ P::r = P::blocks xs.reverse ++ r := by
  induction xs generalizing r with
  | nil => rfl
  | cons d ds ih =>
    simp only [blocks,List.reverse_append,List.reverse_cons,run_reverse,
      blocks_append,List.append_assoc,List.cons_append]
    have ee := ih (run X d ++ P::r)
    simpa only [blocks,List.append_assoc,List.cons_append,List.append_nil,List.nil_append] using ee


def plan (c : Nat) : List Nat → List Nat → Option (List Nat × List Nat)
  | _,[] => none
  | part,d::ds => if d ≤ c then some (part,d::ds) else plan c (d::part) ds

/-- Exit's queue really is the chronological suffix B of the lowered
old word. On each high, the original d is reattached as an intact block of
this same B. The first d≤c is untouched in the older suffix. -/
theorem exit_payload (c k : Nat) (past : List Ink) (accum ds : List Nat) (e : Exit)
    (debt : run X (k+c) ++ past ++ [P] = blocks accum)
    (he : exit c k past ds = some e) :
    ∃ b rest, plan c accum ds = some (b,rest) ∧
      e.queue = blocks b ∧ e.rest = P :: blocks rest := by
  induction ds generalizing k past accum e with
  | nil => simp [exit] at he
  | cons d ds ih =>
    by_cases ok : d ≤ c
    · simp only [exit,ok,if_true,Option.some.injEq] at he
      subst e
      exact ⟨accum,d::ds,by simp [plan,ok], debt, by simp [blocks,List.cons_append]⟩
    · let t := d-c-1
      let old := P :: run X (k+c) ++ past
      let newPast := run X (t+1) ++ old
      cases hit : exit c 0 newPast ds with
      | none =>
        simp only [exit,ok,if_false,← show t=d-c-1 by rfl, ← show old=P::run X (k+c)++past by rfl,
          ← show newPast=run X (t+1)++old by rfl,hit,Option.map] at he
        cases he
      | some f =>
        have step : e = ⟨(d:Int)+1+f.shift,
            (d+1)+testedCost k (t+1) c+(2*(t+old.length)+c+4)+f.ticks,f.queue,f.rest⟩ := by
          simpa only [exit,ok,if_false,← show t=d-c-1 by rfl,
            ← show old=P::run X (k+c)++past by rfl,← show newPast=run X (t+1)++old by rfl,
            hit,Option.map,Option.some.injEq,eq_comm] using he
        subst e
        have hd : c+(t+1)=d := by dsimp [t]; omega
        have dn : run X (0+c) ++ newPast ++ [P] = blocks (d::accum) := by
          dsimp [newPast]
          rw [Nat.zero_add,← List.append_assoc (run X c) (run X (t+1)),run_join,hd]
          simp only [old,blocks,List.append_assoc,List.cons_append]
          simpa only [List.append_assoc,List.cons_append] using
            congrArg (fun w => run X d ++ P::w) debt
        obtain ⟨B,rest,hB,hQ,hR⟩ := ih 0 newPast (d::accum) f dn hit
        exact ⟨B,rest,by simpa [plan,ok] using hB,hQ,hR⟩

theorem plan_keeps_guard (c : Nat) (part ds B rem : List Nat)
    (hp : plan c part (ds++[0]) = some (B,rem)) :
    ∃ rs, rem = rs++[0] := by
  induction ds generalizing part with
  | nil =>
    simp [plan] at hp
    exact ⟨[],hp.2.symm⟩
  | cons d ds ih =>
    by_cases ok : d ≤ c
    · simp [plan,ok] at hp
      exact ⟨d::ds, hp.2.symm⟩
    · exact ih (d::part) (by simpa [plan,ok] using hp)

theorem paid_tape (n : Nat) (q : List Ink) :
    (paid n q).1.reverse ++ (paid n q).2 = (paid n q).2 ++ q.reverse := by
  induction n generalizing q with
  | zero => simp [paid]
  | succ n ih =>
    cases q with
    | nil => rfl
    | cons x xs =>
      simpa only [paid,List.reverse_append,List.append_assoc,List.reverse_cons,List.reverse_nil,
        List.singleton_append,List.nil_append,List.cons_append] using congrArg (fun w => w++[x]) (ih (xs++[x]))

theorem paid_payload_data (n : Nat) (q : List Ink) (d : Data q) : Data (paid n q).2 := by
  induction n generalizing q with
  | zero => exact data_nil
  | succ n ih =>
    cases q with
    | nil => exact data_nil
    | cons x xs =>
      exact data_append.mpr ⟨ih _ (rotate_data _ d),data_cons.mpr ⟨(data_cons.mp d).1,data_nil⟩⟩

/-- Arithmetic word extension by a chronological glyph stream. Its arguments
are reverse digit lists; the head is the current digit after the real e. -/
def extendRev : List Ink → List Nat → List Nat
  | [],w => w
  | x::xs,w =>
    if x = X then
      match w with
      | [] => extendRev xs [1]
      | d::ds => extendRev xs ((d+1)::ds)
    else extendRev xs (0::w)

theorem extend_blocks (xs : List Ink) (w : List Nat) (data : Data xs) (hw : w ≠ []) :
    blocks (extendRev xs w) = xs.reverse ++ blocks w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := data_cons.mp data
    rcases h with rfl|rfl
    · cases w with
      | nil => exact False.elim (hw rfl)
      | cons d ds =>
        simpa only [extendRev,if_pos rfl,if_true,blocks,run_succ,List.reverse_cons,
          List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using
          ih ((d+1)::ds) hs (List.cons_ne_nil _ _)
    · simpa only [extendRev,if_neg (show P≠X by decide),blocks,run_zero,List.nil_append,
        List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih (0::w) hs (List.cons_ne_nil _ _)

theorem xcount_blocks (w : List Nat) : xcount (blocks w) = w.sum := by
  have hx (n : Nat) : xcount (run X n) = n := by induction n <;> simp [*]
  induction w with
  | nil => rfl
  | cons d ds ih => simp [blocks,xcount_append,hx,ih]

theorem blocks_zero_pad (n : Nat) (r : List Nat) :
    blocks (List.replicate n 0 ++ r) = run P n ++ blocks r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,blocks,ih]

/-- The exact positive tape is an honest encoded digit word. This version
retains the original sentinel zero in the physical list. It realizes the
nonrenewing extra zero tail after the genuine z+1 emitted glyphs, rather
than measuring only the untailored candidate or a bounded sample. -/
theorem positive_tape_word (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    ∃ B rem : List Nat, plan c [c] (ds++[0]) = some (B,rem) ∧
      (∃ older, rem=older++[0]) ∧ e.queue = blocks B ∧ xcount e.queue=B.sum ∧
      positiveTape z e =
        blocks (List.replicate B.sum 0 ++
          extendRev ((paid (z+1) (blocks B)).2.reverse) (0::B.reverse++rem)) := by
  have d : run X (0+c) ++ [] ++ [P] = blocks [c] := by simp [blocks]
  obtain ⟨B,rem,hB,hQ,hR⟩ := exit_payload c 0 [] [c] (ds++[0]) e d he
  obtain ⟨dataQ,_,_⟩ := exit_sound c 0 0 [] [] (ds++[0]) e data_nil he
  have hd : Data (blocks B) := by simpa only [hQ] using dataQ
  refine ⟨B,rem,hB,plan_keeps_guard c [c] ds B rem hB,hQ,by rw [hQ,xcount_blocks],?_⟩
  have hp := paid_tape (z+1) (blocks B)
  have hd' : Data ((paid (z+1) (blocks B)).2.reverse) := by
    intro x hx
    exact paid_payload_data (z+1) _ hd _ (by simpa using hx)
  have h := extend_blocks ((paid (z+1) (blocks B)).2.reverse) (0::B.reverse++rem) hd'
    (List.cons_ne_nil _ _)
  rw [blocks_zero_pad,h]
  rw [positiveTape,hQ,hR,xcount_blocks]
  simp only [blocks,run_zero,List.nil_append,List.reverse_reverse,List.append_assoc,
    List.cons_append, blocks_append]
  have hh := congrArg (fun w => run P B.sum ++ w ++ P :: blocks rem) hp
  rw [← List.append_assoc, ← List.append_assoc]
  simp only [List.append_assoc] at hh ⊢
  rw [hh]
  simp only [blocks_reverse,List.cons_append]


theorem extend_retains (xs : List Ink) (w tail : List Nat) (hw : w ≠ []) :
    extendRev xs (w++tail) = extendRev xs w ++ tail := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = X
    · cases w with
      | nil => exact False.elim (hw rfl)
      | cons d ds =>
        simpa [extendRev,h,List.cons_append] using ih ((d+1)::ds) (List.cons_ne_nil _ _)
    · simpa [extendRev,h,List.cons_append] using ih (0::w) (List.cons_ne_nil _ _)

theorem extend_nonempty (xs : List Ink) (w : List Nat) (hw : w ≠ []) :
    extendRev xs w ≠ [] := by
  induction xs generalizing w with
  | nil => exact hw
  | cons x xs ih =>
    by_cases h : x = X
    · cases w with
      | nil => exact False.elim (hw rfl)
      | cons d ds => simpa [extendRev,h] using ih ((d+1)::ds) (List.cons_ne_nil _ _)
    · simpa [extendRev,h] using ih (0::w) (List.cons_ne_nil _ _)

def tile (q : List Ink) : Nat → List Ink
  | 0 => []
  | n+1 => q ++ tile q n

theorem tile_len (q : List Ink) (n : Nat) : (tile q n).length = n*q.length := by
  induction n with
  | zero => simp [tile]
  | succ n ih => simp [tile,ih,Nat.add_mul,Nat.add_comm]

theorem tile_rotate (x : Ink) (xs : List Ink) (n : Nat) :
    xs ++ tile (x::xs) n = tile (xs++[x]) n ++ xs := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile, List.append_assoc,List.singleton_append]
    have e := congrArg (fun w => xs ++ x::w) ih
    simpa only [List.append_assoc,List.cons_append,List.singleton_append] using e

/-- The chronological words produced by the genuine coupon bank are the
first n glyphs of the actual repeating B, not a rotation guessed afterward. -/
theorem paid_periodic (n : Nat) (q : List Ink) (nonempty : q ≠ []) :
    (paid n q).2.reverse = (tile q n).take n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    cases q with
    | nil => exact False.elim (nonempty rfl)
    | cons x xs =>
      have hx : xs++[x] ≠ [] := by simp
      have nl : n ≤ (tile (xs++[x]) n).length := by
        rw [tile_len]
        have p : 1 ≤ (xs++[x]).length := by simp
        simpa using Nat.mul_le_mul_left n p
      simp only [paid,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,tile,List.cons_append,List.take_succ_cons]
      rw [ih (xs++[x]) hx, tile_rotate, List.take_append_of_le_length nl]

theorem plan_nearest (c : Nat) (part ds B rem : List Nat)
    (hp : plan c part ds = some (B,rem)) :
    ∃ hs b rs, ds = hs++b::rs ∧ rem=b::rs ∧ b≤c ∧
      (∀ x ∈ hs, c < x) ∧ B=hs.reverse++part := by
  induction ds generalizing part with
  | nil => simp [plan] at hp
  | cons d ds ih =>
    by_cases h : d≤c
    · simp [plan,h] at hp
      exact ⟨[],d,ds,rfl,hp.2.symm,h,by simp,by simpa using hp.1.symm⟩
    · obtain ⟨hs,b,rs,hds,hr,hb,hh,hB⟩ := ih (d::part) (by simpa [plan,h] using hp)
      refine ⟨d::hs,b,rs,by simp [hds],hr,hb,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · omega
        · exact hh x hx
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hB

/-- Canonical exact cut law in reverse digit order. The old lowered word
is B.reverse ++ older; the real e starts one new digit at zero, and the
next z+1 glyphs are the clipped periodic B. That creates old candidate V.
The extra B.sum zero digits precede V in reverse order (V0^m forward). -/
theorem positive_canonical (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    ∃ B older V : List Nat,
      plan c [c] (ds++[0]) = some (B,older++[0]) ∧
      V = extendRev ((tile (blocks B) (z+1)).take (z+1)) (0::B.reverse++older) ∧
      V ≠ [] ∧ xcount e.queue = B.sum ∧
      positiveTape z e = blocks ((List.replicate B.sum 0 ++ V) ++ [0]) := by
  obtain ⟨B,rem,pr,⟨older,bound⟩,heq,hx,ht⟩ := positive_tape_word z c ds e he
  subst rem
  have hb : blocks B ≠ [] := by
    obtain ⟨_,nq,_⟩ := exit_sound c 0 0 [] [] (ds++[0]) e data_nil he
    rw [heq] at nq
    exact nq
  let glyphs := (tile (blocks B) (z+1)).take (z+1)
  let V := extendRev glyphs (0::B.reverse++older)
  refine ⟨B,older,V,pr,rfl,extend_nonempty _ _ (List.cons_ne_nil _ _),hx,?_⟩
  have keep := extend_retains glyphs (0::B.reverse++older) [0] (List.cons_ne_nil _ _)
  rw [paid_periodic _ _ hb] at ht
  change positiveTape z e =
    blocks ((List.replicate B.sum 0 ++ extendRev glyphs (0::B.reverse++older)) ++ [0])
  simp only [List.append_assoc,List.cons_append] at keep ht ⊢
  rw [keep] at ht
  exact ht

end Stair28
