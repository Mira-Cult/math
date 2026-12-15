import Stair28.Capture

namespace Stair28
open TMLib.Generic

theorem exit_geometry (c k : Nat) (past : List Ink) (ds : List Nat) (e : Exit)
    (he : exit c k past ds = some e) :
    e.shift - (e.queue.length : Int) = -((k:Int)+c+past.length+3) := by
  induction ds generalizing k past e with
  | nil => simp [exit] at he
  | cons d ds ih =>
    by_cases ok : d ≤ c
    · simp only [exit,ok,if_true,Option.some.injEq] at he
      subst e
      simp only [List.length_append,run_len,List.length_singleton]
      omega
    · let t := d-c-1
      let old := P :: run X (k+c) ++ past
      let newPast := run X (t+1) ++ old
      cases hit : exit c 0 newPast ds with
      | none =>
        simp only [exit,ok,if_false,← show t=d-c-1 by rfl,
          ← show old=P::run X (k+c)++past by rfl,
          ← show newPast=run X (t+1)++old by rfl,hit,Option.map] at he
        cases he
      | some f =>
        have step : e = ⟨(d:Int)+1+f.shift,
            (d+1)+testedCost k (t+1) c+(2*(t+old.length)+c+4)+f.ticks,f.queue,f.rest⟩ := by
          simpa only [exit,ok,if_false,← show t=d-c-1 by rfl,
            ← show old=P::run X (k+c)++past by rfl,← show newPast=run X (t+1)++old by rfl,
            hit,Option.map,Option.some.injEq,eq_comm] using he
        subst e
        have h := ih 0 newPast f hit
        simp only [newPast,old,List.length_cons,List.cons_append,List.length_append,run_len] at h
        dsimp [t] at *
        omega

theorem get_blank_pad (n i : Nat) : get (run G n) i = G := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => cases i <;> simp [ih]

theorem get_right_pad (xs : List Ink) (n i : Nat) :
    get (xs ++ run G n) i = get xs i := by
  induction xs generalizing i with
  | nil => simpa using get_blank_pad n i
  | cons x xs ih => cases i <;> simp [ih]

theorem blankPadView (q : State) (h : Int) (w : List Ink) (n : Nat) :
    (Z.mk q h (run G n) w).view = (Z.mk q h [] w).view := by
  change Config.mk (some q) h _ = Config.mk (some q) h _
  congr 1
  funext x
  simp [Z.cells,get_blank_pad]

def positiveTicks (z c : Nat) (e : Exit) : Nat :=
  (z+c+3) + e.ticks + (z+1)*(2*e.queue.length+1) +
    unpaidCost (paid (z+1) e.queue).1 0

def positiveTape (z : Nat) (e : Exit) : List Ink :=
  let p := paid (z+1) e.queue
  run P (xcount e.queue) ++ p.1.reverse ++ p.2 ++ e.rest

/-- Fully authenticated physical positive cut: one blank guard to the next,
even for arbitrary coded runs and arbitrarily many high promotions. The
only made-up list entries are genuine implicit exterior blanks; the tape
view is unchanged by their explicit representation. Every primitive move
is accounted for by the signed Path and exact tick count. -/
theorem positive_path (h : Int) (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    Path
      ⟨FETCH,h,run G (xcount e.queue+1),G::run P z ++ run X (c+1) ++ P::blocks (ds++[0])⟩
      (off (positiveTicks z c e))
      ⟨FETCH,h-1-xcount e.queue,[],G::positiveTape z e⟩ := by
  let pad := run G (xcount e.queue+1)
  let ch : Int := h+z+c+3
  let r := blocks (ds++[0])
  let f := paid (z+1) e.queue
  have init := strip h z c r pad
  obtain ⟨dataQ,nonQ,compare⟩ :=
    exit_sound c 0 ch [] (run B (z+1) ++ pad) (ds++[0]) e data_nil he
  have compare' : Path ⟨RESTORE,ch,P::run O c ++ E::(run B (z+1) ++ pad),r⟩
      (off e.ticks)
      (LAt FETCH (ch+e.shift) (e.queue ++ run B (z+1) ++ pad) e.rest) := by
    simpa only [run_zero,List.nil_append,List.append_nil, List.append_assoc, List.cons_append] using compare
  have debt := paid_path (ch+e.shift) (z+1) e.queue e.rest pad dataQ nonQ
  have free := unpaid_path ((ch+e.shift)-((z+1:Nat):Int)) f.1 (f.2++e.rest) 0 0 (paid_data _ _ dataQ)
  have g := exit_geometry c 0 [] (ds++[0]) e he
  simp only [List.length_nil,Int.zero_add,Int.natCast_zero,Int.add_zero] at g
  have h1 : ch+e.shift-((z+1:Nat):Int)-(f.1.length:Int)-xcount e.queue=h-1-xcount e.queue := by
    simp only [f,paid_len]
    dsimp [ch]
    omega
  simp only [Nat.zero_add,show xcount f.1 = xcount e.queue from paid_count _ _] at free
  rw [h1] at free
  have tail : Path
      (LAt FETCH (ch+e.shift-((z+1:Nat):Int)) (f.1 ++ pad) (f.2 ++ e.rest))
      (off (unpaidCost f.1 0)) ⟨FETCH,h-1-xcount e.queue,[],G::positiveTape z e⟩ := by
    simpa only [Nat.add_zero,f,pad,run_zero,
      List.append_nil, run_succ,lat_cons,List.append_assoc,positiveTape] using free
  have start := (init.append compare').append debt
  have result := start.append tail
  simpa only [off_sum,positiveTicks,r,pad,f,List.append_assoc,List.cons_append] using result

/-- A theorem in the actual machine's semantics, not a zipper-only result.
The exact time has no marked tick, including all internal loan/ferry work. -/
theorem positive_literal (h : Int) (z c : Nat) (ds : List Nat) (e : Exit)
    (he : exit c 0 [] (ds++[0]) = some e) :
    let input := (Z.mk FETCH h [] (G::run P z ++ run X (c+1) ++ P::blocks (ds++[0]))).view
    let final := (Z.mk FETCH (h-1-xcount e.queue) [] (G::positiveTape z e)).view
    machine.advance (positiveTicks z c e) input = final ∧
      ∀ i < positiveTicks z c e, (machine.step (machine.advance i input)).2.beep = false := by
  dsimp
  have p := positive_path h z c ds e he
  have time := p.advance
  rw [off_len,blankPadView] at time
  refine ⟨time,?_⟩
  intro i hi
  have hv := p.observation (k:=i) (by simpa using hi)
  rw [blankPadView] at hv
  have word (n i : Nat) (hi : i < (off n).length) : (off n)[i] = false := by
    simp [off]
  rw [word] at hv
  exact hv

end Stair28
