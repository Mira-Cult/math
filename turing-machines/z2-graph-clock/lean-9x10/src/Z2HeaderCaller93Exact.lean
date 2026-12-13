import Z2HeaderWave93Exact

namespace Z2HeaderCaller93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact Z2HeaderWave93Exact

def modeOf (armed : Bool) : Mode := if armed then .on else .off

inductive TailOK : Bool → List Nat → Prop
  | nil (a : Bool) : TailOK a []
  | rod {a w} (k : TailOK a w) : TailOK a (3::w)
  | slot {a w} (k : TailOK false w) : TailOK a (2::w)
  | credit {w} (k : TailOK true w) : TailOK false (14::w)

theorem offOK {w} (a : Bool) (k : TailOK a w) : TailOK false w := by
  induction k with
  | nil _ => exact .nil _
  | rod _ ih => exact .rod ih
  | slot k _ => exact .slot k
  | credit k _ => exact .credit k

theorem alphabet {a w} (k : TailOK a w) :
    ∀ x∈w, x=2 ∨ x=3 ∨ x=14 := by
  induction k with
  | nil _ => simp
  | rod _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact ih x h
  | slot _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact ih x h
  | credit _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact ih x h

theorem bodyPass {a w} (k : TailOK a w) :
    ∃ f out, pass (modeOf a) w=some (modeOf f,out) ∧ TailOK (!a) out := by
  induction k with
  | nil a => exact ⟨a,[],rfl,.nil _⟩
  | @rod a w k ih =>
    obtain ⟨f,out,step,ok⟩ := ih
    refine ⟨f,3::out,?_,.rod ok⟩
    have aux : rule (modeOf a) 3=some (3,modeOf a) := by cases a <;> decide
    simp [pass,aux,step]
  | @slot a w k ih =>
    obtain ⟨f,out,step,ok⟩ := ih
    cases a
    · refine ⟨f,2::out,?_,.slot (offOK true ok)⟩
      simp [pass,rule,modeOf,show pass .off w=some (modeOf f,out) from step]
    · refine ⟨f,14::out,?_,.credit ok⟩
      simp [pass,rule,modeOf,show pass .off w=some (modeOf f,out) from step]
  | credit _ ih =>
    obtain ⟨f,out,step,ok⟩ := ih
    refine ⟨f,2::out,?_,.slot ok⟩
    simp [pass,rule,modeOf,show pass .on _=some (modeOf f,out) from step]

inductive Body : List Nat → Prop
  | new {w} (tail : TailOK true w) : Body (2::w)
  | earlier {w} (tail : TailOK false w) : Body (3::w)

theorem firstBodyPass {w : List Nat} (b : Body w) :
    ∃ f ys, pass .first w=some (modeOf f,3::ys) ∧ TailOK false ys := by
  cases b with
  | new k =>
    obtain ⟨f,out,e,ok⟩ := bodyPass k
    exact ⟨f,out,by simp [pass,rule,show pass .on _=some (modeOf f,out) from e],ok⟩
  | earlier k =>
    obtain ⟨f,out,e,ok⟩ := bodyPass k
    exact ⟨f,out,by simp [pass,rule,show pass .off _=some (modeOf f,out) from e],offOK true ok⟩

inductive Roster : List Nat → Prop
  | last {w} (body : Body w) : Roster w
  | more {w rest} (body : Body w) (later : Roster rest) : Roster (w ++ 1::rest)

/-- Every later real first letter stays 3, so credits in a later body
    cannot masquerade as a fresh armed-first letter. -/
inductive Stamped : List Nat → Prop
  | last {w} (body : TailOK false w) : Stamped (3::w)
  | more {w rest} (body : TailOK false w) (later : Stamped rest) :
      Stamped (3::w ++ 1::rest)

theorem passAppend {m i j : Mode} {xs ys as bs : List Nat}
    (a : pass m xs=some (i,as)) (b : pass i ys=some (j,bs)) :
    pass m (xs++ys)=some (j,as++bs) := by
  induction xs generalizing m as with
  | nil =>
    simp only [pass,Option.some.injEq,Prod.mk.injEq] at a
    rcases a with ⟨rfl,rfl⟩
    simpa using b
  | cons x xs ih =>
    cases e : rule m x with
    | none => simp [pass,e] at a
    | some v =>
      obtain ⟨r,s⟩ := v
      cases p : pass s xs with
      | none => simp [pass,e,p] at a
      | some v =>
        obtain ⟨q,z⟩ := v
        simp [pass,e,p] at a
        rcases a with ⟨rfl,rfl⟩
        have h := ih p
        simp [pass,e,h]

theorem rosterPass {w : List Nat} (r : Roster w) :
    ∃ f out, pass .first w=some (modeOf f,out) ∧ Stamped out := by
  induction r with
  | last b =>
    obtain ⟨f,ys,la,ok⟩ := firstBodyPass b
    exact ⟨f,3::ys,la,.last ok⟩
  | @more w rest b _ ih =>
    obtain ⟨f,ys,la,ok⟩ := firstBodyPass b
    obtain ⟨g,last,e,ok'⟩ := ih
    have joined : pass (modeOf f) (1::rest) = some (modeOf g,1::last) := by
      cases f <;> simp [pass,rule,modeOf,e]
    exact ⟨g,3::ys++1::last,passAppend la joined,.more ok ok'⟩

theorem stampedFirst {out} (s : Stamped out) : ∃ tail, out=3::tail := by
  cases s <;> exact ⟨_,rfl⟩

theorem stampedAlphabet {out} (s : Stamped out) :
    ∀ x∈out, x=1 ∨ x=2 ∨ x=3 ∨ x=14 := by
  induction s with
  | last b =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact Or.inr (alphabet b x h)
  | more b _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · rcases List.mem_append.mp h with i|i
      · exact Or.inr (alphabet b x i)
      · rcases List.mem_cons.mp i with rfl|q
        · simp
        · exact ih x q

theorem armedCreditRejected : ¬ TailOK true [14] := by intro h; cases h

#print axioms rosterPass
#print axioms stampedAlphabet
end Z2HeaderCaller93Exact
