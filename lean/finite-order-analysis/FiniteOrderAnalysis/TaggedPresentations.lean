import FiniteOrderAnalysis.HenkinOrderClosure
import FiniteOrderAnalysis.Internal.ApertureGlassSeparation

namespace FiniteOrderAnalysis.TaggedPresentations
open Aperture Z3Source Aperture.Bridge Aperture.Formula Aperture.Names
open Aperture.Levels Aperture.Levels.Zero Aperture.Batch Aperture.Descent
open FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section

def pick {α : Type} (base : α) (ps : List (Nat × α)) (i : Nat) : α :=
  match ps with
  | [] => base
  | (j,p)::ps => if i=j then p else pick base ps i

theorem pickMember {α : Type} (base : α) (ps : List (Nat × α)) (i : Nat) :
    pick base ps i = base ∨ pick base ps i ∈ ps.map Prod.snd := by
  induction ps with
  | nil => exact .inl rfl
  | cons p ps ih =>
    simp only [pick]
    split
    · exact .inr (by simp)
    · exact ih.imp id (List.mem_cons_of_mem _)

theorem dispatchExact (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2)) (x y : Nat) :
    test (dispatch key item base ps) y x =
      test (pick base ps (Aperture.Code.unary key x))
        (Aperture.Code.unary item y) (Aperture.Code.unary item x) := by
  induction ps with
  | nil => exact imageRelExact _ _ _ _
  | cons p ps ih =>
    rw [dispatch,pick]
    unfold test
    rw [Aperture.Code.runEq,Aperture.Code.runOne,Aperture.Code.runConstant]
    change (if Aperture.Code.unary key x = p.1 then test (imageRel p.2 item) y x
      else test (dispatch key item base ps) y x) = _
    by_cases h : Aperture.Code.unary key x = p.1
    · rw [ite_eq_left h,ite_eq_left h]
      exact imageRelExact _ _ _ _
    · rw [ite_eq_right h,ite_eq_right h]
      exact ih

theorem taggedSumExact (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2)) (y x : Nat) :
    test (taggedSum key item base ps) y x =
      if Aperture.Code.unary key y < Aperture.Code.unary key x then 1
      else if Aperture.Code.unary key y = Aperture.Code.unary key x then
        test (pick base ps (Aperture.Code.unary key x))
          (Aperture.Code.unary item y) (Aperture.Code.unary item x)
      else 0 := by
  unfold test taggedSum
  rw [Aperture.Code.runLt,Aperture.Code.runOne,Aperture.Code.runOne,Aperture.Code.runInc,
    Aperture.Code.runEq,Aperture.Code.runOne,Aperture.Code.runOne]
  change (if Aperture.Code.unary key y < Aperture.Code.unary key x then 1 else
    if Aperture.Code.unary key y = Aperture.Code.unary key x then test (dispatch key item base ps) y x
    else 0) = _
  rw [dispatchExact]
  rfl

def entries {k} (ps : List (Nat × Present k)) : List (Nat × PR 2) :=
  ps.map (fun p => (p.1,p.2.code))

theorem pickEntries {k} (base : Present k) (ps : List (Nat × Present k)) (i : Nat) :
    pick base.code (entries ps) i = (pick base ps i).code := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [entries,List.map_cons,pick]
    split
    · rfl
    · exact ih

def code {k} (base : Present k) (ps : List (Nat × Present k)) : PR 2 :=
  taggedSum Aperture.Code.first Aperture.Code.second base.code (entries ps)

theorem codeExact {k} (base : Present k) (ps : List (Nat × Present k)) (y x : Nat) :
    test (code base ps) y x =
      if (decode y).1 < (decode x).1 then 1
      else if (decode y).1 = (decode x).1 then test (pick base ps (decode x).1).code
        (decode y).2 (decode x).2 else 0 := by
  rw [code,taggedSumExact,Aperture.Code.runFirst,Aperture.Code.runFirst,
    Aperture.Code.runSecond,Aperture.Code.runSecond,pickEntries]

theorem codeStock {k} (hk : 2≤k) (base : Present k) (ps : List (Nat × Present k)) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula (code base ps))]⟩ := by
  apply taggedSumStock hk
  intro p hp
  rcases hp with rfl|hp
  · exact ⟨base.proof,base.checked⟩
  · simp only [entries,List.map_map,List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨q.2.proof,q.2.checked⟩

theorem codeOne {k} (base : Present k) (ps : List (Nat × Present k)) (y x : Nat) :
    test (code base ps) y x = 1 ↔
      (decode y).1 < (decode x).1 ∨
      (decode y).1 = (decode x).1 ∧ test (pick base ps (decode x).1).code
        (decode y).2 (decode x).2 = 1 := by
  rw [codeExact]
  by_cases h : (decode y).1 < (decode x).1
  · simp [h]
  · simp [h]; split <;> simp_all

def taggedPresent {k} (hk : 2≤k) (base : Present k) (ps : List (Nat × Present k)) :
    Present k where
  code := code base ps
  proof := Classical.choose (codeStock hk base ps)
  checked := Classical.choose_spec (codeStock hk base ps)
  binary y x := by
    rw [codeExact]
    split
    · exact .inr rfl
    · split
      · exact (pick base ps (decode x).1).binary _ _
      · exact .inl rfl
  irreflexive x hx := by
    rcases (codeOne base ps x x).mp hx with h|h
    · omega
    · exact (pick base ps (decode x).1).irreflexive _ h.2
  transitive := by
    intro x y z hxy hyz
    apply (codeOne base ps _ _).mpr
    rcases (codeOne base ps _ _).mp hxy with h|⟨h,e⟩
    · rcases (codeOne base ps _ _).mp hyz with j|⟨j,_⟩ <;> exact .inl (by omega)
    · rcases (codeOne base ps _ _).mp hyz with j|⟨j,f⟩
      · exact .inl (by omega)
      · exact .inr ⟨h.trans j,(pick base ps (decode z).1).transitive (by rw [←j]; exact e) f⟩
  linear x y := by
    rcases Nat.lt_trichotomy (decode x).1 (decode y).1 with h|h|h
    · exact .inr (.inl ((codeOne base ps _ _).mpr (.inl h)))
    · rcases (pick base ps (decode y).1).linear (decode x).2 (decode y).2 with e|e|e
      · left
        rw [←encoded x,←encoded y,h,e]
      · exact .inr (.inl ((codeOne base ps _ _).mpr (.inr ⟨h,e⟩)))
      · exact .inr (.inr ((codeOne base ps _ _).mpr (.inr ⟨h.symm,by rw [h]; exact e⟩)))
    · exact .inr (.inr ((codeOne base ps _ _).mpr (.inl h)))

def fixedPresent (g d k : Nat) (h : g+2≤k) : Present k := by
  have he := Aperture.Names.Mixed.Numerics.BasalColours.Machine.each (g+2) (by omega) d
  let p := Classical.choose he
  have hp := Classical.choose_spec he
  have hp' := Support.liftCheck hp h
  let hi : Aperture.Tier.Source.Target.Input k := ⟨Graded.Code.program g d,p,by simpa using hp'⟩
  exact present hi (Graded.Code.historyOrder g d) (Graded.Code.decides _ _)

def widePresent (g k : Nat) (h : g+3≤k) : Present k := by
  have he := (sharp g k).mpr h
  let p := Classical.choose he
  have hp := Classical.choose_spec he
  exact present ⟨Graded.Wide.program g,p,hp⟩
    (Graded.Wide.historyOrder g) (Graded.Wide.decides _)

def numericPresent (k : Nat) (hk : 2≤k) : Present k := by
  let b := fixedPresent 0 0 k (by omega)
  have hp := cutStock hk b.code .zero ⟨b.proof,b.checked⟩
  let c := paddedCut b.code .zero
  let E : Order := ⟨(·<·),inferInstance,fun _ => Nat.lt_irrefl _,Nat.lt_trans,fun x y => by rcases Nat.lt_trichotomy x y with e|e|e; exact .inr (.inl e); exact .inl e; exact .inr (.inr e), Nat.lt_wfRel.wf⟩
  exact present ⟨c,Classical.choose hp,Classical.choose_spec hp⟩ E (by
    intro y x
    rw [paddedCutExact]
    rfl)

theorem paddedCutOne (p : PR 2) (q : PR 1) (y x : Nat) :
    test (paddedCut p q) y x = 1 ↔
      (Aperture.Code.unary q y = 0 ∧
        (Aperture.Code.unary q x ≠ 0 ∨ y<x)) ∨
      (Aperture.Code.unary q y ≠ 0 ∧ Aperture.Code.unary q x ≠ 0 ∧ test p y x=1) := by
  rw [paddedCutExact]
  by_cases hy : Aperture.Code.unary q y=0 <;>
    by_cases hx : Aperture.Code.unary q x=0 <;> simp [hy,hx] <;> omega

def cutPresent {k : Nat} (hk : 2≤k) (p : Present k) (q : PR 1) : Present k where
  code := paddedCut p.code q
  proof := Classical.choose (cutStock hk p.code q ⟨p.proof,p.checked⟩)
  checked := Classical.choose_spec (cutStock hk p.code q ⟨p.proof,p.checked⟩)
  binary y x := by
    rw [paddedCutExact]
    split
    · split
      · split
        · exact .inr rfl
        · exact .inl rfl
      · exact .inr rfl
    · split
      · exact .inl rfl
      · exact p.binary _ _
  irreflexive x h := by
    rcases (paddedCutOne _ _ _ _).mp h with ⟨h,e⟩|⟨h,_,e⟩
    · rcases e with e|e <;> omega
    · exact p.irreflexive _ e
  transitive := by
    intro x y z hxy hyz
    apply (paddedCutOne _ _ _ _).mpr
    rcases (paddedCutOne _ _ _ _).mp hxy with ⟨hx,hy|hxy⟩|⟨hx,hy,hxy⟩
    · rcases (paddedCutOne _ _ _ _).mp hyz with ⟨e,_⟩|⟨_,hz,_⟩
      · contradiction
      · exact .inl ⟨hx,.inl hz⟩
    · rcases (paddedCutOne _ _ _ _).mp hyz with ⟨_,hz|hyz⟩|⟨_,hz,_⟩
      · exact .inl ⟨hx,.inl hz⟩
      · exact .inl ⟨hx,.inr (by omega)⟩
      · exact .inl ⟨hx,.inl hz⟩
    · rcases (paddedCutOne _ _ _ _).mp hyz with ⟨e,_⟩|⟨_,hz,hyz⟩
      · contradiction
      · exact .inr ⟨hx,hz,p.transitive hxy hyz⟩
  linear x y := by
    by_cases hx : Aperture.Code.unary q x=0 <;>
      by_cases hy : Aperture.Code.unary q y=0
    · rcases Nat.lt_trichotomy x y with h|rfl|h
      · exact .inr (.inl ((paddedCutOne _ _ _ _).mpr (.inl ⟨hx,.inr h⟩)))
      · exact .inl rfl
      · exact .inr (.inr ((paddedCutOne _ _ _ _).mpr (.inl ⟨hy,.inr h⟩)))
    · exact .inr (.inl ((paddedCutOne _ _ _ _).mpr (.inl ⟨hx,.inl hy⟩)))
    · exact .inr (.inr ((paddedCutOne _ _ _ _).mpr (.inl ⟨hy,.inl hx⟩)))
    · rcases p.linear x y with h|h|h
      · exact .inl h
      · exact .inr (.inl ((paddedCutOne _ _ _ _).mpr (.inr ⟨hx,hy,h⟩)))
      · exact .inr (.inr ((paddedCutOne _ _ _ _).mpr (.inr ⟨hy,hx,h⟩)))

#print axioms cutPresent
#print axioms taggedPresent
#print axioms fixedPresent
#print axioms widePresent
#print axioms numericPresent
end
end FiniteOrderAnalysis.TaggedPresentations
