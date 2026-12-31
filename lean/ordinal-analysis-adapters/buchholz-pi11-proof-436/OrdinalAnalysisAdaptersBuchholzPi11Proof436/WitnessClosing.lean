import OrdinalAnalysisAdaptersBuchholzPi11436.FiniteCutTransfer
import PRAL2Bridge.PRAL2GraphBridge

/-! Literal numerical witness closure for the named finite-ID source
translation. Fresh graph witnesses occupy even source names. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open Aperture.PRA.Object (Tm Fm)
variable {A : AtomFamily} {T : F→Prop} {Γ : List F}

theorem withTermValueEven (t : Tm) (ρ : Nat→NTerm) (goal : F) (avoid : List Nat)
    (branch : ∀ y, y%2=0 → y∉avoid →
      D T (Γ++[termGraph t ρ (.var y)]) (termGraph t ρ (.var y)) →
      D T (Γ++[termGraph t ρ (.var y)]) goal) : D T Γ goal := by
  let ts : Fin t.bound→NTerm := fun i=>ρ i.val
  let used := (List.ofFn ts).flatMap Term.vars++Γ.flatMap Form.freeNumVars++goal.freeNumVars++avoid
  let y := freshName used
  have ⟨ey,fy⟩ := freshName_spec used
  have ht (i : Fin t.bound) : y∉(ts i).vars := by
    intro h
    have h' : y∈(List.ofFn ts).flatMap Term.vars := List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact fy (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h')))
  have d : D T Γ (.ex0 y (termGraph t ρ (.var y))) := by
    exact weaken (compileTotal (termProgram t.bound t) ts y ht) (by simp)
  apply ex0Elim d (branch y ey (fun h=>fy (List.mem_append_right _ h)) (hyp (by simp)))
  · intro q hq h
    have e : y∈Γ.flatMap Form.freeNumVars := List.mem_flatMap.mpr ⟨q,hq,h⟩
    exact fy (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ e)))
  · intro h; exact fy (List.mem_append_left _ (List.mem_append_right _ h))

/-- The actual source existential connective is the implication to
source falsity of a universal implication to source falsity. -/
theorem existsIntroTr {e : E} {p : Formula} {Q : F} (ge : good e)
    (hQ : Tr A e (existsF p) Q) (s : NTerm) (gs : EvenTerm s)
    (hd : ∀ P,Tr A (s::e) p P→D T Γ P) : D T Γ Q := by
  let avoid := s.vars.filter (fun v=>!(decide (v∈names e)))
  have he : ∀ x∈avoid,x%2=0 ∧ x∉names e := by
    intro x hx
    have ht := List.mem_filter.mp hx
    exact ⟨gs _ ht.1,by simpa using ht.2⟩
  let x := freshName (avoid++names e)
  have ⟨ex,fx⟩ := freshName_spec (avoid++names e)
  have xe : x∉names e := fun h=>fx (List.mem_append_right _ h)
  have xa : x∉avoid := fun h=>fx (List.mem_append_left _ h)
  have he' : ∀ v∈avoid,v%2=0 ∧ v∉names (.var x::e) := by
    intro v hv
    refine ⟨(he v hv).1,?_⟩
    intro hm
    simp only [names,List.flatMap_cons,PALogic.Spec.PA.Term.vars,List.singleton_append,List.mem_cons] at hm
    rcases hm with eq|hm
    · exact xa (eq ▸ hv)
    · exact (he v hv).2 hm
  let B := canonical A (.var x::e) avoid p
  have ⟨hp,hf⟩ := canonicalSpec A (.var x::e) avoid p he'
  change Tr A (.var x::e) p B at hp
  change ∀ v∈avoid,v∉allNames B at hf
  let R : F := .imp (.all0 x (.imp B (.neg (.eq .zero .zero)))) (.neg (.eq .zero .zero))
  have hR : Tr A e (existsF p) R := .imp (.all ex xe (.imp hp .bot)) .bot
  apply mp (lift (hR.implies ge hQ T))
  obtain ⟨safe,hs⟩ := hp.substNum x s (goodConsVar ge ex) ex gs
    (by simp [names,PALogic.Spec.PA.Term.vars]) (by
      intro v hv hvP
      by_cases hve : v∈names e
      · exact List.mem_append_right _ hve
      · have hav : v∈avoid := List.mem_filter.mpr ⟨hv,by simp [hve]⟩
        exact False.elim (hf v hav hvP))
  rw [envSubHead e x s xe] at hs
  change D T Γ (.imp (.all0 x (.imp B (.neg (.eq .zero .zero)))) (.neg (.eq .zero .zero)))
  apply introImp
  have hAll : D T (Γ++[.all0 x (.imp B (.neg (.eq .zero .zero)))]) (.all0 x (.imp B (.neg (.eq .zero .zero)))) := hyp (by simp)
  have inst := all0Elim hAll s (show SafeSubst0 x s (.imp B (.neg (.eq .zero .zero))) from ⟨safe,True.intro⟩)
  exact mp inst (weaken (hd _ hs) (fun q hq=>List.mem_append_left _ hq))

def existsClose : Nat→Formula→Formula
  | 0,p=>p
  | n+1,p=>existsF (existsClose n p)

private theorem existsCloseIntroRev {e : E} {p : Formula} {Q : F} (xs : List NTerm)
    (gx : good xs) (ge : good e) (hQ : Tr A e (existsClose xs.length p) Q)
    (hd : ∀ P,Tr A (xs.reverse++e) p P→D T Γ P) : D T Γ Q := by
  induction xs generalizing e Q with
  | nil=>exact hd _ hQ
  | cons s xs ih =>
    have gs : EvenTerm s := gx s (by simp)
    have gxs : good xs := fun t h=>gx t (List.mem_cons_of_mem _ h)
    rw [List.length_cons,existsClose] at hQ
    apply existsIntroTr ge hQ s gs
    intro P hP
    apply ih gxs (fun t ht=>by
      rcases List.mem_cons.mp ht with rfl|he
      · exact gs
      · exact ge t he) hP
    intro P hP
    exact hd _ (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hP)

theorem existsCloseIntro {e : E} {p : Formula} {Q : F} (ys : List NTerm)
    (gy : good ys) (ge : good e) (hQ : Tr A e (existsClose ys.length p) Q)
    (hd : ∀ P,Tr A (ys++e) p P→D T Γ P) : D T Γ Q := by
  apply existsCloseIntroRev ys.reverse (fun t h=>gy t (List.mem_reverse.mp h)) ge
  · simpa only [List.length_reverse] using hQ
  · intro P h
    exact hd _ (by simpa only [List.reverse_reverse] using h)

def termValues (ρ : Nat→NTerm) (Γ : List F) : List Tm→List NTerm→Prop
  | [],[]=>True
  | t::ts,y::ys=>D T Γ (termGraph t ρ y) ∧ termValues ρ Γ ts ys
  | _,_=>False

theorem termValuesWeaken (ρ : Nat→NTerm) {Γ Δ : List F} (h : ∀ q∈Γ,q∈Δ)
    (ts : List Tm) (ys : List NTerm) (hv : termValues (T:=T) ρ Γ ts ys) :
    termValues (T:=T) ρ Δ ts ys := by
  induction ts generalizing ys with
  | nil=>cases ys <;> exact hv
  | cons t ts ih=>
    cases ys with
    | nil=>exact hv
    | cons y ys=>exact ⟨weaken hv.1 h,ih _ hv.2⟩

theorem termValuesLength (ρ : Nat→NTerm) (Γ : List F)
    (ts : List Tm) (ys : List NTerm) (hv : termValues (T:=T) ρ Γ ts ys) :
    ts.length=ys.length := by
  induction ts generalizing ys with
  | nil=>cases ys <;> simp [termValues] at hv ⊢
  | cons t ts ih=>
    cases ys with
    | nil=>exact False.elim hv
    | cons y ys=>simp only [List.length_cons]; rw [ih _ hv.2]

/-- Evaluate a finite roster of actual PR witness terms using literal
PA graph totality. No semantic existence or choice is used. -/
theorem withTermValues (ρ : Nat→NTerm) (ts : List Tm) (goal : F) (avoid : List Nat)
    (branch : ∀ Δ ys,(∀ q∈Γ,q∈Δ)→good ys→termValues (T:=T) ρ Δ ts ys→D T Δ goal) :
    D T Γ goal := by
  induction ts generalizing Γ with
  | nil=>exact branch Γ [] (fun _ h=>h) (by simp [good]) True.intro
  | cons t ts ih=>
    apply withTermValueEven t ρ goal avoid
    intro y ey _ hy
    let Δ:=Γ++[termGraph t ρ (.var y)]
    apply ih
    intro Δ' ys ext gy hv
    exact branch Δ' (.var y::ys)
      (fun q h=>ext q (List.mem_append_left _ h))
      (goodConsVar gy ey)
      ⟨weaken hy ext,hv⟩

#print axioms withTermValueEven
#print axioms existsCloseIntro
#print axioms withTermValues
end ParameterFreeReaders.ObjectID.Named
