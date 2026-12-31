import L2Logic.RelationObjectRules
import L2Logic.PRGraphCompose

/-! The actual arithmetized relation membership compiler agrees with
the original membership formula at the unique graph value. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem memEq {a b : Term} (X : Nat) (e : D T Γ (.eq a b)) (d : D T Γ (.mem a X)) : D T Γ (.mem b X) := by
  let p:=L2.Form.mem (.var 0) X
  have r : D T Γ (.imp (.eq a b) (.imp (.mem a X) (.mem b X))) := by
    simpa [p,L2.Form.subst0,Term.subst] using
      (lift (T:=T) (Γ:=Γ) (.ax (.eqSubst 0 a b p trivial trivial)))
  exact mp (mp r e) d

private theorem memBodySubst {n : Nat} (p : PR n) (ts : Fin n→Term) (X x y : Nat)
    (hf : ∀ i,x∉(ts i).vars) (hy : y∉boundNums (.and (graph p ts (.var x)) (.mem (.var x) X))) :
    D T Γ ((L2.Form.and (graph p ts (.var x)) (.mem (.var x) X)).subst0 x (.var y)) ↔
      D T Γ (.and (graph p ts (.var y)) (.mem (.var y) X)) := by
  have e : (fun i=>(ts i).subst x (.var y))=ts:=funext (fun i=>term_subst_of_not_mem _ _ _ (hf i))
  have safe:=safeVarOfNoBind x y (.and (graph p ts (.var x)) (.mem (.var x) X)) hy
  simp only [L2.Form.and,SafeSubst0] at safe
  have h:=graphSubstDerives (T:=T) (Γ:=Γ) p ts (.var x) x (.var y) safe.1
  rw [e] at h
  simp only [Term.subst,ite_true] at h
  let H:=under T Γ
  change D T Γ (.and ((graph p ts (.var x)).subst0 x (.var y)) ((L2.Form.mem (.var x) X).subst0 x (.var y))) ↔ _
  simp only [L2.Form.subst0,Term.subst,ite_true]
  constructor
  · intro d
    exact H.and_intro (h.mp (H.mp (H.and_left _ _) d)) (H.mp (H.and_right _ _) d)
  · intro d
    exact H.and_intro (h.mpr (H.mp (H.and_left _ _) d)) (H.mp (H.and_right _ _) d)

theorem memCompileValue {n : Nat} (p : PR n) (ts : Fin n→Term) (X : Nat) (a : Term)
    (d : D T Γ (graph p ts a)) :
    D T Γ ((Relation.mem X p).compile ts) ↔ D T Γ (.mem a X) := by
  let x:=bound ts .zero
  let P:=L2.Form.and (graph p ts (.var x)) (.mem (.var x) X)
  have hf (i : Fin n) : x∉(ts i).vars:=fun h=>Nat.lt_irrefl _ (boundArg ts .zero i x h)
  change D T Γ (.ex0 x P) ↔ D T Γ (.mem a X)
  constructor
  · intro md
    apply withExistsFreshShadow md []
    intro y _ _ _ hy
    let Δ:=Γ++[P.subst0 x (.var y)]
    have both := (memBodySubst (T:=T) (Γ:=Δ) p ts X x y hf hy).mp (hyp (by simp [Δ,P]))
    let H:=under T Δ
    have g : D T Δ (graph p ts (.var y)):=H.mp (H.and_left _ _) both
    have m : D T Δ (.mem (.var y) X):=H.mp (H.and_right _ _) both
    exact memEq X (compileFunctional p Δ ts (.var y) a g (weaken d (fun q h=>List.mem_append_left _ h))) m
  · intro md
    apply withGraphValue p ts (.ex0 x P) (boundNums P)
    intro y hy g
    let Δ:=Γ++[graph p ts (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have eq:=compileFunctional p Δ ts a (.var y) (weaken d ext) g
    have m:=memEq X eq (weaken md ext)
    have both : D T Δ (.and (graph p ts (.var y)) (.mem (.var y) X)):=(under T Δ).and_intro g m
    exact ex0Intro (safeVarOfNoBind x y P hy) ((memBodySubst p ts X x y hf hy).mpr both)

theorem memComposeInputs {m k : Nat} (p : PR k) (gs : Fin k→PR m) (ts : Fin m→Term)
    (zs : Fin k→Term) (X : Nat) (ds : ∀ i,D T Γ (graph (gs i) ts (zs i))) :
    D T Γ ((Relation.mem X (composeInputs p gs)).compile ts) ↔
      D T Γ ((Relation.mem X p).compile zs) := by
  constructor
  · intro d
    apply withGraphValue p zs _ []
    intro y _ g
    let Δ:=Γ++[graph p zs (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have gc := (graphComposeInputs p gs ts zs (.var y) (fun i=>weaken (ds i) ext)).mpr g
    exact (memCompileValue p zs X (.var y) g).mpr ((memCompileValue (composeInputs p gs) ts X (.var y) gc).mp (weaken d ext))
  · intro d
    apply withGraphValue p zs _ []
    intro y _ g
    let Δ:=Γ++[graph p zs (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have gc := (graphComposeInputs p gs ts zs (.var y) (fun i=>weaken (ds i) ext)).mpr g
    exact (memCompileValue (composeInputs p gs) ts X (.var y) gc).mpr ((memCompileValue p zs X (.var y) g).mp (weaken d ext))

#print axioms memCompileValue
#print axioms memComposeInputs
end L2Logic.Arithmetized.Relation
