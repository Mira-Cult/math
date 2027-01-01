import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaBoundedSound
/-! A syntax-directed positive graph receipt has two independent
parts: the raw-matrix numeric extraction/refutation bridge, and a
fixed elementary receipt on a true formula. Existential construction
requires a separate proof that its named choice really witnesses the
formula. This is not a semantic truth-to-code oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

structure PositiveReceipt (Γ : List Ty) (p : Form) where
  bridge : SigmaBridge Γ p
  code : Term Γ .nat

structure PositiveReceipt.Valid {Γ p} (a : PositiveReceipt Γ p) (e : Env Γ) : Prop where
  bridgeValid : a.bridge.Valid e
  receiptCorrect : ∀ f ρ,truth (e.den f ρ) p→a.bridge.test.den f ρ (a.code.den f ρ)=0

def PositiveReceipt.bounded {Γ} (e : Env Γ) (p : Form) (h : RCA0.Bounded p) : PositiveReceipt Γ p :=
  ⟨SigmaBridge.ofDecision (boundedDecision p Γ e h),.zero⟩

theorem PositiveReceipt.bounded_valid {Γ} (e : Env Γ) (p : Form) (h : RCA0.Bounded p) :
    (PositiveReceipt.bounded e p h).Valid e := by
  let d:=boundedDecision p Γ e h
  have hd:=boundedDecision_valid p Γ e h
  constructor
  · exact SigmaBridge.ofDecision_valid d e hd
  · intro f ρ ok
    change (d.test.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).den f (extendD (A:=.nat) ρ 0)=0
    rw [Term.rename_den (fun {_} i=>(Var.there i : Var (.nat::Γ) _)) d.test f ρ _ (fun {_} _=>rfl)]
    exact (hd.exact f ρ).mpr ok

def PositiveReceipt.and {Γ p q} (a : PositiveReceipt Γ p) (b : PositiveReceipt Γ q) :
    PositiveReceipt Γ (Form.and p q) := ⟨a.bridge.and b.bridge,bin (pair (.proj 0) (.proj 1)) a.code b.code⟩

theorem PositiveReceipt.and_valid {Γ p q} (a : PositiveReceipt Γ p) (b : PositiveReceipt Γ q) (e : Env Γ)
    (ha : a.Valid e) (hb : b.Valid e) : (a.and b).Valid e := by
  constructor
  · exact SigmaBridge.and_valid a.bridge b.bridge e ha.bridgeValid hb.bridgeValid
  · intro f ρ h
    change ¬(truth (e.den f ρ) p→¬truth (e.den f ρ) q) at h
    have hp:truth (e.den f ρ) p:=Classical.byContradiction (fun n=>h (fun hp=>False.elim (n hp)))
    have hq:truth (e.den f ρ) q:=Classical.byContradiction (fun n=>h (fun _=>n))
    change (a.bridge.and b.bridge).test.den f ρ ((bin (pair (.proj 0) (.proj 1)) a.code b.code).den f ρ)=0
    apply (andSigmaTestExact a.bridge b.bridge f ρ _).mpr
    rw [bin_den]
    have ep : test (pair (.proj 0) (.proj 1)) (a.code.den f ρ) (b.code.den f ρ)=encode (a.code.den f ρ) (b.code.den f ρ) := by
      unfold test
      rw [runPair]
      rfl
    rw [ep,decoded]
    exact ⟨ha.receiptCorrect f ρ hp,hb.receiptCorrect f ρ hq⟩

def PositiveReceipt.ex {Γ p} (x : Nat) (n : Term Γ .nat) (a : PositiveReceipt (.nat::Γ) p) :
    PositiveReceipt Γ (Form.ex0 x p) :=
  ⟨a.bridge.ex x,bin (pair (.proj 0) (.proj 1)) n (a.code.subst (Sub.single n))⟩

theorem PositiveReceipt.ex_valid {Γ p} (x : Nat) (n : Term Γ .nat) (a : PositiveReceipt (.nat::Γ) p)
    (e : Env Γ) (ha : a.Valid (body0 e x))
    (choice : ∀ f ρ,truth (e.den f ρ) (Form.ex0 x p)→truth ((body0 e x).den f (extendD ρ (n.den f ρ))) p) :
    (PositiveReceipt.ex x n a).Valid e := by
  constructor
  · exact SigmaBridge.ex_valid a.bridge e x ha.bridgeValid
  · intro f ρ h
    change (exTest a.bridge).den f ρ ((bin (pair (.proj 0) (.proj 1)) n (a.code.subst (Sub.single n))).den f ρ)=0
    rw [exTestExact,bin_den]
    change a.bridge.test.den f (extendD ρ (decode ((pair (.proj 0) (.proj 1):PR 2).eval
      (cons (n.den f ρ) (cons ((a.code.subst (Sub.single n)).den f ρ) Fin.elim0)))).1)
      (decode ((pair (.proj 0) (.proj 1):PR 2).eval (cons (n.den f ρ) (cons ((a.code.subst (Sub.single n)).den f ρ) Fin.elim0)))).2=0
    rw [runPair,decoded,Term.subst_den (Sub.single n) a.code f (extendD ρ (n.den f ρ)) ρ (fun {_} i=>Sub.single_den n f ρ i)]
    exact ha.receiptCorrect f _ (choice f ρ h)

def PositiveReceipt.bAll {Γ p} (e : Env Γ) (x : Nat) (t : NumTerm) (a : PositiveReceipt (.nat::Γ) p) :
    PositiveReceipt Γ (bAllForm x t p) :=
  ⟨a.bridge.bAll (term e t) x t,tableCode (term e t) (.lam a.code)⟩

theorem PositiveReceipt.bAll_valid {Γ p} (e : Env Γ) (x : Nat) (t : NumTerm) (fresh : x∉t.vars)
    (a : PositiveReceipt (.nat::Γ) p) (ha : a.Valid (body0 e x)) :
    (PositiveReceipt.bAll e x t a).Valid e := by
  constructor
  · exact SigmaBridge.bAll_valid a.bridge e x t fresh ha.bridgeValid
  · intro f ρ h
    change (a.bridge.bAll (term e t) x t).test.den f ρ ((tableCode (term e t) (.lam a.code)).den f ρ)=0
    apply (bAllTestExact a.bridge (term e t) x t f ρ _).mpr
    intro i hi
    rw [tableCodeExact,tableLookupExact _ _ _ hi]
    change a.bridge.test.den f (extendD ρ i) (a.code.den f (extendD ρ i))=0
    apply ha.receiptCorrect
    rw [body0Exact]
    apply h i
    change (PALogic.Spec.PA.Term.var x).eval ((e.den f ρ).withNum x i).num<t.eval ((e.den f ρ).withNum x i).num
    rw [termFresh (e.den f ρ) t x i fresh,←term_den e t f ρ]
    simpa [PALogic.Spec.PA.Term.eval,DEnvS.withNum] using hi

#print axioms PositiveReceipt.bounded_valid
#print axioms PositiveReceipt.and_valid
#print axioms PositiveReceipt.ex_valid
#print axioms PositiveReceipt.bAll_valid
end Ground.Elementary.Functional
