import OrdinalAnalysisAdaptersGroundReaderFunctional436.RecursiveMajorization
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary
open Ground.Elementary.Functional

/-- Strong majorant compiler for the original elementary term grammar.
Every output is a literal term with ground-result recursion only. -/
def Term.major {Γ A} : Term Γ A→Term Γ A
  | .var i=>.var i
  | .zero=>.zero
  | .succ=>.succ
  | .ask=>.ask
  | .prim p ts=>primitiveMajor p (fun i=>(ts i).major)
  | .lam b=>.lam b.major
  | .app a b=>.app a.major b.major
  | .recN n z s=>recMajor n.major z.major s.major

theorem Term.strongMajor {Γ : List Ty} {A : Ty} (t : Term Γ A)
    (f g : Nat→Nat) (hf : Strong FTy f g) (ρ δ : DEnv Γ)
    (h : StrongEnv ρ δ) :
    Strong A (t.den f ρ) (t.major.den g δ) ∧ Strong A (t.major.den f ρ) (t.major.den g δ) := by
  induction t generalizing f g with
  | var i=>exact ⟨h i,h i⟩
  | zero=>exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ=>exact ⟨fun a b ab=>⟨Nat.succ_le_succ ab,Nat.succ_le_succ ab⟩,
      fun a b ab=>⟨Nat.succ_le_succ ab,Nat.succ_le_succ ab⟩⟩
  | ask=>exact ⟨hf,hf⟩
  | prim p ts ih=>
    exact ⟨primitiveMajorBound p ts (fun i=>(ts i).major) f g ρ δ
      (fun i=>(ih i f g hf ρ δ h).1),
      primitiveMajorCompare p (fun i=>(ts i).major) f g ρ δ
      (fun i=>(ih i f g hf ρ δ h).2)⟩
  | lam b ih=>
    constructor
    · intro a c ac
      exact ⟨(ih f g hf (extendD ρ a) (extendD δ c) (strongEnvExtend h ac)).1,
        (ih g g (strongRight hf) (extendD δ a) (extendD δ c) (strongEnvExtend (strongEnvRight h) ac)).2⟩
    · intro a c ac
      exact ⟨(ih f g hf (extendD ρ a) (extendD δ c) (strongEnvExtend h ac)).2,
        (ih g g (strongRight hf) (extendD δ a) (extendD δ c) (strongEnvExtend (strongEnvRight h) ac)).2⟩
  | app a b ia ib=>
    exact ⟨strongApp (ia f g hf ρ δ h).1 (ib f g hf ρ δ h).1,strongApp (ia f g hf ρ δ h).2 (ib f g hf ρ δ h).2⟩
  | recN n z s inat iz is=>
    constructor
    · change (Term.recN n z s).den f ρ≤(recMajor n.major z.major s.major).den g δ
      rw [recMajorDen]
      exact recRawBound _ _ _ _ _ _ (inat f g hf ρ δ h).1 (iz f g hf ρ δ h).1 (is f g hf ρ δ h).1
    · change (recMajor n.major z.major s.major).den f ρ≤(recMajor n.major z.major s.major).den g δ
      rw [recMajorDen,recMajorDen]
      exact recMajorCompare _ _ _ _ _ _ (inat f g hf ρ δ h).2 (iz f g hf ρ δ h).2 (is f g hf ρ δ h).2

def Pack.major {Γ xs} : Pack Γ xs→Pack Γ xs
  | .nil=>.nil
  | .cons t rest=>.cons t.major (major rest)

theorem Pack.strongMajor {Γ xs} (p : Pack Γ xs)
    (f g : Nat→Nat) (hf : Strong FTy f g) (ρ δ : DEnv Γ) (h : StrongEnv ρ δ) :
    StrongValues (p.den f ρ) (p.major.den g δ) := by
  induction p with
  | nil=>trivial
  | cons t ts ih=>exact ⟨(t.strongMajor f g hf ρ δ h).1,ih⟩

#print axioms Term.major
#print axioms Term.strongMajor
#print axioms Pack.strongMajor
end Ground.Elementary
