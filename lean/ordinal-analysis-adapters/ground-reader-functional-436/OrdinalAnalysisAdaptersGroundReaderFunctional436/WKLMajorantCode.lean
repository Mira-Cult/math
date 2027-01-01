import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLMatrixReadback
import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryMajorization
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Elementary.WKLFinite
open Ground.Elementary Ground.Elementary.Functional Aperture.Code

def oneNat (Γ : List Ty) : Term Γ .nat := .app .succ .zero
def oneFunction (Γ : List Ty) : Term Γ FTy := .lam (oneNat _)

def powTwo {Γ : List Ty} (n : Term Γ .nat) : Term Γ .nat :=
  .recN n (oneNat Γ) (.lam (.lam (bin plus (.var (.there .here)) (.var (.there .here)))))

theorem powTwoDen {Γ : List Ty} (n : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (powTwo n).den f ρ=2^(n.den f ρ) := by
  change Nat.rec (motive:=fun _=>Nat) 1 (fun i a=>(bin plus
    (.var (.there .here)) (.var (.there .here))).den f
      (extendD (A:=.nat) (extendD (A:=.nat) ρ a) i)) (n.den f ρ)=_
  have h (k : Nat) : Nat.rec (motive:=fun _=>Nat) 1 (fun i a=>(bin plus
    (.var (.there .here)) (.var (.there .here))).den f
      (extendD (A:=.nat) (extendD (A:=.nat) ρ a) i)) k = 2^k := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Nat.pow_succ]
      change (bin plus (.var (.there .here)) (.var (.there .here))).den f
          (extendD (A:=.nat) (extendD (A:=.nat) ρ _) k)=_
      rw [plusDen]
      change _+_=_
      rw [ih]
      exact (Nat.mul_two _).symm
  exact h _

def reachFunction (Γ : List Ty) : Term Γ FTy :=
  .lam (powTwo (.app .succ (.app .succ (.var .here))))

theorem oneFunctionDen {Γ : List Ty} (f : Nat→Nat) (ρ : DEnv Γ) :
    (oneFunction Γ).den f ρ=oneF := rfl

theorem reachFunctionDen {Γ : List Ty} (f : Nat→Nat) (ρ : DEnv Γ) :
    (reachFunction Γ).den f ρ=reachBound := by
  funext m
  unfold reachFunction
  change (powTwo (.app .succ (.app .succ (.var .here)))).den f (extendD ρ m)=_
  rw [powTwoDen]
  rfl

def requestTerm (Γ : List Ty) : Term Γ RequestWitnessType :=
  .lam (.lam (.lam (
    let d : Term (HType::FTy::FTy::Γ) .nat :=
      powTwo (.app .succ (.app (.app (.var .here) (oneFunction _)) (reachFunction _)))
    bin plus d (.app (.var (.there .here)) d))))

theorem requestTermDen {Γ : List Ty} (f : F) (ρ : DEnv Γ) :
    (requestTerm Γ).den f ρ=fun _ a h=>requestBound a h := by
  funext T a h
  unfold requestTerm
  change (bin plus _ _).den f (extendD (extendD (extendD ρ T) a) h)=_
  rw [plusDen]
  change (powTwo (.app .succ (.app (.app (.var .here) (oneFunction _)) (reachFunction _)))).den f
      (extendD (extendD (extendD ρ T) a) h)+
    a ((powTwo (.app .succ (.app (.app (.var .here) (oneFunction _)) (reachFunction _)))).den f
      (extendD (extendD (extendD ρ T) a) h))=_
  rw [powTwoDen]
  change 2^(h ((oneFunction _).den f _) ((reachFunction _).den f _)+1)+
    a (2^(h ((oneFunction _).den f _) ((reachFunction _).den f _)+1))=_
  rw [oneFunctionDen,reachFunctionDen]
  rfl

def majorantPackRaw (Γ : List Ty) : Pack Γ WTypes :=
  .cons (.lam (.lam (.lam (oneFunction _))))
    (.cons (.lam (.lam (.lam (reachFunction _))))
      (.cons (requestTerm Γ) .nil))

def majorantPack (Γ : List Ty) : Pack Γ (shape Ground.Negative.WKLSimple.simpleSentence).witness :=
  majorantPackRaw Γ

private theorem major3 {A B C D : Ty} {f g : Denote (.arr A (.arr B (.arr C D)))}
    (ok : ∀ a a',Strong A a a'→∀ b b',Strong B b b'→∀ c c',Strong C c c'→
      Strong D (f a b c) (g a' b' c'))
    (mono : ∀ a a',Strong A a a'→∀ b b',Strong B b b'→∀ c c',Strong C c c'→
      Strong D (g a b c) (g a' b' c')) :
    Strong (.arr A (.arr B (.arr C D))) f g := by
  intro a a' ha
  constructor
  · intro b b' hb
    constructor
    · intro c c' hc
      exact ⟨ok a a' ha b b' hb c c' hc,
        mono a' a' (strongRight ha) b' b' (strongRight hb) c c' hc⟩
    · intro c c' hc
      exact ⟨mono a' a' (strongRight ha) b b' hb c c' hc,
        mono a' a' (strongRight ha) b' b' (strongRight hb) c c' hc⟩
  · intro b b' hb
    constructor
    · intro c c' hc
      exact ⟨mono a a' ha b b' hb c c' hc,
        mono a' a' (strongRight ha) b' b' (strongRight hb) c c' hc⟩
    · intro c c' hc
      exact ⟨mono a' a' (strongRight ha) b b' hb c c' hc,
        mono a' a' (strongRight ha) b' b' (strongRight hb) c c' hc⟩

theorem semanticWitnessMajor {Γ : List Ty} (f : F) (ρ : DEnv Γ) :
    StrongValues semanticWitness ((majorantPack Γ).den f ρ) := by
  have reachDen : (Term.lam (A:=FTy) (Term.lam (A:=FTy) (Term.lam (A:=HType)
      (reachFunction (HType::FTy::FTy::Γ))))).den f ρ = fun _ _ _=>reachBound := by
    funext T a h
    exact reachFunctionDen f _
  have oneDen : (Term.lam (A:=FTy) (Term.lam (A:=FTy) (Term.lam (A:=HType)
      (oneFunction (HType::FTy::FTy::Γ))))).den f ρ = fun _ _ _=>oneF := rfl
  change StrongValues (semanticWitness : Values WTypes) ((majorantPackRaw Γ).den f ρ)
  change (Strong BranchWitnessType (fun T a h=>(payload T a h).B) 
      ((Term.lam (A:=FTy) (Term.lam (A:=FTy) (Term.lam (A:=HType)
        (oneFunction (HType::FTy::FTy::Γ))))).den f ρ)) ∧
    (Strong BranchWitnessType (fun T a h=>(payload T a h).g)
      ((Term.lam (A:=FTy) (Term.lam (A:=FTy) (Term.lam (A:=HType)
        (reachFunction (HType::FTy::FTy::Γ))))).den f ρ)) ∧
    (Strong RequestWitnessType (fun T a h=>(payload T a h).request) ((requestTerm Γ).den f ρ)) ∧ True
  constructor
  · rw [oneDen]
    apply major3
    · intro T Ts ht a as ha h hs hh
      exact binaryStrong (payloadBinary T a h)
    · intro _ _ _ _ _ _ _ _ _
      exact oneStrong
  constructor
  · rw [reachDen]
    apply major3
    · intro T Ts ht a as ha h hs hh
      exact witnessStrong (payloadReach T a h)
    · intro _ _ _ _ _ _ _ _ _
      exact reachStrong
  · constructor
    · rw [requestTermDen]
      apply major3
      · intro T Ts ht a as ha h hs hh
        exact requestControlled T a as h hs ha hh
      · intro T Ts ht a as ha h hs hh
        exact requestBoundMono ha hh
    · trivial

#print axioms majorantPack
#print axioms semanticWitnessMajor
end Ground.Elementary.WKLFinite
