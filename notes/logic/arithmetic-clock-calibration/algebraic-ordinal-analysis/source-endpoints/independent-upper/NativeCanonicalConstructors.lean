import NativeCanonicalPruning
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def ctor1 (a : X) (k : Nat) := forkN a (dbl (lit k))
def ctor2 (a b : X) (k : Nat) := forkN a (ctor1 b k)

theorem patternFork (p q : SynPat) (a b : X) :
    PatternN (.fork p q) (forkN a b) ↔ PatternN p a ∧ PatternN q b := by
  change (parity (forkN a b) ≠ Z ∧ PatternN p (l (forkN a b)) ∧ PatternN q (r (forkN a b))) ↔ _
  rw [leftFork,rightFork]
  have h : parity (forkN a b) ≠ Z := by rw [forkN_eq,parityOdd]; exact Equations.nz _
  exact ⟨fun h => h.2,fun ⟨hp,hq⟩ => ⟨h,hp,hq⟩⟩

theorem canonCtor1 (s : SynSort) (p : SynPat) (a : X) (k : Nat)
    (h : chainPat [p] k ∈ synPatterns s) (hp : PatternN p a) : Canon s (ctor1 a k) := by
  apply (flagPattern s _).mpr
  refine ⟨_,h,?_⟩
  change PatternN (.fork p (.atom k)) (forkN a (dbl (lit k)))
  exact (patternFork _ _ _ _).mpr ⟨hp,rfl⟩

theorem canonCtor2 (s : SynSort) (p q : SynPat) (a b : X) (k : Nat)
    (h : chainPat [p,q] k ∈ synPatterns s) (hp : PatternN p a) (hq : PatternN q b) :
    Canon s (ctor2 a b k) := by
  apply (flagPattern s _).mpr
  refine ⟨_,h,?_⟩
  change PatternN (.fork p (.fork q (.atom k))) (forkN a (forkN b (dbl (lit k))))
  exact (patternFork _ _ _ _).mpr ⟨hp,(patternFork _ _ _ _).mpr ⟨hq,rfl⟩⟩

theorem canonTermVar (i : X) : Canon .term (varN i) := by
  have e : varN i = ctor1 (dbl i) 0 := by unfold varN ctor1; change forkN (dbl i) Z = forkN (dbl i) (dbl Z); rw [show (dbl (Z:X)) = Z from by unfold dbl; rw [addZ]]
  rw [e]
  apply canonCtor1 .term .anyAtom _ 0 (by simp [synPatterns])
  exact parityEven i

theorem canonTermLam (a b : X) (ha : Canon .ty a) (hb : Canon .term b) :
    Canon .term (ctor2 a b 1) :=
  canonCtor2 .term (.ref .ty) (.ref .term) a b 1 (by simp [synPatterns]) ha hb

theorem canonTermApp (a b : X) (ha : Canon .term a) (hb' : Canon .term b) :
    Canon .term (appN a b) :=
  canonCtor2 .term (.ref .term) (.ref .term) a b 2 (by simp [synPatterns]) ha hb'

theorem canonTermGen (a b : X) (ha : Canon .kind a) (hb : Canon .term b) :
    Canon .term (ctor2 a b 3) :=
  canonCtor2 .term (.ref .kind) (.ref .term) a b 3 (by simp [synPatterns]) ha hb

theorem canonTermSpec (a b : X) (ha : Canon .term a) (hb : Canon .ty b) :
    Canon .term (ctor2 a b 4) :=
  canonCtor2 .term (.ref .term) (.ref .ty) a b 4 (by simp [synPatterns]) ha hb

theorem canonTermAsk (a : X) (ha : Canon .term a) : Canon .term (askN a) :=
  canonCtor1 .term (.ref .term) a 5 (by simp [synPatterns]) ha

theorem canonTyVar (i : X) : Canon .ty (varN i) := by
  have e : varN i = ctor1 (dbl i) 0 := by unfold varN ctor1; change forkN (dbl i) Z = forkN (dbl i) (dbl Z); rw [show (dbl (Z:X)) = Z from by unfold dbl; rw [addZ]]
  rw [e]
  apply canonCtor1 .ty .anyAtom _ 0 (by simp [synPatterns])
  exact parityEven i

theorem canonTyArrow (a b : X) (ha : Canon .ty a) (hb' : Canon .ty b) :
    Canon .ty (ctor2 a b 1) :=
  canonCtor2 .ty (.ref .ty) (.ref .ty) a b 1 (by simp [synPatterns]) ha hb'

theorem canonTyAll (a b : X) (ha : Canon .kind a) (hb : Canon .ty b) :
    Canon .ty (ctor2 a b 2) :=
  canonCtor2 .ty (.ref .kind) (.ref .ty) a b 2 (by simp [synPatterns]) ha hb

theorem canonTyLam (a b : X) (ha : Canon .kind a) (hb : Canon .ty b) :
    Canon .ty (ctor2 a b 3) :=
  canonCtor2 .ty (.ref .kind) (.ref .ty) a b 3 (by simp [synPatterns]) ha hb

theorem canonTyApp (a b : X) (ha : Canon .ty a) (hb' : Canon .ty b) :
    Canon .ty (ctor2 a b 4) :=
  canonCtor2 .ty (.ref .ty) (.ref .ty) a b 4 (by simp [synPatterns]) ha hb'

theorem canonKindStar : Canon .kind (Z:X) := by
  apply (flagPattern .kind _).mpr
  refine ⟨.atom 0,by simp [synPatterns],?_⟩
  change Z = dbl (Z:X)
  unfold dbl; rw [addZ]

/-- Canonical shape inversion exposed by constructor tag. -/
theorem canonAppFields (t : X) (ht : Canon .term t) (htag : tagN t = lit 2) :
    Canon .term (l t) ∧ Canon .term (l (r t)) ∧ t = appN (l t) (l (r t)) := by
  rcases canonTermShape t ht with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨f,hf,e⟩
  all_goals rw [e] at htag ⊢
  all_goals try
    first
      | rw [unaryTag] at htag
      | rw [binaryTag] at htag
    try change (lit 0:X) = _ at htag
    have eq := litInj htag
    omega
  rw [leftFork,rightFork,leftFork]
  exact ⟨ha,hb,rfl⟩

theorem canonAskFields (t : X) (ht : Canon .term t) (htag : tagN t = lit 5) :
    Canon .term (l t) ∧ t = askN (l t) := by
  rcases canonTermShape t ht with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨f,hf,e⟩
  all_goals rw [e] at htag ⊢
  all_goals try
    first
      | rw [unaryTag] at htag
      | rw [binaryTag] at htag
    try change (lit 0:X) = _ at htag
    have eq := litInj htag
    omega
  rw [leftFork]
  exact ⟨hf,rfl⟩

theorem canonLamFields (t : X) (ht : Canon .term t) (htag : tagN t = lit 1) :
    Canon .ty (l t) ∧ Canon .term (l (r t)) ∧ t = ctor2 (l t) (l (r t)) 1 := by
  rcases canonTermShape t ht with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨f,hf,e⟩
  all_goals rw [e] at htag ⊢
  all_goals try
    first
      | rw [unaryTag] at htag
      | rw [binaryTag] at htag
    try change (lit 0:X) = _ at htag
    have eq := litInj htag
    omega
  rw [leftFork,rightFork,leftFork]
  exact ⟨ha,hb,rfl⟩

theorem canonGenFields (t : X) (ht : Canon .term t) (htag : tagN t = lit 3) :
    Canon .kind (l t) ∧ Canon .term (l (r t)) ∧ t = ctor2 (l t) (l (r t)) 3 := by
  rcases canonTermShape t ht with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨f,hf,e⟩
  all_goals rw [e] at htag ⊢
  all_goals try
    first
      | rw [unaryTag] at htag
      | rw [binaryTag] at htag
    try change (lit 0:X) = _ at htag
    have eq := litInj htag
    omega
  rw [leftFork,rightFork,leftFork]
  exact ⟨ha,hb,rfl⟩

theorem canonSpecFields (t : X) (ht : Canon .term t) (htag : tagN t = lit 4) :
    Canon .term (l t) ∧ Canon .ty (l (r t)) ∧ t = ctor2 (l t) (l (r t)) 4 := by
  rcases canonTermShape t ht with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨f,hf,e⟩
  all_goals rw [e] at htag ⊢
  all_goals try
    first
      | rw [unaryTag] at htag
      | rw [binaryTag] at htag
    try change (lit 0:X) = _ at htag
    have eq := litInj htag
    omega
  rw [leftFork,rightFork,leftFork]
  exact ⟨ha,hb,rfl⟩

theorem canonVarFields (t : X) (ht : Canon .term t) (htag : tagN t = lit 0) :
    t = varN (half (l t)) := by
  rcases canonTermShape t ht with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨f,hf,e⟩
  all_goals rw [e] at htag ⊢
  all_goals try
    first
      | rw [unaryTag] at htag
      | rw [binaryTag] at htag
    try change (lit 0:X) = _ at htag
    have eq := litInj htag
    omega
  rw [leftFork,halfEven]
  unfold varN dbl
  rw [addZ]

#print axioms canonTermApp
#print axioms canonAppFields
#print axioms canonVarFields
end NativeLongAsk.FinitePlan.Numeric
