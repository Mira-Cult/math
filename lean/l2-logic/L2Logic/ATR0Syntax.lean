import L2Logic.ACA0Certificate

/-! Arithmetic transfinite recursion in the ordinary two-sorted language.
Set variables: 0 domain, 1 strict comparison, 2 subset used in WO,
3 result graph, 4 earlier-history slice. Number variables 0 and 1
are the stage and output coordinate; the other bound numbers occur
only in the displayed auxiliary formulas. Additional parameters of
the arithmetic defining formula may be freely named. -/
set_option autoImplicit false
namespace L2Logic.ATR0
open L2Logic.L2

def graph (X a n : Nat) : Form := CodedOmega.graphMember X 5 (.var a) (.var n)
def rel (a b : Nat) : Form := graph 1 a b
def dom (a : Nat) : Form := .mem (.var a) 0

def linear : Form :=
  .and (.all0 0 (.imp (dom 0) (.neg (rel 0 0))))
    (.and
      (.all0 0 (.all0 1 (.imp (dom 0) (.imp (dom 1)
        (.imp (.neg (.eq (.var 0) (.var 1))) (.or (rel 0 1) (rel 1 0)))))))
      (.all0 0 (.all0 1 (.all0 2 (.imp (dom 0) (.imp (dom 1) (.imp (dom 2)
        (.imp (rel 0 1) (.imp (rel 1 2) (rel 0 2))))))))))

def leastSubset : Form :=
  .all1 2 (.imp
    (.and (.all0 0 (.imp (.mem (.var 0) 2) (dom 0))) (.ex0 0 (.mem (.var 0) 2)))
    (.ex0 0 (.and (.mem (.var 0) 2)
      (.all0 1 (.imp (.mem (.var 1) 2) (.neg (rel 1 0)))))))

def wellOrder : Form := .and linear leastSubset

def coverage : Form := .all0 0 (.all0 1 (.imp (graph 3 0 1) (dom 0)))

def slice : Form :=
  .all0 2 (.all0 3 (.iff (graph 4 2 3)
    (.and (dom 2) (.and (rel 2 0) (graph 3 2 3)))))

def stage (p : Form) : Form :=
  .ex1 4 (.and slice (.all0 1 (.iff (graph 3 0 1) p)))

def recursion (p : Form) : Form :=
  .ex1 3 (.and coverage (.all0 0 (.imp (dom 0) (stage p))))

def atrAx (p : Form) : Form := .imp wellOrder (recursion p)

def Allowed (p : Form) : Prop := (IsArith p ∧ 2∉p.freeSetVars) ∧ 3∉p.freeSetVars

def allowedCheck (p : Form) : Bool :=
  ACA0.arithCheck p && decide (2∉p.freeSetVars) && decide (3∉p.freeSetVars)

theorem allowedExact (p : Form) : allowedCheck p=true ↔ Allowed p := by
  simp [allowedCheck,Allowed]

/-- Search only the finite subformulas of the proposed literal instance.
This is a syntax matcher for a fixed schema, not a proof recognizer. -/
def subforms : Form → List Form
  | p@(.imp q r) => p :: (subforms q ++ subforms r)
  | p@(.neg q) | p@(.all0 _ q) | p@(.all1 _ q) => p :: subforms q
  | p => [p]

theorem selfSubform (p : Form) : p∈subforms p := by
  cases p <;> simp [subforms]

theorem axiomSubform (p : Form) : p∈subforms (atrAx p) := by
  simp [atrAx,recursion,stage,L2.Form.ex1,L2.Form.iff,L2.Form.and,subforms,selfSubform]

def Extra (f : Form) : Prop := ∃ p, Allowed p ∧ atrAx p=f

def extraCheck (f : Form) : Bool :=
  (subforms f).any fun p=>allowedCheck p && decide (atrAx p=f)

theorem extraExact (f : Form) : extraCheck f=true ↔ Extra f := by
  simp only [extraCheck,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,allowedExact,Extra]
  constructor
  · rintro ⟨p,_,h,e⟩; exact ⟨p,h,e⟩
  · rintro ⟨p,h,rfl⟩; exact ⟨p,axiomSubform p,h,rfl⟩

abbrev Derives := ACA0.Derives Extra
abbrev Accepts := ACA0.Certificate.Accepts Extra
abbrev check := ACA0.Certificate.check extraCheck

theorem checkExact (c : ACA0.Certificate) (p : Form) :
    check c p=true ↔ Accepts c p :=
  ACA0.Certificate.checkExact extraExact c p

theorem derivesIffCheck (p : Form) : Derives p ↔ ∃ c, check c p=true := by
  constructor
  · intro d
    obtain ⟨c,h,e⟩ := ACA0.Certificate.complete extraExact d
    exact ⟨c,by simp [check,ACA0.Certificate.check,h,e]⟩
  · rintro ⟨c,h⟩
    exact ACA0.Certificate.acceptsSound extraExact ((checkExact c p).mp h)

#print axioms allowedExact
#print axioms extraExact
#print axioms checkExact
#print axioms derivesIffCheck
end L2Logic.ATR0
