import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressUniform
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Ordinal

noncomputable section
variable (R : Nat→Nat→Prop) [IsWellOrder Nat R]
variable (baseTruth : Nat→List Nat→Bool) (r p : Nat)

/-- An external predicate P_y is the strict lower segment of y.  The
remaining arithmetic vocabulary has one fixed interpretation. -/
noncomputable def thresholdTruth (y : Nat) (s : Nat) (xs : List Nat) : Bool := by
  classical
  exact if s=p then match xs with | [x] => decide (R x y) | _=>false else baseTruth s xs

def P (t : NTerm) (b : Bool) : Formula := .arith p [t] b
def edge (x : Nat) (z : NTerm) : Formula := .disj (.arith r [z,.num x] false) (P p z true)
def cone (x : Nat) : Formula := .all (edge r p x (.var 0))
def witness (x : Nat) : Formula := .conj (P p (.num x) false) (cone r p x)
def Ebody : Formula := .conj (P p (.var 0) false) (.all (.disj (.arith r [.var 0,.var 1] false) (P p (.var 0) true)))
def E : Formula := .ex (Ebody r p)

theorem EbodyAt (x : Nat) : (Ebody r p).at (.num x)=witness r p x := rfl
theorem coneAt (x z : Nat) : (edge r p x (.var 0)).at (.num z)=edge r p x (.num z) := rfl

inductive Allowed : Formula→Prop
  | lit (s : Nat) (xs : List NTerm) (b : Bool) : Allowed (.arith s xs b)
  | progress : Allowed (E r p)
  | point (x : Nat) : Allowed (witness r p x)
  | pred (x : Nat) : Allowed (cone r p x)
  | pair (x z : Nat) : Allowed (edge r p x (.num z))

abbrev AllowedSequent (Γ : Sequent) : Prop := ∀ a∈Γ, Allowed r p a

def sat (truth : Nat→List Nat→Bool) (env : Nat→Nat) : Formula→Prop
  | .arith s xs b => truth s (xs.map (NTerm.eval env))=b
  | .row _ _ b => b=false
  | .conj a b => sat truth env a ∧ sat truth env b
  | .disj a b => sat truth env a ∨ sat truth env b
  | .all a => ∀ n,sat truth (fun i=>match i with | 0=>n | k+1=>env k) a
  | .ex a => ∃ n,sat truth (fun i=>match i with | 0=>n | k+1=>env k) a

theorem satNeg (truth : Nat→List Nat→Bool) (env : Nat→Nat) (f : Formula) : sat truth env f.neg ↔ ¬sat truth env f := by
  classical
  induction f generalizing env with
  | arith s xs b => cases b <;> simp [sat,Formula.neg]
  | row i t b => cases b <;> simp [sat,Formula.neg]
  | conj A C ia ic => simp [sat,Formula.neg,ia,ic]; tauto
  | disj A C ia ic => simp [sat,Formula.neg,ia,ic]
  | all A ih | ex A ih => simp [sat,Formula.neg,ih]

abbrev satAt (y : Nat) (f : Formula) := sat (thresholdTruth R baseTruth p y) (fun _=>0) f

theorem thresholdPos (x y : Nat) : satAt R baseTruth p y (P p (.num x) true) ↔ R x y := by
  classical
  simp [P,sat,thresholdTruth,NTerm.eval]
theorem thresholdNeg (x y : Nat) : satAt R baseTruth p y (P p (.num x) false) ↔ ¬R x y := by
  classical
  simp [P,sat,thresholdTruth,NTerm.eval]

theorem edgeSat (hpr : r≠p) (hR : ∀ z x,baseTruth r [z,x]=true ↔ R z x) (x z y : Nat) :
    satAt R baseTruth p y (edge r p x (.num z)) ↔ ¬R z x ∨ R z y := by
  classical
  have hh : baseTruth r [z,x]=false ↔ ¬R z x := by rw [←hR]; cases baseTruth r [z,x] <;> simp
  simp [edge,P,sat,thresholdTruth,hpr,NTerm.eval,hh]

theorem coneSat (hpr : r≠p) (hR : ∀ z x,baseTruth r [z,x]=true ↔ R z x) (x y : Nat) :
    satAt R baseTruth p y (cone r p x) ↔ ¬R y x := by
  classical
  have e (z : Nat) : baseTruth r [z,x]=false ↔ ¬R z x := by rw [←hR]; cases baseTruth r [z,x] <;> simp
  simp only [cone,edge,P,sat,thresholdTruth,hpr,ite_false,ite_true,NTerm.eval,List.map_cons,List.map_nil]
  simp only [e,decide_eq_true_eq]
  constructor
  · intro h hy
    have hh := h y
    exact ((IsWellOrder.wf (r:=R)).irrefl.irrefl y) (hh.resolve_left (fun hn=>hn hy))
  · intro h z
    rcases trichotomous_of R x y with hh|rfl|hh
    · by_cases hz : R z x
      · exact Or.inr (IsTrans.trans _ _ _ hz hh)
      · exact Or.inl hz
    · by_cases hz : R z x
      · exact Or.inr hz
      · exact Or.inl hz
    · exact False.elim (h hh)

-- The cone and negative membership both hold exactly at the threshold x.
theorem witnessSat (hpr : r≠p) (hR : ∀ z x,baseTruth r [z,x]=true ↔ R z x) (x y : Nat) :
    satAt R baseTruth p y (witness r p x) ↔ y=x := by
  change (satAt R baseTruth p y (P p (.num x) false) ∧ satAt R baseTruth p y (cone r p x)) ↔ y=x
  rw [thresholdNeg,coneSat R baseTruth r p hpr hR]
  constructor
  · rintro ⟨h1,h2⟩
    rcases trichotomous_of R y x with h|h|h
    · contradiction
    · exact h
    · contradiction
  · rintro rfl
    exact ⟨(IsWellOrder.wf (r:=R)).irrefl.irrefl _,(IsWellOrder.wf (r:=R)).irrefl.irrefl _⟩

#print axioms witnessSat
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
