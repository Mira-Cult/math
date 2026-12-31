import L2Logic.Syntax
import ArithmeticCoding.Pairing

/-! Coded compositional satisfaction for the existing L2 syntax. The
roster and truth relation are two reals, not a full powerset carrier.
Assignments are finite shadowing lists with numerical default zero.
-/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA L2
/-- Reuse the published Cantor pairing rather than a new code convention. -/
abbrev pair := Aperture.Batch.encode
abbrev unpair := Aperture.Batch.decode

@[simp] theorem pair_eq_pair {a b c d : Nat} : pair a b = pair c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have e := congrArg unpair h
    change Aperture.Batch.decode (Aperture.Batch.encode a b) = Aperture.Batch.decode (Aperture.Batch.encode c d) at e
    rw [Aperture.Batch.decoded,Aperture.Batch.decoded] at e
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def termCode : Term → Nat
  | .var n => pair 0 n
  | .zero => pair 1 0
  | .succ t => pair 2 (termCode t)
  | .add t u => pair 3 (pair (termCode t) (termCode u))
  | .mul t u => pair 4 (pair (termCode t) (termCode u))

theorem termCode_injective : Function.Injective termCode := by
  intro a b h
  induction a generalizing b with
  | var n => cases b <;> simp_all [termCode]
  | zero => cases b <;> simp_all [termCode]
  | succ a ih => cases b <;> simp_all [termCode]; grind
  | add a c ih jh => cases b <;> simp_all [termCode]; grind
  | mul a c ih jh => cases b <;> simp_all [termCode]; grind

def formCode : L2.Form → Nat
  | .eq t u => pair 0 (pair (termCode t) (termCode u))
  | .lt t u => pair 1 (pair (termCode t) (termCode u))
  | .mem t X => pair 2 (pair (termCode t) X)
  | .imp p q => pair 3 (pair (formCode p) (formCode q))
  | .neg p => pair 4 (formCode p)
  | .all0 x p => pair 5 (pair x (formCode p))
  | .all1 x p => pair 6 (pair x (formCode p))

theorem formCode_injective : Function.Injective formCode := by
  have tc : ∀ a b, termCode a = termCode b → a=b := fun _ _ h => termCode_injective h
  intro a b h
  induction a generalizing b <;> cases b <;> simp_all [formCode] <;> grind

abbrev Assignment := List (Nat × Nat)
def lookup : Assignment → Nat → Nat
  | [], _ => 0
  | (x,v)::tail, y => if y=x then v else lookup tail y

def assignmentCode : Assignment → Nat
  | [] => 0
  | (x,v)::tail => pair (pair x v) (assignmentCode tail) + 1

theorem assignmentCode_injective : Function.Injective assignmentCode := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp [assignmentCode] at h ⊢
  | cons a l ih =>
    rcases a with ⟨x,v⟩
    intro b h
    cases b with
    | nil => simp [assignmentCode] at h
    | cons a tail =>
      rcases a with ⟨y,w⟩
      simp only [assignmentCode,Nat.add_right_cancel_iff,pair_eq_pair] at h
      rcases h with ⟨⟨rfl,rfl⟩,e⟩
      simp [ih e]

def key (p : L2.Form) (a b : Assignment) := pair (formCode p) (pair (assignmentCode a) (assignmentCode b))

theorem key_injective {p q : L2.Form} {a b c d : Assignment} (h : key p a b = key q c d) :
    p=q ∧ a=c ∧ b=d := by
  simp only [key,pair_eq_pair] at h
  exact ⟨formCode_injective h.1,assignmentCode_injective h.2.1,assignmentCode_injective h.2.2⟩

abbrev Real := Nat → Prop

def bundle (R S : Real) : Real := fun n =>
  if n % 2 = 0 then R (n/2) else S (n/2)

def firstReal (X : Real) : Real := fun n => X (2*n)
def secondReal (X : Real) : Real := fun n => X (2*n+1)

@[simp] theorem bundle_first (R S : Real) : firstReal (bundle R S)=R := by
  funext n
  simp [firstReal,bundle,show 2*n%2=0 by omega,show 2*n/2=n by omega]

@[simp] theorem bundle_second (R S : Real) : secondReal (bundle R S)=S := by
  funext n
  simp [secondReal,bundle,show (2*n+1)/2=n by omega]

def member (R : Real) (i n : Nat) : Prop := R (pair i n)

/-- The usual compositional clauses with quantification only over the
actual indexed roster. Both assignments have finite literal codes. -/
def holds (R : Real) (a b : Assignment) : L2.Form → Prop
  | .eq t u => t.eval (lookup a)=u.eval (lookup a)
  | .lt t u => t.eval (lookup a)<u.eval (lookup a)
  | .mem t X => member R (lookup b X) (t.eval (lookup a))
  | .imp p q => holds R a b p → holds R a b q
  | .neg p => ¬ holds R a b p
  | .all0 x p => ∀ v, holds R ((x,v)::a) b p
  | .all1 X p => ∀ i, holds R a ((X,i)::b) p

def Sat (S : Real) (a b : Assignment) (p : L2.Form) := S (key p a b)

structure Compositional (R S : Real) : Prop where
  eq : ∀ a b t u, Sat S a b (.eq t u) ↔ t.eval (lookup a)=u.eval (lookup a)
  lt : ∀ a b t u, Sat S a b (.lt t u) ↔ t.eval (lookup a)<u.eval (lookup a)
  mem : ∀ a b t X, Sat S a b (.mem t X) ↔ member R (lookup b X) (t.eval (lookup a))
  imp : ∀ a b p q, Sat S a b (.imp p q) ↔ (Sat S a b p → Sat S a b q)
  neg : ∀ a b p, Sat S a b (.neg p) ↔ ¬ Sat S a b p
  all0 : ∀ a b x p, Sat S a b (.all0 x p) ↔ ∀ v, Sat S ((x,v)::a) b p
  all1 : ∀ a b X p, Sat S a b (.all1 X p) ↔ ∀ i, Sat S a ((X,i)::b) p

theorem adequacy {R S : Real} (h : Compositional R S) (p : L2.Form) :
    ∀ a b, Sat S a b p ↔ holds R a b p := by
  induction p with
  | eq t u => exact fun a b => h.eq a b t u
  | lt t u => exact fun a b => h.lt a b t u
  | mem t X => exact fun a b => h.mem a b t X
  | imp p q ih jh => intro a b; rw [h.imp,ih,jh]; rfl
  | neg p ih => intro a b; rw [h.neg,ih]; rfl
  | all0 x p ih => intro a b; rw [h.all0]; exact forall_congr' fun v => ih _ _
  | all1 X p ih => intro a b; rw [h.all1]; exact forall_congr' fun i => ih _ _

def truthReal (R : Real) : Real := fun n =>
  ∃ p a b, key p a b=n ∧ holds R a b p

theorem truthReal_correct (R : Real) (p : L2.Form) (a b : Assignment) :
    Sat (truthReal R) a b p ↔ holds R a b p := by
  constructor
  · rintro ⟨q,c,d,k,h⟩
    rcases key_injective k with ⟨rfl,rfl,rfl⟩
    exact h
  · intro h; exact ⟨p,a,b,rfl,h⟩

theorem truthReal_compositional (R : Real) : Compositional R (truthReal R) where
  eq := by intros; rw [truthReal_correct]; rfl
  lt := by intros; rw [truthReal_correct]; rfl
  mem := by intros; rw [truthReal_correct]; rfl
  imp := by intros; simp only [truthReal_correct,holds]
  neg := by intros; simp only [truthReal_correct,holds]
  all0 := by intros; simp only [truthReal_correct,holds]
  all1 := by intros; simp only [truthReal_correct,holds]

/-- Arithmetic comprehension expressed with the actual satisfaction real. -/
def Comprehension (S R : Real) : Prop :=
  ∀ p : L2.Form, IsArith p → ∀ a b x, ∃ i, ∀ n,
    member R i n ↔ Sat S ((x,n)::a) b p

theorem comprehension_semantic {R S : Real} (h : Compositional R S)
    (comp : Comprehension S R) (p : L2.Form) (arith : IsArith p)
    (a b : Assignment) (x : Nat) :
    ∃ i, ∀ n, member R i n ↔ holds R ((x,n)::a) b p := by
  obtain ⟨i,hi⟩ := comp p arith a b x
  exact ⟨i,fun n => (hi n).trans (adequacy h p _ _)⟩

theorem pa_absolute (R : Real) (p : PALogic.Spec.PA.Form) :
    ∀ a b, holds R a b (ofPA p) ↔ p.holds (lookup a) := by
  induction p with
  | eq t u => intros; rfl
  | lt t u => intros; rfl
  | imp p q ih jh => intro a b; simp only [ofPA,holds,PALogic.Spec.PA.Form.holds,ih,jh]
  | neg p ih => intro a b; simp only [ofPA,holds,PALogic.Spec.PA.Form.holds,ih]
  | all x p ih => intro a b; simp only [ofPA,holds,PALogic.Spec.PA.Form.holds]; exact forall_congr' fun n => ih _ _

theorem coded_pa_absolute {R S : Real} (h : Compositional R S)
    (p : PALogic.Spec.PA.Form) (a b : Assignment) :
    Sat S a b (ofPA p) ↔ p.holds (lookup a) :=
  (adequacy h _ _ _).trans (pa_absolute R p _ _)

theorem oneReal_truth (R : Real) :
    ∃ X : Real, firstReal X=R ∧ Compositional (firstReal X) (secondReal X) := by
  refine ⟨bundle R (truthReal R),bundle_first R _,?_⟩
  simpa only [bundle_first,bundle_second] using truthReal_compositional R

#print axioms oneReal_truth
#print axioms coded_pa_absolute
#print axioms termCode_injective
#print axioms formCode_injective
#print axioms key_injective
#print axioms adequacy
#print axioms truthReal_compositional
#print axioms comprehension_semantic
end L2Logic.CodedOmega
