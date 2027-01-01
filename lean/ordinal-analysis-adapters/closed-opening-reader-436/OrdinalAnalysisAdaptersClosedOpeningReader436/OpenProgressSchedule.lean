import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSaturation
import Mathlib.Data.Nat.Pairing
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin

def listCode : List Nat→Nat
  | []=>0
  | n::ns=>Nat.pair n (listCode ns)+1
theorem listCodeInjective : Function.Injective listCode := by
  intro a
  induction a with
  | nil=>intro b h;cases b <;> simp_all [listCode]
  | cons n ns ih=>
    intro b h
    cases b with
    | nil=>simp [listCode] at h
    | cons k ks=>
      simp only [listCode,Nat.add_right_cancel_iff,Nat.pair_eq_pair] at h
      rw [h.1,ih h.2]

def termCode : NTerm→Nat
  | .var n=>Nat.pair 0 n
  | .shifted n k=>Nat.pair 1 (Nat.pair n k)
  | .num n=>Nat.pair 2 n
theorem termCodeInjective : Function.Injective termCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [termCode]

def bitCode (b : Bool) : Nat := if b then 1 else 0
theorem bitCodeInjective : Function.Injective bitCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitCode]

def formulaCode : Formula→Nat
  | .arith s args b => Nat.pair 0 (Nat.pair s (Nat.pair (listCode (args.map termCode)) (bitCode b)))
  | .row i t b => Nat.pair 1 (Nat.pair i (Nat.pair (termCode t) (bitCode b)))
  | .conj a b=>Nat.pair 2 (Nat.pair (formulaCode a) (formulaCode b))
  | .disj a b=>Nat.pair 3 (Nat.pair (formulaCode a) (formulaCode b))
  | .all a=>Nat.pair 4 (formulaCode a)
  | .ex a=>Nat.pair 5 (formulaCode a)

theorem formulaCodeInjective : Function.Injective formulaCode := by
  intro a
  induction a with
  | arith s args p =>
    intro b h
    cases b <;> simp only [formulaCode,Nat.pair_eq_pair] at h <;> try omega
    case arith t ts q =>
      have he := listCodeInjective h.2.2.1
      have ht := List.map_injective_iff.mpr termCodeInjective he
      rw [h.2.1,ht,bitCodeInjective h.2.2.2]
  | row i t p =>
    intro b h
    cases b <;> simp only [formulaCode,Nat.pair_eq_pair] at h <;> try omega
    case row j u q =>
      rw [h.2.1,termCodeInjective h.2.2.1,bitCodeInjective h.2.2.2]
  | conj a b ia ib =>
    intro c h
    cases c <;> simp only [formulaCode,Nat.pair_eq_pair] at h <;> try omega
    case conj c d=>rw [ia h.2.1,ib h.2.2]
  | disj a b ia ib =>
    intro c h
    cases c <;> simp only [formulaCode,Nat.pair_eq_pair] at h <;> try omega
    case disj c d=>rw [ia h.2.1,ib h.2.2]
  | all a ih =>
    intro b h
    cases b <;> simp only [formulaCode,Nat.pair_eq_pair] at h <;> try omega
    case all b=>rw [ih h.2]
  | ex a ih =>
    intro b h
    cases b <;> simp only [formulaCode,Nat.pair_eq_pair] at h <;> try omega
    case ex b=>rw [ih h.2]

noncomputable def formulaRead (n : Nat) : Formula := by
  classical
  exact if h : ∃ A,formulaCode A=n then Classical.choose h else .arith 0 [] true

theorem formulaReadCode (A : Formula) : formulaRead (formulaCode A)=A := by
  unfold formulaRead
  split
  · exact formulaCodeInjective (Classical.choose_spec ‹_›)
  · rename_i h; exact False.elim (h ⟨A,rfl⟩)

noncomputable def cofinalSchedule (n : Nat) : Formula := formulaRead (Nat.unpair n).1

theorem cofinalScheduleCofinal (A : Formula) (n : Nat) :
    ∃ k,n≤k ∧ cofinalSchedule k=A := by
  refine ⟨Nat.pair (formulaCode A) n,Nat.right_le_pair _ _,?_⟩
  unfold cofinalSchedule
  rw [Nat.unpair_pair]
  exact formulaReadCode A

#print axioms cofinalScheduleCofinal
end ParameterFreeReaders.Buchholz.ID.UniformHenkin
