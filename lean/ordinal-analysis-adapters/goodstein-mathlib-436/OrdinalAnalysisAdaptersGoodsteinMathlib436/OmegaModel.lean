import OrdinalAnalysisAdaptersGoodsteinMathlib436.Alphabet
import OrdinalAnalysisAdaptersGoodsteinMathlib436.MarkerPR
import OrdinalAnalysisMathlib.OmegaLexClosure

/-! Semantic omega-model proof for the actual successive finite
exponent alphabets. The roster's graph-comprehension closure is explicit;
there is no assumption that it contains all subsets or all well-order
certificates. A literal second-order object derivation is separate. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open Aperture.Bridge
open OrdinalProperties.OmegaList

def rawR (a b : Nat) : Prop := (read a).ltb (read b)=true

def domain (j n : Nat) : Prop := Alphabet j (read n)

def expandCodes (f : Nat→Nat) (n : Nat) : List Nat :=
  (exponents (read (f n))).map Coding.code

/-- Beyond the explicit arithmetic graph instances in `Roster`, an
omega-model of ACA0 contains the graph of each literal primitive-
recursive function and the finite list of exponents of each coded term.
The latter is the arithmetic finite recursion that reads a raw code and
follows its rest-child until zero. -/
structure TowerRoster where
  model : Roster rawR
  primitive : ∀ f : Nat→Nat, Primrec f → model.nums f
  expand : ∀ f, model.nums f → model.lists (expandCodes f)

theorem rawAsymm (a b : Nat) (h : rawR a b) : ¬rawR b a := by
  have z := RawE0.ltb_asym (read a) (read b) h
  unfold rawR
  rw [z]
  simp

theorem weakRawTrans {a b c : RawE0} (ab : a.ltb b=false) (bc : b.ltb c=false) : a.ltb c=false := by
  cases ba : b.ltb a with
  | false => have eq := RawE0.ltb_total a b ab ba; simpa [eq] using bc
  | true =>
    cases cb : c.ltb b with
    | false => have eq := RawE0.ltb_total b c bc cb; simpa [←eq] using ab
    | true => exact RawE0.ltb_asym c a (RawE0.ltb_trans c b a cb ba)

theorem adjacentPairwise (l : List RawE0) (h : Adjacent l) :
    l.Pairwise (fun a b => a.ltb b=false) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have tail := ih h.2
      apply List.pairwise_cons.mpr
      refine ⟨?_,tail⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|mem
      · exact h.1
      · exact weakRawTrans h.1 ((List.pairwise_cons.mp tail).1 f mem)

theorem mappedLex {a b : List RawE0} (h : List.Lex (fun e f : RawE0 => e.ltb f=true) a b) :
    List.Lex rawR (a.map Coding.code) (b.map Coding.code) := by
  induction h with
  | nil => exact .nil
  | rel lt => exact .rel (by simpa [rawR,read_code] using lt)
  | cons _ ih => exact .cons ih

theorem descendingPairs (f : Nat→Nat) (h : ∀ n, rawR (f (n+1)) (f n)) :
    ∀ i j, i<j → rawR (f j) (f i) := by
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with less|eq
    · exact RawE0.ltb_trans _ _ _ (h j) (ih less)
    · subst i; exact h j

theorem modelTowerWO (M : TowerRoster) (j : Nat) : WO M.model (domain j) := by
  induction j with
  | zero =>
    intro f _ legal bad
    have z0 := (alphabetZero (read (f 0))).mp (legal 0)
    have z1 := (alphabetZero (read (f 1))).mp (legal 1)
    have h := bad 0
    unfold rawR at h
    rw [z0,z1] at h
    contradiction
  | succ j ih =>
    intro f vf legal bad
    let s := expandCodes f
    have vs := M.expand f vf
    have desc (i k : Nat) (lt : i<k) : List.Lex rawR (s k) (s i) :=
      mappedLex ((rawLexExact _ _).mp (descendingPairs f bad i k lt))
    have leg (n k : Nat) (lt : k<(s n).length) : domain j ((s n).getD k 0) := by
      let l := exponents (read (f n))
      have len : k<l.length := by simpa [s,expandCodes,l] using lt
      have ok := (alphabetSuccessor j (read (f n))).mp (legal n)
      have al : Alphabet j (l[k]) := ok.2 _ (List.getElem_mem len)
      change Alphabet j (read ((l.map Coding.code).getD k 0))
      simp [len,read_code,al]
    have dec (n i k : Nat) (ik : i≤k) (lt : k<(s n).length) :
        (s n).getD k 0=(s n).getD i 0 ∨ rawR ((s n).getD k 0) ((s n).getD i 0) := by
      rcases Nat.eq_or_lt_of_le ik with rfl|less
      · exact Or.inl rfl
      · let l := exponents (read (f n))
        have lk : k<l.length := by simpa [s,expandCodes,l] using lt
        have li : i<l.length := less.trans lk
        have adj := ((alphabetSuccessor j (read (f n))).mp (legal n)).1
        have pw := adjacentPairwise l adj
        have h := pw.rel_getElem_of_lt li lk less
        cases eq : l[k].ltb l[i] with
        | false =>
          left
          have same := RawE0.ltb_total (l[i]) (l[k]) h eq
          change (l.map Coding.code).getD k 0=(l.map Coding.code).getD i 0
          simp [lk,li,same]
        | true =>
          right
          change rawR ((l.map Coding.code).getD k 0) ((l.map Coding.code).getD i 0)
          simp [lk,li,rawR,read_code,eq]
    exact lexWO M.model (domain j) rawAsymm ih s vs desc leg dec

/-- Only the arithmetic-comprehension closures of an omega-model are
used to rule out the actual Goodstein descent in its finite alphabet.
This is the semantic core of the paper's coded truth argument. -/
theorem modelGoodstein (M : TowerRoster) (n : Nat) : ∃ i, run n i=0 := by
  by_contra h
  push Not at h
  have admitted := M.primitive (markerCode n) (markerCodePR.comp (Primrec.const n) Primrec.id)
  have legal : ∀ i, domain (n+2) (markerCode n i) := by
    intro i
    unfold domain
    rw [markerCodeExact,read_code]
    exact actualAlphabet n i
  have step (i : Nat) : rawR (markerCode n (i+1)) (markerCode n i) := by
    unfold rawR
    rw [markerCodeExact,markerCodeExact,read_code,read_code]
    exact strictRawStep n i (Nat.pos_of_ne_zero (h i))
  exact modelTowerWO M (n+2) _ admitted legal step

#print axioms modelTowerWO
#print axioms modelGoodstein
end OrdinalProperties.Goodstein
