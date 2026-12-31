import OrdinalAnalysisAdaptersGoodsteinMathlib436.Depth
import Mathlib.Data.List.Lex

/-! Exact repeated-summand CNF alphabet recursion: the singleton at
level zero, and finite weakly decreasing exponent lists at each next
level. The ordinary published `ltb` is precisely the list comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal

def Alphabet (j : Nat) (a : RawE0) : Prop := a.isCNF=true ∧ depth a≤j

def Adjacent : List RawE0→Prop
  | [] => True
  | [_] => True
  | e::f::r => e.ltb f=false ∧ Adjacent (f::r)

theorem cnfExponents (a : RawE0) : a.isCNF=true ↔
    (∀ e∈exponents a, e.isCNF=true) ∧ Adjacent (exponents a) := by
  induction a with
  | zero => simp [RawE0.isCNF,exponents,Adjacent]
  | cons e r ie ir =>
    cases r with
    | zero => simp [RawE0.isCNF,exponents,Adjacent]
    | cons f s =>
      simp only [RawE0.isCNF,Bool.and_eq_true,Bool.not_eq_true',exponents,Adjacent,List.mem_cons]
      have tail : (RawE0.cons f s).isCNF=true ↔
          (∀ q∈f::exponents s, q.isCNF=true) ∧ Adjacent (f::exponents s) := ir
      change (e.ltb f=false ∧ e.isCNF=true) ∧ (RawE0.cons f s).isCNF=true ↔
        (∀ q, q=e ∨ q=f ∨ q∈exponents s → q.isCNF=true) ∧ e.ltb f=false ∧ Adjacent (f::exponents s)
      rw [tail]
      constructor
      · rintro ⟨⟨lt,he⟩,⟨ht,adj⟩⟩
        refine ⟨?_,lt,adj⟩
        intro q hq
        rcases hq with rfl|hq
        · exact he
        · exact ht q (List.mem_cons.mpr hq)
      · rintro ⟨he,lt,adj⟩
        exact ⟨⟨lt,he e (Or.inl rfl)⟩,⟨fun q hq => he q (Or.inr (List.mem_cons.mp hq)),adj⟩⟩

theorem rawLexExact (a b : RawE0) : a.ltb b=true ↔
    List.Lex (fun e f : RawE0 => e.ltb f=true) (exponents a) (exponents b) := by
  cases a with
  | zero =>
    cases b with
    | zero => simp [RawE0.ltb,exponents]
    | cons f s => simp [RawE0.ltb,exponents]
  | cons e r =>
    cases b with
    | zero => simp [RawE0.ltb,exponents]
    | cons f s =>
      by_cases eq : e=f
      · subst f
        simp [RawE0.ltb,exponents,List.cons_lex_cons_iff,RawE0.ltb_irrefl,rawLexExact r s]
      · simp [RawE0.ltb,exponents,List.cons_lex_cons_iff,beq_false_of_ne eq,eq]
termination_by sizeOf a+sizeOf b

theorem alphabetZero (a : RawE0) : Alphabet 0 a ↔ a=.zero := by
  cases a with
  | zero => simp [Alphabet,depth,RawE0.isCNF]
  | cons e r => simp [Alphabet,depth]

theorem alphabetSuccessor (j : Nat) (a : RawE0) : Alphabet (j+1) a ↔
    Adjacent (exponents a) ∧ ∀ e∈exponents a, Alphabet j e := by
  unfold Alphabet
  rw [cnfExponents,depthLists]
  constructor
  · rintro ⟨⟨hc,adj⟩,hd⟩
    exact ⟨adj,fun e he => ⟨hc e he,hd e he⟩⟩
  · rintro ⟨adj,h⟩
    exact ⟨⟨fun e he => (h e he).1,adj⟩,fun e he => (h e he).2⟩

theorem actualAlphabet (n i : Nat) : Alphabet (n+2) (rawMarker n i) :=
  ⟨rawMarkerCNF n i,actualDepthBound n i⟩

#print axioms rawLexExact
#print axioms alphabetSuccessor
#print axioms actualAlphabet
end OrdinalProperties.Goodstein
