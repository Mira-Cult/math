import FiniteOrderCollapsing.Lazy.CostRawWellFounded
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open StructuralMajorant OrdinalAnalysis
universe u

/-- Bounded weighted token words are compared in their ordinary
lexicographic order. Padding with zero and shifting each token by one
embeds this order into a fixed-length lexicographic product. -/
def padTokens : Nat→List Nat→List Nat
  | 0,_=>[]
  | n+1,[]=>0::padTokens n []
  | n+1,a::l=>(a+1)::padTokens n l

theorem padTokensLength (n : Nat) (l : List Nat) : (padTokens n l).length=n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l <;> simp [padTokens,ih]

theorem padTokensStrict {l k : List Nat} (h : List.Lex (·<·) l k) {n : Nat}
    (hl : l.length≤n) (hk : k.length≤n) :
    List.Lex (·<·) (padTokens n l) (padTokens n k) := by
  induction h generalizing n with
  | nil =>
    cases n with
    | zero=>simp at hk
    | succ n=>exact .rel (Nat.zero_lt_succ _)
  | rel h =>
    cases n with
    | zero=>simp at hl
    | succ n=>exact .rel (Nat.succ_lt_succ h)
  | cons h ih =>
    cases n with
    | zero=>simp at hl
    | succ n=>exact .cons (ih (by simpa using hl) (by simpa using hk))

theorem tokenCmpStrict (l k : List Nat) (h : pathCmp l k=.lt) :
    List.Lex (·<·) l k := by
  induction l generalizing k with
  | nil=>cases k with
    | nil=>contradiction
    | cons=>exact .nil
  | cons a l ih=>
    cases k with
    | nil=>contradiction
    | cons b k =>
      simp only [pathCmp] at h
      cases e : Ord.compare a b <;> simp [e] at h
      · exact .rel (Nat.compare_eq_lt.mp e)
      · have he:=Nat.compare_eq_eq.mp e
        subst b
        exact .cons (ih k h)

def operatorLT (e f : OperatorCertificate.Cert) : Prop :=
  certWeight e<certWeight f ∨ certWeight e=certWeight f ∧
    pathCmp (OperatorCertificate.tokens e) (OperatorCertificate.tokens f)=.lt

def weightedToken (e : OperatorCertificate.Cert) :
    PSigma fun n : Nat=>{l : List Nat // l.length=3*n} :=
  ⟨certWeight e,⟨padTokens (3*certWeight e) (OperatorCertificate.tokens e),padTokensLength _ _⟩⟩

def natOrder : RelationalOrder.{0} where
  Carrier:=Nat
  lt:=(·<·)
  irrefl:=Nat.lt_irrefl
  trans _ _ _:=Nat.lt_trans
  total a b:=by omega

theorem operatorLT_wf : WellFounded operatorLT := by
  apply Subrelation.wf (r:=InvImage (PSigma.Lex (·<·)
    (fun n l k=>List.Lex (·<·) (l : {l : List Nat // l.length=3*n}).val k.val)) weightedToken) ?_
    (InvImage.wf _ (PSigma.lex ⟨_,Nat.lt_wfRel.wf⟩
      (fun n=>⟨_,RelationalOrder.fixedLex_wf (A:=natOrder) Nat.lt_wfRel.wf (3*n)⟩)).wf)
  intro e f h
  rcases h with h|⟨he,h⟩
  · exact .left _ _ h
  · have hn (a : OperatorCertificate.Cert) :
        (OperatorCertificate.tokens a).length≤3*certWeight a :=
      Nat.le_trans (OperatorCertificate.tokensLength a) (Nat.mul_le_mul_left 3 (Nat.le_max_left _ _))
    have ha : weightedToken e=
      ⟨certWeight f,⟨padTokens (3*certWeight f) (OperatorCertificate.tokens e),padTokensLength _ _⟩⟩ := by
      exact congrArg (fun n=> (⟨n,⟨padTokens (3*n) (OperatorCertificate.tokens e),padTokensLength _ _⟩⟩ :
        PSigma fun n : Nat=>{l : List Nat // l.length=3*n})) he
    change PSigma.Lex (·<·) (fun n l k=>List.Lex (·<·) (l : {l : List Nat // l.length=3*n}).val k.val) (weightedToken e) (weightedToken f)
    rw [ha]
    exact .right _ (padTokensStrict (tokenCmpStrict _ _ h) (by rw [←he];exact hn e) (hn f))

#print axioms operatorLT_wf
end FiniteTrace.LazyFlat
