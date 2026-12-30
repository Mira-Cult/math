import StockSponsorSourceRoofData
import StockSponsorSourceEigen
import StockSponsorSourceOrdinary

/-! Typed source-path projection from exact old guard roof laws. The
three laws below are proof-only; they do not supply an executable
provider, a root address, or a current activation. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceRoofLaw
open Z3Source RichGentzen StockSponsor.Static
open StockTheoryLeafEnvelope (Cursor move moveWith)
open StockSponsorSourceEigen (allScope exScope allLabel exLabel)
open StockSponsorSourceRoofStep (State sort after)

structure Laws (roof : Cursor → Nat) : Prop where
  advance : ∀ {N M : Cursor} {i : Nat}, move N i = some M →
    roof M = roof N + (sort N.proof).elim 0 (fun _ => 1)
  all : ∀ {N : Cursor} {q : Seq}, infer N.ctx N.proof = some q →
    allLabel (Scope.trace N.binders) N.ctx q = roof N
  ex : ∀ {N : Cursor} {s : SortTy} {a : Fm} {b q : Seq} {p : Pf},
    N.proof = .exL s a b p → infer N.ctx N.proof = some q →
    exLabel (Scope.trace N.binders) N.ctx q s a = roof N

def node (roof : Cursor → Nat) (N : Cursor) : State :=
  (N.proof,N.ctx,Scope.trace N.binders,roof N)

theorem eigenKind {p : Pf} {s : SortTy} (h : sort p = some s) :
    (∃ a q z, p = .allR s a q z) ∨ (∃ a q z, p = .exL s a q z) := by
  cases p <;> simp [sort] at h
  · subst s
    exact Or.inl ⟨_,_,_,rfl⟩
  · subst s
    exact Or.inr ⟨_,_,_,rfl⟩

theorem all_actual {roof : Cursor → Nat} (law : Laws roof)
    {N M : Cursor} {i : Nat} {s : SortTy} {a : Fm} {q : Seq} {p : Pf}
    (kind : N.proof = .allR s a q p) (h : move N i = some M) :
    after (node roof N) = (node roof M).2.2 := by
  have eq : i = 0 := by
    cases i
    · rfl
    · simp [move,moveWith,kind] at h
  subst i
  cases chk : infer N.ctx N.proof with
  | none =>
    unfold move at h
    rw [chk] at h
    simp [moveWith,kind] at h
  | some z =>
    have e := allScope kind chk h
    rw [law.all chk] at e
    have budget := law.advance h
    simp only [node,after,kind,sort]
    rw [e,budget,kind] <;> rfl

theorem ex_actual {roof : Cursor → Nat} (law : Laws roof)
    {N M : Cursor} {i : Nat} {s : SortTy} {a : Fm} {q : Seq} {p : Pf}
    (kind : N.proof = .exL s a q p) (h : move N i = some M) :
    after (node roof N) = (node roof M).2.2 := by
  have eq : i = 0 := by
    cases i
    · rfl
    · simp [move,moveWith,kind] at h
  subst i
  cases chk : infer N.ctx N.proof with
  | none =>
    unfold move at h
    rw [chk] at h
    simp [moveWith,kind] at h
  | some z =>
    have e := exScope kind chk h
    rw [law.ex kind chk] at e
    have budget := law.advance h
    simp only [node,after,kind,sort]
    rw [e,budget,kind] <;> rfl

theorem actual {roof : Cursor → Nat} (law : Laws roof) {N M : Cursor} {i : Nat}
    (h : move N i = some M) : after (node roof N) = (node roof M).2.2 := by
  cases k : sort N.proof with
  | none =>
    have b := StockSponsorSourceOrdinary.same k h
    simp only [node,after,k,law.advance h,b]
    rfl
  | some s =>
    rcases eigenKind k with ⟨a,q,p,e⟩ | ⟨a,q,p,e⟩
    · exact all_actual law e h
    · exact ex_actual law e h

#print axioms actual
end StockSponsorSourceRoofLaw
