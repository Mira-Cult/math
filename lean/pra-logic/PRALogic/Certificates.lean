import PRALogic.Derives
import PRALogic.Enumeration

/-! Finite rule-labelled certificates for the existing quantifier-free PRA
calculus. Rule parameters are ordinary finite data; hypotheses, weakening,
induction freshness, and every child judgment are actually checked. The
accepted evidence is independent of the original Prop-valued derivation.
No proof search or semantic soundness oracle enters the checker. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates
open Bridge

structure Judgment where
  context : List Fm
  conclusion : Fm

def Judgment.derivable (j : Judgment) : Prop := Derives plain j.context j.conclusion

def fmEqual (p q : Fm) : Bool := p.code == q.code

theorem fmEqual_exact (p q : Fm) : fmEqual p q = true ↔ p = q := by
  simp only [fmEqual,beq_iff_eq]
  exact ⟨Fm.codeInj,congrArg Fm.code⟩

def includes (Γ : List Fm) (p : Fm) : Bool := Γ.any (fun q => fmEqual p q)

theorem includes_exact (Γ : List Fm) (p : Fm) : includes Γ p = true ↔ p ∈ Γ := by
  simp only [includes,List.any_eq_true, fmEqual_exact]
  constructor
  · rintro ⟨_,h,rfl⟩; exact h
  · intro h; exact ⟨p,h,rfl⟩

def judgmentEqual (a b : Judgment) : Bool :=
  (a.context.map Fm.code == b.context.map Fm.code) && fmEqual a.conclusion b.conclusion

theorem mapCode_inj (as bs : List Fm) (h : as.map Fm.code = bs.map Fm.code) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [Fm.codeInj h.1,ih _ h.2]

theorem judgmentEqual_exact (a b : Judgment) : judgmentEqual a b = true ↔ a = b := by
  cases a with
  | mk Γ p =>
    cases b with
    | mk Δ q =>
      simp only [judgmentEqual,Bool.and_eq_true,beq_iff_eq,fmEqual_exact,Judgment.mk.injEq]
      exact ⟨fun h => ⟨mapCode_inj _ _ h.1,h.2⟩,fun h => ⟨congrArg (List.map Fm.code) h.1,h.2⟩⟩

/-- A local rule specifies the actual premises and conclusion. The empty
plain theory has no instantiation rule; no axiom parameter can be smuggled
into this syntax. -/
inductive Rule where
  | hyp (Γ : List Fm) (p : Fm)
  | weaken (Γ Δ : List Fm) (p : Fm)
  | refl (Γ : List Fm) (t : Tm)
  | symm (Γ : List Fm) (t u : Tm)
  | trans (Γ : List Fm) (t u v : Tm)
  | cong (Γ : List Fm) {k : Nat} (f : PR k) (v w : Fin k → Tm)
  | nz (Γ : List Fm) (t : Tm)
  | inj (Γ : List Fm) (t u : Tm)
  | zero (Γ : List Fm) {k : Nat} (v : Fin k → Tm)
  | proj (Γ : List Fm) {k : Nat} (i : Fin k) (v : Fin k → Tm)
  | comp (Γ : List Fm) {k m : Nat} (f : PR m) (g : Fin m → PR k) (v : Fin k → Tm)
  | recZ (Γ : List Fm) {k : Nat} (b : PR k) (r : PR (k+2)) (v : Fin k → Tm)
  | recS (Γ : List Fm) {k : Nat} (b : PR k) (r : PR (k+2)) (t : Tm) (v : Fin k → Tm)
  | falseE (Γ : List Fm) (p : Fm)
  | impI (Γ : List Fm) (p q : Fm)
  | impE (Γ : List Fm) (p q : Fm)
  | classical (Γ : List Fm) (p : Fm)
  | induction (Γ : List Fm) (p : Fm) (t : Tm) (k : Nat)

def Rule.conclusion : Rule → Judgment
  | .hyp Γ p | .weaken _ Γ p | .falseE Γ p | .classical Γ p => ⟨Γ,p⟩
  | .refl Γ t => ⟨Γ,.eq t t⟩
  | .symm Γ t u => ⟨Γ,.eq u t⟩
  | .trans Γ t _ v => ⟨Γ,.eq t v⟩
  | .cong Γ f v w => ⟨Γ,.eq (.op f v) (.op f w)⟩
  | .nz Γ t => ⟨Γ,(Fm.eq t.succ .zero).neg⟩
  | .inj Γ t u => ⟨Γ,.eq t u⟩
  | .zero Γ v => ⟨Γ,.eq (.op .zero v) .zero⟩
  | .proj Γ i v => ⟨Γ,.eq (.op (.proj i) v) (v i)⟩
  | .comp Γ f g v => ⟨Γ,.eq (.op (.comp f g) v) (.op f (fun i => .op (g i) v))⟩
  | .recZ Γ b r v => ⟨Γ,.eq (.op (.recN b r) (push .zero v)) (.op b v)⟩
  | .recS Γ b r t v => ⟨Γ,.eq (.op (.recN b r) (push t.succ v))
      (.op r (push (.op (.recN b r) (push t v)) (push t v)))⟩
  | .impI Γ p q => ⟨Γ,.imp p q⟩
  | .impE Γ _ q => ⟨Γ,q⟩
  | .induction Γ p t _ => ⟨Γ,p.plug t⟩

def Rule.premises : Rule → List Judgment
  | .weaken Γ _ p => [⟨Γ,p⟩]
  | .symm Γ t u => [⟨Γ,.eq t u⟩]
  | .trans Γ t u v => [⟨Γ,.eq t u⟩,⟨Γ,.eq u v⟩]
  | @Rule.cong Γ k _ v w => List.ofFn (fun i : Fin k => ⟨Γ,.eq (v i) (w i)⟩)
  | .inj Γ t u => [⟨Γ,.eq t.succ u.succ⟩]
  | .falseE Γ _ => [⟨Γ,.bot⟩]
  | .impI Γ p q => [⟨p::Γ,q⟩]
  | .impE Γ p q => [⟨Γ,.imp p q⟩,⟨Γ,p⟩]
  | .classical Γ p => [⟨p.neg::Γ,.bot⟩]
  | .induction Γ p _ k => [⟨Γ,p.plug .zero⟩,⟨p.plug (.var k)::Γ,p.plug (.succ (.var k))⟩]
  | _ => []

def Rule.side : Rule → Bool
  | .hyp Γ p => includes Γ p
  | .weaken Γ Δ _ => Γ.all (includes Δ)
  | .induction Γ p _ k => decide (cut Γ p ≤ k)
  | _ => true

theorem Rule.sound (r : Rule) (ok : r.side = true)
    (h : ∀ p ∈ r.premises, p.derivable) : r.conclusion.derivable := by
  cases r with
  | hyp Γ p => exact .hyp ((includes_exact Γ p).mp ok)
  | weaken Γ Δ p =>
    exact .weaken (fun q hq => (includes_exact Δ q).mp ((List.all_eq_true.mp ok) q hq)) (h ⟨Γ,p⟩ (by simp [Rule.premises]))
  | refl Γ t => exact .refl t
  | symm Γ t u => exact .symm (h ⟨Γ,.eq t u⟩ (by simp [Rule.premises]))
  | trans Γ t u v => exact .trans (h ⟨Γ,.eq t u⟩ (by simp [Rule.premises])) (h ⟨Γ,.eq u v⟩ (by simp [Rule.premises]))
  | cong Γ f v w => exact .cong f (fun i => h ⟨Γ,.eq (v i) (w i)⟩ (by simp [Rule.premises,List.mem_ofFn]; exact ⟨i,rfl,rfl⟩))
  | nz Γ t => exact .nz t
  | inj Γ t u => exact .inj (h ⟨Γ,.eq t.succ u.succ⟩ (by simp [Rule.premises]))
  | zero Γ v => exact .zero v
  | proj Γ i v => exact .proj i v
  | comp Γ f g v => exact .comp f g v
  | recZ Γ b r v => exact .recZ b r v
  | recS Γ b r t v => exact .recS b r t v
  | falseE Γ p => exact .falseE (h ⟨Γ,.bot⟩ (by simp [Rule.premises]))
  | impI Γ p q => exact .impI (h ⟨p::Γ,q⟩ (by simp [Rule.premises]))
  | impE Γ p q => exact .impE (h ⟨Γ,.imp p q⟩ (by simp [Rule.premises])) (h ⟨Γ,p⟩ (by simp [Rule.premises]))
  | classical Γ p => exact .classical (h ⟨p.neg::Γ,.bot⟩ (by simp [Rule.premises]))
  | induction Γ p t k =>
    exact .induction p t k (of_decide_eq_true ok) (h ⟨Γ,p.plug .zero⟩ (by simp [Rule.premises]))
      (h ⟨p.plug (.var k)::Γ,p.plug (.succ (.var k))⟩ (by simp [Rule.premises]))

/-- Finite family of mandatory children; the checker still checks their
judgments and recursively all their side conditions. -/
inductive Proof where
  | node (r : Rule) (children : Fin r.premises.length → Proof)

def Proof.judgment : Proof → Judgment
  | .node r _ => r.conclusion

def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, p => p 0 && allFin (fun i : Fin n => p i.succ)

theorem allFin_exact {n : Nat} (p : Fin n → Bool) : allFin p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    simp only [allFin,Bool.and_eq_true,ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

def Proof.check : Proof → Bool
  | .node r cs => r.side && allFin (fun i => (cs i).check && judgmentEqual (cs i).judgment (r.premises.get i))

inductive Accepted : Proof → Judgment → Prop where
  | node (r : Rule) (cs : Fin r.premises.length → Proof) : r.side = true →
      (∀ i, Accepted (cs i) (r.premises.get i)) → Accepted (.node r cs) r.conclusion

theorem Proof.check_ok (p : Proof) (j : Judgment) :
    (p.check && judgmentEqual p.judgment j) = true ↔ Accepted p j := by
  induction p generalizing j with
  | node r cs ih =>
    constructor
    · simp only [Proof.check,Bool.and_eq_true,allFin_exact,Proof.judgment,judgmentEqual_exact]
      rintro ⟨⟨hside,hall⟩,rfl⟩
      refine .node r cs hside (fun i => (ih i _).mp ?_)
      simp only [Bool.and_eq_true,judgmentEqual_exact]
      exact hall i
    · intro h
      cases h with
      | node _ _ ok hs =>
        simp only [Proof.check,Bool.and_eq_true,allFin_exact,Proof.judgment,judgmentEqual_exact]
        refine ⟨⟨ok,fun i => ?_⟩,trivial⟩
        have hi := (ih i _).mpr (hs i)
        simp only [Bool.and_eq_true,judgmentEqual_exact] at hi
        exact hi

theorem Accepted.sound {p : Proof} {j : Judgment} (h : Accepted p j) : j.derivable := by
  induction h with
  | node r cs ok hs ih =>
    apply r.sound ok
    intro j hj
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
    rw [←hi]
    exact ih i

/-- Assemble the actual certificate once each finitely required child has
been obtained. Choice below is used only in proof existence, not checking. -/
theorem Rule.assemble (r : Rule) (ok : r.side = true)
    (h : ∀ p ∈ r.premises, ∃ c, Accepted c p) : ∃ c, Accepted c r.conclusion := by
  let f := fun i : Fin r.premises.length => Classical.choose (h (r.premises.get i) (List.get_mem _ _))
  exact ⟨.node r f,.node r f ok (fun i => Classical.choose_spec (h (r.premises.get i) (List.get_mem _ _)))⟩

/-- Every derivation in the original plain PRA calculus has an accepted
finite certificate. This proof inducts over the actual constructors of
`Derives`, including fresh-variable induction and all arities of PR. -/
theorem complete {Γ : List Fm} {p : Fm} (d : Derives plain Γ p) :
    ∃ c, Accepted c ⟨Γ,p⟩ := by
  induction d with
  | @hyp Γ p h =>
    exact Rule.assemble (.hyp Γ p) ((includes_exact Γ p).mpr h) (by simp [Rule.premises])
  | @weaken Γ Δ p sub d ih =>
    apply Rule.assemble (.weaken Γ Δ p) (List.all_eq_true.mpr (fun q hq => (includes_exact Δ q).mpr (sub q hq)))
    intro j hj
    simp [Rule.premises] at hj
    subst j; exact ih
  | inst h _ => exact False.elim h
  | @refl Γ t => exact Rule.assemble (.refl Γ t) rfl (by simp [Rule.premises])
  | @symm Γ t u d ih =>
    apply Rule.assemble (.symm Γ t u) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @trans Γ t u v d e ihd ihe =>
    apply Rule.assemble (.trans Γ t u v) rfl
    intro j hj; simp [Rule.premises] at hj
    rcases hj with rfl|rfl <;> assumption
  | @cong Γ k f v w d ih =>
    apply Rule.assemble (.cong Γ f v w) rfl
    intro j hj
    simp only [Rule.premises,List.mem_ofFn] at hj
    obtain ⟨i,hi⟩ := hj
    subst j; exact ih i
  | @nz Γ t => exact Rule.assemble (.nz Γ t) rfl (by simp [Rule.premises])
  | @inj Γ t u d ih =>
    apply Rule.assemble (.inj Γ t u) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @zero Γ k v => exact Rule.assemble (.zero Γ v) rfl (by simp [Rule.premises])
  | @proj Γ k i v => exact Rule.assemble (.proj Γ i v) rfl (by simp [Rule.premises])
  | @comp Γ k m f g v => exact Rule.assemble (.comp Γ f g v) rfl (by simp [Rule.premises])
  | @recZ Γ k b r v => exact Rule.assemble (.recZ Γ b r v) rfl (by simp [Rule.premises])
  | @recS Γ k b r t v => exact Rule.assemble (.recS Γ b r t v) rfl (by simp [Rule.premises])
  | @falseE Γ p d ih =>
    apply Rule.assemble (.falseE Γ p) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @impI Γ p q d ih =>
    apply Rule.assemble (.impI Γ p q) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @impE Γ p q d e ihd ihe =>
    apply Rule.assemble (.impE Γ p q) rfl
    intro j hj; simp [Rule.premises] at hj; rcases hj with rfl|rfl <;> assumption
  | @classical Γ p d ih =>
    apply Rule.assemble (.classical Γ p) rfl
    intro j hj; simp [Rule.premises] at hj; subst j; exact ih
  | @induction Γ p t k fresh d e ihd ihe =>
    apply Rule.assemble (.induction Γ p t k) (decide_eq_true fresh)
    intro j hj; simp [Rule.premises] at hj; rcases hj with rfl|rfl <;> assumption

/-- Actual total typed certificate checker, including exact requested judgment. -/
def check (p : Proof) (j : Judgment) : Bool := p.check && judgmentEqual p.judgment j

theorem check_exact (p : Proof) (j : Judgment) : check p j = true ↔ Accepted p j := Proof.check_ok p j

#print axioms Rule.sound
#print axioms Proof.check_ok
#print axioms Accepted.sound
#print axioms Rule.assemble
#print axioms complete
#print axioms check_exact
end Aperture.PRA.Object.Certificates
