import GradedClockArithmetic.ClosedOpening.Saturation
import L2Logic.RelationInduction

/-!
# Transitivity and negative transitivity in the object arithmetic

Search terms · lexical comparison | extension-first graph | Kleene–Brouwer |
strong induction on the first word | nonstandard input codes

We quantify the second and third words in the object induction formula,
so the induction hypothesis applies at the three tails. All graph tests
use the original comparator.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Lexical
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open L2Logic.Arithmetized
variable {T : L2.Form → Prop} {Γ : List L2.Form}

def tri (p q r : L2.Form) : L2.Form :=
  .and (.imp q (.imp p r)) (.imp (.neg q) (.imp r p))

def lex (a b : Term) (u : L2.Form) : L2.Form :=
  .or (.lt a b) (.and (.eq a b) u)

abbrev cmp := rel compareWords
abbrev triple (x y z : Term) := tri (cmp x y) (cmp y z) (cmp x z)

open ProgramLaws (unaryTerms)

namespace Head

private theorem more {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ e => List.mem_append_left _ e)

private theorem last {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

variable {a b c : Term} {u v w : L2.Form}

private theorem compose (tail : D T Γ (.imp v (.imp u w)))
    (first : D T Γ (lex a b u)) (second : D T Γ (lex b c v)) :
    D T Γ (lex a c w) := by
  let H := under T Γ
  refine H.mp (H.or_elim (introImp ?_) (introImp ?_)) second
  · let J := under T (Γ ++ [.lt b c])
    refine J.mp (J.or_elim (introImp ?_) (introImp ?_)) (more first)
    · exact (under T _).or_inl (ltTrans last (more last))
    · let K := under T (Γ ++ [.lt b c] ++ [.and (.eq a b) u])
      have e : D T _ (.eq a b) := K.mp (K.and_left _ _) last
      exact K.or_inl (mp (ltRwLeft c (eqSymm e)) (more last))
  · let J := under T (Γ ++ [.and (.eq b c) v])
    have e : D T _ (.eq b c) := J.mp (J.and_left _ _) last
    have hv : D T _ v := J.mp (J.and_right _ _) last
    refine J.mp (J.or_elim (introImp ?_) (introImp ?_)) (more first)
    · exact (under T _).or_inl (mp (ltRwRight a (more e)) last)
    · let K := under T (Γ ++ [.and (.eq b c) v] ++ [.and (.eq a b) u])
      have f : D T _ (.eq a b) := K.mp (K.and_left _ _) last
      have hu : D T _ u := K.mp (K.and_right _ _) last
      exact K.or_inr (K.and_intro (eqTrans f (more e)) (mp (more (mp (more tail) hv)) hu))

private theorem flip (h : D T Γ (.neg (lex b c v))) : D T Γ (lex c b (.neg v)) := by
  let H := under T Γ
  refine H.mp (H.or_elim (introImp ?_) (H.or_elim (introImp ?_) (introImp ?_)))
    (lift (compareTotal b c))
  · let J := under T (Γ ++ [.eq b c])
    have e : D T (Γ ++ [.eq b c]) (.eq b c) := last
    have g : D T (Γ ++ [.eq b c]) (.imp v (lex b c v)) :=
      introImp ((under T _).or_inr ((under T _).and_intro (more e) last))
    exact J.or_inr (J.and_intro (eqSymm e) (J.mp (J.contrapos g) (more h)))
  · let J := under T (Γ ++ [.lt b c])
    exact J.mp (J.mp (J.ex_falso _ _) (more h)) (J.or_inl last)
  · exact (under T _).or_inl last

end Head

theorem headStep {a b c : Term} {p q r u v w : L2.Form} (tail : D T Γ (tri u v w))
    (left : D T Γ (.iff p (lex a b u))) (right : D T Γ (.iff q (lex b c v)))
    (long : D T Γ (.iff r (lex a c w))) : D T Γ (tri p q r) := by
  let H := under T Γ
  apply H.and_intro
  · apply introImp
    apply introImp
    have t : D T Γ (.imp v (.imp u w)) := H.mp (H.and_left _ _) tail
    exact mp (Head.more (Head.more (H.iff_mpr long)))
      (Head.compose (Head.more (Head.more t))
        (mp (Head.more (Head.more (H.iff_mp left))) Head.last)
        (Head.more (mp (Head.more (H.iff_mp right)) Head.last)))
  · apply introImp
    apply introImp
    have t : D T Γ (.imp (.neg v) (.imp w u)) := H.mp (H.and_right _ _) tail
    exact mp (Head.more (Head.more (H.iff_mpr left)))
      (Head.compose (Head.more (Head.more t))
        (mp (Head.more (Head.more (H.iff_mp long))) Head.last)
        (Head.more (Head.flip (mp (Head.more (H.contrapos (H.iff_mpr right))) Head.last))))
namespace Head
variable {p q r : L2.Form}

/-- The first word is empty, so it precedes neither of the others. -/
theorem emptyFirst (np : D T Γ (.neg p)) (nr : D T Γ (.neg r)) :
    D T Γ (tri p q r) := by
  let H := under T Γ
  exact H.and_intro (introImp (more (H.mp (H.ex_falso _ _) np)))
    (introImp (more (H.mp (H.ex_falso _ _) nr)))

/-- The second word is empty and the first nonempty. -/
theorem emptySecond (hp : D T Γ p) (nq : D T Γ (.neg q)) :
    D T Γ (tri p q r) := by
  let H := under T Γ
  exact H.and_intro (H.mp (H.ex_falso _ _) nq)
    (introImp (introImp (more (more hp))))

/-- Only the third word is empty. -/
theorem emptyThird (hq : D T Γ q) (hr : D T Γ r) :
    D T Γ (tri p q r) := by
  let H := under T Γ
  exact H.and_intro (introImp (introImp (more (more hr))))
    (introImp ((under T _).mp ((under T _).mp ((under T _).ex_falso _ _) last) (more hq)))


private theorem equal {a b : Term} (e : D T Γ (.eq a b)) (u : L2.Form) :
    D T Γ (.iff u (lex a b u)) := by
  let H := under T Γ
  have n : D T Γ (.neg (.lt a b)) :=
    H.mp (H.contrapos (ltRwLeft b e)) (notLtSelf b)
  apply iffIntro
  · exact introImp ((under T _).or_inr ((under T _).and_intro (more e) last))
  · exact H.or_elim (H.mp (H.ex_falso _ _) n) (H.and_right _ _)

private theorem different {a b : Term} (n : D T Γ (.neg (.eq a b))) (u : L2.Form) :
    D T Γ (.iff (.lt a b) (lex a b u)) := by
  let H := under T Γ
  apply iffIntro
  · exact H.or_inl_imp _ _
  · exact H.or_elim (H.imp_id _) (H.imp_syl (H.and_left _ _) (H.mp (H.ex_falso _ _) n))

end Head

theorem consLaw {i j a b u v : Term}
    (ha : D T Γ (graph first (unaryTerms i) a)) (hb : D T Γ (graph first (unaryTerms j) b))
    (hu : D T Γ (graph second (unaryTerms i) u)) (hv : D T Γ (graph second (unaryTerms j) v)) :
    D T Γ (.iff (cmp (.succ i) (.succ j)) (lex a b (cmp u v))) := by
  let H := under T Γ
  refine H.mp (H.or_elim (introImp ?_) (introImp ?_)) (H.imp_id (.neg (.eq a b)))
  · have e : D T (Γ ++ [.eq a b]) (.eq a b) := Head.last
    exact iffTrans (WordStep.equalHeads (.num 1) (Head.more ha) (Head.more hb) e
      (Head.more hu) (Head.more hv)) (Head.equal e _)
  · have n : D T (Γ ++ [.neg (.eq a b)]) (.neg (.eq a b)) := Head.last
    exact iffTrans (WordStep.different (Head.more ha) (Head.more hb) n)
      (Head.different n _)

theorem zeroLaw (x : Term) : D T Γ (.neg (cmp .zero x)) := by
  have e : D T Γ (.imp (cmp .zero x) (.eq (.num 1) .zero)) :=
    introImp (compileFunctional compareWords _ (pairTerms .zero x) _ _
      Head.last (WordStep.emptyLeft x))
  exact mp ((under T Γ).contrapos e) (lift (.ax (.pa1 .zero)))

/-- Split a word into the empty code or a successor whose predecessor
has the displayed head and tail. The continuation is stable under
context extension for the existentially introduced graph values. -/
theorem withCode {p : L2.Form} (x : Term)
    (zero : ∀ {Δ : List L2.Form}, (∀ f ∈ Γ, f ∈ Δ) → D T Δ (.eq x .zero) → D T Δ p)
    (cons : ∀ {Δ : List L2.Form} (i a u : Term), (∀ f ∈ Γ, f ∈ Δ) →
      D T Δ (.eq x (.succ i)) → D T Δ (graph first (Fin.cases i Fin.elim0) a) →
      D T Δ (graph second (Fin.cases i Fin.elim0) u) → D T Δ p) :
    D T Γ p := by
  let H := under T Γ
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _)
    (lift (.ax (.ltZero x)))))) (lift (compareZeroLeft x))
  · apply introImp
    exact zero (fun _ h => List.mem_append_left _ h) (eqSymm (hyp (by simp)))
  · apply introImp
    apply withDifference (t := .zero) (u := x) (hyp (by simp))
    intro d
    let i := Term.add .zero (.var d)
    apply withGraphValue first (Fin.cases i Fin.elim0) p []
    intro a _ ha
    apply withGraphValue second (Fin.cases i Fin.elim0) p []
    intro u _ hu
    refine cons i (.var a) (.var u) ?_ ?_ (weaken ha (fun _ h => List.mem_append_left _ h)) hu
    · intro f h
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact eqTrans (hyp (by simp)) (lift (.ax (.pa4 .zero (.var d))))

private theorem triMap {p q r u v w : L2.Form}
    (a : D T Γ (.iff p u)) (b : D T Γ (.iff q v)) (c : D T Γ (.iff r w))
    (h : D T Γ (tri u v w)) : D T Γ (tri p q r) := by
  let H := under T Γ
  apply H.and_intro
  · apply introImp
    let K := under T (Γ ++ [q])
    have d : D T Γ (.imp v (.imp u w)) := H.mp (H.and_left _ _) h
    exact K.imp_syl (Head.more (H.iff_mp a))
      (K.imp_syl (mp (Head.more d)
        (mp (Head.more (H.iff_mp b)) Head.last)) (Head.more (H.iff_mpr c)))
  · apply introImp
    let K := under T (Γ ++ [.neg q])
    have d : D T Γ (.imp (.neg v) (.imp w u)) := H.mp (H.and_right _ _) h
    exact K.imp_syl (Head.more (H.iff_mp c))
      (K.imp_syl (mp (Head.more d)
        (mp (Head.more (H.contrapos (H.iff_mpr b))) Head.last)) (Head.more (H.iff_mpr a)))

private theorem reverseIff {p q : L2.Form} (h : D T Γ (.iff p q)) :
    D T Γ (.iff q p) :=
  let H := under T Γ
  iffIntro (H.iff_mpr h) (H.iff_mp h)

private theorem cmpEq {x y a b : Term} (l : D T Γ (.eq x a)) (r : D T Γ (.eq y b)) :
    D T Γ (.iff (cmp x y) (cmp a b)) := by
  apply iffIntro
  · apply introImp
    apply graphEqArgs compareWords (pairTerms x y) (pairTerms a b) (.num 1) _ Head.last
    intro i
    exact Fin.cases (Head.more l) (fun j => Fin.cases (Head.more r) (fun k => Fin.elim0 k) j) i
  · apply introImp
    apply graphEqArgs compareWords (pairTerms a b) (pairTerms x y) (.num 1) _ Head.last
    intro i
    exact Fin.cases (Head.more (eqSymm l))
      (fun j => Fin.cases (Head.more (eqSymm r)) (fun k => Fin.elim0 k) j) i

private theorem transfer {x y z a b c : Term} (l : D T Γ (.eq x a)) (m : D T Γ (.eq y b))
    (r : D T Γ (.eq z c)) (h : D T Γ (triple a b c)) : D T Γ (triple x y z) :=
  triMap (cmpEq l m) (cmpEq m r) (cmpEq l r) h

private def testPair (i j : Fin 3) : Relation 3 := .check (two compareWords (.proj i) (.proj j))

private def matrix : Relation 3 :=
  .and (.imp (testPair 1 0) (.imp (testPair 2 1) (testPair 2 0)))
    (.imp (.neg (testPair 1 0)) (.imp (testPair 2 0) (testPair 2 1)))

private def args (x y z : Term) : Fin 3 → Term := Fin.cases z (pairTerms y x)

private theorem atPair (i j : Fin 3) (ts : Fin 3 → Term) :
    D T Γ (.iff ((testPair i j).compile ts) (cmp (ts i) (ts j))) :=
  ProgramLaws.twoLaw (x := .proj i) (y := .proj j) (ts := ts)
    compareWords (.num 1) (eqRefl _) (eqRefl _)

private theorem atMatrix (x y z : Term) :
    D T Γ (matrix.compile (args x y z)) ↔ D T Γ (triple x y z) := by
  have l := atPair (T := T) (Γ := Γ) 2 1 (args x y z)
  have m := atPair (T := T) (Γ := Γ) 1 0 (args x y z)
  have r := atPair (T := T) (Γ := Γ) 2 0 (args x y z)
  exact ⟨triMap (reverseIff l) (reverseIff m) (reverseIff r),triMap l m r⟩

open L2Logic.Arithmetized.Relation

private def predicate : Relation 1 := .all (.all matrix)

private theorem read (x y z : Term) (h : D T Γ (predicate.compile (unaryTerms x))) :
    D T Γ (triple x y z) := by
  have pair := allCompileElim (.all matrix) (unaryTerms x) y h
  exact (atMatrix x y z).mp (allCompileElim matrix (pairTerms y x) z pair)

private def smaller (i j : Nat) :=
  indPrefix i j (predicate.compile (unaryTerms (.var i)))

/-- Give the new first word a fresh name before instantiating the
induction hypothesis. This avoids capture inside the graph compiler. -/
private theorem earlier {i j : Nat} (ne : i ≠ j) (ih : D T Γ (smaller i j))
    (x y z : Term) (lt : D T Γ (.lt x (.var j))) : D T Γ (triple x y z) := by
  let P := predicate.compile (unaryTerms (.var i))
  apply withGraphValue (.proj 0) (unaryTerms x) _ (boundNums P)
  intro v hv he
  let Δ := Γ ++ [graph (.proj 0) (unaryTerms x) (.var v)]
  have e : D T Δ (.eq x (.var v)) := he
  have less := mp (ltRwLeft (.var j) e) (Head.more lt)
  have safe := safeVarOfNoBind i v P hv
  have old := all0Elim (Head.more (Δ := [graph (.proj 0) (unaryTerms x) (.var v)]) ih) (.var v)
    (show L2.SafeSubst0 i (.var v) (.imp (.lt (.var i) (.var j)) P) from ⟨trivial,safe⟩)
  have sub : (fun k => (unaryTerms (.var i) k).subst i (.var v)) = unaryTerms (.var v) := by
    funext k
    refine Fin.cases ?_ (fun m => Fin.elim0 m) k
    simp [unaryTerms,Term.subst]
  have target : D T Δ (P.subst0 i (.var v)) := by
    rw [L2.Form.subst0,L2.Form.subst0] at old
    simp [Term.subst,Ne.symm ne] at old
    exact mp old less
  have use := (compileSubstDerives predicate (unaryTerms (.var i)) i (.var v) safe).mp target
  rw [sub] at use
  exact transfer e (eqRefl y) (eqRefl z) (read _ _ _ use)

private theorem step {i j : Nat} (ne : i ≠ j) (ih : D T Γ (smaller i j))
    (y z : Term) : D T Γ (triple (.var j) y z) := by
  apply withCode (.var j)
  · intro _ _ x0
    exact transfer x0 (eqRefl y) (eqRefl z) (Head.emptyFirst (zeroLaw y) (zeroLaw z))
  intro Δ l a u incl x1 ha hu
  have old := weaken ih incl
  have lt := mp (ltRwRight u (eqSymm x1)) (ProgramLaws.second_lt_succ hu)
  apply withCode y
  · intro _ k y0
    exact transfer (weaken x1 k) y0 (eqRefl z)
      (Head.emptySecond (WordStep.emptyRight l) (zeroLaw z))
  intro Ξ m b v k y1 hb hv
  have x1' := weaken x1 k
  apply withCode z
  · intro _ t z0
    exact transfer (weaken x1' t) (weaken y1 t) z0
      (Head.emptyThird (WordStep.emptyRight m) (WordStep.emptyRight l))
  intro Ω n c w t z1 hc hw
  have sub : ∀ p ∈ Δ, p ∈ Ω := fun p e => t p (k p e)
  apply transfer (weaken x1 sub) (weaken y1 t) z1
  apply headStep (earlier ne (weaken old sub) u v w (weaken lt sub))
    (consLaw (weaken ha sub) (weaken hb t) (weaken hu sub) (weaken hv t))
    (consLaw (weaken hb t) hc (weaken hv t) hw)
    (consLaw (weaken ha sub) hc (weaken hu sub) hw)

/-- Simultaneous transitivity and negative transitivity, in the
literal arithmetic language, for arbitrarily supplied terms. -/
theorem triples (x y z : Term) : D T Γ (triple x y z) := by
  apply read
  apply allCompileElim predicate Fin.elim0 x
  apply compileStrongInduction _ Fin.elim0 []
  intro i j ne _ _ _ _ _ _
  apply allCompileIntroFresh _ _ []
  intro b _ _ _
  apply allCompileIntroFresh _ _ []
  intro c _ _ _
  exact (atMatrix (.var j) (.var b) (.var c)).mpr (step ne Head.last _ _)

/-- The two object sequents used by the union of the constituent cones. -/
theorem comparator : Cone.EdgeLaws T (.check compareWords) := by
  constructor
  · intro u v w
    rw [ProgramLaws.edgeCheck,ProgramLaws.edgeCheck,ProgramLaws.edgeCheck]
    exact mp ((under T []).and_left _ _) (triples (.var u) (.var v) (.var w))
  · intro u v w
    rw [ProgramLaws.edgeCheck,ProgramLaws.edgeCheck,ProgramLaws.edgeCheck]
    exact mp ((under T []).and_right _ _) (triples (.var u) (.var v) (.var w))

end Aperture.Graded.Port.Numerical.Lexical
