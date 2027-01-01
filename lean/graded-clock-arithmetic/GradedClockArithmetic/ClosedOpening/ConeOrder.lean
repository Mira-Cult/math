import GradedClockArithmetic.ClosedOpening.Lexical
import GradedClockArithmetic.ClosedOpening.ConeStep
import L2Logic.RelationExistential
import L2Logic.RelationPRComposition

/-!
# Arithmetic progress for the actual extension-first cones

Search terms · least occupied prefix | Kleene–Brouwer | digit cover |
residual digit | strong induction | guarded cone progress

The induction is on the code of the common prefix. The words, the
competing digit, and the residual witness are expressed
in the object calculus. Filtering happens only after both digit laws
have been proved, so they also apply to the arrow-only admission test.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ConeOrder
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Lexical (cmp)
open ProgramLaws (unaryTerms)
open ConeStep
variable {T : L2.Form → Prop} {Γ Δ : List L2.Form} {w x y i : Term}
abbrev SubsetCtx (Γ Δ : List L2.Form) := ∀ p ∈ Γ, p ∈ Δ
def args (w x y i : Term) : Fin 4 → Term := Fin.cases i (Fin.cases y (pairTerms x w))
def dig (j k : Fin 5) : Relation 5 :=
  ConeForm.nextDigit.project (Fin.cases k (Fin.cases j (fun _ => 4)))
/-- Arguments in order are witness digit, competing digit, larger word,
smaller word and common prefix. -/
def payload : Relation 5 :=
  .and (dig 0 3) (.imp (dig 1 2) (.imp (.neg (dig 1 3))
    (.check (ltIf (.proj 0) (.proj 1) (inc .zero) .zero))))
abbrev Result (w x y i : Term) := payload.ex.compile (args w x y i)
abbrev Law (w x y i : Term) :=
  L2.Form.imp (prefixAt w y) (.imp (prefixAt w x) (.imp (cmp x y) (Result w x y i)))
private theorem more {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ e => List.mem_append_left _ e)
private theorem last {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

/-- Pointwise object equalities transport an entire compiled relation,
including any number quantifiers in the relation. -/
theorem replaceInputs {n : Nat} (r : Relation n) (ts us : Fin n → Term)
    (e : ∀ k, D T Γ (.eq (ts k) (us k))) (h : D T Γ (r.compile ts)) :
    D T Γ (r.compile us) := by
  let ids : Fin n → PR n := PR.proj
  apply (mapPRRead r ids ts us e).mp
  exact (mapPRRead r ids ts ts (fun k => eqRefl (ts k))).mpr h

private theorem replacePair (p : PR 2) {x' y' : Term}
    (hx : D T Γ (.eq x x')) (hy : D T Γ (.eq y y')) (h : D T Γ (rel p x y)) :
    D T Γ (rel p x' y') := by
  apply graphEqArgs p (pairTerms x y) (pairTerms x' y') (.num 1) _ h
  intro k
  exact Fin.cases hx (fun j => Fin.cases hy (fun u => Fin.elim0 u) j) k

theorem moveLaw {w' x' y' : Term} (hw : D T Γ (.eq w w')) (hx : D T Γ (.eq x x'))
    (hy : D T Γ (.eq y y')) (h : D T Γ (Law w' x' y' i)) : D T Γ (Law w x y i) := by
  apply introImp
  have py : D T (Γ ++ [prefixAt w y]) (prefixAt w' y') :=
    replacePair ConeForm.prefixPR (more hw) (more hy) last
  apply introImp
  have px : D T (Γ ++ [prefixAt w y] ++ [prefixAt w x]) (prefixAt w' x') :=
    replacePair ConeForm.prefixPR (more (more hw)) (more (more hx)) last
  apply introImp
  let Δ := Γ ++ [prefixAt w y] ++ [prefixAt w x] ++ [cmp x y]
  have sub : SubsetCtx Γ Δ := fun _ f => List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ f))
  have e : D T Δ (cmp x' y') :=
    replacePair compareWords (weaken hx sub) (weaken hy sub) last
  have result := mp (mp (mp (weaken h sub) (more (more py))) (more px)) e
  apply replaceInputs payload.ex (args w' x' y' i) (args w x y i) _ result
  intro k
  refine Fin.cases (eqRefl _) (fun l => ?_) k
  refine Fin.cases (eqSymm (weaken hy sub)) (fun m => ?_) l
  exact Fin.cases (eqSymm (weaken hx sub))
    (fun n => Fin.cases (eqSymm (weaken hw sub)) (fun p => Fin.elim0 p) n) m

private theorem digLaw (ts : Fin 5 → Term) (j k : Fin 5) :
    D T Γ (.iff ((dig j k).compile ts) (digitAt (ts 4) (ts k) (ts j))) := by
  let idx : Fin 3 → Fin 5 := Fin.cases k (Fin.cases j (fun _ => 4))
  have e : (fun l => ts (idx l)) = Fin.cases (ts k) (pairTerms (ts j) (ts 4)) := by
    funext l
    refine Fin.cases rfl (fun m => ?_) l
    refine Fin.cases rfl (fun n => ?_) m
    exact Fin.cases rfl (fun u => Fin.elim0 u) n
  have h (Δ : List L2.Form) :
      D T Δ ((dig j k).compile ts) ↔ D T Δ (digitAt (ts 4) (ts k) (ts j)) := by
    unfold dig
    rw [projectRead,show (fun l => ts (Fin.cases k (Fin.cases j (fun _ => 4)) l)) = _ from e]
  exact iffIntro (introImp ((h _).mp last)) (introImp ((h _).mpr last))

private theorem payloadRead (ts : Fin 5 → Term) :
    D T Γ (payload.compile ts) ↔ D T Γ (digitAt (ts 4) (ts 3) (ts 0)) ∧
      D T Γ (.imp (digitAt (ts 4) (ts 2) (ts 1))
        (.imp (.neg (digitAt (ts 4) (ts 3) (ts 1))) (.lt (ts 0) (ts 1)))) := by
  let H := under T Γ
  have a := digLaw (T:=T) (Γ:=Γ) ts 0 3
  have b := digLaw (T:=T) (Γ:=Γ) ts 1 2
  have c := digLaw (T:=T) (Γ:=Γ) ts 1 3
  have d := ProgramLaws.ltLaw (T:=T) (Γ:=Γ) (ts:=ts) (x:=.proj 0) (y:=.proj 1)
    (eqRefl (ts 0)) (eqRefl (ts 1))
  change D T Γ (.and ((dig 0 3).compile ts) (.imp ((dig 1 2).compile ts)
    (.imp (.neg ((dig 1 3).compile ts))
      (graph (ltIf (.proj 0) (.proj 1) (inc .zero) .zero) ts (.num 1))))) ↔ _
  constructor
  · intro h
    refine ⟨H.mp (H.iff_mp a) (H.mp (H.and_left _ _) h), ?_⟩
    have f := H.imp_syl (H.iff_mpr b) (H.mp (H.and_right _ _) h)
    exact introImp (introImp (mp (more (more (H.iff_mp d)))
      (mp (more (mp (more f) last)) (mp (more (more (H.contrapos (H.iff_mp c)))) last))))
  · rintro ⟨h,g⟩
    refine H.and_intro (H.mp (H.iff_mpr a) h) ?_
    have f := H.imp_syl (H.iff_mp b) g
    exact introImp (introImp (mp (more (more (H.iff_mpr d)))
      (mp (more (mp (more f) last)) (mp (more (more (H.contrapos (H.iff_mpr c)))) last))))

theorem give (j : Term) (d : D T Γ (digitAt w x j))
    (split : D T Γ (.imp (digitAt w y i) (.imp (.neg (digitAt w x i)) (.lt j i)))) :
    D T Γ (Result w x y i) :=
  existsCompileIntro payload (args w x y i) j
    ((payloadRead _).mpr ⟨d,split⟩)

theorem useResult {p : L2.Form} (d : D T Γ (Result w x y i))
    (branch : ∀ {Δ : List L2.Form} (j : Term), SubsetCtx Γ Δ → D T Δ (digitAt w x j) →
      D T Δ (.imp (digitAt w y i) (.imp (.neg (digitAt w x i)) (.lt j i))) → D T Δ p) :
    D T Γ p := by
  apply existsCompileElimFresh payload (args w x y i) _ d []
  intro j _ _ _ _
  let ts : Fin 5 → Term := Fin.cases (Term.var j) (args w x y i)
  obtain ⟨e,h⟩ := (payloadRead (T:=T) (Γ:=Γ ++ [payload.compile ts]) ts).mp last
  exact branch (.var j) (fun _ a => List.mem_append_left _ a) e h

/-- With no shared prefix to strip, the witness is the first digit
of the smaller word. Whenever the two digits differ, the arithmetic
comparison of those digits determines the full word comparison. -/
theorem nilLaw (x y i : Term) : D T Γ (Law .zero x y i) := by
  apply Lexical.withCode x
  · intro _ _ e
    apply moveLaw (eqRefl .zero) e (eqRefl y)
    apply introImp
    apply introImp
    exact mp ((under T _).ex_falso _ _) (Lexical.zeroLaw y)
  intro Δ l a u _ ex ha _
  apply Lexical.withCode y
  · intro Ξ k ey
    apply moveLaw (eqRefl .zero) (weaken ex k) ey
    apply introImp
    apply introImp
    apply introImp
    apply give a
    · exact mp ((under T _).iff_mpr (digitNonempty a (more (more (more (weaken ha k))))))
        (eqRefl a)
    · exact mp ((under T _).ex_falso _ _) (digitEmpty i)
  intro Ξ m b v k ey hb _
  apply moveLaw (eqRefl .zero) (weaken ex k) ey
  apply introImp
  apply introImp
  apply introImp
  let A := Ξ ++ [prefixAt .zero (.succ m)] ++ [prefixAt .zero (.succ l)] ++
    [cmp (.succ l) (.succ m)]
  have left : D T A (graph first (unaryTerms l) a) := more (more (more (weaken ha k)))
  have right : D T A (graph first (unaryTerms m) b) := more (more (more hb))
  apply give a
  · exact mp ((under T A).iff_mpr (digitNonempty a left)) (eqRefl a)
  apply introImp
  apply introImp
  let B := A ++ [digitAt .zero (.succ m) i] ++ [.neg (digitAt .zero (.succ l) i)]
  let H := under T B
  have bi : D T B (.eq b i) := mp (H.iff_mp (digitNonempty i (more (more right)))) (more last)
  have ab : D T B (.neg (.eq a b)) := by
    have imp : D T B (.imp (.eq a b) (digitAt .zero (.succ l) i)) :=
      introImp (mp (more (H.iff_mpr (digitNonempty i (more (more left))))) (eqTrans last (more bi)))
    exact mp (H.contrapos imp) last
  exact mp (ltRwRight a bi)
    (mp (H.iff_mp (WordStep.different (more (more left)) (more (more right)) ab)) (more (more last)))
private def relation4 : Relation 4 :=
  .imp (.check (two ConeForm.prefixPR (.proj 3) (.proj 1)))
    (.imp (.check (two ConeForm.prefixPR (.proj 3) (.proj 2)))
      (.imp (.check (two compareWords (.proj 2) (.proj 1))) payload.ex))

private theorem rewriteThree {p q r u v z f : L2.Form}
    (a : D T Γ (.imp p u)) (b : D T Γ (.imp q v)) (c : D T Γ (.imp r z))
    (h : D T Γ (.imp u (.imp v (.imp z f)))) : D T Γ (.imp p (.imp q (.imp r f))) := by
  apply introImp
  apply introImp
  exact (under T _).imp_syl (more (more c))
    (mp (more (mp (more h) (mp (more a) last))) (mp (more (more b)) last))

private theorem relation4Read (w x y i : Term) :
    D T Γ (relation4.compile (args w x y i)) ↔ D T Γ (Law w x y i) := by
  let ts := args w x y i
  let H := under T Γ
  have a := ProgramLaws.twoLaw (T:=T) (Γ:=Γ) (x:=.proj 3) (y:=.proj 1)
    (ts:=ts) ConeForm.prefixPR (.num 1) (eqRefl (ts 3)) (eqRefl (ts 1))
  have b := ProgramLaws.twoLaw (T:=T) (Γ:=Γ) (x:=.proj 3) (y:=.proj 2)
    (ts:=ts) ConeForm.prefixPR (.num 1) (eqRefl (ts 3)) (eqRefl (ts 2))
  have c := ProgramLaws.twoLaw (T:=T) (Γ:=Γ) (x:=.proj 2) (y:=.proj 1)
    (ts:=ts) compareWords (.num 1) (eqRefl (ts 2)) (eqRefl (ts 1))
  exact ⟨rewriteThree (H.iff_mpr a) (H.iff_mpr b) (H.iff_mpr c),
    rewriteThree (H.iff_mp a) (H.iff_mp b) (H.iff_mp c)⟩

private def pred4 : Relation 1 := .all (.all (.all relation4))

private abbrev prefixArgs (w x y : Term) : Fin 3 → Term :=
  Fin.cases (motive := fun _ => Term) y (pairTerms x w)

private theorem specialize4 (m : Relation 4) (w x y i : Term)
    (h : D T Γ ((Relation.all (.all (.all m))).compile (unaryTerms w))) :
    D T Γ (m.compile (args w x y i)) := by
  have one := allCompileElim (.all (.all m)) (unaryTerms w) x h
  have two := allCompileElim (.all m) (pairTerms x w) y one
  exact allCompileElim m (prefixArgs w x y) i two

private theorem read4 (w x y i : Term) (h : D T Γ (pred4.compile (unaryTerms w))) :
    D T Γ (Law w x y i) :=
  (relation4Read w x y i).mp (specialize4 relation4 w x y i h)

private def smaller4 (l j : Nat) := indPrefix l j (pred4.compile (unaryTerms (.var l)))

private theorem useEarlier {l j : Nat} (ne : l ≠ j) (ih : D T Γ (smaller4 l j))
    (w x y i : Term) (lt : D T Γ (.lt w (.var j))) : D T Γ (Law w x y i) := by
  let P := pred4.compile (unaryTerms (.var l))
  apply withGraphValue (.proj 0) (unaryTerms w) _ (boundNums P)
  intro v hv he
  let Ξ := Γ ++ [graph (.proj 0) (unaryTerms w) (.var v)]
  have e : D T Ξ (.eq w (.var v)) := he
  have less := mp (ltRwLeft (.var j) e) (more lt)
  have safe := safeVarOfNoBind l v P hv
  have old := all0Elim (more (Δ := [graph (.proj 0) (unaryTerms w) (.var v)]) ih) (.var v)
    (show L2.SafeSubst0 l (.var v) (.imp (.lt (.var l) (.var j)) P) from ⟨trivial,safe⟩)
  have sub : (fun k => (unaryTerms (.var l) k).subst l (.var v)) = unaryTerms (.var v) := by
    funext k
    refine Fin.cases ?_ (fun m => Fin.elim0 m) k
    simp [unaryTerms,Term.subst]
  have target : D T Ξ (P.subst0 l (.var v)) := by
    rw [L2.Form.subst0,L2.Form.subst0] at old
    simp [Term.subst,Ne.symm ne] at old
    exact mp old less
  have use := (compileSubstDerives pred4 (unaryTerms (.var l)) l (.var v) safe).mp target
  rw [sub] at use
  exact moveLaw e (eqRefl x) (eqRefl y) (read4 _ _ _ _ use)

/-- Strong induction on the shared prefix code, with arbitrary residual
words and competing digit quantified inside the induction formula. -/
theorem induction (step : ∀ {Γ : List L2.Form} (w x y i : Term),
    (∀ {Δ : List L2.Form} (s a b j : Term), SubsetCtx Γ Δ → D T Δ (.lt s w) →
      D T Δ (Law s a b j)) → D T Γ (Law w x y i))
    (w x y i : Term) : D T Γ (Law w x y i) := by
  apply read4
  apply allCompileElim pred4 Fin.elim0 w
  apply compileStrongInduction _ Fin.elim0 []
  intro l j ne _ _ _ _ _ _
  apply allCompileIntroFresh _ _ []
  intro a _ _ _
  apply allCompileIntroFresh _ _ []
  intro b _ _ _
  apply allCompileIntroFresh _ _ []
  intro k _ _ _
  apply (relation4Read (.var j) (.var a) (.var b) (.var k)).mpr
  apply step
  intro Ξ s x y i incl lt
  exact useEarlier ne (weaken last incl) s x y i lt

private theorem returnResult {s u v : Term}
    (left : ∀ j, D T Γ (.iff (digitAt w x j) (digitAt s u j)))
    (right : D T Γ (.iff (digitAt w y i) (digitAt s v i)))
    (h : D T Γ (Result s u v i)) : D T Γ (Result w x y i) := by
  apply useResult h
  intro Δ j sub e split
  let H := under T Δ
  apply give j (mp (H.iff_mpr (weaken (left j) sub)) e)
  have p := H.imp_syl (H.iff_mp (weaken right sub)) split
  have q := H.contrapos (H.iff_mpr (weaken (left i) sub))
  apply introImp
  exact (under T _).imp_syl (more q) (mp (more p) last)

private theorem commonDigit {a b : Term}
    (ha : D T Γ (graph first (unaryTerms w) a))
    (hb : D T Γ (graph first (unaryTerms x) b))
    (h : D T Γ (prefixAt (.succ w) (.succ x))) : D T Γ (.eq a b) := by
  let H := under T Γ
  have no : D T Γ (.imp (.neg (.eq a b)) (.neg (prefixAt (.succ w) (.succ x)))) :=
    introImp (prefixDifferent (more ha) (more hb) last)
  exact H.mp (H.dne _) (H.mp (H.contrapos no) (H.mp (H.dni _) h))

private theorem commonStep {a b c s u v : Term}
    (ha : D T Γ (graph first (unaryTerms w) a))
    (hb : D T Γ (graph first (unaryTerms x) b))
    (hc : D T Γ (graph first (unaryTerms y) c))
    (hs : D T Γ (graph second (unaryTerms w) s))
    (hu : D T Γ (graph second (unaryTerms x) u))
    (hv : D T Γ (graph second (unaryTerms y) v))
    (ih : D T Γ (Law s u v i)) : D T Γ (Law (.succ w) (.succ x) (.succ y) i) := by
  apply introImp
  apply introImp
  apply introImp
  let Δ := Γ ++ [prefixAt (.succ w) (.succ y)] ++ [prefixAt (.succ w) (.succ x)] ++
    [cmp (.succ x) (.succ y)]
  have sub : SubsetCtx Γ Δ := fun _ f => List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ f))
  have px : D T Δ (prefixAt (.succ w) (.succ x)) := more last
  have py : D T Δ (prefixAt (.succ w) (.succ y)) := more (more last)
  have ab := commonDigit (weaken ha sub) (weaken hb sub) px
  have ac := commonDigit (weaken ha sub) (weaken hc sub) py
  let H := under T Δ
  have pu := H.mp (H.iff_mp (prefixEqual (weaken ha sub) (weaken hb sub) ab
    (weaken hs sub) (weaken hu sub))) px
  have pv := H.mp (H.iff_mp (prefixEqual (weaken ha sub) (weaken hc sub) ac
    (weaken hs sub) (weaken hv sub))) py
  have uv := H.mp (H.iff_mp (WordStep.equalHeads (.num 1) (weaken hb sub) (weaken hc sub)
    (eqTrans (eqSymm ab) ac) (weaken hu sub) (weaken hv sub))) last
  exact returnResult
    (fun j => digitEqual j (weaken ha sub) (weaken hb sub) ab (weaken hs sub) (weaken hu sub))
    (digitEqual i (weaken ha sub) (weaken hc sub) ac (weaken hs sub) (weaken hv sub))
    (mp (mp (mp (weaken ih sub) pv) pu) uv)

/-- In a cone with prefix w, the smaller of two comparable words has
a residual digit. If the larger has digit i and the smaller does not,
the witnessed digit is numerically below i. -/
theorem law (w x y i : Term) : D T Γ (Law w x y i) := by
  apply induction
  intro Δ r l m t ih
  apply Lexical.withCode r
  · intro _ _ eq
    exact moveLaw eq (eqRefl l) (eqRefl m) (nilLaw l m t)
  intro Ξ p a s inc e ha hs
  have dec := mp (ltRwRight s (eqSymm e)) (ProgramLaws.second_lt_succ hs)
  apply Lexical.withCode l
  · intro _ k e0
    apply moveLaw (weaken e k) e0 (eqRefl m)
    apply introImp
    exact mp ((under T _).ex_falso _ _) (prefixEmpty p)
  intro Ω q b u k eq hb hu
  apply Lexical.withCode m
  · intro _ j e0
    apply moveLaw (weaken (weaken e k) j) (weaken eq j) e0
    exact mp ((under T _).ex_falso _ _) (prefixEmpty p)
  intro Λ h c v j eh hc hv
  have sub : SubsetCtx Ξ Λ := fun f d => j f (k f d)
  apply moveLaw (weaken e sub) (weaken eq j) eh
  exact commonStep (weaken ha sub) (weaken hb j) hc (weaken hs sub) (weaken hu j) hv
    (ih s u v t (fun f d => sub f (inc f d)) (weaken dec sub))

private theorem firstAt {ts : Fin 1 → Term} {u : Nat}
    (h : D T Γ (Cone.point ConeForm.initialSegment ts u)) :
    D T Γ (prefixAt (ts 0) (.var u)) :=
  mp ((under T Γ).iff_mp (ProgramLaws.twoLaw (x := .proj 1) (y := .proj 0)
    (ts := Cone.args u ts) ConeForm.prefixPR (.num 1) (eqRefl _) (eqRefl _))) h

private theorem atDigit (ts : Fin 1 → Term) (u z : Nat) :
    Cone.point ConeForm.nextDigit (Cone.args z ts) u = digitAt (ts 0) (.var u) (.var z) := by
  have et : ts = unaryTerms (ts 0) := by
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  unfold Cone.point Cone.args
  rw [show Fin.cases (.var z) ts = pairTerms (.var z) (ts 0) from
    congrArg (fun t => Fin.cases (motive := fun _ => Term) (.var z) t) et]

private theorem edgeAt (u v : Nat) :
    Cone.edge ConeForm.earlier u v = cmp (.var u) (.var v) :=
  ProgramLaws.edgeCheck compareWords u v

/-- A graph witness may use variables bound in the formula for the digit.
Name it by a fresh variable before introducing the displayed existential. -/
private theorem withDigitSubst {p : L2.Form} {z : Nat} {j : Term}
    (zw : z ∉ w.vars) (zx : z ∉ x.vars) (d : D T Γ (digitAt w x j))
    (branch : ∀ {Δ : List L2.Form} (k : Nat), SubsetCtx Γ Δ →
      D T Δ (.eq j (.var k)) →
      L2.SafeSubst0 z (.var k) (digitAt w x (.var z)) →
      D T Δ ((digitAt w x (.var z)).subst0 z (.var k)) → D T Δ p) : D T Γ p := by
  let P := digitAt w x (.var z)
  apply withGraphValue (.proj 0) (unaryTerms j) _ (boundNums P)
  intro k hk he
  let Δ := Γ ++ [graph (.proj 0) (unaryTerms j) (.var k)]
  have e : D T Δ (.eq j (.var k)) := he
  have safe := safeVarOfNoBind z k P hk
  apply branch k (fun _ h => List.mem_append_left _ h) e safe
  let ts (a : Term) := Fin.cases (motive := fun _ => Term) x (pairTerms a w)
  apply (compileSubstDerives ConeForm.nextDigit (ts (.var z)) z (.var k) safe).mpr
  have sub : (fun m => (ts (.var z) m).subst z (.var k)) = ts (.var k) := by
    funext m
    refine Fin.cases ?_ (fun n => ?_) m
    · exact PALogic.PAControls.term_subst_of_not_mem x z _ zx
    refine Fin.cases ?_ (fun o => ?_) n
    · change (Term.var z).subst z (.var k) = .var k
      simp [Term.subst]
    exact Fin.cases (PALogic.PAControls.term_subst_of_not_mem w z _ zw) (fun q => Fin.elim0 q) o
  rw [sub]
  unfold ConeForm.nextDigit
  apply graphEqArgs _ (ts j) (ts (.var k)) (.num 1) _ (more d)
  intro m
  exact Fin.cases (eqRefl x) (fun n => Fin.cases e (fun _ => eqRefl _) n) m

theorem digitLaws (ts : Fin 1 → Term) :
    Cone.DigitLaws T Γ ConeForm.initialSegment ConeForm.nextDigit ConeForm.earlier ts := by
  constructor
  · intro u v z fresh h
    rw [edgeAt,atDigit]
    apply introImp
    have p := firstAt (T:=T) (Γ:=Γ ++ [Cone.point ConeForm.initialSegment ts v]) last
    apply introImp
    apply introImp
    have hres := mp (mp (mp (law (ts 0) (.var u) (.var v) .zero)
      (more (more p))) (more (firstAt (ts:=ts) (u:=u) last))) last
    apply useResult hres
    intro Δ j _ d _
    apply withDigitSubst (h 0) (show z ∉ (Term.var u).vars from fun a => fresh (by
      simp [Term.vars] at a
      simp [a])) d
    intro Ξ k _ _ safe sub
    exact ex0Intro safe sub
  · intro i u v z fresh h
    rw [edgeAt,atDigit,atDigit,atDigit]
    apply introImp
    have p := firstAt (T:=T) (Γ:=Γ ++ [Cone.point ConeForm.initialSegment ts v]) last
    apply introImp
    apply introImp
    have hres := mp (mp (mp (law (ts 0) (.var u) (.var v) (.var i))
      (more (more p))) (more (firstAt (ts:=ts) (u:=u) last))) last
    apply introImp
    apply introImp
    apply useResult (more (more hres))
    intro Δ j sub d b
    have lt := mp (mp b (weaken (more last) sub)) (weaken last sub)
    have zi : i ≠ z := fun e => fresh (by simp [e])
    apply withDigitSubst (h 0) (show z ∉ (Term.var u).vars from fun a => fresh (by
      simp [Term.vars] at a
      simp [a])) d
    intro Ξ k sub' e safe actual
    apply ex0Intro (s:=.var k)
    · exact ⟨trivial,safe⟩
    · simp only [L2.Form.and,L2.Form.subst0,Term.subst,zi,ite_true,ite_false]
      exact (under T Ξ).and_intro (mp (ltRwLeft _ e) (weaken lt sub')) actual

/-- Any fixed arithmetic admission condition on the candidate and
prefix can now be used for the entire cone proof. -/
theorem geometry (A : Relation 2) (ts : Fin 1 → Term) :
    Cone.Geometry T Γ (.and A ConeForm.initialSegment)
      (Cone.restrict (.and A ConeForm.initialSegment) ConeForm.nextDigit) ConeForm.earlier ts :=
  (digitLaws ts).geometry A

/-- The decorated constituent uses the same admission test on every
candidate. The set of occupied points is still arbitrary. -/
theorem progress (f : PR 2) (H : Nat) (ts : Fin 1 → Term) :
    D T Γ (.imp ((Relation.all (Cone.good H (ConeForm.child f) ConeForm.earlier)).compile ts)
      ((ConeForm.good f H).compile ts)) :=
  Cone.progress (geometry (.check (one (boardWordPR f) (.proj 0))) ts) H

theorem guarded (f : PR 2) (H : Nat) (ts : Fin 1 → Term) :
    D T Γ (.imp ((Relation.all (.imp (ConeForm.hasChild f)
      (Cone.good H (ConeForm.child f) ConeForm.earlier))).compile ts)
      ((ConeForm.good f H).compile ts)) := by
  apply Cone.guardedProgress (geometry (.check (one (boardWordPR f) (.proj 0))) ts)
    H (ConeForm.hasChild f)
  intro i v
  exact introImp (existsCompileIntro (ConeForm.child f) (Cone.args i ts) (.var v) last)

theorem terminal (f : PR 2) (H : Nat) (ts : Fin 1 → Term) :
    D T Γ (.imp ((Relation.all (.neg (ConeForm.hasChild f))).compile ts)
      ((ConeForm.good f H).compile ts)) := by
  apply introImp
  apply mp (guarded f H ts)
  apply allCompileIntroFresh _ _ []
  intro i _ _ _
  exact mp ((under T _).ex_falso _ _)
    (allCompileElim (.neg (ConeForm.hasChild f)) ts (.var i) last)

end Aperture.Graded.Port.Numerical.ConeOrder
