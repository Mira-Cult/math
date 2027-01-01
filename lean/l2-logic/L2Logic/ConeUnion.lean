import L2Logic.ConeProgress

/-!
# From two constituent minima to well-foundedness with numerical padding

Search terms · closed-opening board | overlapping arrow and decorated
histories | negative transitivity | invalid-code pad | induction formula

For a positive level take A to test entire arrow plays and B to test
entire decorated plays. At level zero take both tests to be the arrow
test. L compares the underlying words. The supplied PR 2 program p acts
on *all* numerical codes. All order hypotheses below are derivations of
literal formulas in the base calculus with the indicated extra axioms.
-/
set_option autoImplicit false
namespace L2Logic.Arithmetized.Cone
open L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Arithmetized.Relation L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge

variable {T : Form → Prop} {Γ Δ : List Form} {H : Nat}
variable {A B : Relation 1} {L : Relation 2} {p : PR 2} {u v w : Nat}

def union (A B : Relation 1) : Relation 1 := .imp (.neg A) B

def rootGood (H : Nat) (A : Relation 1) (L : Relation 2) :=
  (good H A L).compile Fin.elim0

abbrev atCode (A : Relation 1) (u : Nat) := point A Fin.elim0 u
abbrev has (H : Nat) (A : Relation 1) := (occupied H A).compile Fin.elim0
abbrev minimum (H : Nat) (A : Relation 1) (L : Relation 2) :=
  (Relation.ex (least H A L)).compile Fin.elim0

/-- Transitivity and its negative counterpart. Both hold for a strict
linear comparison, without any assumption that the two tests are disjoint. -/
structure EdgeLaws (T : Form → Prop) (L : Relation 2) : Prop where
  trans : ∀ u v w, ACA0.Derives T (.imp (edge L v w) (.imp (edge L u v) (edge L u w)))
  negTrans : ∀ u v w, ACA0.Derives T (.imp (.neg (edge L v w)) (.imp (edge L u w) (edge L u v)))

/-- No premise concerns minima. The first implication says that every
predecessor of an invalid code is an invalid code with smaller number.
The second reads the actual comparator on accepted words. -/
structure PadLaws (T : Form → Prop) (A : Relation 1) (L : Relation 2) (p : PR 2) : Prop where
  invalid : ∀ u v, ACA0.Derives T (.imp (.neg (atCode A v)) (.imp (edge (.check p) u v)
    (.and (.neg (atCode A u)) (.lt (.var u) (.var v)))))
  valid : ∀ u v, ACA0.Derives T (.imp (atCode A u) (.imp (atCode A v)
    (.imp (edge (.check p) u v) (edge L u v))))

private abbrev Included (Γ Δ : List Form) := ∀ f ∈ Γ, f ∈ Δ
private theorem addOne (q : Form) : Included Γ (Γ ++ [q]) :=
  fun _ h => List.mem_append_left _ h

private theorem suppose {q s : Form} (f : D T (Γ ++ [q]) q → D T (Γ ++ [q]) s) :
    D T Γ (.imp q s) := introImp (f (hyp (by simp)))

private theorem byEither {q r s : Form} (d : D T Γ (.or q r))
    (l : ∀ Δ, Included Γ Δ → D T Δ q → D T Δ s)
    (k : ∀ Δ, Included Γ Δ → D T Δ r → D T Δ s) : D T Γ s :=
  mp ((under T Γ).or_elim (suppose (l _ (addOne _))) (suppose (k _ (addOne _)))) d

private theorem dichotomy (q : Form) {s : Form}
    (l : ∀ Δ, Included Γ Δ → D T Δ q → D T Δ s)
    (r : ∀ Δ, Included Γ Δ → D T Δ (.neg q) → D T Δ s) : D T Γ s :=
  byEither (q:=q) ((under T Γ).imp_id (.neg q)) l r

private theorem contradict {q r : Form} (a : D T Γ (.neg q)) (b : D T Γ q) : D T Γ r :=
  mp (mp ((under T Γ).ex_falso _ _) a) b

private theorem reject {q r : Form} (a : D T Γ (.neg r))
    (b : D T Γ (.imp q r)) : D T Γ (.neg q) :=
  mp ((under T Γ).contrapos b) a

private theorem occupiedAt (a : D T Γ (atCode (member H A) u)) : D T Γ (has H A) :=
  existsCompileIntro (member H A) Fin.elim0 (.var u) a

private theorem minimumAt (a : D T Γ (atCode (least H A L) u)) : D T Γ (minimum H A L) :=
  existsCompileIntro (least H A L) Fin.elim0 (.var u) a

private theorem useMinimum {s : Form} (a : D T Γ (minimum H A L))
    (f : ∀ Δ, Included Γ Δ → ∀ u, D T Δ (atCode (least H A L) u) → D T Δ s) : D T Γ s := by
  apply existsCompileElimFresh (least H A L) Fin.elim0 _ a []
  intro u _ _ _ _
  exact f _ (addOne _) u (hyp (by simp))

private theorem leftMember (a : D T Γ (atCode (member H A) v)) :
    D T Γ (atCode (member H (union A B)) v) := by
  obtain ⟨h,p⟩ := memberRead.mp a
  exact memberRead.mpr ⟨h,(under T Γ).or_inl p⟩

private theorem rightMember (b : D T Γ (atCode (member H B) v)) :
    D T Γ (atCode (member H (union A B)) v) := by
  obtain ⟨h,p⟩ := memberRead.mp b
  exact memberRead.mpr ⟨h,(under T Γ).or_inr p⟩

private theorem unionCases {s : Form} (d : D T Γ (atCode (member H (union A B)) u))
    (left : ∀ Δ, Included Γ Δ → D T Δ (atCode (member H A) u) → D T Δ s)
    (right : ∀ Δ, Included Γ Δ → D T Δ (atCode (member H B) u) → D T Δ s) : D T Γ s := by
  obtain ⟨h,e⟩ := memberRead.mp d
  apply byEither (q:=atCode A u) (r:=atCode B u) e
  · exact fun Δ incl a => left Δ incl (memberRead.mpr ⟨weaken h incl,a⟩)
  · exact fun Δ incl b => right Δ incl (memberRead.mpr ⟨weaken h incl,b⟩)

private def Excludes (T : Form → Prop) (Γ : List Form) (H : Nat) (A : Relation 1)
    (L : Relation 2) (v : Nat) :=
  ∀ Δ, Included Γ Δ → ∀ u, D T Δ (atCode (member H A) u) → D T Δ (.neg (edge L u v))

private theorem joinLeast (h : D T Γ (atCode (member H (union A B)) v))
    (left : Excludes T Γ H A L v) (right : Excludes T Γ H B L v) :
    D T Γ (minimum H (union A B) L) := by
  apply minimumAt (u:=v)
  refine leastRead.mpr ⟨h,?_⟩
  intro Δ i u hu
  apply unionCases hu
  · exact fun Ξ j => left Ξ (fun f h => j f (i f h)) u
  · exact fun Ξ j => right Ξ (fun f h => j f (i f h)) u

private theorem emptyExcludes (d : D T Γ (.neg (has H A))) : Excludes T Γ H A L v :=
  fun _ i _ h => contradict (weaken d i) (occupiedAt h)

/-- Given two minima, select the first exactly when it precedes the
second. Equality takes the second branch. -/
theorem twoMinima (laws : EdgeLaws T L)
    (a : D T Γ (atCode (least H A L) v)) (b : D T Γ (atCode (least H B L) w)) :
    D T Γ (minimum H (union A B) L) := by
  apply dichotomy (edge L v w)
  · intro Δ i vw
    obtain ⟨h,no⟩ := leastRead.mp (weaken a i)
    apply joinLeast (leftMember h) no
    intro Ξ j u p
    have e := (leastRead.mp (weaken b i)).2 Ξ j u p
    exact reject e (mp (lift (laws.trans u v w)) (weaken vw j))
  · intro Δ i nv
    obtain ⟨h,no⟩ := leastRead.mp (weaken b i)
    apply joinLeast (rightMember h) _ no
    intro Ξ j u p
    have e := (leastRead.mp (weaken a i)).2 Ξ j u p
    exact reject e (mp (lift (laws.negTrans u v w)) (weaken nv j))

/-- Partitions may overlap. A single occupied constituent suffices. -/
theorem unionGood (laws : EdgeLaws T L) (a : D T Γ (rootGood H A L))
    (b : D T Γ (rootGood H B L)) : D T Γ (rootGood H (union A B) L) := by
  apply suppose
  intro occ
  apply dichotomy (has H A)
  · intro Δ i ha
    apply useMinimum (mp (weaken a (fun f h => i f (addOne _ f h))) ha)
    intro Ξ j v hv
    apply dichotomy (has H B)
    · intro Λ k hb
      apply useMinimum (mp (weaken b (fun f h => k f (j f (i f (addOne _ f h))))) hb)
      intro Υ l w hw
      exact twoMinima laws (weaken (weaken hv k) l) hw
    · intro Λ k nb
      obtain ⟨h,no⟩ := leastRead.mp (weaken hv k)
      exact joinLeast (leftMember h) no (emptyExcludes nb)
  · intro Δ i na
    have hb : D T Δ (has H B) := by
      apply existsCompileElimFresh (member H (union A B)) Fin.elim0 _ (weaken occ i) []
      intro u _ _ _ _
      apply unionCases (u:=u) (H:=H) (A:=A) (B:=B) (hyp (by simp))
      · exact fun _ j h => contradict (weaken (weaken na (addOne _)) j) (occupiedAt h)
      · exact fun _ _ h => occupiedAt h
    apply useMinimum (mp (weaken b (fun f h => i f (addOne _ f h))) hb)
    intro Ξ j w hw
    obtain ⟨h,no⟩ := leastRead.mp hw
    exact joinLeast (rightMember h) (emptyExcludes (weaken na j)) no

private theorem allPoints : D T Γ (atCode entire v) := (under T Γ).imp_id _

private theorem toWhole (h : D T Γ (.mem (.var v) H)) :
    D T Γ (atCode (member H entire) v) := memberRead.mpr ⟨h,allPoints⟩

/-- The least invalid number is least globally because its predecessors
are invalid and numerically smaller. This is an object induction on the
complement of the actual union, with the set parameter H retained. -/
theorem padMinimum (laws : PadLaws T A L p)
    (h : D T Γ (has H (.neg A))) : D T Γ (minimum H entire (.check p)) := by
  let R := member H (.neg A)
  apply withLeastRelationWitness R Fin.elim0 _ h []
  intro Δ x i ne _ _ fx _ _ hi first
  obtain ⟨hH,outside⟩ := memberRead.mp hi
  let M := member H entire
  let others : Relation 2 := .imp (M.project other) (.neg ((Relation.check p).project firstTwo))
  let smaller := Form.imp (.lt (.var x) (.var i)) (.neg (atCode R x))
  apply minimumAt (u:=i)
  apply (under T Δ).and_intro (toWhole hH)
  apply allCompileIntroFresh others (args i Fin.elim0) (boundNums smaller)
  intro u safe _ _
  let params := args u (args i Fin.elim0)
  apply suppose
  intro mu
  let Ξ := Δ ++ [(M.project other).compile params]
  have keep : (fun k => params (other k)) = args u Fin.elim0 := by
    funext k
    exact Fin.cases rfl (fun j => Fin.elim0 j) k
  have pair : (fun k => params (firstTwo k)) = args u (fun _ : Fin 1 => .var i) := by
    funext k
    exact Fin.cases rfl (fun j => by rw [Subsingleton.elim j 0]; rfl) k
  have read := (projectRead M other params).mp mu
  rw [keep] at read
  have hU := (memberRead.mp read).1
  apply (projectRead (Relation.neg (.check p)) firstTwo params).mpr
  rw [pair]
  have step := mp (lift (T:=T) (Γ:=Ξ) (laws.invalid u i)) (weaken outside (addOne _))
  apply mp ((under T Ξ).clavius _)
  apply suppose
  intro nn
  let Λ := Ξ ++ [Form.neg (.neg (edge (.check p) u i))]
  have e : D T Λ (edge (.check p) u i) := mp ((under T Λ).dne _) nn
  have conditions := mp (weaken step (addOne _)) e
  have excluded := leastRelationRejectAtVar R Fin.elim0 x i u ne fx safe
    (weaken (weaken first (addOne _)) (addOne _)) (mp ((under T Λ).and_right _ _) conditions)
  exact contradict excluded (memberRead.mpr
    ⟨weaken hU (addOne _),mp ((under T Λ).and_left _ _) conditions⟩)

private theorem withoutPad (h : D T Γ (.neg (has H (.neg A))))
    (x : D T Γ (.mem (.var u) H)) : D T Γ (atCode A u) := by
  apply mp ((under T Γ).clavius _)
  apply suppose
  intro notA
  exact contradict (weaken h (addOne _))
    (occupiedAt (u:=u) (memberRead.mpr ⟨weaken x (addOne _),notA⟩))

/-- When no invalid code belongs to H, the nonempty domain has a
point of H and every potential predecessor in H lies in the domain. -/
theorem acceptedMinimum (laws : PadLaws T A L p) (valid : D T Γ (rootGood H A L))
    (emptyPad : D T Γ (.neg (has H (.neg A)))) (somePoint : D T Γ (has H entire)) :
    D T Γ (minimum H entire (.check p)) := by
  have occupiedA : D T Γ (has H A) := by
    apply existsCompileElimFresh (member H entire) Fin.elim0 _ somePoint []
    intro v _ _ _ _
    have h0 := (memberRead.mp (show D T (Γ ++ [atCode (member H entire) v])
      (atCode (member H entire) v) from hyp (by simp))).1
    exact occupiedAt (u:=v) (memberRead.mpr ⟨h0,withoutPad (weaken emptyPad (addOne _)) h0⟩)
  apply useMinimum (mp valid occupiedA)
  intro Δ i v leastV
  obtain ⟨atV,exclude⟩ := leastRead.mp leastV
  obtain ⟨hv,cv⟩ := memberRead.mp atV
  apply minimumAt (u:=v)
  refine leastRead.mpr ⟨toWhole hv,?_⟩
  intro Ξ j u pointU
  have hu := (memberRead.mp pointU).1
  have cu := withoutPad (weaken (weaken emptyPad i) j) hu
  exact reject (exclude Ξ j u (memberRead.mpr ⟨hu,cu⟩))
    (mp (mp (lift (laws.valid u v)) cu) (weaken cv j))

theorem padGood (laws : PadLaws T A L p) (valid : D T Γ (rootGood H A L)) :
    D T Γ (rootGood H entire (.check p)) := by
  apply suppose
  intro occ
  apply dichotomy (has H (.neg A))
  · exact fun _ _ h => padMinimum laws h
  · exact fun _ i h => acceptedMinimum laws (weaken (weaken valid (addOne _)) i) h (weaken occ i)

/-- Endpoint in the original object calculus. The two premises use
set variable 1 freely for H, so it can subsequently be generalized.
In particular it cannot be fixed to the empty set. -/
theorem woFromConstituents (p : PR 2) (order : EdgeLaws T L)
    (pad : PadLaws T (union A B) L p)
    (a : ACA0.Derives T (rootGood 1 A L)) (b : ACA0.Derives T (rootGood 1 B L)) :
    ACA0.Derives T (wfF p) := by
  apply ACA0.Derives.mp (fullGoodToWF p)
  exact ACA0.Derives.gen1 1 (padGood (Γ:=[]) (H:=1) pad (unionGood order a b))

/-- The same conclusion with a concrete Π¹₁-CA₀ checker output. -/
theorem woCertificate (p : PR 2) (order : EdgeLaws Pi11CA0.Extra L)
    (pad : PadLaws Pi11CA0.Extra (union A B) L p)
    (a : Pi11CA0.Derives (rootGood 1 A L)) (b : Pi11CA0.Derives (rootGood 1 B L)) :
    ∃ c, Pi11CA0.check c (wfF p) = true :=
  (Pi11CA0.derivesIffCheck _).mp (woFromConstituents p order pad a b)

end L2Logic.Arithmetized.Cone
