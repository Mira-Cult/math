import L2Logic.PRWellFoundedness
import L2Logic.Pi11AccessibilityPR
import L2Logic.RelationLeastRead
import L2Logic.RelationProject
import L2Logic.Pi11CA0

/-!
# Arithmetic least-digit progress in extension-first cones

Search terms · closed-opening board | occupied successor | least witness |
Kleene–Brouwer cone | first differing digit | arithmetic induction with set parameters

The candidate is the leading argument of a cone predicate. The remaining
arguments include the prefix. Both the order test and the constituent
admission test are object formulas. H remains a free set parameter.
-/
set_option autoImplicit false
namespace L2Logic.Arithmetized.Cone
open L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open L2Logic.Arithmetized.Relation

variable {m : Nat}

def member (H : Nat) (C : Relation (m+1)) : Relation (m+1) :=
  .and (.mem H (.proj 0)) C

def occupied (H : Nat) (C : Relation (m+1)) : Relation m :=
  .ex (member H C)

def other : Fin (m+1) → Fin (m+2) := Fin.cases 0 (fun i => i.succ.succ)
def firstTwo : Fin 2 → Fin (m+2) := Fin.cases 0 (fun _ => 1)

def least (H : Nat) (C : Relation (m+1)) (L : Relation 2) : Relation (m+1) :=
  .and (member H C) (.all (.imp ((member H C).project other) (.neg (L.project firstTwo))))

def good (H : Nat) (C : Relation (m+1)) (L : Relation 2) : Relation m :=
  .imp (occupied H C) (.ex (least H C L))

variable {T : Form → Prop} {Γ Δ : List Form}
variable {H : Nat} {C : Relation (m+1)} {B : Relation (m+2)} {L : Relation 2}
variable {ts : Fin m → Term}

abbrev args (u : Nat) (ts : Fin m → Term) : Fin (m+1) → Term := Fin.cases (.var u) ts
abbrev point (C : Relation (m+1)) (ts : Fin m → Term) (u : Nat) := C.compile (args u ts)
abbrev edge (L : Relation 2) (u v : Nat) := L.compile (args u (fun _ => .var v))

private theorem extend (p : Form) : ∀ q ∈ Γ, q ∈ Γ ++ [p] :=
  fun _ h => List.mem_append_left _ h

private theorem assumeF {p q : Form} (f : D T (Γ ++ [p]) p → D T (Γ ++ [p]) q) :
    D T Γ (.imp p q) := introImp (f (hyp (by simp)))

private theorem deny {p q : Form} (f : D T (Γ ++ [p]) q) (d : D T Γ (.neg q)) :
    D T Γ (.neg p) :=
  mp ((under T Γ).contrapos (introImp f)) d

theorem memberRead {u : Nat} :
    D T Γ (point (member H C) ts u) ↔ D T Γ (.mem (.var u) H) ∧ D T Γ (point C ts u) := by
  let h := under T Γ
  have a := projectMemRead (Γ:=Γ) (T:=T) H 0 (args u ts)
  constructor
  · intro d
    exact ⟨a.mp (h.mp (h.and_left _ _) d), h.mp (h.and_right _ _) d⟩
  · rintro ⟨e, c⟩
    exact h.and_intro (a.mpr e) c

private theorem dropMiddle (u v : Nat) (ts : Fin m → Term) :
    (fun i => args u (args v ts) (other i)) = args u ts := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem dropTail (u v : Nat) (ts : Fin m → Term) :
    (fun i => args u (args v ts) (firstTwo i)) = args u (fun _ : Fin 1 => .var v) := by
  funext i
  exact Fin.cases rfl (fun j => by rw [Subsingleton.elim j 0]; rfl) i

/-- Read back the genuine membership and exclusion laws from the selected
minimum. The comparison has its earlier number in the first slot. -/
theorem leastRead {v : Nat} :
    D T Γ (point (least H C L) ts v) ↔
    D T Γ (point (member H C) ts v) ∧
      ∀ Δ, (∀ f ∈ Γ, f ∈ Δ) → ∀ u, D T Δ (point (member H C) ts u) →
        D T Δ (.neg (edge L u v)) := by
  let M := member H C
  let A := M.project (other (m:=m))
  let R := L.project (firstTwo (m:=m))
  let others := Relation.imp A (.neg R)
  have mem {Ξ : List Form} (u : Nat) :
      D T Ξ (A.compile (args u (args v ts))) ↔ D T Ξ (point M ts u) := by
    rw [show A = M.project other from rfl,projectRead,dropMiddle]
  have ord {Ξ : List Form} (u : Nat) :
      D T Ξ ((Relation.neg R).compile (args u (args v ts))) ↔ D T Ξ (.neg (edge L u v)) := by
    change D T Ξ (((Relation.neg L).project firstTwo).compile (args u (args v ts))) ↔ _
    rw [projectRead,dropTail]; rfl
  let h := under T Γ
  change D T Γ (.and (point M ts v) ((Relation.all others).compile (args v ts))) ↔ _
  constructor
  · intro d
    refine ⟨h.mp (h.and_left _ _) d, ?_⟩
    intro Δ incl u p
    have allQ := weaken (mp (h.and_right _ _) d) incl
    have uv := allCompileElim others (args v ts) (.var u) allQ
    exact (ord u).mp (mp uv ((mem u).mpr p))
  · rintro ⟨d,q⟩
    apply h.and_intro d
    apply allCompileIntroFresh others (args v ts) []
    intro u _ _ _
    apply assumeF
    intro a
    exact (ord u).mpr (q _ (extend _) u ((mem u).mp a))

/-- The parent has predicate C, and B takes a digit after its candidate.
Only local order and partition laws are required. They mention neither H
nor occupied cones. The last digit variable is fresh at instantiation. -/
structure Geometry (T : Form → Prop) (Γ : List Form) (C : Relation (m+1))
    (B : Relation (m+2)) (L : Relation 2) (ts : Fin m → Term) : Prop where
  inside : ∀ i v, D T Γ (.imp (point B (args i ts) v) (point C ts v))
  cover : ∀ u v z, z ∉ [u,v] → (∀ j,z ∉ (ts j).vars) →
    D T Γ (.imp (point C ts v) (.imp (point C ts u) (.imp (edge L u v)
      (.ex0 z (point B (args z ts) u)))))
  split : ∀ i u v z, z ∉ [i,u,v] → (∀ j,z ∉ (ts j).vars) →
    D T Γ (.imp (point B (args i ts) v) (.imp (point C ts u) (.imp (edge L u v)
      (.imp (.neg (point B (args i ts) u))
        (.ex0 z (.and (.lt (.var z) (.var i)) (point B (args z ts) u)))))))

theorem Geometry.weaken (g : Geometry T Γ C B L ts) (h : ∀ f ∈ Γ, f ∈ Δ) :
    Geometry T Δ C B L ts :=
  ⟨fun i v => L2Logic.ACA0.Context.weaken (g.inside i v) h,
   fun u v z ne fr => L2Logic.ACA0.Context.weaken (g.cover u v z ne fr) h,
   fun i u v z ne fr => L2Logic.ACA0.Context.weaken (g.split i u v z ne fr) h⟩

private theorem refute {p : Form}
    (f : ∀ Δ, (∀ a ∈ Γ, a ∈ Δ) → D T Δ p → D T Δ (.neg p)) : D T Γ (.neg p) := by
  apply mp ((under T Γ).clavius _)
  apply assumeF
  intro nn
  exact f _ (extend _) (mp ((under T _).dne _) nn)

private theorem withDigit (ts : Fin m → Term) (avoid : List Nat) (P : Nat → Form) (q : Form)
    (ex : ∀ z, z ∉ avoid → (∀ i,z ∉ (ts i).vars) → D T Γ (.ex0 z (P z)))
    (use : ∀ z, z ∉ avoid → D T (Γ ++ [P z]) (P z) → D T (Γ ++ [P z]) q) :
    D T Γ q := by
  let names := avoid ++ q.freeNumVars ++ (List.ofFn ts).flatMap Term.vars ++ Γ.flatMap Form.freeNumVars
  let z := PALogic.PAControls.freshVar names
  have hz : z ∉ names := PALogic.PAControls.freshVar_not_mem _
  have ne : z ∉ avoid := fun h => hz (by simp [names,h])
  have fr (i : Fin m) : z ∉ (ts i).vars := by
    intro e
    have h := List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,e⟩
    exact hz (by simp [names,h])
  apply ex0Elim (ex z ne fr) (use z ne (hyp (by simp)))
  · intro f hf e
    have h : z ∈ Γ.flatMap Form.freeNumVars := List.mem_flatMap.mpr ⟨f,hf,e⟩
    exact hz (by simp [names,h])
  · exact fun h => hz (by simp [names,h])

/-- An earlier point of the parent must occupy a child. Thus in particular
the argument covers a terminal prefix with no legal child. -/
theorem noChildLeast (g : Geometry T Γ C B L ts)
    (none : D T Γ (.neg ((Relation.ex (occupied H B)).compile ts))) {v : Nat}
    (pv : D T Γ (point (member H C) ts v)) :
    D T Γ (point (least H C L) ts v) := by
  refine leastRead.mpr ⟨pv, ?_⟩
  intro Δ ext u pu
  obtain ⟨hu,cu⟩ := memberRead.mp pu
  have cv := (memberRead.mp pv).2
  apply deny _ (weaken none ext)
  let Ξ := Δ ++ [edge L u v]
  have emb : ∀ f ∈ Γ, f ∈ Ξ := fun f h => extend _ f (ext f h)
  have e : D T Ξ (edge L u v) := hyp (by simp [Ξ])
  apply withDigit ts [u,v] (fun z => point B (args z ts) u)
  · intro z ne fr
    exact mp (mp (mp (weaken (g.cover u v z ne fr) emb) (weaken cv emb))
      (weaken cu (extend _))) e
  · intro z _ c
    apply existsCompileIntro (occupied H B) ts (.var z)
    apply existsCompileIntro (member H B) (args z ts) (.var u)
    exact memberRead.mpr ⟨weaken (weaken hu (extend _)) (extend _), c⟩

/-- If the least occupied digit is i, a minimum of its cone is a minimum
of the parent. No comparison is assumed between different histories of
the same length. Only the earlier-point implication in Geometry is used. -/
theorem firstChildLeast (g : Geometry T Γ C B L ts) {x i v : Nat} (ne : x ≠ i)
    (fr : ∀ j, x ∉ (ts j).vars)
    (first : D T Γ (indPrefix x i (.neg (point (occupied H B) ts x))))
    (d : D T Γ (point (least H B L) (args i ts) v)) :
    D T Γ (point (least H C L) ts v) := by
  obtain ⟨bv,minimal⟩ := leastRead.mp d
  obtain ⟨hv,cv⟩ := memberRead.mp bv
  refine leastRead.mpr ⟨memberRead.mpr ⟨hv,mp (g.inside i v) cv⟩,?_⟩
  intro Δ incl u pu
  obtain ⟨hu,cu⟩ := memberRead.mp pu
  apply refute
  intro Ξ ext e
  have emb : ∀ f ∈ Γ, f ∈ Ξ := fun f a => ext f (incl f a)
  have no : D T Ξ (.neg (point B (args i ts) u)) := by
    apply refute
    intro Λ ext' h
    have earlier := minimal Λ (fun f a => ext' f (emb f a)) u
      (memberRead.mpr ⟨weaken (weaken hu ext) ext',h⟩)
    exact mp (mp ((under T Λ).ex_falso _ _) earlier) (weaken e ext')
  let P := Form.imp (.lt (.var x) (.var i)) (.neg (point (occupied H B) ts x))
  apply withDigit ts ([i,u,v] ++ boundNums P)
    (fun z => .and (.lt (.var z) (.var i)) (point B (args z ts) u))
  · intro z hz fresh
    have h := g.split i u v z (fun a => hz (List.mem_append_left _ a)) fresh
    exact mp (mp (mp (mp (weaken h emb) (weaken cv emb)) (weaken cu ext)) e) no
  · intro z hz h
    let Λ := Ξ ++ [Form.and (.lt (.var z) (.var i)) (point B (args z ts) u)]
    have hlt : D T Λ (.lt (.var z) (.var i)) := mp ((under T Λ).and_left _ _) h
    have hzU : D T Λ (point B (args z ts) u) := mp ((under T Λ).and_right _ _) h
    have reject := leastRelationRejectAtVar (occupied H B) ts x i z ne fr
      (fun a => hz (List.mem_append_right _ a)) (weaken (weaken first emb) (extend _)) hlt
    have accept := existsCompileIntro (member H B) (args z ts) (.var u)
      (memberRead.mpr ⟨weaken (weaken hu ext) (extend _),hzU⟩)
    exact mp (mp ((under T Λ).ex_falso _ _) reject) accept

/-- If a child is occupied, object arithmetic selects a least occupied
digit. The induction formula is the negation of the actual arithmetical
occupancy predicate, with H as a set parameter. -/
theorem withChildMinimum (g : Geometry T Γ C B L ts)
    (children : D T Γ ((Relation.all (good H B L)).compile ts))
    (h : D T Γ ((Relation.ex (occupied H B)).compile ts)) :
    D T Γ ((Relation.ex (least H C L)).compile ts) := by
  apply withLeastRelationWitness (occupied H B) ts _ h []
  intro Δ x i ne _ _ fx _ ext occupiedI first
  have gi := allCompileElim (good H B L) ts (.var i) (weaken children ext)
  have minI := mp gi occupiedI
  apply existsCompileElimFresh (least H B L) (args i ts) _ minI []
  intro v _ _ _ _
  let Ξ := Δ ++ [point (least H B L) (args i ts) v]
  have d : D T Ξ (point (least H B L) (args i ts) v) := hyp (by simp [Ξ])
  apply existsCompileIntro (least H C L) ts (.var v)
  exact firstChildLeast ((g.weaken ext).weaken (extend _)) ne fx (weaken first (extend _)) d

/-- Object-level cone progress for each arithmetic constituent. -/
theorem progress (g : Geometry T Γ C B L ts) (H : Nat) :
    D T Γ (.imp ((Relation.all (good H B L)).compile ts) ((good H C L).compile ts)) := by
  apply assumeF
  intro allGood
  apply assumeF
  intro nonempty
  let goal := (Relation.ex (least H C L)).compile ts
  apply mp ((under T _).clavius goal)
  apply assumeF
  intro noMin
  have noChild := mp ((under T _).contrapos
    (assumeF fun occupiedChild => withChildMinimum
      ((((g.weaken (extend _)).weaken (extend _)).weaken (extend _)).weaken (extend _))
      (weaken (weaken (weaken allGood (extend _)) (extend _)) (extend _)) occupiedChild)) noMin
  apply existsCompileElimFresh (member H C) ts _ (weaken nonempty (extend _)) []
  intro v _ _ _ _
  apply existsCompileIntro (least H C L) ts (.var v)
  exact noChildLeast ((((g.weaken (extend _)).weaken (extend _)).weaken (extend _)).weaken
    (extend _)) (weaken noChild (extend _)) (hyp (by simp))

theorem pi11Progress (g : Geometry Pi11CA0.Extra [] C B L ts) (H : Nat) :
    Pi11CA0.Derives
      (.imp ((Relation.all (good H B L)).compile ts) ((good H C L).compile ts)) :=
  progress g H

/-- A child retains parent membership and reads its first remaining digit.
The candidate is argument zero, the digit argument one. -/
def restrict (C : Relation (m+1)) (E : Relation (m+2)) : Relation (m+2) :=
  .and (C.project other) E

theorem restrictRead {E : Relation (m+2)} {u i : Nat} :
    D T Γ (point (restrict C E) (args i ts) u) ↔
      D T Γ (point C ts u) ∧ D T Γ (point E (args i ts) u) := by
  let h := under T Γ
  have e := projectRead (Γ:=Γ) (T:=T) C other (args u (args i ts))
  rw [dropMiddle] at e
  constructor
  · intro d
    exact ⟨e.mp (h.mp (h.and_left _ _) d), h.mp (h.and_right _ _) d⟩
  · rintro ⟨a,b⟩
    exact h.and_intro (e.mpr a) b

/-- Two laws of the residual digit before any constituent admission
test is imposed. In particular they do not mention the state machine.
P tests for the prefix, E reads the next digit and L compares words. -/
structure DigitLaws (T : Form → Prop) (Γ : List Form) (P : Relation (m+1))
    (E : Relation (m+2)) (L : Relation 2) (ts : Fin m → Term) : Prop where
  cover : ∀ u v z, z ∉ [u,v] → (∀ j,z ∉ (ts j).vars) →
    D T Γ (.imp (point P ts v) (.imp (point P ts u) (.imp (edge L u v)
      (.ex0 z (point E (args z ts) u)))))
  split : ∀ i u v z, z ∉ [i,u,v] → (∀ j,z ∉ (ts j).vars) →
    D T Γ (.imp (point P ts v) (.imp (point P ts u) (.imp (edge L u v)
      (.imp (point E (args i ts) v) (.imp (.neg (point E (args i ts) u))
        (.ex0 z (.and (.lt (.var z) (.var i)) (point E (args z ts) u))))))))

private theorem pointFresh {z u : Nat} (zu : z ≠ u) (fresh : ∀ j,z ∉ (ts j).vars) :
    z ∉ (point C ts u).freeNumVars := by
  intro h
  obtain ⟨j,hj⟩ := compile_numScope C (args u ts) z h
  revert hj
  refine Fin.cases ?_ (fun j => fresh j) j
  simpa [args,Term.vars] using zu

private theorem exCarry {p q w : Form} {z : Nat}
    (d : D T Γ p) (h : D T Γ (.ex0 z q)) (fresh : z ∉ p.freeNumVars)
    (step : D T [p,q] p → D T [p,q] q → D T [p,q] w) :
    D T Γ (.ex0 z w) := by
  have law : D T [] (.imp p (.imp (.ex0 z q) (.ex0 z w))) := by
    apply introImp
    apply assumeF
    intro ex
    apply ex0Elim ex
    · apply ex0Intro (s:=.var z) (safeNumSelf _ _)
      rw [substNumSelf]
      exact weaken (step (hyp (by simp)) (hyp (by simp))) (by simp)
    · intro f hf
      simp at hf
      rcases hf with rfl|rfl
      · exact fresh
      · simp [Form.ex0,Form.freeNumVars]
    · simp [Form.ex0,Form.freeNumVars]
  exact mp (mp (lift law) d) h

private theorem more (p : Form) {q : Form} (d : D T Γ q) : D T (Γ ++ [p]) q :=
  weaken d (extend _)

/-- The same prefix geometry suffices after filtering by *any* arithmetic
admission test A, including either constituent of the physical board.
A child keeps the same test on the same full candidate. -/
theorem DigitLaws.geometry {P : Relation (m+1)} {E : Relation (m+2)}
    (g : DigitLaws T Γ P E L ts) (A : Relation (m+1)) :
    Geometry T Γ (.and A P) (restrict (.and A P) E) L ts := by
  let C := Relation.and A P
  have pr {Ξ : List Form} {v : Nat} (h : D T Ξ (point C ts v)) :
      D T Ξ (point P ts v) := mp ((under T Ξ).and_right _ _) h
  constructor
  · intro i v
    exact assumeF (fun h => (restrictRead.mp h).1)
  · intro u v z ne fr
    apply assumeF
    intro cv
    have law := mp (more _ (g.cover u v z ne fr)) (pr cv)
    apply assumeF
    intro cu
    have step := mp (more _ law) (pr cu)
    apply assumeF
    intro e
    have ex := mp (more _ step) e
    exact exCarry (more _ cu) ex (pointFresh (fun h => ne (by simp [h])) fr)
      (fun p q => restrictRead.mpr ⟨p,q⟩)
  · intro i u v z ne fr
    apply assumeF
    intro bv
    obtain ⟨cv,ev⟩ := restrictRead.mp bv
    have law := mp (more _ (g.split i u v z ne fr)) (pr cv)
    apply assumeF
    intro cu
    have step := mp (more _ law) (pr cu)
    apply assumeF
    intro e
    have earlier := mp (mp (more _ step) e) (more _ (more _ ev))
    apply assumeF
    intro no
    have neq := deny (p:=point E (args i ts) u)
      (restrictRead.mpr ⟨more _ (more _ (more _ cu)),hyp (by simp)⟩) no
    have ex := mp (more _ earlier) neq
    apply exCarry (more _ (more _ cu)) ex (pointFresh (fun h => ne (by simp [h])) fr)
    intro p q
    exact (under T _).and_intro (mp ((under T _).and_left _ _) q)
      (restrictRead.mpr ⟨p,mp ((under T _).and_right _ _) q⟩)

/-- Only ask for progress at legal digits. A caller justifies the guard
by showing a full child history contains a legal immediate step. -/
theorem guardedProgress (g : Geometry T Γ C B L ts) (H : Nat)
    (legal : Relation (m+1))
    (guard : ∀ i v, D T Γ (.imp (point B (args i ts) v) (point legal ts i))) :
    D T Γ (.imp ((Relation.all (.imp legal (good H B L))).compile ts)
      ((good H C L).compile ts)) := by
  apply assumeF
  intro h
  apply mp (more _ (progress g H))
  apply allCompileIntroFresh (good H B L) ts []
  intro i _ _ _
  have step := allCompileElim (.imp legal (good H B L)) ts (.var i) h
  apply assumeF
  intro occ
  apply mp _ occ
  apply mp (more _ step)
  apply existsCompileElimFresh (member H B) (args i ts) _ occ []
  intro v _ _ _ _
  apply mp (more _ (more _ (more _ (guard i v))))
  exact (memberRead.mp (show D T _ (point (member H B) (args i ts) v)
    from hyp (by simp))).2

/-- No outgoing digit is needed when there is no strict comparison
between two members of the cone. This includes singleton terminal
prefixes, regardless of whether the prefix itself belongs to H. -/
theorem terminal (H : Nat)
    (stop : ∀ u v, D T Γ (.imp (point C ts v) (.imp (point C ts u) (.neg (edge L u v))))) :
    D T Γ ((good H C L).compile ts) := by
  apply assumeF
  intro occ
  apply existsCompileElimFresh (member H C) ts _ occ []
  intro v _ _ _ _
  apply existsCompileIntro (least H C L) ts (.var v)
  apply leastRead.mpr
  refine ⟨hyp (by simp),?_⟩
  intro Δ ext u pu
  apply mp _ (memberRead.mp pu).2
  apply mp (weaken (more _ (more _ (stop u v))) ext)
  exact (memberRead.mp (show D T Δ (point (member H C) ts v)
    from hyp (ext _ (by simp)))).2

/-! ## From the entire numerical domain to the published WO formula

The full domain includes the numerical pad. This step uses no linearity
or order assumptions. A counterexample to transfinite induction is
turned into a nonempty set H by arithmetic comprehension. -/
open Aperture.Bridge L2Logic.ACA0.PRWellFoundedness

def entire : Relation 1 := .imp (.check .zero) (.check .zero)

def fullGood (p : PR 2) : Form :=
  .all1 1 ((good 1 entire (.check p)).compile Fin.elim0)

private theorem allRead {i X : Nat} :
    D T Γ (point (member X entire) Fin.elim0 i) ↔ D T Γ (.mem (.var i) X) := by
  rw [memberRead]
  exact and_iff_left ((under T Γ).imp_id _)

private def complement : Form :=
  .all0 0 (.iff (.mem (.var 0) 1) (.neg (.mem (.var 0) 0)))

private theorem complementExists : D T Γ (.ex1 1 complement) :=
  lift (.ax (.arithComp 0 1 (.neg (.mem (.var 0) 0)) trivial (by simp [Form.freeSetVars])))

private theorem complementAt (h : D T Γ complement) (i : Nat) :
    D T Γ (.iff (.mem (.var i) 1) (.neg (.mem (.var i) 0))) := by
  simpa only [Form.iff,Form.and,Form.subst0,Term.subst,ite_true] using
    all0Elim h (.var i) (by simp [Form.iff,Form.and,SafeSubst0])

private theorem readEdge (p : PR 2) (u v : Nat) :
    edge (.check p) u v = rel p (.var u) (.var v) := by
  have ts : args u (fun _ : Fin 1 => Term.var v) = pairTerms (.var u) (.var v) := by
    funext i
    exact Fin.cases rfl (fun j => by rw [Subsingleton.elim j 0]; rfl) i
  unfold edge
  rw [ts]
  rfl

private theorem minimalInComplement {p : PR 2} {v : Nat}
    (h : D T Γ complement)
    (minimal : D T Γ (point (least 1 entire (.check p)) Fin.elim0 v)) :
    D T Γ (earlierF p 0 (.var v)) := by
  have minimality := (leastRead.mp minimal).2
  apply allCompileIntroFresh (.imp (.check p) (.mem 0 (.proj 0))) _ []
  intro u _ _ _
  apply assumeF
  intro lt
  apply (projectMemRead 0 0 (pairTerms (.var u) (.var v))).mpr
  apply mp ((under T _).dne _)
  apply refute
  intro Δ inc neg
  have opp := mp ((under T Δ).iff_mpr (complementAt (weaken (more _ h) inc) u)) neg
  have no := minimality Δ (fun f hf => inc f (extend _ f hf)) u (allRead.mpr opp)
  rw [readEdge] at no
  exact mp (mp ((under T Δ).ex_falso _ _) no) (weaken lt inc)

private theorem forceInduction {p : PR 2} (h : D T Γ complement)
    (minimum : D T Γ (fullGood p)) (pr : D T Γ (progF p 0)) : D T Γ (allMemF 0) := by
  apply allCompileIntroFresh (memRel 0) _ []
  intro i _ _ _
  apply (memRelRead 0 (.var i)).mpr
  apply mp ((under T Γ).dne _)
  apply refute
  intro Δ inc no
  have comp := weaken h inc
  have opp := mp ((under T Δ).iff_mpr (complementAt comp i)) no
  have occ := existsCompileIntro (member 1 entire) Fin.elim0 (.var i) (allRead.mpr opp)
  have ex := mp (all1Self (weaken minimum inc)) occ
  apply existsCompileElimFresh (least 1 entire (.check p)) Fin.elim0 _ ex []
  intro v _ _ _ _
  let Ξ := Δ ++ [point (least 1 entire (.check p)) Fin.elim0 v]
  have minV : D T Ξ (point (least 1 entire (.check p)) Fin.elim0 v) := hyp (by simp [Ξ])
  have hV := allRead.mp (leastRead.mp minV).1
  have out := mp ((under T Ξ).iff_mp (complementAt (more _ comp) v)) hV
  have within := progressElim (more _ (weaken pr inc)) (minimalInComplement (more _ comp) minV)
  exact mp (mp ((under T Ξ).ex_falso _ _) out) within

theorem fullGoodToWF (p : PR 2) : ACA0.Derives T (.imp (fullGood p) (wfF p)) := by
  change D T [] _
  apply assumeF
  intro h
  apply gen1
  · apply ex1Elim complementExists
    · apply assumeF
      intro pr
      exact forceInduction (hyp (by simp)) (more _ (more _ h)) pr
    · intro f hf
      obtain rfl : f = fullGood p := by simpa using hf
      simp [fullGood,Form.freeSetVars]
    · simp [Form.freeSetVars,progF,allMemF,compileSetNames]
      change ¬ 1 ∈ [0,0] ∧ ¬ 1 ∈ [0]
      decide
  · intro f hf
    obtain rfl : f = fullGood p := by simpa using hf
    simp [fullGood,Form.freeSetVars,compileSetNames]
    change ¬ 0 ∈ [1,1,1]
    decide

end L2Logic.Arithmetized.Cone
