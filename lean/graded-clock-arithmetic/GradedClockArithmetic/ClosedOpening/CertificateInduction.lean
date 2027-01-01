import GradedClocks.ClosedOpening.Admission
import GradedClockArithmetic.ClosedOpening.Layers
import L2Logic.RelationInduction
import L2Logic.RelationExistential

/-!
# Simultaneous size induction for the first opening table

Search terms · C-fold soundness | certificate table code | arithmetic
strong induction | universal one-set test | opening at a stored payload

The induction variable is the entire numerical proof table. The predicate
ranges over every admissible simple body, box and age. The remaining
premises are object proofs of local progress. Their induction hypothesis
is restricted by strict numerical inequality in the object language.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical.CertificateInduction
open Aperture.Bridge Aperture.Batch Aperture.Code
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)

abbrev Theory := Pi11CA0.Extra
variable {Γ : List L2.Form} {n d H : Nat} {a : Form}

def rows (d : Nat) : List Form := (Layers.bodies d 0).filter Form.plain

theorem inRows : a ∈ rows d ↔ Fold.bodyOK d a := by
  rw [rows,List.mem_filter,Layers.admitted]
  exact ⟨fun h => ⟨h.2,h.1.1,h.1.2.2⟩,
    fun h => ⟨⟨h.2.1,Nat.le_of_eq (Form.plainLevel h.1),h.2.2⟩,h.1⟩⟩

theorem inBank (h : Fold.bodyOK d a) : a ∈ Layers.bodies d 0 :=
  (List.mem_filter.mp (inRows.mpr h)).1

def layer (n d H : Nat) := Layers.bank n d 0 (Layers.start n d H)

/-- The matrix of the existential in the actual interpretation of a fold.
Its arguments are proof, box, age. -/
def checkPR (n d : Nat) (a : Form) : PR 3 :=
  two (Fold.certificatePR n d)
    (pair (.proj 2) (pair (constant (formEncode a)) (.proj 1))) (.proj 0)

def checker (n d : Nat) (a : Form) : Relation 3 := .check (checkPR n d a)

theorem checker_eq (n d : Nat) (a : Form) :
    (checker n d a).ex = Layers.certified n d a := rfl

/-- The ordinary opening in the first bank, including its actual index. -/
def assigned (d H : Nat) (a : Form) : Relation 2 :=
  .mem (H+2) (Layers.lookup (Layers.bodies d 0) a)

theorem assigned_eq (n d H : Nat) (a : Form) (U : Nat → Nat) :
    assigned d H a = Layers.value n d (Layers.level n d H 1) U (.closed a) := rfl

def arg (t : Term) : Fin 1 → Term := Fin.cases t Fin.elim0
def inputs (b r : Term) : Fin 2 → Term := Fin.cases b (arg r)

def proofAt (n d : Nat) (a : Form) (b r t : Term) : L2.Form :=
  (checker n d a).compile (Fin.cases t (inputs b r))

def rotate : Fin 3 → PR 3 :=
  Fin.cases (.proj 2) (Fin.cases (.proj 0) (fun _ => .proj 1))

def takePair : Fin 2 → PR 3 := Fin.cases (.proj 0) (fun _ => .proj 1)

/-- The two universal quantifiers in each conjunct prepend the box and
the age to the induction variable. -/
def claim (n d H : Nat) (a : Form) : Relation 3 :=
  .imp ((checker n d a).mapPRInputs rotate) ((assigned d H a).mapPRInputs takePair)

def predicate (n d H : Nat) : List Form → Relation 1
  | [] => .imp (.check (.proj 0)) (.check (.proj 0))
  | a::as => .and (.all (.all (claim n d H a))) (predicate n d H as)

def smaller (n d H x y : Nat) : L2.Form :=
  indPrefix x y ((predicate n d H (rows d)).compile (arg (.var x)))

/-- The context extension consists solely of the induction hypothesis
at strictly smaller proof-table codes and the arithmetized checker. -/
def Progress (n d H : Nat) (Γ : List L2.Form) : Prop :=
  ∀ a, Fold.bodyOK d a →
    ∀ x y r b : Nat, x ≠ y → r ∉ [x,y] → b ∉ [x,y,r] →
      (∀ p ∈ Γ, x ∉ p.freeNumVars) → (∀ p ∈ Γ, y ∉ p.freeNumVars) →
      (∀ p ∈ Γ, r ∉ p.freeNumVars) → (∀ p ∈ Γ, b ∉ p.freeNumVars) →
    D Theory (Γ ++ [smaller n d H x y] ++ [proofAt n d a (.var b) (.var r) (.var y)])
      ((assigned d H a).compile (inputs (.var b) (.var r)))

private theorem assemble {es : List Form} {t : Term}
    (allRows : ∀ e ∈ es, D Theory Γ ((Relation.all (.all (claim n d H e))).compile (arg t))) :
    D Theory Γ ((predicate n d H es).compile (arg t)) := by
  induction es with
  | nil =>
    rw [predicate,compile]
    exact introImp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  | cons e es ih =>
    rw [predicate,Relation.and,compile,compile,compile]
    exact (under Theory Γ).and_intro (allRows e (.head _))
      (ih fun a h => allRows a (.tail _ h))

private theorem selectRow {es : List Form} {e : Form} {t : Term}
    (he : e ∈ es) (p : D Theory Γ ((predicate n d H es).compile (arg t))) :
    D Theory Γ ((Relation.all (.all (claim n d H e))).compile (arg t)) := by
  induction es with
  | nil => exact False.elim (List.not_mem_nil he)
  | cons a es ih =>
    rw [predicate,Relation.and,compile,compile,compile] at p
    rcases List.mem_cons.mp he with rfl|ht
    · exact mp ((under Theory Γ).and_left _ _) p
    · exact ih ht (mp ((under Theory Γ).and_right _ _) p)

def triple (b r t : Term) : Fin 3 → Term := Fin.cases b (inputs r t)

private theorem rotated (b r t : Term) :
    D Theory Γ (((checker n d a).mapPRInputs rotate).compile (triple b r t)) ↔
    D Theory Γ (proofAt n d a b r t) := by
  apply mapPRRead
  intro i
  refine Fin.cases (eqRefl _) (fun j => ?_) i
  refine Fin.cases (eqRefl _) (fun k => ?_) j
  exact Fin.cases (eqRefl _) (fun l => Fin.elim0 l) k

private theorem atPair (b r t : Term) :
    D Theory Γ (((assigned d H a).mapPRInputs takePair).compile (triple b r t)) ↔
    D Theory Γ ((assigned d H a).compile (inputs b r)) := by
  apply mapPRRead
  intro i
  refine Fin.cases (eqRefl _) (fun j => ?_) i
  exact Fin.cases (eqRefl _) (fun k => Fin.elim0 k) j

private theorem last {p : L2.Form} : D Theory (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

theorem claimAt (b r t : Term) :
    D Theory Γ ((claim n d H a).compile (triple b r t)) ↔
    D Theory (Γ ++ [proofAt n d a b r t]) ((assigned d H a).compile (inputs b r)) := by
  rw [claim,compile]
  constructor
  · intro h
    apply (atPair b r t).mp
    exact mp (weaken h (fun _ e => List.mem_append_left _ e)) ((rotated b r t).mpr last)
  · intro h
    apply introImp
    apply (atPair b r t).mpr
    exact mp (weaken (introImp h) (fun _ e => List.mem_append_left _ e)) ((rotated b r t).mp last)

/-- Simultaneous strong induction in the original object theory. -/
theorem inductionDerives (step : Progress n d H Γ) :
    D Theory Γ ((Relation.all (predicate n d H (rows d))).compile Fin.elim0) := by
  apply compileStrongInduction _ Fin.elim0 []
  intro x y xy _ _ _ _ fx fy
  apply assemble
  intro a ha
  apply allCompileIntroFresh _ _ [x,y]
  intro r hr _ fr
  apply allCompileIntroFresh _ _ [x,y,r]
  intro b hb _ fb
  apply (claimAt _ _ _).mpr
  exact step a (inRows.mp ha) x y r b xy hr hb fx fy
    (fun p h => fr p (List.mem_append_left _ h))
    (fun p h => fb p (List.mem_append_left _ h))

theorem read {b r t : Term} (h : Fold.bodyOK d a)
    (p : D Theory Γ ((predicate n d H (rows d)).compile (arg t)))
    (ok : D Theory Γ (proofAt n d a b r t)) :
    D Theory Γ ((assigned d H a).compile (inputs b r)) := by
  have row := allCompileElim _ (arg t) r (selectRow (inRows.mpr h) p)
  have body := allCompileElim _ (inputs r t) b row
  exact mp (introImp ((claimAt b r t).mp body)) ok

/-- Use the actual smaller-proof hypothesis at an arbitrary capture-safe
term. A numerical strict inequality must be derived inside the theory. -/
private theorem earlierSafe {x y : Nat} {b r t : Term} (ne : x ≠ y)
    (h : Fold.bodyOK d a) (ih : D Theory Γ (smaller n d H x y))
    (lt : D Theory Γ (.lt t (.var y)))
    (safe : L2.SafeSubst0 x t ((predicate n d H (rows d)).compile (arg (.var x))))
    (ok : D Theory Γ (proofAt n d a b r t)) : D Theory Γ ((assigned d H a).compile (inputs b r)) := by
  let pred := predicate n d H (rows d)
  have old := all0Elim ih t (show L2.SafeSubst0 x t (.imp (.lt (.var x) (.var y))
      (pred.compile (arg (.var x)))) from ⟨trivial,safe⟩)
  have e : (fun i => (arg (.var x) i).subst x t) = arg t := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    simp [arg,Term.subst]
  have target : D Theory Γ ((pred.compile (arg (.var x))).subst0 x t) := by
    rw [L2.Form.subst0,L2.Form.subst0] at old
    simp [Term.subst,Ne.symm ne] at old
    exact mp old lt
  have use := (compileSubstDerives pred (arg (.var x)) x t safe).mp target
  rw [e] at use
  exact read h use ok

/-- The proof argument may be any term, even one whose variables occur
bound inside the compiled checker. Introduce a fresh name for its value
and transport the checker and strict bound by object equality. -/
theorem earlier {x y : Nat} {b r t : Term} (ne : x ≠ y)
    (h : Fold.bodyOK d a) (ih : D Theory Γ (smaller n d H x y))
    (lt : D Theory Γ (.lt t (.var y))) (ok : D Theory Γ (proofAt n d a b r t)) :
    D Theory Γ ((assigned d H a).compile (inputs b r)) := by
  let P := (predicate n d H (rows d)).compile (arg (.var x))
  apply withGraphValue (.proj 0) (arg t) _ (boundNums P)
  intro z hz eq
  let Δ := Γ ++ [graph (.proj 0) (arg t) (.var z)]
  have incl : ∀ p ∈ Γ, p ∈ Δ := fun _ hp => List.mem_append_left _ hp
  have e : D Theory Δ (.eq t (.var z)) := eq
  apply earlierSafe ne h (weaken ih incl)
    (mp (ltRwLeft (.var y) e) (weaken lt incl)) (safeVarOfNoBind x z P hz)
  apply graphEqArgs (checkPR n d a) (Fin.cases t (inputs b r))
    (Fin.cases (.var z) (inputs b r)) (.num 1) _ (weaken ok incl)
  intro i
  exact Fin.cases e (fun _ => eqRefl _) i

/-- The fold interpretation of Layers.value implies membership in the
first bank at the corresponding ordinary opening. Both arguments are
arbitrary terms of the object language. -/
theorem certified (step : Progress n d H Γ) (h : Fold.bodyOK d a) (b r : Term) :
    D Theory Γ (.imp ((Layers.certified n d a).compile (inputs b r))
      ((assigned d H a).compile (inputs b r))) := by
  have allTables := inductionDerives step
  apply introImp
  apply existsCompileElimFresh (checker n d a) (inputs b r) _ last []
  intro t _ _ _ _
  have p := allCompileElim _ Fin.elim0 (.var t) allTables
  exact read h (weaken p (fun _ e => List.mem_append_left _ (List.mem_append_left _ e)))
    (b:=b) (r:=r) (t:=.var t) last

def L (n d H : Nat) (a : Form) : L2.Form :=
  .all1 (H+1) ((Layers.test n d (Layers.start n d H) a).subst0 1 (.var 0))

def pairAt (b r : Term) : L2.Form :=
  graph (pair (.proj 0) (.proj 1)) (inputs b r) (.var 0)

theorem rowRead {b r : Term} (h : Fold.bodyOK d a)
    (setup : D Theory Γ (layer n d H).setup)
    (p : D Theory Γ (pairAt b r)) :
    D Theory Γ ((assigned d H a).compile (inputs b r)) ↔ D Theory Γ (L n d H a) := by
  let s := Layers.start n d H
  have e := Layers.row n s (inBank h) setup
  rw [assigned,Layers.lookup_address n d 0 s,
    memCompileValue _ _ _ _ (Layers.address_graph _ _ p)]
  exact ⟨mp ((under _ Γ).iff_mp e), mp ((under _ Γ).iff_mpr e)⟩

/-- Variable 0 names the pair of box and age. Its defining equation is
the graph of the actual primitive-recursive pairing program. -/
def law (n d H : Nat) (a : Form) (b r : Term) : L2.Form :=
  .imp ((Layers.certified n d a).compile (inputs b r)) (.imp (pairAt b r) (L n d H a))

theorem openingOfCertificate (step : Progress n d H Γ) (h : Fold.bodyOK d a)
    (setup : D Theory Γ (layer n d H).setup) (b r : Term) :
    D Theory Γ (law n d H a b r) := by
  apply introImp
  let Δ := Γ ++ [(Layers.certified n d a).compile (inputs b r)]
  have mem : D Theory Δ ((assigned d H a).compile (inputs b r)) :=
    mp (weaken (certified step h b r) (fun _ e => List.mem_append_left _ e)) last
  apply introImp
  exact (rowRead h (weaken setup (fun _ e =>
    List.mem_append_left _ (List.mem_append_left _ e))) (b:=b) (r:=r) last).mp
      (weaken mem (fun _ e => List.mem_append_left _ e))

private theorem freeSets (p : L2.Form) (x : Nat) (s : Term) :
    (p.subst0 x s).freeSetVars = p.freeSetVars := by
  induction p <;> simp_all [L2.Form.subst0,L2.Form.freeSetVars]
  split <;> simp_all [L2.Form.freeSetVars]

private theorem tableFresh (n H : Nat) (h : Fold.bodyOK d a) (b r : Term) :
    (layer n d H).J ∉ (law n d H a b r).freeSetVars := by
  let l := layer n d H
  let s := Layers.start n d H
  have hp : Layers.test n d s a ∈ l.ps :=
    List.mem_iff_getElem?.mpr ⟨_,Layers.row_index n s (inBank h)⟩
  have e : ((Layers.certified n d a).compile (inputs b r)).freeSetVars = [] := by
    rw [compileSetNames]
    rfl
  rw [law,L2.Form.freeSetVars,e,List.nil_append,L2.Form.freeSetVars,
    L,L2.Form.freeSetVars,freeSets]
  intro hv
  rcases List.mem_append.mp hv with pair | matrix
  · simp [pairAt,graph,ofPA_freeSetVars_nil] at pair
  · exact (l.scopedSets _ hp _ (List.mem_filter.mp matrix).1).elim l.ji l.ju

/-- Eliminate the first bank by its actual Π¹₁ comprehension instance.
The local step remains a metatheoretic proof obligation. -/
theorem eliminateTable (fresh : ∀ p ∈ Γ, H+2 ∉ p.freeSetVars)
    (step : Progress n d H (Γ ++ [(layer n d H).setup]))
    (h : Fold.bodyOK d a) (b r : Term) :
    D Theory Γ (law n d H a b r) := by
  apply ex1Elim (lift (layer n d H).derives) _ fresh (tableFresh n H h b r)
  exact openingOfCertificate step h last b r

/-- C implies L with the actual one-set opening test. All number and
set variables are bound in the resulting object derivation. -/
theorem certificateInduction (n d H : Nat)
    (step : Progress n d H [(layer n d H).setup]) (a : Form) (ok : Fold.bodyOK d a) :
    Pi11CA0.Derives (.all1 H (.all0 1 (.all0 2 (.all0 0
      (law n d H a (.var 1) (.var 2)))))) := by
  have proof := eliminateTable (Γ:=[]) (by simp) step ok (.var 1) (.var 2)
  exact gen1 (gen0 (gen0 (gen0 proof (by simp)) (by simp)) (by simp)) (by simp)

/-- Pairing is total even on nonstandard inputs. The existential output
is derived by object PR totality, with no graph premise. -/
theorem openingExists (step : Progress n d H [(layer n d H).setup])
    (ok : Fold.bodyOK d a) (b r : Term) (fresh : ∀ i, 0 ∉ (inputs b r i).vars) :
    D Theory [] (.imp ((Layers.certified n d a).compile (inputs b r))
      (.ex0 0 (.and (pairAt b r) (L n d H a)))) := by
  let P := (Layers.certified n d a).compile (inputs b r)
  let Q := L2.Form.and (pairAt b r) (L n d H a)
  have law := eliminateTable (Γ:=[]) (by simp) step ok b r
  have total : D Theory [] (.ex0 0 (pairAt b r)) :=
    compileTotal (pair (.proj 0) (.proj 1)) (inputs b r) 0 fresh
  have ctx : ∀ p ∈ [P], 0 ∉ p.freeNumVars := by
    intro p hp h
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨i,hi⟩ := compile_numScope _ _ _ h
    exact fresh i hi
  apply introImp
  apply ex0Elim (weaken total (by simp)) _ ctx
    (by simp [L2.Form.ex0,L2.Form.freeNumVars])
  apply ex0Intro (safeNumSelf 0 Q)
  rw [substNumSelf]
  let Δ := [P] ++ [pairAt b r]
  have cert : D Theory Δ P := hyp (List.mem_append_left _ (List.mem_singleton_self _))
  have u := mp (mp (weaken law (Δ:=Δ) (by simp)) cert) last
  exact (under Theory Δ).and_intro last u

theorem certificateTotal (n d H : Nat)
    (step : Progress n d H [(layer n d H).setup]) (a : Form) (ok : Fold.bodyOK d a) :
    Pi11CA0.Derives (.all1 H (.all0 1 (.all0 2
      (.imp ((Layers.certified n d a).compile (inputs (.var 1) (.var 2)))
        (.ex0 0 (.and (pairAt (.var 1) (.var 2)) (L n d H a))))))) := by
  have proof := openingExists step ok (.var 1) (.var 2) (by
    intro i
    refine Fin.cases (by decide) (fun j => ?_) i
    exact Fin.cases (by decide) (fun k => Fin.elim0 k) j)
  exact gen1 (gen0 (gen0 proof (by simp)) (by simp)) (by simp)

/-! ## Local progress in terms of an arbitrary payload -/

/-- The matrix of the first ordinary opening, before binding U. -/
def openBody (n d H : Nat) (a : Form) : Relation 1 :=
  let s := Layers.start n d H
  Logical.opening s.T (Layers.value n d s (fun _ => H+1) a)

private theorem predFresh (n d H : Nat) (as : List Form) :
    H+1 ∉ (predicate n d H as).setNames := by
  induction as with
  | nil => simp [predicate,setNames]
  | cons a as ih =>
    simp [predicate,Relation.and,claim,setNames,Logical.mapSets,checker,assigned,ih]

private theorem setupFresh (l : Pi11CA0.Tests.Layer) : l.U ∉ l.setup.freeSetVars := by
  simp [Pi11CA0.Tests.Layer.setup,Pi11CA0.Tests.definition,L2.Form.iff,L2.Form.and,
    L2.Form.freeSetVars,Ne.symm l.ju]

/-- For each local rule it suffices to prove the arithmetic opening
against the arbitrary set H+1. The induction hypothesis mentions only J₁.
Here q names the actual pair of the given box and age. -/
theorem stepByOpening {x y : Nat} {b r : Term} (ok : Fold.bodyOK d a)
    (run : ∀ q : Nat,
      D Theory [(layer n d H).setup,smaller n d H x y,proofAt n d a b r (.var y),
        graph (pair (.proj 0) (.proj 1)) (inputs b r) (.var q)]
        ((openBody n d H a).compile (fun _ => .var q))) :
    D Theory [(layer n d H).setup,smaller n d H x y,proofAt n d a b r (.var y)]
      ((assigned d H a).compile (inputs b r)) := by
  let l := layer n d H
  let s := Layers.start n d H
  let P := Layers.test n d s a
  let i := (Layers.bodies d 0).idxOf a
  let Δ := [l.setup,smaller n d H x y,proofAt n d a b r (.var y)]
  apply withGraphValue (pair (.proj 0) (.proj 1)) (inputs b r) _ (1 :: boundNums P)
  intro q hq hpair
  let Φ := Δ ++ [graph (pair (.proj 0) (.proj 1)) (inputs b r) (.var q)]
  have sc : L2.SafeSubst0 1 (.var q) P :=
    safeVarOfNoBind _ _ _ (fun h => hq (.tail _ h))
  have setup : D Theory Φ l.setup := hyp (List.mem_append_left _ (.head _))
  have iff := l.row setup (Layers.row_index n s (inBank ok)) (y:=q)
    (show 1 ≠ q from fun e => hq (by rw [e]; exact .head _)) sc
  rw [assigned,Layers.lookup_address n d 0 s,
    memCompileValue _ _ _ _ (Layers.address_graph _ _ hpair)]
  apply mp ((under Theory Φ).iff_mpr iff)
  change D Theory Φ (.all1 (H+1) (P.subst0 1 (.var q)))
  apply gen1
  · apply (compileSubstDerives (openBody n d H a) (fun _ => .var 1) 1 (.var q) sc).mpr
    exact run q
  · have hf : H+1 ∉ l.setup.freeSetVars := setupFresh l
    simp [Φ,Δ,hf,smaller,indPrefix,L2.Form.freeSetVars,compileSetNames,predFresh,
      proofAt,checker,setNames,graph,ofPA_freeSetVars_nil]

open PALogic.PRRepresentation PALogic.Spec.PA

def statement (n d H : Nat) (a : Form) : L2.Form :=
  .all1 H (.all0 1 (.all0 2
      (.imp ((Layers.certified n d a).compile (inputs (.var 1) (.var 2)))
        (.ex0 0 (.and (pairAt (.var 1) (.var 2)) (L n d H a))))))

theorem statement_derives (n d H : Nat)
    (step : Progress n d H [(layer n d H).setup]) (a : Form) (ok : Fold.bodyOK d a) :
    Pi11CA0.Derives (statement n d H a) := certificateTotal n d H step a ok

private theorem input_scope (x : Nat) (h : ∃ i, x ∈ (inputs (.var 1) (.var 2) i).vars) :
    x = 1 ∨ x = 2 := by
  obtain ⟨i,e⟩ := h
  revert e
  refine Fin.cases ?_ (fun j => ?_) i
  · exact fun h => .inl (List.mem_singleton.mp h)
  · refine Fin.cases ?_ (fun u => Fin.elim0 u) j
    exact fun h => .inr (List.mem_singleton.mp h)

private theorem set_subst (p : L2.Form) (x : Nat) (s : Term) :
    (p.subst0 x s).freeSetVars = p.freeSetVars := by
  induction p <;> simp_all [L2.Form.subst0,L2.Form.freeSetVars]
  split <;> simp_all [L2.Form.freeSetVars]

theorem statement_closed (n d H : Nat) (a : Form) (ok : Fold.bodyOK d a) :
    (statement n d H a).freeNumVars = [] ∧ (statement n d H a).freeSetVars = [] := by
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    simp only [statement,L2.Form.freeNumVars,L2.Form.ex0,L2.Form.and,List.mem_filter,
      List.mem_append,bne_iff_ne] at h
    obtain ⟨⟨h,n2⟩,n1⟩ := h
    rcases h with e | ⟨e,n0⟩
    · exact (input_scope x (compile_numScope _ _ x e)).elim n1 n2
    rcases e with pair | body
    · rw [pairAt,graph,ofPA_freeNumVars] at pair
      rcases compile_scope _ _ _ x pair with e | e
      · exact n0 (List.mem_singleton.mp e)
      · exact (input_scope x e).elim n1 n2
    · rw [L,L2.Form.freeNumVars] at body
      rcases formSubstFree body with ⟨e,ne⟩ | e
      · obtain ⟨i,hi⟩ := compile_numScope _ _ _ e
        exact ne (List.mem_singleton.mp hi)
      exact n0 (List.mem_singleton.mp e)
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro X h
    have ce : ((Layers.certified n d a).compile (inputs (.var 1) (.var 2))).freeSetVars = [] := by
      rw [compileSetNames]
      rfl
    simp only [statement,L2.Form.freeSetVars,ce,L2.Form.ex0,L2.Form.and,pairAt,graph,
      ofPA_freeSetVars_nil,L,set_subst,List.nil_append,List.mem_filter,bne_iff_ne] at h
    let l := layer n d H
    have hrow : Layers.test n d (Layers.start n d H) a ∈ l.ps :=
      List.mem_iff_getElem?.mpr ⟨_,Layers.row_index n _ (inBank ok)⟩
    exact (l.scopedSets _ hrow X h.1.1).elim h.2 h.1.2

end Aperture.Graded.Port.Numerical.CertificateInduction
