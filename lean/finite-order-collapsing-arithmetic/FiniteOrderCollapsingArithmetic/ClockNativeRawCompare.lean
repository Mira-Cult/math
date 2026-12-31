import FiniteOrderCollapsingArithmetic.ClockNativeCoding
import PRALogic.ModelAutomation.PackedCourse

/-! Raw numerical comparator. Codes are those of ClockNativeCoding.
0, 1, 2 are respectively equal, less, greater. The table at pair
code k stores only results at smaller pair codes. There is no proof
predicate or oracle in this computation.
-/
namespace FiniteTrace.ClockNative.Raw
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding
open FiniteTrace.PRCourse
attribute [local instance] Classical.propDecidable

def f1 {k : Nat} (a : PR k) := one first a
def f2 {k : Nat} (a : PR k) := one second a
def tag {k : Nat} (t : PR k) := f1 (one pred t)
def payload {k : Nat} (t : PR k) := f2 (one pred t)
def numCmp {k : Nat} (a b : PR k) : PR k :=
  ltIf a b (constant 1) (eqIf a b .zero (constant 2))

def firstNonzero (f : PR 2) : PR 2 :=
  .recN .zero (chooseZero (.proj 0) (two f (.proj 1) (.proj 2)) (.proj 0))

/-- Previous table query: env=(current pair code, previous table).
The smaller-code check makes malformed inputs total too. -/
def lookup : PR 2 :=
  let q : PR 2 := .proj 0
  let e : PR 2 := .proj 1
  ltIf q (f1 e) (slotPR (sub (one pred (f1 e)) q) (f2 e)) .zero

def query {k : Nat} (x y env : PR k) := two lookup (pair x y) env

/-- Cross-support test: look for the first support member which is
not strictly below the compared root. -/
def crossEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let root := f1 p
  let supp := f1 (f2 p)
  let env := f2 (f2 p)
  eqIf (query root (slotPR i supp) env) (constant 2) .zero (constant 1)

def crossTest {k : Nat} (root supp env : PR k) : PR k :=
  two (firstNonzero crossEntry) (widthPR supp) (pair root (pair supp env))

/-- Compare the expanded incidence entries by the same raw table.
A missing index uses numerical comparison, as in StagedBH.incidenceCmp;
the legality check excludes such missing indices in actual terms. -/
def incEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let u := f1 p
  let v := f1 (f2 p)
  let xs := f1 (f2 (f2 p))
  let ys := f1 (f2 (f2 (f2 p)))
  let env := f2 (f2 (f2 (f2 p)))
  let a := slotPR i u
  let b := slotPR i v
  ltIf a (widthPR xs)
    (ltIf b (widthPR ys) (query (slotPR a xs) (slotPR b ys) env) (numCmp a b))
    (numCmp a b)

def incidenceCmp {k : Nat} (u v xs ys env : PR k) : PR k :=
  eqIf (widthPR u) (widthPR v)
    (two (firstNonzero incEntry) (widthPR u) (pair u (pair v (pair xs (pair ys env)))))
    (numCmp (widthPR u) (widthPR v))

/-- First unequal incidence list of the word, with extension-first
ordering if the right word is exhausted. -/
def historyEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let u := f1 p
  let v := f1 (f2 p)
  let xs := f1 (f2 (f2 p))
  let ys := f1 (f2 (f2 (f2 p)))
  let env := f2 (f2 (f2 (f2 p)))
  ltIf i (widthPR v)
    (incidenceCmp (slotPR i u) (slotPR i v) xs ys env)
    (constant 1)

def historyCmp {k : Nat} (u v xs ys env : PR k) : PR k :=
  let ans := two (firstNonzero historyEntry) (widthPR u) (pair u (pair v (pair xs (pair ys env))))
  chooseZero ans (ltIf (widthPR u) (widthPR v) (constant 2) .zero) ans

/-- Endpoint labels store their (grade,width) pair directly.
History labels store ((grade,width), incidence word). -/
def gd {k : Nat} (l : PR k) : PR k :=
  chooseZero (tag l) (f1 (payload l)) (payload l)

def traceCmp {k : Nat} (l m xs ys env : PR k) : PR k :=
  let g := f1 (gd l)
  let d := f2 (gd l)
  let h := f1 (gd m)
  let e := f2 (gd m)
  eqIf (add g d) (add h e)
    (eqIf g h
      (chooseZero (tag l)
        (chooseZero (tag m)
          (historyCmp (f2 (payload l)) (f2 (payload m)) xs ys env) (constant 1))
        (chooseZero (tag m) (constant 2) .zero))
      (numCmp g h))
    (numCmp (add g d) (add h e))

def compareStep : PR 2 :=
  let q : PR 2 := .proj 0
  let env := pair q (.proj 1)
  let x := f1 q
  let y := f2 q
  let xs := supportPR x
  let ys := supportPR y
  chooseZero (tag x)
    (chooseZero (tag y) (numCmp (payload x) (payload y)) (constant 1))
    (chooseZero (tag y) (constant 2)
      (chooseZero (crossTest x ys env)
        (chooseZero (crossTest y xs env)
          (traceCmp (labelPR x) (labelPR y) xs ys env) (constant 2))
        (constant 1)))

def compareCode : PR 2 := one (course compareStep) (pair (.proj 0) (.proj 1))

/-! Table evaluation in every PRA model. -/
variable {M : Type} [Ops M] [Model M]

noncomputable def numCmpM (x y : M) : M := if x<ₚ y then O else if x=y then Z else lit 2

theorem numCmp_eval {k : Nat} (a b : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (numCmp a b) v = numCmpM (Aperture.PRA.eval a v) (Aperture.PRA.eval b v) := by
  unfold numCmp numCmpM
  rw [Exec.lessE,Exec.eqvE]
  simp only [pra_eval]
  by_cases h : Aperture.PRA.eval a v <ₚ Aperture.PRA.eval b v
  · rw [Exec.small h,ite_eq_left h]
    rfl
  · have he : Aperture.PRA.eval b v ≤ₚ Aperture.PRA.eval a v := by
      rcases leOrLt (Aperture.PRA.eval b v) (Aperture.PRA.eval a v) with e|e
      · exact e
      · exact False.elim (h e)
    rw [Exec.large he,ite_eq_right h]
    by_cases e : Aperture.PRA.eval a v = Aperture.PRA.eval b v
    · rw [Exec.eqvHit _ _ e,ite_eq_left e]
    · rw [Exec.eqvMiss _ _ e,ite_eq_right e]

theorem firstNonzero_zero (f : PR 2) (x : M) :
    at2 (firstNonzero f) Z x = Z := by
  unfold at2 firstNonzero
  rw [Equations.recZ,Equations.zero]

theorem firstNonzero_succ (f : PR 2) (n x : M) :
    at2 (firstNonzero f) (S n) x =
      cond (at2 (firstNonzero f) n x) (at2 f n x) (at2 (firstNonzero f) n x) := by
  unfold at2 firstNonzero
  rw [Equations.recS,chooseE,twoE,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem firstNonzero_bad (f : PR 2) (n x : M)
    (h : at2 (firstNonzero f) n x ≠ Z) :
    at2 (firstNonzero f) (n ⊕ₚ Z) x ≠ Z := by rw [addZ]; exact h

theorem firstNonzero_persist {f : PR 2} {i n x : M}
    (h : at2 (firstNonzero f) i x ≠ Z) (hi : i ≤ₚ n) :
    at2 (firstNonzero f) n x = at2 (firstNonzero f) i x := by
  have e : ∀ j, at2 (firstNonzero f) (i⊕ₚ j) x = at2 (firstNonzero f) i x := by
    refine Model.induction _ (by pra_matrix) ?_ ?_
    · rw [addZ]
    · intro j ih
      rw [addS,firstNonzero_succ,ih,condNZ h]
  have q := e (n⊖ₚ i)
  rw [invSub _ _ hi] at q
  exact q

theorem firstNonzero_all {f : PR 2} (n x : M)
    (h : ∀ i, i<ₚ n → at2 f i x = Z) :
    at2 (firstNonzero f) n x = Z := by
  have e : ∀ j, j≤ₚ n → at2 (firstNonzero f) j x = Z := by
    refine Model.induction _ (by pra_matrix) ?_ ?_
    · intro _; exact firstNonzero_zero _ _
    · intro j ih hj
      rw [firstNonzero_succ,ih (leTrans (leStep _) hj),condZ,h j hj]
  exact e n (leR _)

theorem firstNonzero_at {f : PR 2} (n i x : M) (hi : i<ₚ n)
    (earlier : ∀ j, j<ₚ i → at2 f j x = Z) (h : at2 f i x ≠ Z) :
    at2 (firstNonzero f) n x = at2 f i x := by
  have e : at2 (firstNonzero f) (S i) x = at2 f i x := by
    rw [firstNonzero_succ,firstNonzero_all i x earlier,condZ]
  exact (firstNonzero_persist (e.symm ▸ h) hi).trans e


theorem firstNonzero_some {f : PR 2} (n i x : M) (hi : i<ₚ n)
    (h : at2 f i x ≠ Z) : at2 (firstNonzero f) n x ≠ Z := by
  intro e
  have h₁ : at2 (firstNonzero f) i x = Z := by
    by_cases z : at2 (firstNonzero f) i x=Z
    · exact z
    · exact (firstNonzero_persist z (leTrans (leStep _) hi)).symm.trans e
  have h₂ : at2 (firstNonzero f) (S i) x ≠ Z := by
    rw [firstNonzero_succ,h₁,condZ]
    exact h
  exact h₂ ((firstNonzero_persist h₂ hi).symm.trans e)

theorem compareCode_at (x y : M) :
    at2 compareCode x y = courseM compareStep (pairN x y) := by
  unfold at2 compareCode
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

abbrev constantM (i : M) : M := S (pairN Z i)
abbrev collapseM (l s : M) : M := S (pairN O (pairN l s))

theorem compare_constants (i j : M) :
    at2 compareCode (constantM i) (constantM j) = numCmpM i j := by
  rw [compareCode_at,courseEqM]
  unfold at2 compareStep tag payload f1 f2
  simp only [pra_eval,push,Fin.cases_zero,predS,fstPair,sndPair]
  rw [numCmp_eval]
  simp only [pra_eval,push,Fin.cases_zero,predS,fstPair,sndPair]

theorem compare_constant_collapse (i l s : M) :
    at2 compareCode (constantM i) (collapseM l s) = O := by
  rw [compareCode_at,courseEqM]
  unfold at2 compareStep tag payload f1 f2
  simp only [pra_eval,push,Fin.cases_zero,predS,fstPair,sndPair,O,lit]

theorem compare_collapse_constant (l s i : M) :
    at2 compareCode (collapseM l s) (constantM i) = lit 2 := by
  rw [compareCode_at,courseEqM]
  unfold at2 compareStep tag payload f1 f2
  simp only [pra_eval,push,Fin.cases_zero,predS,fstPair,sndPair,O,lit]


def crossM (root supp env : M) :=
  at2 (firstNonzero crossEntry) (Rows.width supp) (pairN root (pairN supp env))

theorem cross_eval {k : Nat} (a b c : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (crossTest a b c) v =
      crossM (Aperture.PRA.eval a v) (Aperture.PRA.eval b v) (Aperture.PRA.eval c v) := by
  unfold crossTest crossM widthPR Rows.width
  rw [twoE,oneE,pairE,pairE]

def histM (u v xs ys env : M) :=
  let ans := at2 (firstNonzero historyEntry) (Rows.width u)
    (pairN u (pairN v (pairN xs (pairN ys env))))
  cond ans (less (Rows.width u) (Rows.width v) (lit 2) Z) ans

theorem history_eval {k : Nat} (u v xs ys env : PR k) (a : Fin k → M) :
    Aperture.PRA.eval (historyCmp u v xs ys env) a =
      histM (Aperture.PRA.eval u a) (Aperture.PRA.eval v a)
        (Aperture.PRA.eval xs a) (Aperture.PRA.eval ys a) (Aperture.PRA.eval env a) := by
  unfold historyCmp histM widthPR Rows.width
  rw [chooseE,Exec.lessE]
  simp only [twoE,oneE,pairE,pra_eval]

def labelTagM (l : M) := F (P l)
def labelDataM (l : M) := G (P l)
def gdM (l : M) := cond (labelTagM l) (F (labelDataM l)) (labelDataM l)

noncomputable def traceM (l m xs ys env : M) :=
  let g := F (gdM l)
  let d := G (gdM l)
  let h := F (gdM m)
  let e := G (gdM m)
  eqv (g⊕ₚ d) (h⊕ₚ e)
    (eqv g h
      (cond (labelTagM l)
        (cond (labelTagM m) (histM (G (labelDataM l)) (G (labelDataM m)) xs ys env) O)
        (cond (labelTagM m) (lit 2) Z))
      (numCmpM g h))
    (numCmpM (g⊕ₚ d) (h⊕ₚ e))

theorem trace_eval {k : Nat} (l m xs ys env : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (traceCmp l m xs ys env) v =
      traceM (Aperture.PRA.eval l v) (Aperture.PRA.eval m v)
        (Aperture.PRA.eval xs v) (Aperture.PRA.eval ys v) (Aperture.PRA.eval env v) := by
  unfold traceCmp traceM gd gdM tag payload labelTagM labelDataM f1 f2
  simp only [Exec.eqvE,history_eval,numCmp_eval,pra_eval]
  rfl


theorem compareStep_collapses (l m xs ys tab : M) :
    at2 compareStep (pairN (collapseM l xs) (collapseM m ys)) tab =
      let env := pairN (pairN (collapseM l xs) (collapseM m ys)) tab
      cond (crossM (collapseM l xs) ys env)
        (cond (crossM (collapseM m ys) xs env)
          (traceM l m xs ys env) (lit 2))
        O := by
  unfold at2 compareStep tag payload f1 f2 supportPR labelPR
  simp only [cross_eval,trace_eval,pra_eval,push,Fin.cases_zero,
    predS,fstPair,sndPair,O,lit]
  rfl

theorem compare_collapses (l m xs ys : M) :
    at2 compareCode (collapseM l xs) (collapseM m ys) =
      let q := pairN (collapseM l xs) (collapseM m ys)
      let env := pairN q (tableM compareStep q)
      cond (crossM (collapseM l xs) ys env)
        (cond (crossM (collapseM m ys) xs env)
          (traceM l m xs ys env) (lit 2))
        O := by
  rw [compareCode_at,courseEqM,compareStep_collapses]


theorem pair_sum_lt {a b x y : M} (h : a⊕ₚ b <ₚ x⊕ₚ y) :
    pairN a b <ₚ pairN x y := by
  unfold pairN
  have h₁ : S (tri (a⊕ₚ b) ⊕ₚ b) ≤ₚ tri (S (a⊕ₚ b)) := by
    rw [triS]
    exact leSucc (leAddLeft _ (leParts' _ _))
  exact leTrans h₁ (leTrans (triMono h) (leParts _ _))

theorem slot_lt_word {i w : M} (hi : i<ₚ Rows.width w) : Rows.slot i w<ₚ w := by
  have drop_le : ∀ j, Rows.drop j w ≤ₚ w := by
    refine Model.induction _ (by unfold Rows.drop; pra_matrix) ?_ ?_
    · rw [dropZ]; exact leR _
    · intro j ih
      rw [dropS]
      by_cases h : Rows.drop j w = Z
      · rw [h,tail,predZ,sndZ]; exact leZ _
      · exact leTrans (leTrans (leStep _) (shortTail h)) ih
  have hz : Rows.drop i w ≠ Z := bounds.mp hi
  rcases Specialize.split (Rows.drop i w) with e|⟨a,b,e⟩
  · exact False.elim (hz e)
  · have hm : Rows.slot i w = a := by
      change head (Rows.drop i w)=a
      rw [e,headCons]
    rw [hm]
    exact leTrans (show S a ≤ₚ Rows.drop i w by
      rw [e]; exact Aperture.PRA.Packed.consHeadGrows a b) (drop_le i)

theorem support_child_lt (l s i : M) (h : i<ₚ Rows.width s) :
    Rows.slot i s <ₚ collapseM l s :=
  leTrans (slot_lt_word h) (leTrans (sndSmall l s)
    (leTrans (sndSmall O (pairN l s)) (leStep _)))

theorem slot_eval {k : Nat} (i w : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (slotPR i w) v =
      Rows.slot (Aperture.PRA.eval i v) (Aperture.PRA.eval w v) := by
  unfold slotPR
  rw [headE,twoE,iterE]
  rfl

theorem width_eval {k : Nat} (w : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (widthPR w) v = Rows.width (Aperture.PRA.eval w v) := by
  unfold widthPR Rows.width
  rw [oneE]

theorem lookup_eval (q n t : M) :
    at2 lookup q (pairN n t) =
      if q<ₚ n then Rows.slot (P n ⊖ₚ q) t else Z := by
  unfold at2 lookup f1 f2
  rw [Exec.lessE]
  simp only [slot_eval,pra_eval,push,show (1:Fin 2) = Fin.succ 0 from rfl,
    Fin.cases_succ,Fin.cases_zero,fstPair,sndPair]
  by_cases h : q<ₚ n
  · rw [Exec.small h,ite_eq_left h]
  · have ht : n≤ₚ q := by
      rcases leOrLt n q with a|a
      · exact a
      · exact False.elim (h a)
    rw [Exec.large ht,ite_eq_right h]

/-- Every smaller table lookup computes the same raw comparator, in
arbitrary models. No recursive comparison is supplied as a parameter. -/
theorem lookup_correct_for (f : PR 2) (q n : M) (h : q<ₚ n) :
    at2 lookup q (pairN n (tableM f n)) = courseM f q := by
  rw [lookup_eval,ite_eq_left h]
  have hn : n≠Z := fun e => noSuccZ _ (e ▸ h)
  have e : P n⊖ₚ q = n⊖ₚ S q := by
    rw [← pos hn,subSS,predS]
  rw [e]
  change Aperture.PRA.Packed.Rows.slot (n⊖ₚ S q) (tableM f n) = _
  rw [tableSlotM f n _ (reflectLt h),reflectTwice h]

theorem lookup_correct (q n : M) (h : q<ₚ n) :
    at2 lookup q (pairN n (tableM compareStep n)) = courseM compareStep q :=
  lookup_correct_for compareStep q n h

theorem crossEntry_eval (i root supp env : M) :
    at2 crossEntry i (pairN root (pairN supp env)) =
      if at2 lookup (pairN root (Rows.slot i supp)) env = lit 2 then Z else O := by
  unfold at2 crossEntry query f1 f2
  rw [Exec.eqvE]
  simp only [slot_eval,pra_eval,push,show (1:Fin 2) = Fin.succ 0 from rfl,
    Fin.cases_succ,Fin.cases_zero,fstPair,sndPair,lit,O]
  change eqv (at2 lookup (pairN root (Rows.slot i supp)) env) (lit 2) Z O =
    if at2 lookup (pairN root (Rows.slot i supp)) env = lit 2 then Z else O
  by_cases h : at2 lookup (pairN root (Rows.slot i supp)) env = lit 2
  · rw [Exec.eqvHit _ _ h,ite_eq_left h]
  · rw [Exec.eqvMiss _ _ h,ite_eq_right h]

theorem cross_canonical_left (l m a b : M) :
    let xs := at1 constantSupport a
    let ys := at1 constantSupport b
    let q := pairN (collapseM l xs) (collapseM m ys)
    let env := pairN q (tableM compareStep q)
    crossM (collapseM l xs) ys env = Z := by
  intro xs ys q env
  unfold crossM
  apply firstNonzero_all
  intro i hi
  rw [crossEntry_eval]
  have hc : Rows.slot i ys <ₚ collapseM m ys := support_child_lt m ys i hi
  have hq : pairN (collapseM l xs) (Rows.slot i ys) <ₚ q := by
    apply pair_sum_lt
    have e := leAddLeft (collapseM l xs) hc
    rw [addS] at e
    exact e
  have eq : at2 lookup (pairN (collapseM l xs) (Rows.slot i ys)) env = lit 2 := by
    change at2 lookup _ (pairN q (tableM compareStep q)) = _
    rw [lookup_correct _ _ hq,← compareCode_at]
    have hi' : i<ₚ b := by simpa only [ys,support_width] using hi
    rw [show Rows.slot i ys = constantM i from support_slot hi',compare_collapse_constant]
  rw [ite_eq_left eq]

theorem cross_canonical_right (l m a b : M) :
    let xs := at1 constantSupport a
    let ys := at1 constantSupport b
    let q := pairN (collapseM l xs) (collapseM m ys)
    let env := pairN q (tableM compareStep q)
    crossM (collapseM m ys) xs env = Z := by
  intro xs ys q env
  unfold crossM
  apply firstNonzero_all
  intro i hi
  rw [crossEntry_eval]
  have hc : Rows.slot i xs <ₚ collapseM l xs := support_child_lt l xs i hi
  have hq : pairN (collapseM m ys) (Rows.slot i xs) <ₚ q := by
    apply pair_sum_lt
    rw [addComm (collapseM l xs) (collapseM m ys)]
    have e := leAddLeft (collapseM m ys) hc
    rw [addS] at e
    exact e
  have eq : at2 lookup (pairN (collapseM m ys) (Rows.slot i xs)) env = lit 2 := by
    change at2 lookup _ (pairN q (tableM compareStep q)) = _
    rw [lookup_correct _ _ hq,← compareCode_at]
    have hi' : i<ₚ a := by simpa only [xs,support_width] using hi
    rw [show Rows.slot i xs = constantM i from support_slot hi',compare_collapse_constant]
  rw [ite_eq_left eq]


noncomputable def incM (u v xs ys env : M) :=
  eqv (Rows.width u) (Rows.width v)
    (at2 (firstNonzero incEntry) (Rows.width u) (pairN u (pairN v (pairN xs (pairN ys env)))))
    (numCmpM (Rows.width u) (Rows.width v))

theorem inc_eval {k : Nat} (u v xs ys env : PR k) (z : Fin k → M) :
    Aperture.PRA.eval (incidenceCmp u v xs ys env) z =
      incM (Aperture.PRA.eval u z) (Aperture.PRA.eval v z) (Aperture.PRA.eval xs z)
        (Aperture.PRA.eval ys z) (Aperture.PRA.eval env z) := by
  unfold incidenceCmp incM
  simp only [Exec.eqvE,numCmp_eval,width_eval,twoE,pairE]

theorem incEntry_eval (i u v xs ys env : M) :
    at2 incEntry i (pairN u (pairN v (pairN xs (pairN ys env)))) =
      let a := Rows.slot i u
      let b := Rows.slot i v
      less a (Rows.width xs) (less b (Rows.width ys)
        (at2 lookup (pairN (Rows.slot a xs) (Rows.slot b ys)) env) (numCmpM a b))
        (numCmpM a b) := by
  unfold at2 incEntry f1 f2 query
  simp only [Exec.lessE,numCmp_eval,slot_eval,width_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair]
  rfl

theorem historyEntry_eval (i u v xs ys env : M) :
    at2 historyEntry i (pairN u (pairN v (pairN xs (pairN ys env)))) =
      less i (Rows.width v) (incM (Rows.slot i u) (Rows.slot i v) xs ys env) O := by
  unfold at2 historyEntry f1 f2
  simp only [Exec.lessE,inc_eval,slot_eval,width_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair,lit,O]

theorem trace_same_history (g d u v xs ys env : M) :
    traceM (S (pairN Z (pairN (pairN g d) u))) (S (pairN Z (pairN (pairN g d) v)))
      xs ys env = histM u v xs ys env := by
  unfold traceM gdM labelTagM labelDataM
  simp only [predS,fstPair,sndPair,condZ,Exec.eqvHit]

theorem pair_both_lt {a b x y : M} (ha : a<ₚ x) (hb : b<ₚ y) :
    pairN a b<ₚ pairN x y := by
  apply pair_sum_lt
  have h := leAddRight ha b
  rw [addSucc] at h
  exact leTrans h (leAddLeft _ (leTrans (leStep _) hb))

/-- Every matching canonical incidence list is compared by actual
recursive raw constant comparisons, not by a source-history alias. -/
theorem incidence_same_range (l m a b n : M) (ha : n≤ₚ a) (hb : n≤ₚ b) :
    let xs := at1 constantSupport a
    let ys := at1 constantSupport b
    let q := pairN (collapseM l xs) (collapseM m ys)
    let env := pairN q (tableM compareStep q)
    incM (at1 rangeCode n) (at1 rangeCode n) xs ys env = Z := by
  intro xs ys q env
  unfold incM
  rw [Exec.eqvHit _ _ rfl]
  apply firstNonzero_all
  intro i hi
  have hn : i<ₚ n := by simpa only [range_width] using hi
  have hia := leTrans hn ha
  have hib := leTrans hn hb
  rw [incEntry_eval,range_slot hn]
  have hxs : i<ₚ Rows.width xs := by
    rw [show Rows.width xs = a from support_width a]
    exact hia
  have hys : i<ₚ Rows.width ys := by
    rw [show Rows.width ys = b from support_width b]
    exact hib
  rw [Exec.small hxs,Exec.small hys]
  have hq : pairN (Rows.slot i xs) (Rows.slot i ys) <ₚ q :=
    pair_both_lt (support_child_lt l xs i hxs) (support_child_lt m ys i hys)
  change at2 lookup _ (pairN q (tableM compareStep q)) = Z
  rw [lookup_correct _ _ hq,← compareCode_at,
    show Rows.slot i xs = constantM i from support_slot hia,
    show Rows.slot i ys = constantM i from support_slot hib,compare_constants]
  unfold numCmpM
  rw [ite_eq_right (notLT i),ite_eq_left rfl]

theorem history_extension_cmp (l m a b u v : M)
    (long : Rows.width v<ₚ Rows.width u)
    (prefix_eq : ∀ i, i<ₚ Rows.width v → ∃ k,
      Rows.slot i u = at1 rangeCode k ∧ Rows.slot i v = at1 rangeCode k ∧ k≤ₚ a ∧ k≤ₚ b) :
    let xs := at1 constantSupport a
    let ys := at1 constantSupport b
    let q := pairN (collapseM l xs) (collapseM m ys)
    let env := pairN q (tableM compareStep q)
    histM u v xs ys env = O := by
  intro xs ys q env
  let p := pairN u (pairN v (pairN xs (pairN ys env)))
  have hfirst : at2 (firstNonzero historyEntry) (Rows.width u) p = O := by
    have he : at2 historyEntry (Rows.width v) p = O := by
      rw [show p = pairN u (pairN v (pairN xs (pairN ys env))) from rfl,historyEntry_eval,Exec.large (leR _)]
    rw [← he]
    apply firstNonzero_at (Rows.width u) (Rows.width v) p long
    · intro i hi
      rw [show p = pairN u (pairN v (pairN xs (pairN ys env))) from rfl,historyEntry_eval,Exec.small hi]
      obtain ⟨k,hu,hv,ha,hb⟩ := prefix_eq i hi
      rw [hu,hv]
      exact incidence_same_range l m a b k ha hb
    · rw [he]
      exact Equations.nz _
  unfold histM
  rw [hfirst]
  dsimp only
  change cond (S Z) (less (Rows.width u) (Rows.width v) (lit 2) Z) (S Z) = S Z
  rw [condS]

/-- Strict comparison on the literal raw term codes for two actual
fixed-grade fixed-width histories with the second a proper prefix of
the first. The comparison still executes the full raw table. -/
theorem raw_marker_extension (g d w v : M)
    (long : Rows.width w<ₚ Rows.width v)
    (common : ∀ i, i<ₚ Rows.width w → Rows.slot i v = Rows.slot i w) :
    at2 compareCode (at1 markerCode (seat g d v)) (at1 markerCode (seat g d w)) = O := by
  rw [marker_at,marker_at]
  change at2 compareCode
    (collapseM (S (pairN Z (pairN (pairN g d) (at1 decorate v)))) (at1 constantSupport (at1 maxCode v)))
    (collapseM (S (pairN Z (pairN (pairN g d) (at1 decorate w)))) (at1 constantSupport (at1 maxCode w))) = O
  rw [compare_collapses]
  dsimp only
  rw [cross_canonical_left,cross_canonical_right,condZ,condZ,trace_same_history]
  apply history_extension_cmp
  · rw [decorate_width,decorate_width]
    exact long
  · intro i hi
    rw [decorate_width] at hi
    have hv := leTrans hi (leTrans (leStep _) long)
    rw [decorate_slot hv,decorate_slot hi,common i hi]
    refine ⟨Rows.slot i w,rfl,rfl,?_ ,?_⟩
    · rw [max_at,← common i hi]
      exact max_all (Rows.width v) v i hv
    · rw [max_at]
      exact max_all (Rows.width w) w i hi

#print axioms firstNonzero_all
#print axioms firstNonzero_at
#print axioms compare_constants
#print axioms compare_constant_collapse
#print axioms compare_collapse_constant
#print axioms compare_collapses
end FiniteTrace.ClockNative.Raw

#print axioms FiniteTrace.ClockNative.Raw.cross_canonical_left
#print axioms FiniteTrace.ClockNative.Raw.cross_canonical_right

#print axioms FiniteTrace.ClockNative.Raw.incidence_same_range
#print axioms FiniteTrace.ClockNative.Raw.raw_marker_extension
