import StockModelStaticList2
import StockSponsorPRABillLaws
import StockPRAActualTable
import StockModelPackedMap

/-! The old graph compiler's rev/rev concatenation is the actual ordered
packed append in every PRA model. The proof scans at primitive-recursive
list lengths and uses fixed quantifier-free matrices, never external list
induction on an arbitrary model-valued input. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelOrderedCat
open Bridge Code StockSponsor.PRA
open StockSponsor.Graph.Numeric (scan rev cat)
open StockModelStaticList2 (scan_idle scan_step rev_exact rev_nil)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockRawAppend (app app_cons app_zero)
open StockPairRaw (cons_eta pair_eta)
variable {M : Type} [Ops M] [Model M]

def size (w : M) := at1 lenPR w
def scanAt (w z i : M) := run scan i (pairN w z)
theorem scan_at_succ (w z i : M) : scanAt w z (S i) = at1 scan (scanAt w z i) :=
  runS _ _ _

theorem size_zero : size (Z : M) = Z := lenPR_Z
theorem size_cons (a w : M) : size (consN a w) = S (size w) := lenPR_cons _ _
theorem size_nil (w : M) : size w = Z ↔ w = Z := StockActualTable.length_empty w

theorem step_count (w z i : M) (fit : i ≤ₚ size w) :
    i ⊕ₚ size (F (scanAt w z i)) = size w := by
  refine Model.induction (fun i => i ≤ₚ size w → i ⊕ₚ size (F (scanAt w z i)) = size w)
    (by unfold LEq size scanAt run; pra_matrix) ?_ ?_ i fit
  · intro _
    rw [scanAt,runZ,fstPair,addZero]
  · intro j ih low
    let y := scanAt w z j
    let a := head (F y)
    let u := tail (F y)
    have eq := ih (leTrans (leStep j) low)
    have live : F y ≠ Z := by
      intro h
      change j ⊕ₚ size (F y) = size w at eq
      rw [h,size_zero,addZ] at eq
      rw [← eq] at low
      exact (ltNe low) rfl
    have spl : y = pairN (consN a u) (G y) := by rw [show consN a u = F y from cons_eta _ live,pair_eta]
    have e : F (scanAt w z (S j)) = u := by
      rw [scan_at_succ]
      change F (at1 scan y) = _
      rw [spl,scan_step,fstPair]
    rw [e,addSucc,← addS]
    change j ⊕ₚ S (size u) = _
    have eu : size (F y) = S (size u) := by rw [show F y = consN a u from (cons_eta _ live).symm,size_cons]
    rw [← eu]
    exact eq

theorem finished (w z : M) : F (scanAt w z (size w)) = Z := by
  have e := step_count w z (size w) (leR _)
  have c := congrArg (fun i => i ⊖ₚ size w) e
  rw [sub_add_left,subSelf] at c
  exact (size_nil _).mp c

theorem size_fit (w : M) : size w ≤ₚ w := by
  let q : PR 2 := sub (one lenPR (.proj 0)) (.proj 0)
  have eq (n : M) : at2 q n Z = size n ⊖ₚ n := by
    let v := push n (push (Z : M) Fin.elim0)
    have v0 : v 0 = n := rfl
    change eval q v = _
    rw [subE,oneE,Equations.proj,v0]
    rfl
  change size w ⊖ₚ w = Z
  rw [← eq]
  apply strong_induction
  intro n prior
  rw [eq]
  by_cases q : n = Z
  · rw [q,size_zero,subZ]
  · let a := head n
    let u := tail n
    have e : n = consN a u := (cons_eta n q).symm
    have lt : S u ≤ₚ n := by rw [e]; exact consGrows _ _
    have h : size u ≤ₚ u := by
      have h := prior u lt
      rwa [eq] at h
    change size n ≤ₚ n
    rw [e,size_cons]
    exact leTrans (leSucc h) (consGrows _ _)

theorem reverse (w z : M) : at2 rev w z = G (scanAt w z (size w)) := by
  let st := scanAt w z (size w)
  have hold : at1 scan st = st := by
    have e : st = pairN Z (G st) := by
      change st = pairN Z (G st)
      rw [← finished w z,pair_eta]
    rw [e,scan_idle]
  have eq : scanAt w z w = st := Aperture.PRA.pad rfl hold (size_fit w)
  rw [rev_exact]
  exact congrArg G eq

theorem rev_cons (a w z : M) :
    at2 rev (consN a w) z = at2 rev w (consN a z) := by
  rw [reverse,reverse,size_cons]
  unfold scanAt
  have e : S (size w) = O ⊕ₚ size w := by rw [show (O : M) = S Z from rfl,addSucc,addZero]
  rw [e,runPlus,show run scan O (pairN (consN a w) z) = pairN w (consN a z) from by
    change run scan (S Z) (pairN (consN a w) z) = _
    rw [runS,runZ,scan_step]]

theorem len_app (w z : M) : size (app w z) = size w ⊕ₚ size z := by
  let f : PR 2 := one lenPR StockRawAppend.appPR
  let g : PR 2 := add (one lenPR (.proj 0)) (one lenPR (.proj 1))
  have a (w : M) : at2 f w z = size (app w z) := by
    change eval f (push w (push z Fin.elim0)) = _
    rw [oneE]
    change at1 lenPR (at2 StockRawAppend.appPR w z) = _
    rw [StockRawAppend.app_exact]
    rfl
  have b (w : M) : at2 g w z = size w ⊕ₚ size z := by
    let v := push w (push z Fin.elim0)
    have v0 : v 0 = w := rfl
    have v1 : v 1 = z := rfl
    change eval g v = _
    rw [addE,oneE,oneE,Equations.proj,Equations.proj,v0,v1]
    rfl
  rw [← a,← b]
  apply strong_induction_eq
  intro n prior
  rw [a,b]
  by_cases q : n = Z
  · rw [q,app_zero,size_zero,addZero]
  · let j := head n
    let k := tail n
    have e : n = consN j k := (cons_eta n q).symm
    have lt : S k ≤ₚ n := by rw [e]; exact consGrows _ _
    have ih := prior k lt
    rw [a,b] at ih
    rw [e,app_cons,size_cons,size_cons,addSucc,ih]

theorem scan_seed (w z i : M) :
    scanAt w z i = pairN (F (scanAt w Z i)) (app (G (scanAt w Z i)) z) := by
  refine Model.induction (fun k => scanAt w z k =
    pairN (F (scanAt w Z k)) (app (G (scanAt w Z k)) z))
    (by unfold scanAt run app StockRawAppend.table StockRawAppend.flow StockRawAppend.seed; pra_matrix) ?_ ?_ i
  · rw [scanAt,runZ,scanAt,runZ,fstPair,sndPair,app_zero]
  · intro k ih
    rw [scan_at_succ,scan_at_succ,ih]
    let b := scanAt w Z k
    change at1 scan (pairN (F b) (app (G b) z)) =
      pairN (F (at1 scan b)) (app (G (at1 scan b)) z)
    by_cases h : F b = Z
    · have eb : b = pairN Z (G b) := by rw [← h,pair_eta]
      have idle : at1 scan b = b := by rw [eb,scan_idle]
      rw [idle,h,scan_idle]
    · let a := head (F b)
      let t := tail (F b)
      have e : F b = consN a t := (cons_eta _ h).symm
      have y : b = pairN (consN a t) (G b) := by rw [← e,pair_eta]
      rw [e,scan_step]
      have out : at1 scan b = pairN t (consN a (G b)) := by
        conv => lhs; rw [y]
        rw [scan_step]
      rw [out,fstPair,sndPair,app_cons]

theorem rev_seed (w z : M) : at2 rev w z = app (at2 rev w Z) z := by
  rw [reverse,reverse,scan_seed w z (size w),sndPair]

theorem scan_app (w u z i : M) (fit : i ≤ₚ size w) :
    scanAt (app w u) z i = pairN (app (F (scanAt w z i)) u) (G (scanAt w z i)) := by
  refine Model.induction (fun k => k ≤ₚ size w →
    scanAt (app w u) z k = pairN (app (F (scanAt w z k)) u) (G (scanAt w z k)))
    (by unfold LEq scanAt size run app StockRawAppend.table StockRawAppend.flow StockRawAppend.seed; pra_matrix)
    ?_ ?_ i fit
  · intro _
    rw [scanAt,runZ,scanAt,runZ,fstPair,sndPair]
  · intro k ih low
    rw [scan_at_succ,scan_at_succ,ih (leTrans (leStep k) low)]
    let b := scanAt w z k
    change at1 scan (pairN (app (F b) u) (G b)) =
      pairN (app (F (at1 scan b)) u) (G (at1 scan b))
    have h : F b ≠ Z := by
      have eq := step_count w z k (leTrans (leStep k) low)
      change k ⊕ₚ size (F b) = size w at eq
      intro zero
      rw [zero,size_zero,addZ] at eq
      rw [← eq] at low
      exact ltNe low rfl
    let a := head (F b)
    let t := tail (F b)
    have e : F b = consN a t := (cons_eta _ h).symm
    have y : b = pairN (consN a t) (G b) := by rw [← e,pair_eta]
    rw [e,app_cons,scan_step]
    have out : at1 scan b = pairN t (consN a (G b)) := by
      conv => lhs; rw [y]
      rw [scan_step]
    rw [out,fstPair,sndPair]

theorem rev_app (w u z : M) : at2 rev (app w u) z = at2 rev u (at2 rev w z) := by
  rw [reverse,reverse w z,reverse u, len_app]
  have st := scan_app w u z (size w) (leR _)
  rw [finished,app_zero] at st
  unfold scanAt at st ⊢
  rw [runPlus,st]

theorem cat_exact (w z : M) : at2 cat w z =
    at2 rev (at2 rev w Z) z := by
  unfold at2 cat
  simp only [twoE,Equations.proj,Equations.zero]
  rfl

theorem cat_nil (z : M) : at2 cat Z z = z := by rw [cat_exact,rev_nil,rev_nil]

theorem cat_cons (a w z : M) :
    at2 cat (consN a w) z = consN a (at2 cat w z) := by
  rw [cat_exact,rev_cons,rev_seed w (consN a Z),rev_app,rev_cons,rev_nil,← cat_exact]

theorem cat_is_app (w z : M) : at2 cat w z = app w z := by
  have e (w : M) : at2 StockRawAppend.appPR w z = app w z := StockRawAppend.app_exact _ _
  rw [← e]
  apply strong_induction_eq
  intro k older
  rw [e]
  by_cases q : k = Z
  · rw [q,cat_nil,app_zero]
  · let a := head k
    let u := tail k
    have x : k = consN a u := (cons_eta k q).symm
    have lt : S u ≤ₚ k := by rw [x]; exact consGrows _ _
    have ih := older u lt
    rw [e] at ih
    rw [x,cat_cons,app_cons,ih]

theorem drop_app_prefix (w z : M) : run StockIndexedUnifiedPRScaffold.tailPR (size w) (app w z) = z := by
  let f : PR 2 := two (iterate StockIndexedUnifiedPRScaffold.tailPR)
    (one lenPR (.proj 0)) StockRawAppend.appPR
  have eq (w : M) : at2 f w z = run StockIndexedUnifiedPRScaffold.tailPR (size w) (app w z) := by
    let v := push w (push z Fin.elim0)
    have v0 : v 0 = w := rfl
    change eval f v = _
    rw [twoE,oneE,Equations.proj,v0]
    change run _ _ (at2 StockRawAppend.appPR w z) = _
    rw [StockRawAppend.app_exact]
    rfl
  have rhs (w : M) : at2 (.proj 1) w z = z := by unfold at2; rw [Equations.proj]; rfl
  refine (eq w).symm.trans ?_
  refine Eq.trans ?_ (rhs w)
  apply strong_induction_eq f (.proj 1) z
  intro n older
  rw [eq,rhs]
  by_cases q : n = Z
  · rw [q,size_zero,app_zero,runZ]
  · let h := head n
    let t := tail n
    have decomp : n = consN h t := (cons_eta n q).symm
    have low : S t ≤ₚ n := by rw [decomp]; exact consGrows _ _
    have ih := older t low
    rw [eq,rhs] at ih
    rw [decomp,size_cons,app_cons,StockRawAppend.tail_remove,ih]

theorem lookupAfter (w z i : M) :
    valAtM (size w ⊕ₚ i) (app w z) = valAtM i z := by
  rw [valAtM,runPlus,drop_app_prefix,valAtM]

theorem len_map (f : PR 2) (w cfg : M) :
    size (at2 (StockIndexedUnifiedPRRawPaintRows.mapVec f) w cfg) = size w := by
  let a : PR 2 := one lenPR (StockIndexedUnifiedPRRawPaintRows.mapVec f)
  let b : PR 2 := one lenPR (.proj 0)
  have ea (w : M) : at2 a w cfg = size (at2 (StockIndexedUnifiedPRRawPaintRows.mapVec f) w cfg) := by
    unfold at2 a size
    rw [oneE]
  have eb (w : M) : at2 b w cfg = size w := by
    let v := push w (push cfg Fin.elim0)
    have v0 : v 0 = w := rfl
    change eval b v = _
    rw [oneE,Equations.proj,v0]
    rfl
  rw [← ea,← eb]
  apply strong_induction_eq
  intro n older
  rw [ea,eb]
  by_cases h : n = Z
  · rw [h,StockModelPackedMap.nil]
  · let x := head n
    let w := tail n
    have e : n = consN x w := (cons_eta n h).symm
    have lt : S w ≤ₚ n := by rw [e]; exact consGrows _ _
    have ih := older w lt
    rw [ea,eb] at ih
    rw [e,StockModelPackedMap.cons,size_cons,size_cons,ih]

theorem app_assoc (w y z : M) : app (app w y) z = app w (app y z) := by
  let f : PR 2 := two StockRawAppend.appPR
    (two StockRawAppend.appPR (.proj 0) (one first (.proj 1))) (one second (.proj 1))
  let g : PR 2 := two StockRawAppend.appPR (.proj 0)
    (two StockRawAppend.appPR (one first (.proj 1)) (one second (.proj 1)))
  have ef (w : M) : at2 f w (pairN y z) = app (app w y) z := by
    let v := push w (push (pairN y z) Fin.elim0)
    have v0 : v 0 = w := rfl
    have v1 : v 1 = pairN y z := rfl
    change eval f v = _
    rw [twoE,twoE,oneE,oneE,Equations.proj,Equations.proj,v0,v1,fE,gE,fstPair,sndPair,
      StockRawAppend.app_exact,StockRawAppend.app_exact]
  have eg (w : M) : at2 g w (pairN y z) = app w (app y z) := by
    let v := push w (push (pairN y z) Fin.elim0)
    have v0 : v 0 = w := rfl
    have v1 : v 1 = pairN y z := rfl
    change eval g v = _
    rw [twoE,twoE,oneE,oneE,Equations.proj,Equations.proj,v0,v1,fE,gE,fstPair,sndPair,
      StockRawAppend.app_exact,StockRawAppend.app_exact]
  rw [← ef,← eg]
  apply strong_induction_eq
  intro n older
  rw [ef,eg]
  by_cases hz : n = Z
  · rw [hz,app_zero,app_zero]
  · let a := head n
    let t := tail n
    have e : n = consN a t := (cons_eta n hz).symm
    have low : S t ≤ₚ n := by rw [e]; exact consGrows _ _
    have ih := older t low
    rw [ef,eg] at ih
    rw [e,app_cons,app_cons,app_cons,ih]

#print axioms app_assoc

#print axioms lookupAfter
#print axioms len_map

#print axioms cat_is_app

#print axioms step_count
#print axioms reverse
#print axioms rev_cons
end Aperture.PRA.StockModelOrderedCat
