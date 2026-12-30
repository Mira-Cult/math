import StockModelCutBillShape
import StockModelPackedMap
import StockModelStaticList2

/-! Exact numerical Cut rotation for a singleton negative roof. The
three evaluated widths are named to keep source inference and leaf
custody independent. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutRootRoutes
open Bridge Code
open StockSponsor.Static (Rep binary down)
open StockSponsor.Static.Rules (At Return mkCut)
open StockModelCutBillShape (lroute rroute)
open StockModelCutFirstCall (src)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockSponsor.Graph.Numeric (rev)
open StockModelStaticList2 (twoSlots range_two)
open StockSponsor.PRA (ltIfFalse zeroNeOne)
variable {M : Type} [Ops M] [Model M]

def guards : PR 1 := ((At.scenePR (shape:=mkCut)).param (Return × Return)).first.Paths_left0.out.pr
def ant : PR 1 := ((At.scenePR (shape:=mkCut)).param (Return × Return)).second.second.Seq_ant.length.out.pr
def suc : PR 1 := ((At.scenePR (shape:=mkCut)).param (Return × Return)).second.second.Seq_suc.length.out.pr

def renderer (p : PR 1) : PR 1 :=
  let i := Code.left src
  let j := one p (Code.right src)
  eqIf (sub (add i (constant 1)) j) (constant 0) (add i (constant 1))
    (eqIf i j (constant 0) i)

def route (p d : PR 1) : PR 1 :=
  two (mapVec (binary (renderer p)))
    (two rev (one down (add (add p (constant 1)) d)) (constant 0)) src

set_option maxHeartbeats 2000000 in
theorem left_bytes : lroute = route (add guards ant) suc := rfl
set_option maxHeartbeats 2000000 in
theorem right_bytes : rroute = route guards (add ant suc) := rfl

theorem args (p : PR 1) (i x : M) :
    at2 (binary (renderer p)) i x = at1 (renderer p) (pairN i x) := by
  unfold at2 binary
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

theorem index0 (p : PR 1) (x : M) (z : at1 p x = Z) :
    at2 (binary (renderer p)) Z x = Z := by
  rw [args]
  let v := push (pairN (Z : M) x) Fin.elim0
  have t : v 0 = pairN Z x := rfl
  have a : eval (Code.left src) v = Z := by
    unfold Code.left src
    rw [oneE,Equations.proj,t,fE,fstPair]
  have b : eval (one p (Code.right src)) v = Z := by
    unfold Code.right src
    rw [oneE,oneE,Equations.proj,t,gE,sndPair,z]
  change eval (renderer p) v = _
  unfold renderer
  have h : eval (sub (add (Code.left src) (constant 1)) (one p (Code.right src))) v ≠
      eval (constant 0) v := by
    rw [subE,addE,a,b,constE,constE,subZ,addZero]
    exact Equations.nz _
  rw [eqIfDiff _ _ _ _ _ h,eqIfSame _ _ _ _ _ (a.trans b.symm),constE]
  rfl

theorem index1 (p : PR 1) (x : M) (z : at1 p x = Z) :
    at2 (binary (renderer p)) O x = O := by
  rw [args]
  let v := push (pairN (O : M) x) Fin.elim0
  have t : v 0 = pairN O x := rfl
  have a : eval (Code.left src) v = O := by
    unfold Code.left src
    rw [oneE,Equations.proj,t,fE,fstPair]
  have b : eval (one p (Code.right src)) v = Z := by
    unfold Code.right src
    rw [oneE,oneE,Equations.proj,t,gE,sndPair,z]
  change eval (renderer p) v = _
  unfold renderer
  have h : eval (sub (add (Code.left src) (constant 1)) (one p (Code.right src))) v ≠
      eval (constant 0) v := by
    rw [subE,addE,a,b,constE,constE,subZ]
    change O ⊕ₚ S Z ≠ Z
    rw [addS,addZ]
    exact Equations.nz _
  rw [eqIfDiff _ _ _ _ _ h,eqIfDiff _ _ _ _ _ (by rw [a,b]; exact Equations.nz _),a]

theorem route01 (p d : PR 1) (x : M) (p0 : at1 p x = Z) (d1 : at1 d x = O) :
    at1 (route p d) x = twoSlots := by
  let v := push x Fin.elim0
  have v0 : v 0 = x := rfl
  change eval (route p d) v = _
  unfold route src
  have pe : eval p v = Z := p0
  have de : eval d v = O := d1
  simp only [twoE,oneE,addE,constE,Equations.proj,v0,pe,de,StockSponsor.PRA.lit_zero]
  have n : (Z : M) ⊕ₚ lit 1 ⊕ₚ O = S (S Z) := by
    change (Z : M) ⊕ₚ O ⊕ₚ O = _
    rw [addZero,O,addS,addZ]
  rw [n,range_two]
  unfold twoSlots
  rw [StockModelPackedMap.two,index0 _ _ p0,index1 _ _ p0]

theorem exact (x : M) (g : at1 guards x = Z) (a : at1 ant x = Z) (d : at1 suc x = O) :
    at1 lroute x = twoSlots ∧ at1 rroute x = twoSlots := by
  rw [left_bytes,right_bytes]
  constructor
  · apply route01 _ _ _ _ d
    unfold at1
    rw [addE]
    change at1 guards x ⊕ₚ at1 ant x = Z
    rw [g,a,addZ]
  · apply route01 _ _ _ g
    unfold at1
    rw [addE]
    change at1 ant x ⊕ₚ at1 suc x = O
    rw [a,d,addZero]

#print axioms left_bytes
#print axioms right_bytes
#print axioms exact
end Aperture.PRA.StockModelCutRootRoutes
