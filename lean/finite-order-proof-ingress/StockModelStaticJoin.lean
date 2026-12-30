import StockModelStaticDispatch

/-! Numeric continuation states for actual Clause.bind/Task.thenBoth.
A returned leftPC result is sent only to the saved second clause. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticJoin
open Bridge Code
open StockSponsor.Static (join wrapResult)
open StockModelStaticDispatch (wrapped_done wrapped_call)
variable {M : Type} [Ops M] [Model M]

def leftPC (c i : M) := pairN Z (pairN c i)
def rightPC (i : M) := pairN O i

theorem model (p mid q : PR 1) (w : M) :
    let s := F w
    let y := G w
    let a := G s
    let l := at1 p (pairN (G a) y)
    let second := fun x => StockModelStaticDispatch.wrap O (at1 q x)
    at1 (join p mid q) w = cond (F s)
      (cond (F l) (second (pairN (at1 mid (pairN (F a) (G l))) Z))
        (pairN (F l) (leftPC (F a) (G l))))
      (second (pairN a y)) := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  have z0 : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  have z1 : eval (Aperture.Code.constant 1) v = O := by
    change eval (inc .zero) v = _
    rw [incE,Equations.zero]
    rfl
  change eval (join p mid q) v = _
  unfold join wrapResult Code.left Code.right leftPC StockModelStaticDispatch.wrap
  simp only [chooseE,oneE,pairE,Equations.proj,v0,fE,gE,z0,z1]

theorem first_calls (p mid q : PR 1) (c i y x k : M)
    (a : at1 p (pairN i y) = pairN (S x) k) :
    at1 (join p mid q) (pairN (leftPC c i) y) = pairN (S x) (leftPC c k) := by
  rw [model,leftPC,fstPair,sndPair,fstPair,sndPair,condZ,fstPair,sndPair,a,fstPair,sndPair,condS]

theorem first_done (p mid q : PR 1) (c i y z : M)
    (a : at1 p (pairN i y) = pairN Z z) :
    at1 (join p mid q) (pairN (leftPC c i) y) =
      at1 (join p mid q) (pairN (rightPC (at1 mid (pairN c z))) Z) := by
  rw [model,model,leftPC,rightPC,fstPair,fstPair,sndPair,sndPair,fstPair,sndPair,condZ,
    fstPair,sndPair,a,fstPair,sndPair,condZ]
  simp only [fstPair,sndPair]
  rw [condNZ (show (O : M) ≠ Z from Equations.nz _)]

theorem second_calls (p mid q : PR 1) (i y x k : M)
    (a : at1 q (pairN i y) = pairN (S x) k) :
    at1 (join p mid q) (pairN (rightPC i) y) = pairN (S x) (rightPC k) := by
  rw [model,rightPC,fstPair,fstPair,sndPair,sndPair,condNZ (show (O : M) ≠ Z from Equations.nz _)]
  change StockModelStaticDispatch.wrap O (at1 q (pairN i y)) = _
  rw [a,wrapped_call,rightPC]

theorem second_done (p mid q : PR 1) (i y z : M)
    (a : at1 q (pairN i y) = pairN Z z) :
    at1 (join p mid q) (pairN (rightPC i) y) = pairN Z z := by
  rw [model,rightPC,fstPair,fstPair,sndPair,sndPair,condNZ (show (O : M) ≠ Z from Equations.nz _)]
  change StockModelStaticDispatch.wrap O (at1 q (pairN i y)) = _
  rw [a,wrapped_done]

#print axioms first_calls
#print axioms first_done
#print axioms second_calls
#print axioms second_done
end Aperture.PRA.StockModelStaticJoin
