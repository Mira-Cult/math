import StockLegacyRootCursor
import StockModelReturnSym

/-! Exact canonical historical contradiction command at original launch
in arbitrary models; no supplied current frame or caller. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelFullRootCmd
open Bridge Code
open StockLegacyRootCursor (pack mk signPR cmdPR rolePR framePR readPR envPR handlePR)
open StockWordFields (push_model const_model)
open StockNextRows (n3)
open StockStackScore (withOne withTwo)
variable {M : Type} [Ops M] [Model M] {k : Nat}

def data (p : M) := at1 signPR p
def oldRole : M := withTwo 16 Z (consN (lit 2) (consN Z Z))
def roof (p : M) := consN (withTwo 19 oldRole (data p)) Z
def read (p : M) := n3 20 Z oldRole (data p)
def capture (p : M) := consN (withOne 58 (read p)) Z
def authored (p : M) := withTwo 33 (roof p) (n3 136 p Z (roof p))

def vec (xs : List M) : M := xs.foldr consN Z

theorem pack_run (ps : List (PR k)) (v : Fin k → M) :
    eval (pack ps) v = vec (ps.map (fun x => eval x v)) := by
  induction ps with
  | nil => rw [pack,Equations.zero]; rfl
  | cons p r h => rw [pack,push_model,h]; rfl

theorem mk_run (t : Nat) (ps : List (PR k)) (v : Fin k → M) :
    eval (mk t ps) v = consN (lit t) (vec (ps.map (fun x => eval x v))) := by
  rw [mk,push_model,const_model,pack_run]

theorem exact (p : M) :
    at1 cmdPR p = n3 85 (roof p) (authored p) (withTwo 57 (roof p) (capture p)) := by
  let v := push p Fin.elim0
  have v0 : v 0 = p := rfl
  change eval cmdPR v = _
  unfold cmdPR envPR handlePR framePR readPR rolePR
  simp only [mk_run,pack_run,const_model,Equations.zero,Equations.proj,v0,List.map_cons,List.map_nil]
  rfl

#print axioms exact
end Aperture.PRA.StockModelFullRootCmd
