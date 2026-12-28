import GuardedSequentEditor.Source.Input
import GuardedSequentEditor.Draft.Context

set_option warningAsError true
set_option autoImplicit false
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor seek move moveWith nominal)

/-- The source pointer is rooted by the actual source cursor, including its
nominal stack and target stencil. Neither tree nor subordinate Kit is present. -/
structure Origin (R : Root) where
  path : Site
  cursor : Cursor
  original : seek R path = some cursor
  header : Seq
  checked : infer cursor.ctx cursor.proof = some header

theorem seekKid {R : Root} {p : Site} {u v : Cursor} {b : Nat}
    (h : seek R p = some u) (step : move u b = some v) :
    seek R (p ++ [b]) = some v := by
  unfold seek at *
  cases r : infer R.context R.original with
  | none => simp [r] at h
  | some q =>
    simp only [r] at h ⊢
    let start : Cursor := ⟨R.context,[],[],R.original,[]⟩
    change List.foldlM move start p = some u at h
    change List.foldlM move start (p ++ [b]) = some v
    rw [List.foldlM_append,h]
    simpa [List.foldlM] using step

def Origin.kid {R : Root} (u : Origin R) (b : Nat) (v : Cursor)
    (hop : moveWith (fun _ => some u.header) u.cursor b = some v)
    (q : Seq) (chk : infer v.ctx v.proof = some q) : Origin R :=
  ⟨u.path ++ [b],v,seekKid u.original (by simpa [move,u.checked] using hop),q,chk⟩

def hdr {R : Root} (u : Origin R) : Br :=
  StockNominalShells.bracket (nominal u.cursor.binders) u.cursor.ctx u.header

/-- Frame preservation is ordered. Equal signs in different rows do not
supply a typed read at an alternate original slot. -/
structure Handle (R : Root) (k : Nat) (F : Frame) where
  source : Origin R
  height : source.cursor.ctx.length = k
  frame : bracket F = hdr source
  sorted : well k (bracket F) = true

theorem bracketApp (P D : Frame) : bracket (P++D) = bracket P ++ bracket D :=
  List.map_append

def stamp (tag : Nat) : Nat → Br → Frame
  | _,[] => []
  | j,x::xs => ⟨⟨[],[tag,j]⟩,x⟩ :: stamp tag (j+1) xs

@[simp] theorem bracket_stamp (tag j : Nat) (B : Br) : bracket (stamp tag j B) = B := by
  induction B generalizing j with
  | nil => rfl
  | cons x xs ih => simp [stamp,StockIndexedCutTree.ITree.bracket_cons,ih]

def canonicalRoot (R : Root) (q : Seq) : Frame :=
  stamp 0 0 (freeGuards R.context) ++
    stamp 1 0 (q.ant.map fun a => pos (form names a)) ++
    stamp 2 0 (q.suc.map fun a => neg (form names a))

def rootHandle (R : Root) (q : Seq) (ok : infer R.context R.original = some q)
    (kOK : 1 < R.context.length) : Handle R R.context.length (canonicalRoot R q) := by
  let here : Cursor := ⟨R.context,[],[],R.original,[]⟩
  have frame : bracket (canonicalRoot R q) = translate R.context q := by
    simp only [canonicalRoot,bracketApp,bracket_stamp,translate]
  have origin : StockTheoryLeafEnvelope.seek R [] = some here := by
    simp only [StockTheoryLeafEnvelope.seek,ok]
    rfl
  exact ⟨⟨[],here,origin,q,ok⟩,rfl,frame,
    well_iff.mpr (frame.symm ▸ typed_translate kOK rfl (OpenWf.checked ok))⟩


end StockLazyShellLocal

namespace StockSponsor.Live.Gentzen.Input
open StockLazyShellLocal (rootHandle canonicalRoot Handle)
open StockSponsor.Live (Draft)
open StockIndexedCutTree
variable {k : Nat}

def handle (i : Input k) := rootHandle i.root i.sequent i.ok i.high

/-- A source-owned suspended port, before the historical Work seed and price. -/
def suspended (i : Input k) : Draft i.root.context.length (Handle i.root i.root.context.length) (canonicalRoot i.root i.sequent) := .port i.handle

theorem suspendedRoot (i : Input k) : i.handle.source.path = [] ∧
    i.handle.source.cursor.proof = i.root.original ∧
    i.handle.source.header = i.sequent ∧
    bracket (canonicalRoot i.root i.sequent) = i.goal := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [canonicalRoot,StockLazyShellLocal.bracketApp,StockLazyShellLocal.bracket_stamp,goal,RichGentzen.translate]

#print axioms StockLazyShellLocal.rootHandle
#print axioms suspendedRoot
end StockSponsor.Live.Gentzen.Input
