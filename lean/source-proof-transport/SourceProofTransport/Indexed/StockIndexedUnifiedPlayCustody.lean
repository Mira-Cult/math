import SourceProofTransport.Indexed.StockIndexedUnifiedObservation

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPlayCustody
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyMath (Zig rootBeta)
open StockReadyAll (reverseZig)
open StockLazyUnifiedCell
open StockLazyUnifiedCommand (Cmd exec Instr)
open StockLazyUnifiedPlay (ScopeOps PHead NHead PCore NCore heads coreToCore emitPosCore)
open StockIndexedUnifiedObservation (Mount Arm chosen)

universe u v
variable {Code : Frame → Type u}

theorem forcedOriginal {k : Nat} {C F : Frame} {A B : E} {r : Role} {n : Nat}
    (ops : ScopeOps Code k)
    (code : Code (⟨r,neg A⟩::F)) (g : Env Code k C F)
    (nxt : NHead Code k C B) (path : Zig rootBeta A B n) :
    chosen .sole (heads ops (.clos code g) nxt path) =
      some ⟨C,_,code,.cons (.castN (reverseZig path) nxt.value) g⟩ := rfl

theorem pairExactCapture {k : Nat} {C F : Frame} {a b : E} {l r : Role}
    (ops : ScopeOps Code k) (code : Code (⟨l,pos a⟩::⟨r,pos b⟩::F))
    (g : Env Code k C F) (u : Cell Code k C (pos a)) (v : Cell Code k C (pos b)) :
    chosen .sole (coreToCore ops (.pair u v) (.split code g)) =
      some ⟨C,_,code,.cons u (.cons v g)⟩ := rfl

/-- No law is presumed for an arbitrary backend. Actual source
frontends must prove both operations keep their authored source stamp.
The old capture is not part of the rehosted code key. -/
structure StampLaw {k : Nat} {Stamp : Type v} (ops : ScopeOps Code k) (stamp : ∀ {F}, Code F → Stamp) where
  rebase : ∀ {F : Frame} {s n : Nat} {a : E} {r : Role}
    (x : Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (frame : bound (bracket F) ≤ n) (mat : a.roof ≤ n) (m : Nat),
    stamp (ops.rebase x frame mat m) = stamp x
  specialize : ∀ {F : Frame} {s n : Nat} {a t : E} {r : Role}
    (x : Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (frame : bound (bracket F) ≤ n) (mat : a.roof ≤ n) (typed : t.kind k [] = some (.obj s)),
    stamp (ops.specialize x frame mat typed) = stamp x

def PathAt {k : Nat} {Stamp : Type v} (stamp : ∀ {F}, Code F → Stamp) (x : Mount Code k) : Stamp :=
  stamp x.code

theorem activateFamily {k : Nat} {C F : Frame} {s n : Nat} {a t : E} {r : Role}
    (ops : ScopeOps Code k) (code : Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (fr : bound (bracket F) ≤ n) (mat : a.roof ≤ n) (g : Env Code k C F)
    (typed : t.kind k [] = some (.obj s)) (q : Cell Code k C (neg (E.plug t 0 a))) :
    chosen .sole (coreToCore ops (.family fr mat code g) (.request t typed q)) =
      some ⟨C,_,ops.specialize code fr mat typed,.cons q g⟩ := rfl

theorem familyOriginal {k : Nat} {C F : Frame} {s n : Nat} {a t : E} {r : Role}
    {Stamp : Type v} (ops : ScopeOps Code k) (stamp : ∀ {F}, Code F → Stamp) (law : StampLaw ops stamp)
    (code : Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (fr : bound (bracket F) ≤ n) (mat : a.roof ≤ n) (g : Env Code k C F)
    (typed : t.kind k [] = some (.obj s)) (q : Cell Code k C (neg (E.plug t 0 a))) :
    (chosen .sole (coreToCore ops (.family fr mat code g) (.request t typed q))).map (PathAt stamp) =
      some (stamp code) := by
  rw [activateFamily]
  change some (stamp (ops.specialize code fr mat typed)) = _
  rw [law.specialize]

theorem freshOriginal {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r owner : Role}
    {Stamp : Type v} (ops : ScopeOps Code k) (stamp : ∀ {F}, Code F → Stamp) (law : StampLaw ops stamp)
    (code : Code (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (fr : bound (bracket F) ≤ n) (mat : a.roof ≤ n) (g : Env Code k C F)
    (h : Read C owner (neg (.all s a))) :
    (chosen .sole (emitPosCore ops (.family fr mat code g) h)).map (PathAt stamp) =
      some (stamp code) := by
  change some (stamp (ops.rebase code fr mat (bound (bracket C)))) = _
  rw [law.rebase]

theorem exactCutLoan {k : Nat} {C F : Frame} {a : E} {l r : Role}
    (type : a.kind k [] = some .fm)
    (left : Code (⟨l,neg a⟩::F)) (right : Code (⟨r,pos a⟩::F)) (g : Env Code k C F) :
    StockIndexedUnifiedObservation.fromCmd (exec (.cut a l r type left right) g) =
      some ⟨C,_,right,.cons (.clos left g) g⟩ := rfl

#print axioms forcedOriginal
#print axioms pairExactCapture
#print axioms activateFamily
#print axioms familyOriginal
#print axioms freshOriginal
#print axioms exactCutLoan
end StockIndexedUnifiedPlayCustody
