import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalTransportRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics

def rawMapPair (f r : Term) : Term := rawRecord [.arr L L,.arr L L] [f,r]
def rawMapForward (p : Term) : Term := rawProject [.arr L L,.arr L L] (.arr L L) 1 p
def rawMapReverse (p : Term) : Term := rawProject [.arr L L,.arr L L] (.arr L L) 0 p

def rawMapFromTable (j : Nat) (table : Term) : Term := .lam CN (rawProject [.arr L L,.arr L L] (.arr L L) j (.app (table.ren (·+1)) (.var 0)))
def rawMutualMaps (ms mt table : Term) : Term := rawMapPair
    (rawLocalMap ms mt (rawMapFromTable 0 table)) (rawLocalMap mt ms (rawMapFromTable 1 table))

theorem rawMapFromTableApply (j : Nat) (hj : j<2) (table k : Term) (hk : Value k) :
    Silent (.app (rawMapFromTable j table) k) (rawProject [.arr L L,.arr L L] (.arr L L) j (.app table k)) := by
  unfold rawMapFromTable
  have e:=silentBeta CN (rawProject [.arr L L,.arr L L] (.arr L L) j (.app (table.ren (·+1)) (.var 0))) hk
  unfold Term.plug at e
  rw [rawProjectSub _ _ _ _ _ hj] at e
  simp only [Term.sub,termSubRen,termSubId] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

def MutualMapRep (a : I) (p : Term) : Prop :=
  (∀ t x,STree wf sys a t x→STree wf sys a t (.app (rawMapForward p) x)) ∧
  (∀ t x,STree wf sys a t x→STree wf sys a t (.app (rawMapReverse p) x))

def LowerTableRep (a : I) (table : Term) : Prop := ∀ b,lt b a→∀ k,NumRep (sys.label b) k→MutualMapRep wf sys b (.app table k)

theorem lowerMapFromForward (a : I) (table : Term) (h : LowerTableRep wf sys a table) :
    LowerMapRep wf sys a (rawMapFromTable 1 table) := by
  intro b hb k hk t x hx
  obtain ⟨v,e,hv⟩:=hk
  have h₁:=silentAppL (silentAppR e (f:=rawMapFromTable 1 table) (.lam _ _)) x
  have h₂:=silentAppL (rawMapFromTableApply 1 (by decide) table v hv.1) x
  exact streePrefix wf sys b t (silentTrans h₁ h₂) ((h b hb v ⟨v,.refl _,hv⟩).1 t x hx)

theorem lowerMapFromReverse (a : I) (table : Term) (h : LowerTableRep wf sys a table) :
    LowerMapRep wf sys a (rawMapFromTable 0 table) := by
  intro b hb k hk t x hx
  obtain ⟨v,e,hv⟩:=hk
  have h₁:=silentAppL (silentAppR e (f:=rawMapFromTable 0 table) (.lam _ _)) x
  have h₂:=silentAppL (rawMapFromTableApply 0 (by decide) table v hv.1) x
  exact streePrefix wf sys b t (silentTrans h₁ h₂) ((h b hb v ⟨v,.refl _,hv⟩).2 t x hx)

theorem mutualMapPairRep (a : I) (f r : Term) (hf : Value f) (hr : Value r)
    (forward : ∀ t x,STree wf sys a t x→STree wf sys a t (.app f x))
    (backward : ∀ t x,STree wf sys a t x→STree wf sys a t (.app r x)) :
    MutualMapRep wf sys a (rawMapPair f r) := by
  have fw : Silent (rawMapForward (rawMapPair f r)) f := rawProjectEval [.arr L L,.arr L L] (.arr L L) 1 _ _ rfl (by decide)
      (.cons (.refl _) hf (.cons (.refl _) hr .nil))
  have bw : Silent (rawMapReverse (rawMapPair f r)) r := rawProjectEval [.arr L L,.arr L L] (.arr L L) 0 _ _ rfl (by decide)
      (.cons (.refl _) hf (.cons (.refl _) hr .nil))
  exact ⟨fun t x hx=>streePrefix wf sys a t (silentAppL fw x) (forward t x hx),
    fun t x hx=>streePrefix wf sys a t (silentAppL bw x) (backward t x hx)⟩

/-- Both actual maps use only strictly smaller maps in their high
handlers, and the literal pair projections return the corresponding
class-preserving maps. -/
theorem mutualMapsRep (a : I) (source target : sys.Occ) (hs : ∀ b,lt b a→lt b (sys.tag source))
    (ht : ∀ b,lt b a→lt b (sys.tag target)) (ns : NodeWitness g (sys.package source)) (nt : NodeWitness g (sys.package target))
    (table : Term) (low : LowerTableRep wf sys a table)
    (es : LowerExtractRep wf sys a source) (et : LowerExtractRep wf sys a target)
    (vs : LowerVectorRep wf sys a source) (vt : LowerVectorRep wf sys a target)
    (fs : ∀ (t : ClassTree wf a) x,STree wf sys a t x→∀ R (h:LAnswer wf sys a (fun c _=>SLocal wf sys c source) R),
      h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package source)) R) (h.handlers wf sys ++ [x])))
    (ft : ∀ (t : ClassTree wf a) x,STree wf sys a t x→∀ R (h:LAnswer wf sys a (fun c _=>SLocal wf sys c target) R),
      h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package target)) R) (h.handlers wf sys ++ [x]))) :
    MutualMapRep wf sys a (rawMutualMaps (sys.package source) (sys.package target) table) := by
  apply mutualMapPairRep wf sys a _ _ (.lam _ _) (.lam _ _)
  · exact localMapTransportRep wf sys a source target ht nt _ (lowerMapFromReverse wf sys a table low) et vs fs
  · exact localMapTransportRep wf sys a target source hs ns _ (lowerMapFromForward wf sys a table low) es vt ft

#print axioms mutualMapsRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
