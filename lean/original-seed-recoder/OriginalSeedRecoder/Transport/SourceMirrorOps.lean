import OriginalSeedRecoder.Transport.SourceTwin
import OriginalSeedRecoder.Transport.SourceMirror

/-! Ghost-insensitivity of all the arithmetic transport requests and return
    packets. Only lexical scope and ports are read, including after a delay. -/
namespace Aperture.PRA.Finite.Expr.Plain.Relay
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
variable {M : Type} [Ops M] [Model M]
open BinderBox

private theorem towerE {z t : M} (e : scope z = scope t ∧ ports z = ports t) (b : M) (x : M) :
    scope (tower b z x) = scope (tower b t x) ∧
    ports (tower b z x) = ports (tower b t x) := by
  simp only [tower,scopeGrow,portsGrow,target,e.1,e.2,and_self]

private theorem conjE {z t : M} (e : scope z = scope t ∧ ports z = ports t) (b : M) (x y : M) :
    scope (andBand b z x y) = scope (andBand b t x y) ∧
    ports (andBand b z x y) = ports (andBand b t x y) := by
  simp only [andBand,joined,scopeGrow,portsGrow,target,origin,e.1,e.2,and_self]

private theorem disjE {z t : M} (e : scope z = scope t ∧ ports z = ports t) (b : M) (x y j : M) :
    scope (orBand b z x y j) = scope (orBand b t x y j) ∧
    ports (orBand b z x y j) = ports (orBand b t x y j) := by
  simp only [orBand,orZone,scopeGrow,portsGrow,target,origin,e.1,e.2,and_self]

private theorem allE {z t : M} (e : scope z = scope t ∧ ports z = ports t) (b : M) (x y : M) :
    scope (allChild b z x y) = scope (allChild b t x y) ∧
    ports (allChild b z x y) = ports (allChild b t x y) := by
  simp only [allChild,bindCols,bindPorts,scopeGrow,portsGrow,origin,e.1,e.2,and_self]

private theorem exE {z t : M} (e : scope z = scope t ∧ ports z = ports t) (b : M) (x y : M) :
    scope (exChild b z x y) = scope (exChild b t x y) ∧
    ports (exChild b z x y) = ports (exChild b t x y) := by
  simp only [exChild,exBound,existential,origin,bindCols,bindPorts,scopeGrow,portsGrow,e.1,e.2,and_self]

theorem sameGrab (k : Nat) (a : M) {p q : M} (h : Co p q) :
    Co (restore (grab k a) p) (restore (grab k a) q) := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  obtain ⟨v',n',f',r',b',t,w',rfl⟩ := bagAll q
  obtain ⟨rfl,rfl,rfl,rfl,rfl,e,rfl⟩ := coBag.mp h
  rw [restored,restored]
  unfold grab
  dsimp only
  split
  · simp only [coBag,(towerE e b a).1,(towerE e b a).2,(mirrorSink (towerE e b a) (reverse b) a).2,
      retreat,e.2,and_true]
  · have ch : scope (alcove b z (F a) (G a)) = scope (alcove b t (F a) (G a)) ∧
        ports (alcove b z (F a) (G a)) = ports (alcove b t (F a) (G a)) := mirrorSink (towerE e b _) b _
    simp only [coBag,before,retreat,e.2,ch.1,ch.2,(mirrorSink ch (reverse b) (F a)).2,
      and_true]
  · have ch := conjE e b (F a) (G a)
    simp only [coBag,askChild,ch.1,ch.2,(mirrorSink ch b (F a)).2,e.2,and_true]
  · have ch := disjE e b (F a) (G a) (F a)
    simp only [coBag,askChild,ch.1,ch.2,(mirrorSink ch b (F a)).2,e.2,and_true]
  · have ch := allE e b (F a) (G a)
    simp only [coBag,allInput,nBound,origin,ch.1,ch.2,(mirrorSink ch (underB b (F a)) (G a)).2,
      e.2,and_true]
  · have ch := exE e b (F a) (G a)
    have exP : ports (exBound b z (F a) (G a)) = ports (exBound b t (F a) (G a)) := by
      simp only [exBound,bindPorts,portsGrow,existential,e.1,e.2]
    simp only [coBag,exInput,nBound,ch.1,ch.2,exP,(mirrorSink ch (underB b (F a)) (G a)).2,
      e.2,and_true]

theorem sameHand (k : Nat) (a l : M) {p q : M} (h : Co p q) :
    Co (restore (hand k a l) p) (restore (hand k a l) q) := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  obtain ⟨v',n',f',r',b',t,w',rfl⟩ := bagAll q
  obtain ⟨rfl,rfl,rfl,rfl,rfl,e,rfl⟩ := coBag.mp h
  rw [restored,restored]
  unfold hand
  dsimp only
  split
  · have ch := towerE e b (F a)
    simp only [coBag,ch.1,ch.2,and_true]
  · have ch := conjE e b (F a) (G a)
    simp only [coBag,askChild,ch.1,ch.2,(mirrorSink ch b (G a)).2,e.2,and_true]
  · have ch := disjE e b (F a) (G a) (G a)
    simp only [coBag,askChild,ch.1,ch.2,(mirrorSink ch b (G a)).2,e.2,and_true]

theorem sameSplice (k : Nat) (a l j : M) {p q : M} (h : Co p q) :
    restore (splice k a l j) p = restore (splice k a l j) q := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  obtain ⟨v',n',f',r',b',t,w',rfl⟩ := bagAll q
  obtain ⟨rfl,rfl,rfl,rfl,rfl,e,rfl⟩ := coBag.mp h
  rw [restored,restored]
  unfold splice
  dsimp only
  split
  · rw [negPacket,negPacket,target,target,e.1]
  · rw [arrowPacket,arrowPacket,target,target,e.1]
  · simp only [andCert,origin,target,e.1]
  · simp only [orCert,origin,target,e.1]
  · simp only [allCert,origin,e.1]
  · simp only [exCert,origin,target,exBound,existential,bindCols,scopeGrow,e.1,e.2]

#print axioms sameGrab
#print axioms sameHand
#print axioms sameSplice
end Aperture.PRA.Finite.Expr.Plain.Relay
