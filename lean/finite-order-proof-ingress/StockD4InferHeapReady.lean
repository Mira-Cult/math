import StockD4InferReroot
import StockD4RootCutGeometry
import StockD4CutReroot

/-! A forward all-model audit of the actual source inference heap. A real
strict source-height step pays for the appended binary address bit, using
the original exact 2^height cap, without replacing it by an arbitrary
larger heap. The remaining input is only the 29 local parsed height laws. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4InferHeapReady
open Bridge Code StockSponsor.PRA
open StockD4InferReroot (seen readiness)
open StockD4LeafInfer (roh)
open StockD4RootCutGeometry (height_nonzero cap_eq pow_spread)
open StockIndexedSourcePRHeap (capPR scopePR scopeStep halves)
open StockIndexedSourcePRBounds (heightPR)
open StockIndexedSourcePRRoute (stateChildPR)
open StockSponsorSourceWordCheck (parsePR)
open StockModelSourceGrammar (Parsed)
open StockModelCompilerAtlasBounds (child_fits address_fits spread dn)
open StockModelReverseHeap (child child_later_address)
open StockModelInferTableAt (result rows result_at)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def ChildHeight : Prop :=
  ∀ p c a : M, Parsed .proof p → (a = Z ∨ a = O) →
    let v := at2 stateChildPR (pairN c p) a
    v ≠ Z → Parsed .proof (G (P v)) ∧ G (P v) <ₚ p ∧ at1 heightPR (G (P v)) <ₚ at1 heightPR p

def bounded : PR 2 :=
  let w := two scopePR (.proj 0) (.proj 1)
  let p := one second (one pred w)
  let k := one pred (one heightPR p)
  let t := two (iterate dn) k (inc (.proj 0))
  chooseZero w .zero
    (eqIf (one (parsePR .proof) p) (inc .zero)
      (chooseZero (sub t (one capPR (.proj 1))) .zero (inc .zero)) (inc .zero))

theorem bounded_iff (r i : M) :
    at2 bounded i r = Z ↔
      (seen r i ≠ Z → Parsed .proof (G (P (seen r i))) ∧
        spread (P (at1 heightPR (G (P (seen r i))))) (S i) ≤ₚ at1 capPR r) := by
  let v := push i (push r Fin.elim0)
  have v0 : v 0 = i := rfl
  have v1 : v 1 = r := rfl
  let w := seen r i
  let p := G (P w)
  change eval bounded v = Z ↔ (w ≠ Z → _)
  unfold bounded
  have wv : eval (two scopePR (.proj 0) (.proj 1)) v = w := by
    rw [twoE,Equations.proj,Equations.proj,v0,v1]
    rfl
  have pv : eval (one second (one pred (two scopePR (.proj 0) (.proj 1)))) v = p := by
    rw [oneE,oneE,gE,predE,wv]
  have test : eval (one (parsePR .proof) (one second (one pred (two scopePR (.proj 0) (.proj 1))))) v =
      at1 (parsePR .proof) p := by rw [oneE,pv]
  have yes : eval (inc (.zero : PR 2)) v = O := by rw [incE,Equations.zero]; rfl
  rw [chooseE,wv]
  by_cases live : w = Z
  · rw [live,condZ,Equations.zero]
    exact ⟨fun _ h => False.elim (h rfl),fun _ => rfl⟩
  · rw [condNZ live]
    by_cases parse : Parsed .proof p
    · rw [eqIfSame _ _ _ _ _ (by rw [test,yes]; exact parse),chooseE,subE,twoE,oneE,oneE,
        predE,pv,incE,oneE,Equations.proj,Equations.proj,v0,v1,Equations.zero,yes]
      change cond (spread (P (at1 heightPR p)) (S i) ⊖ₚ at1 capPR r) Z O = Z ↔ _
      by_cases room : spread (P (at1 heightPR p)) (S i) ≤ₚ at1 capPR r
      · rw [show spread (P (at1 heightPR p)) (S i) ⊖ₚ at1 capPR r = Z from room,condZ]
        exact ⟨fun _ _ => ⟨parse,room⟩,fun _ => rfl⟩
      · rw [condNZ room]
        exact ⟨fun q => False.elim (oneNeZero q),fun q => False.elim (room (q live).2)⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [test,yes]; exact parse),yes]
      exact ⟨fun q => False.elim (oneNeZero q),fun q => False.elim (parse (q live).1)⟩

theorem source_zero (r : M) : seen r Z = Z := by
  change result scopeStep r Z = _
  rw [result_at]
  let v := push (Z : M) (push (rows scopeStep r Z) (push r Fin.elim0))
  have v0 : v 0 = Z := rfl
  change eval scopeStep v = _
  rw [scopeStep,chooseE,Equations.proj,v0,condZ,Equations.zero]

theorem root_fuel (p c : M) :
    spread (P (at1 heightPR p)) (S (O : M)) = at1 capPR (roh p c) := by
  rw [cap_eq,pow_spread]
  have posH := pos (height_nonzero p)
  rw [← posH,StockModelCompilerAtlasBounds.spread_first]
  have e : (O : M) ⊕ₚ O = S O := by change O ⊕ₚ S Z = S O; rw [addS,addZ]
  rw [e,predS]

theorem ranks (low : ChildHeight (M:=M)) (p c i : M) (parse : Parsed .proof p) :
    at2 bounded i (roh p c) = Z := by
  let r := roh p c
  change at2 bounded i r = Z
  apply strong_induction bounded r
  intro j ih
  apply (bounded_iff r j).mpr
  intro live
  by_cases z : j = Z
  · rw [z,source_zero] at live
    exact False.elim (live rfl)
  by_cases root : j = O
  · rw [root,StockD4CutReroot.at_root,predS,sndPair]
    exact ⟨parse,(by rw [root_fuel p c]; exact leR _)⟩
  obtain ⟨hp,hb,hj⟩ := StockModelCompilerAtlasBounds.parent j z root
  let u := F (at1 halves j)
  let a := G (at1 halves j)
  have hu : u <ₚ j := by rw [hj]; exact child_later_address u a hp
  have link : seen r j = cond (seen r u) Z (at2 stateChildPR (P (seen r u)) a) := by
    unfold seen
    conv => lhs; arg 2; rw [hj]
    exact StockModelScopeChild.exact r u a hb hp
  have prev : seen r u ≠ Z := by
    intro z0
    rw [link,z0,condZ] at live
    exact live rfl
  have here : seen r j = at2 stateChildPR (P (seen r u)) a := by rw [link,condNZ prev]
  obtain ⟨owner,paid⟩ := (bounded_iff r u).mp (ih u hu) prev
  let v := P (seen r u)
  have w : pairN (F v) (G v) = v := StockPairRaw.pair_eta v
  have picked := low (G v) (F v) a owner hb
  change at2 stateChildPR (pairN (F v) (G v)) a ≠ Z → _ at picked
  rw [w] at picked
  have here' : seen r j = at2 stateChildPR v a := here
  have got := picked (here' ▸ live)
  rw [← here'] at got
  obtain ⟨parseChild,_,drop⟩ := got
  refine ⟨parseChild,?_⟩
  have step : S (P (at1 heightPR (G (P (seen r j))))) ≤ₚ
      P (at1 heightPR (G (P (seen r u)))) := by
    rw [pos (height_nonzero _)]
    rw [← pos (height_nonzero (G v))] at drop
    exact lePred drop
  have q := child_fits (at1 capPR r) u _ _ a hb paid step
  have j' : j = child u a := hj
  rw [← j'] at q
  exact q

theorem ready (low : ChildHeight (M:=M)) (p c : M) (parse : Parsed .proof p) :
    readiness (roh p c) := by
  let r := roh p c
  intro i fits live
  have prev := (bounded_iff r i).mp (ranks low p c i parse) live
  constructor
  · intro z
    rw [z,source_zero] at live
    exact live rfl
  · intro a bit h
    let v := P (seen r i)
    have w : pairN (F v) (G v) = v := StockPairRaw.pair_eta v
    have picked := low (G v) (F v) a prev.1 bit
    change at2 stateChildPR (pairN (F v) (G v)) a ≠ Z → _ at picked
    rw [w] at picked
    obtain ⟨_,code,drop⟩ := picked h
    refine ⟨?_,code⟩
    apply address_fits (at1 capPR r) (child i a)
      (P (at1 heightPR (G (P (at2 stateChildPR v a)))))
    apply child_fits _ i _ _ a bit prev.2
    rw [pos (height_nonzero _)]
    rw [← pos (height_nonzero (G v))] at drop
    exact lePred drop

#print axioms ranks
#print axioms ready
end Aperture.PRA.StockD4InferHeapReady
