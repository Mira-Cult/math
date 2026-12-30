import NativeCanonicalArrow
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem canonIter (k : Q B) : Canon .term (iterBuild k) := by
  let P (k : Q B) := Canon .term (iterBuild k)
  have hP : Predicate B P := witnessCanon (root.next _) .term (termPRA1 iterBuildPR (Term.here B _))
  apply inductionQ hP
  · change Canon .term (iterBuild (0:Q B))
    rw [← praZero,iterBuildZero]; exact canonTermVar _
  · intro i ih
    change Canon .term (iterBuild i) at ih
    change Canon .term (iterBuild (Numerics.S i))
    rw [← praSucc,iterBuildNext]
    exact canonTermApp _ _ (canonTermVar _) ih

private theorem var0CodeOne : var0Code = 1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem arrow0Code275 : arrow0Code = 275 := by decide

theorem canonLitOne : Canon .ty (Aperture.PRA.lit 1 : Q B) := by
  have e : (Aperture.PRA.lit 1 : Q B) = varN Aperture.PRA.Z := by
    rw [← var0CodeOne]
    unfold var0Code
    rw [← modelForkLit]
    unfold varN
    rw [show (dbl (Aperture.PRA.Z:Q B)) = Aperture.PRA.Z from by unfold dbl; rw [Aperture.PRA.addZ]]
    rfl
  rw [e]
  exact canonTyVar _

theorem canonLit275 : Canon .ty (Aperture.PRA.lit 275 : Q B) := by
  have eq : (Aperture.PRA.lit 275 : Q B) =
      ctor2 (Aperture.PRA.lit 1) (Aperture.PRA.lit 1) 1 := by
    unfold ctor2 ctor1
    rw [modelAtomLit,modelForkLit,modelForkLit]
    rw [← var0CodeOne]
    exact congrArg Aperture.PRA.lit arrow0Code275.symm
  rw [eq]
  exact canonTyArrow _ _ canonLitOne canonLitOne

theorem canonNum (k : Q B) : Canon .term (numN (iterBuild k)) :=
  canonTermGen _ _ canonKindStar (canonTermLam _ _ canonLit275 (canonTermLam _ _ canonLitOne (canonIter k)))

def AskedC (D : Nat) (f : Q B) := ∀ t, Canon .term t → AskShape t f → CComp D t

theorem witnessAskedC {Y : Type} {a : Y → Assign.Map} {D : Y → Nat} {f : Y → Q B}
    (rich : Rich a) (d : Atom a (.set .nat) D) (tf : Term a f) :
    Form B.table a (fun y => AskedC (D y) (f y)) := by
  apply allQ
  apply Form.arr
  · exact witnessCanon (fun t n => (rich t n).old) .term (Term.here B _)
  · apply Form.arr
    · exact witnessAskShape (fun t n => (rich t n).old) (Term.here B _) tf.old
    · exact witnessRelComp (canonicalCompRelation B) (fun t n => (rich t n).old) d.old (Term.here B _)

theorem compAskCanonical (C D E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrC C D f)
    (hC : ∀ k a : Q B, Canon .term a → ChurchTask k a → setMem B C a)
    (f : Q B) (hf : CComp E f) : AskedC D f := by
  apply relCompInduct (canonicalCompRelation B) E (fun f : Q B => AskedC D f) _ _ _ f hf
  · exact witnessAskedC (root.next _) (Atom.fixed (.set .nat) D).old (Term.here B _)
  · intro f hv hm t hct ht
    have ha := (hE f).mp hm
    apply relCompStep (canonicalCompRelation B) D t
    · let k : Q B := Aperture.PRA.Z
      let a := numN (iterBuild k)
      exact ⟨appN f a,hct,canonTermApp _ _ hv.1 (canonNum k),taskReply t _ f a k ht (appShape _ _) hv.2 (churchExists k)⟩
    · intro u hu
      rcases askTaskCases t f u ht hu.2.2 with ⟨_,a,k,hch,hshape⟩|⟨g,hg,_⟩
      · have hc := (canonAppIn u f a hu.2.1 hshape).2
        exact ha.2 a ⟨hc,churchValue k a hch⟩ (hC k a hc hch) u hu.2.1 hshape
      · exact False.elim (valueNoTaskStep f hv.2 g hg)
  · intro f hs ih t hct ht
    obtain ⟨g,hg⟩ := hs
    have hnv : ¬ ValueN f := fun he => valueNoTaskStep f he g hg.2.2
    apply relCompStep (canonicalCompRelation B) D t
    · exact ⟨askN g,hct,canonTermAsk _ hg.2.1,taskAskContext t _ f g ht (askShape g) hg.2.2⟩
    · intro u hu
      rcases askTaskCases t f u ht hu.2.2 with ⟨hv,_⟩|⟨g,hg,hshape⟩
      · exact False.elim (hnv hv)
      · have ca := (canonAskFields t hct ht.1).1
        have cb := (canonAskFields u hu.2.1 hshape.1).1
        rw [ht.2] at ca; rw [hshape.2] at cb
        exact ih g ⟨ca,cb,hg⟩ u hu.2.1 hshape

#print axioms canonNum
#print axioms compAskCanonical
end
end NativeLongAsk.FinitePlan.Numeric
