import AddressedCPSLogicalRelation
import NativeOracleStep

/-! Actual suspended Church-pair recursor. Its stored computation is
never evaluated when a pair is advanced: both projections only
normalize privately to a numeral and a CPS value. -/
namespace NativeQuery.NativeStoredRecursor
open NativeLongAsk NativeLazyReceipt NativeStreamTrace NativeAnnotationErasure
open NativeCPSRuntime NativeSelectedSemantics AddressedCPSLogicalRelation
open Aperture.Pure.Oracle (Data Job Run)

abbrev Fst := pairFstTerm CN CN
abbrev Snd := pairSndTerm CN CN

def stepFn (h p : Term) : Term :=
  .lam CN (bindRaw (.app (h.ren (·+1)) ((Fst p).ren (·+1)))
    (.lam CN (.app (.var 0) (.var 1))))

def stepBody (h p : Term) : Term :=
  rawPair CN CN (rawSucc (Fst p)) (bindRaw (Snd p) (stepFn h p))

def step (h : Term) : Term := .lam CN (stepBody (h.ren (·+1)) (.var 0))

def start (z : Term) : Term := rawPair CN CN (numeral 0) (etaRaw z)

def recRaw (z h n : Term) : Term :=
  Snd (.app (.app (.spec n CN) (step h)) (start z))

variable {r : Nat → Nat} {S : Nat → Term → Prop} {F : Nat → Term → Prop}
  {R : Candidate} {dZ dH : Data}

def Stored (r : Nat → Nat) (S : Nat → Term → Prop) (F : Nat → Term → Prop)
    (R : Candidate) (dZ dH : Data) (n : Nat) (p : Term) : Prop :=
  Value p ∧ ShapeNumRep n (Fst p) ∧
    ∃ m, Silent (Snd p) m ∧ Value m ∧ Comp r S F R (.iter dZ dH n) m

theorem storedPair {n x y : _} (hx : ShapeNumRep n x)
    (hy : Value y) (hc : Comp r S F R (.iter dZ dH n) y) :
    Stored r S F R dZ dH n (rawPair CN CN x y) := by
  refine ⟨.gen _ _,?_,?_⟩
  · obtain ⟨xr,⟨xv,ex,hxv⟩,eshape⟩ := hx
    have ht : Silent (Fst (rawPair CN CN xr y)) xv := silentTrans (rawPairUnroll CN CN xr y CN (.lam _ _))
      (selectFst ex hxv.1 (.refl _) hy)
    exact ⟨_,⟨xv,ht,hxv⟩,by simp [Fst,pairFstTerm,rawPair,shape,shapeRen,shapeTyRen,eshape]⟩
  · obtain ⟨xv,ex,hxv⟩ := hx.reduce
    exact ⟨y,silentTrans (rawPairUnroll CN CN x y CN (.lam _ _))
      (selectSnd ex hxv.value (.refl _) hy),hy,hc⟩

theorem stepFnSub (h p : Term) (env : Nat → Term) :
    (stepFn h p).sub env = stepFn (h.sub env) (p.sub env) := by
  unfold stepFn
  simp only [Term.sub,bindRawSub,Term.upSub]
  rw [termSubLift,termSubLift,pairFstSub]
  rfl

theorem stepBodySub (h p : Term) (env : Nat → Term) :
    (stepBody h p).sub env = stepBody (h.sub env) (p.sub env) := by
  simp [stepBody,rawPairSub,rawSuccSub,pairFstSub,pairSndSub,bindRawSub,stepFnSub]

theorem stepApply (h p : Term) (hp : Value p) :
    Silent (.app (step h) p) (stepBody h p) := by
  have e : (stepBody (h.ren (·+1)) (.var 0)).plug p = stepBody h p := by
    unfold Term.plug
    rw [stepBodySub,←Term.plug,plugLift]
    rfl
  exact e ▸ silentBeta _ _ hp

theorem stepFnApply (h p x : Term) (hx : Value x) :
    Silent (.app (stepFn h p) x)
      (bindRaw (.app h (Fst p)) (.lam CN (.app (.var 0) (x.ren (·+1))))) := by
  unfold stepFn
  have e : (bindRaw (.app (h.ren (·+1)) ((Fst p).ren (·+1)))
      (.lam CN (.app (.var 0) (.var 1)))).plug x =
      bindRaw (.app h (Fst p)) (.lam CN (.app (.var 0) (x.ren (·+1)))) := by
    unfold Term.plug
    rw [bindRawSub]
    simp only [Term.sub]
    rw [←Term.plug,plugLift,←Term.plug,plugLift]
    rfl
  exact e ▸ silentBeta _ _ hx

theorem storedAdvance {n p h : _}
    (hp : Stored r S F R dZ dH n p) (hh : Value h)
    (hH : arrowCandidate r S F numeralCandidate (arrowCandidate r S F R R) dH h) :
    Stored r S F R dZ dH (n+1) (stepBody h p) := by
  obtain ⟨hv,hix,m,hm,hM,hc⟩ := hp
  obtain ⟨ix,his,hI⟩ := hix.reduce
  have hi : Comp r S F (arrowCandidate r S F R R) (.invoke dH (.num n)) (.app h (Fst p)) :=
    (hH (.num n) ix hI.value ⟨n,rfl,hI⟩).prepend (fun i => (.ofSilent his : RunsTo r i (Fst p) i ix).appR h hh)
  have hbase : Comp r S F R (.iter dZ dH n) (Snd p) := hc.prepend (fun i => .ofSilent hm)
  have hnext : Comp r S F R (.iter dZ dH (n+1)) (bindRaw (Snd p) (stepFn h p)) := by
    apply compBind hbase
    intro d v hd hV hR
    have ha : Comp r S F R (.advance dH n d)
        (bindRaw (.app h (Fst p)) (.lam CN (.app (.var 0) (v.ren (·+1))))) := by
      apply compBind hi
      intro f u hf hu hF
      have hcall := hF d v hV hR
      have eh : (Term.app (.var 0) (v.ren (·+1))).plug u = .app u v := by
        unfold Term.plug
        change Term.app u ((v.ren (·+1)).plug u) = _
        rw [plugLift]
      exact ⟨_,hcall.prepend (fun i => .ofSilent (eh ▸ silentBeta _ _ hu)),
        fun _ hy => Run.advance hf hy⟩
    exact ⟨_,ha.prepend (fun i => .ofSilent (stepFnApply h p v hV)),
      fun _ hy => Run.step hd hy⟩
  apply storedPair _ (.lam _ _) hnext
  exact rawPRShapeRep (.succ : Aperture.Bridge.PR 1)
    (fun _ => Fst p) (fun _ => n) (fun _ => hix)

theorem storedInitial {z : Term} (hz : Value z) (hZ : R dZ z) :
    Stored r S F R dZ dH 0 (start z) := by
  apply storedPair _ (.lam _ _)
    (compEta Run.base (.introValue hz hZ))
  exact (canonicalNumRep 0).shapeRep

theorem storedIterate {z h : Term} (hz : Value z) (hZ : R dZ z)
    (hh : Value h)
    (hH : arrowCandidate r S F numeralCandidate (arrowCandidate r S F R R) dH h)
    (n : Nat) :
    ∃ p, ValueIteration (step h) n (start z) p ∧ Stored r S F R dZ dH n p := by
  induction n with
  | zero => exact ⟨_,.zero _ (.gen _ _),storedInitial hz hZ⟩
  | succ n ih =>
    obtain ⟨p,hp,hs⟩ := ih
    have ha := storedAdvance hs hh hH
    exact ⟨_,.succ hp (stepApply h p hs.1) ha.1,ha⟩

theorem recRawComp {z h num : Term} (hz : Value z) (hZ : R dZ z)
    (hh : Value h)
    (hH : arrowCandidate r S F numeralCandidate (arrowCandidate r S F R R) dH h)
    {n : Nat} (hn : ShapeNumRep n num) :
    Comp r S F R (.iter dZ dH n) (recRaw z h num) := by
  obtain ⟨p,hp,hs⟩ := storedIterate hz hZ hh hH n
  obtain ⟨q,hq,eq⟩ := shapeNumEliminate hn CN (.lam _ _) (.gen _ _) hp
  obtain ⟨_,_,m,hm,hM,hc⟩ := hs
  have he : shape (Snd q) = shape (Snd p) := by simp [Snd,pairSndTerm,shape,eq]
  have hcomp : Comp r S F R (.iter dZ dH n) (Snd q) :=
    (hc.prepend (fun i => .ofSilent hm)).congr he
  exact hcomp.prepend (fun i => .ofSilent (silentAppL (silentSpec hq CN) _))

theorem stepSub (h : Term) (env : Nat → Term) :
    (step h).sub env = step (h.sub env) := by
  unfold step
  simp only [Term.sub,stepBodySub,Term.upSub]
  rw [termSubLift]

theorem startSub (z : Term) (env : Nat → Term) :
    (start z).sub env = start (z.sub env) := by
  simp [start,rawPairSub,canonicalNumeralSub,etaRawSub]

theorem recRawSub (z h n : Term) (env : Nat → Term) :
    (recRaw z h n).sub env = recRaw (z.sub env) (h.sub env) (n.sub env) := by
  simp [recRaw,pairSndSub,Term.sub,stepSub,startSub]

open NativeTypedBuilders NativeChurchBuilders AddressedTypeTranslation

set_option linter.unusedSimpArgs false in
theorem recTermShape {g κ Γ a}
    (z : Tm g κ Γ a) (h : Tm g κ Γ (.arr CN (M (.arr a (M a)))))
    (n : Tm g κ Γ CN) (ha : NativeLongAsk.FinitePlan.Numeric.RawLongTy
      (g+2) (context g κ) a 0) :
    shape (NativeChurchBuilders.recN z h n ha).term = shape (recRaw z.term h.term n.term) := by
  unfold NativeChurchBuilders.recN
  rw [sndTerm]
  simp only [iterate,Tm.app,Tm.spec,Tm.lam,mkPairTerm,numeralBuilderTerm,bindShape,etaShape]
  simp only [recRaw,step,start,stepBody,stepFn,Fst,Snd,rawPair,pairSndTerm,pairFstTerm,
    rawSucc,etaRaw,bindRaw,kRaw,shape,shapeRen,shapeTyRen]
  -- Casted projections and CPS combinators nested under stored values.
  simp only [Tm.term,Tm.weak,Tm.rename,Tm.var,NativeChurchBuilders.succNum,
    NativeTypeWeakening.weakenType,iterate,Tm.app,Tm.spec,Tm.gen,Tm.lam,
    fstTerm,sndTerm,shape,shapeRen,shapeTyRen]
  simp only [bindShape,etaShape,bindRaw,etaRaw,kRaw,sndTerm,pairFstTerm,pairSndTerm,shape,shapeRen,shapeTyRen]

#print axioms recRawSub
#print axioms recTermShape
#print axioms storedAdvance
#print axioms recRawComp
#print axioms stepApply
#print axioms stepFnApply
end NativeQuery.NativeStoredRecursor
