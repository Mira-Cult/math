import AddressModelOrderCore
import ArithmeticCoding.LeastReceipt
import NativeDependencyWellFounded
import RawSourceOrder
import MarkerPathSound
import TraversalObservations
import NativeReceiptRelationalProof
import NativeReceiptAlignment

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
def earlier (p : PR 2) (n q : M) := at2 (earlierAccept p) n q

theorem earlierZero (p : PR 2) (q : M) : earlier p Z q=Z := by
  unfold earlier at2 earlierAccept
  rw [Equations.recZ,Equations.zero]

theorem earlierStep (p : PR 2) (n q : M) :
    earlier p (S n) q=
      if earlier p n q=Z then if at2 p n q=O then O else Z else O := by
  unfold earlier at2 earlierAccept
  rw [Equations.recS]
  simp only [chooseModel,eqIfModel,twoE,constantModel,Equations.proj,Equations.zero,Aperture.PRA.push,
    Fin.cases_zero]
  rfl

theorem earlierAt (p : PR 2) (n q : M) (h : at2 p n q=O) : earlier p (S n) q=O := by
  rw [earlierStep,h]
  split <;> simp

theorem earlierMono (p : PR 2) (n m q : M) (h : earlier p n q≠Z) (le : n≤ₚ m) :
    earlier p m q≠Z := by
  refine Model.induction (fun m=>n≤ₚ m → earlier p m q≠Z)
    (by unfold LEq earlier; pra_matrix) ?_ ?_ m le
  · intro h0
    have e : n=Z := by simpa [LEq,subZ] using h0
    exact e ▸ h
  · intro j ih lj
    rcases ltOrEq lj with l|rfl
    · have e := ih (lePred l)
      rw [earlierStep,ite_eq_right e]
      exact Equations.nz _
    · exact h

theorem earlierSound (p : PR 2) (n q : M) (h : earlier p n q=Z) :
    ∀ k, k<ₚ n → at2 p k q≠O := by
  intro k hk e
  have h' := earlierAt p k q e
  exact earlierMono p (S k) n q (h' ▸ Equations.nz _) hk h

theorem leastModel (p : PR 2) (n q : M) :
    at2 (leastAccept p) n q=O ↔ at2 p n q=O ∧ earlier p n q=Z := by
  unfold leastAccept earlier at2
  simp only [eqIfModel,chooseModel,constantModel,Equations.zero]
  have e1 : (lit 1:M)=O := rfl
  rw [e1]
  have nz : (O:M)≠Z := Equations.nz _
  by_cases e : eval p (push n (push q Fin.elim0))=O <;>
    by_cases f : eval (earlierAccept p) (push n (push q Fin.elim0))=Z <;>
    simp [e,f,Ne.symm nz]

#print axioms earlierSound
#print axioms leastModel
end NativeLongAsk.OrderSemantic.ModelAddress

/-! A bounded accepted word of genuine numerical source receipts
produces an actual nonempty source computation in an arbitrary model,
not just a host-path witness. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace NativeQuery.PathReachability
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder NativeQuery.DependencyWellFounded
open Aperture.MarkerAddress Aperture.MarkerAddress.Model
open FiniteOrderAnalysis.HenkinReachability
noncomputable section
variable {B : Base}
open Aperture.PRA
open Aperture.Code
open Aperture.PRA.Rows

def current (w q i : Q B) := Aperture.PRA.P (ckAt sourceI i w q)

theorem currentSeen {Y : Type} {a : Y → Assign.Map} {i : Y → Q B}
    (hr : Rich a) (ti : Term a i) (w q : Q B) : Term a (fun y=>current w q (i y)) := by
  have x := termPRA3 (prefixStatusPR sourceI) ti (Term.fixed hr w) (Term.fixed hr q)
  have e : (fun y => Aperture.PRA.at1 Aperture.Code.pred (Aperture.PRA.at3 (prefixStatusPR sourceI) (i y) w q)) = (fun y=>current w q (i y)) := by
    funext y
    rw [prefixStatusModel]
    rfl
  rw [←e]
  exact termPRA1 Aperture.Code.pred x

theorem currentZero (w q : Q B) : current w q 0=q := by
  unfold current ckAt ckRun
  rw [←praZero,runZ,sndPair,predS]

theorem currentStep {w q : Q B} (h : ck sourceI w q≠Z) {i : Q B}
    (hi : Aperture.PRA.LTh i (width w)) : CStep (current w q i) (current w q (Aperture.PRA.S i)) := by
  have e := ckPrefixStep sourceI w q i hi h
  have nextAlive := ckPrefixLive sourceI w q (Aperture.PRA.S i) hi h
  have ee := acceptedSuccessor (ckAt sourceI i w q) (slot i w) (by rwa [←e])
  rw [←e] at ee
  exact canonicalEdgeStep _ _ ee

attribute [local irreducible] current

theorem acceptedPathReach (w q : Q B) (h : ck sourceI w q≠Z) :
    FiniteOrderAnalysis.HenkinReachability.Reach B CStep q (Aperture.PRA.P (ck sourceI w q)) ∧
    (width w≠Z → StrictReach B CStep q (Aperture.PRA.P (ck sourceI w q))) := by
  let K (i : Q B) := i≤width w → FiniteOrderAnalysis.HenkinReachability.Reach B CStep q (current w q i) ∧
    (i≠0 → StrictReach B CStep q (current w q i))
  have kv : Predicate B K := by
    have hr := root.next .nat
    have i := Term.here B base
    have u := currentSeen hr i w q
    have q' := Term.fixed hr q
    exact Form.arr (seenLe i (Term.fixed hr (width w)))
      (Form.conj (reachSeen (stepSeen B) hr q' u)
        (Form.arr (same i (Term.fixed hr 0)).neg (strictReachSeen (stepSeen B) hr q' u)))
  have inv : ∀ i,K i := by
    apply inductionQ kv
    · change (0:Q B)≤width w → _
      intro _; rw [currentZero]
      exact ⟨FiniteOrderAnalysis.HenkinReachability.refl (B:=B) (R:=CStep) _,fun h=>False.elim (h rfl)⟩
    · intro i ih
      change Numerics.S i ≤ width w → _
      intro hi
      have ilt : i<width w := hi
      have hstep := currentStep (i:=i) h ((praLtBridge _ _).mpr ilt)
      rw [praSucc] at hstep
      have prev := ih (lt_le ilt)
      have hn : FiniteOrderAnalysis.HenkinReachability.Reach B CStep (current w q i) (current w q (Numerics.S i)) := FiniteOrderAnalysis.HenkinReachability.edge (B:=B) (R:=CStep) hstep
      refine ⟨FiniteOrderAnalysis.HenkinReachability.trans (B:=B) (R:=CStep) prev.1 hn,fun _=>?_⟩
      by_cases ez : i=0
      · subst i
        refine ⟨current w q (Numerics.S 0),?_,FiniteOrderAnalysis.HenkinReachability.refl (B:=B) (R:=CStep) _⟩
        simpa only [currentZero] using hstep
      · obtain ⟨z,hz,hr⟩ := prev.2 ez
        exact ⟨z,hz,FiniteOrderAnalysis.HenkinReachability.trans (B:=B) (R:=CStep) hr hn⟩
  have e : FiniteOrderAnalysis.HenkinReachability.Reach B CStep q (current w q (width w)) ∧ (width w≠0 → StrictReach B CStep q (current w q (width w))) := inv (width w) (le_refl _)
  unfold current at e
  rw [←ckWidth] at e
  simpa only [praZero] using e

#print axioms currentStep
#print axioms acceptedPathReach
end
end NativeQuery.PathReachability

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape
open Aperture.Bridge Aperture.Code
open NativeLongAsk.ReceiptProofPlan.Numeric

/-- Fixed-shape syntactic test on the actual historical numerical
term coding; annotations are intentionally ignored. -/
def shapeCheck (s : Shape) : PR 1 :=
  let n : PR 1 := .proj 0
  let tag := tagPR n
  let l := leftOfPR n
  let r := rightOfPR n
  match s with
  | .var i => andPR (eqBit tag (constant 0)) (eqBit (one halfPR l) (constant i))
  | .lam b => andPR (eqBit tag (constant 1)) (one (shapeCheck b) r)
  | .app f a => andPR (eqBit tag (constant 2)) (andPR (one (shapeCheck f) l) (one (shapeCheck a) r))
  | .gen b => andPR (eqBit tag (constant 3)) (one (shapeCheck b) r)
  | .spec f => andPR (eqBit tag (constant 4)) (one (shapeCheck f) l)
  | .ask f => andPR (eqBit tag (constant 5)) (one (shapeCheck f) l)

theorem shapeCheckExact (s : Shape) (t : Term) :
    unary (shapeCheck s) (termCode t)=1 ↔ shape t=s := by
  induction s generalizing t <;> cases t <;>
    change (shapeCheck _).eval (cons (termCode _) Fin.elim0)=1 ↔ _
  all_goals simp only [shapeCheck,andPR_true,eqBit_true,tagPR_correct,runConstant,runOne,
    runLeftOf,runRightOf,PR.eval,cons,Fin.cases_zero,rawTag_exact,termTag,shape]
  all_goals simp_all [halfPR_correct,rawVar_index,rawBin_left,rawBin_right,
    termCode_var,termCode_lam,termCode_app,termCode_gen,termCode_spec,termCode_ask,
    (forkPR_children _ _).2.1]
  all_goals try simp_all [leftNat,(forkPR_children _ _).2.1]

def tagNumeralPR (tag : Nat) : PR 1 := shapeCheck (S.num tag)

theorem tagNumeralExact (tag : Nat) (t : Term) :
    unary (tagNumeralPR tag) (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode t)=1 ↔
      shape t=S.num tag := by
  rw [←NativeQuery.NativeSourceReceiptExact.termCodeEq]
  exact shapeCheckExact _ _

#print axioms shapeCheckExact
#print axioms tagNumeralExact
end NativeLongAsk.OrderSemantic

set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.TraversalPath
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress
open NativeQuery.RawSourceOrder
open NativeLongAsk.FinitePlan.Numeric

/-- Source paths use the literal status checker with each source receipt
serving as its own canonical selector. Only the labels are projected. -/
def rowLabel {n : Nat} (row : PR n) : PR n :=
  one leftPR (one rightPR (one rightPR (one second row)))

def labelStep : PR 1 :=
  let st : PR 1 := .proj 0
  let w := one first st
  let labels := one second st
  let l := rowLabel (hd w)
  chooseZero w st
    (pair (tl w) (chooseZero l labels (inc (pair l labels))))

def labelScanPR : PR 1 :=
  let w : PR 1 := .proj 0
  one second (two (iterate labelStep) w (pair w .zero))

def lastLabelPR {n : Nat} (w : PR n) : PR n :=
  rowLabel (hd (two (iterate tails) (one pred (one Aperture.PRA.Rows.widthCode w)) w))

def status {n : Nat} (w q : PR n) : PR n := two (checkStatusPR sourceI) w q

def zeroLabel {n : Nat} : PR n := labelReplyPR (.zero : PR n)
def oneLabel {n : Nat} : PR n := labelReplyPR (constant 1 : PR n)
def wordCons {n : Nat} (h t : PR n) : PR n := inc (pair h t)

def testTag {n : Nat} (tag v labels : PR n) : PR n :=
  eqIf tag (constant 0) (andPR (eqBit labels .zero) (one (tagNumeralPR 0) v))
  (eqIf tag (constant 1) (andPR (eqBit labels .zero) (one (tagNumeralPR 1) v))
  (eqIf tag (constant 2) (andPR (eqBit labels (wordCons zeroLabel .zero)) (one (tagNumeralPR 2) v))
  (eqIf tag (constant 3) (andPR (eqBit labels (wordCons zeroLabel .zero)) (one (tagNumeralPR 3) v))
  (eqIf tag (constant 4) (andPR (eqBit labels (wordCons zeroLabel .zero)) (one (tagNumeralPR 4) v))
  (eqIf tag (constant 5) (andPR (eqBit labels (wordCons zeroLabel .zero)) (one (tagNumeralPR 5) v)) .zero)))))

/-- Observe one of the six constructor tags. The least observation
record is canonical even in a nonstandard arithmetic model. -/
def tagAccept : PR 2 :=
  let o : PR 2 := .proj 0
  let q : PR 2 := .proj 1
  let p := one second o
  let k := status p q
  andPR (nonzeroBit k) (testTag (one first o) (one pred k) (one labelScanPR p))

def canonicalTag : PR 2 := leastAccept tagAccept

/-- The packed key is (source,(arity,index)); arity one is used for
the unary power constructor, arity two for binary/indexed children.
Only the actual final selected reply may be the last edge. -/
def childAccept : PR 2 :=
  let p : PR 2 := .proj 0
  let key : PR 2 := .proj 1
  let q := one first key
  let arity := one first (one second key)
  let index := one second (one second key)
  let labels := one labelScanPR p
  let expected := eqIf arity (constant 1) (wordCons oneLabel .zero)
    (wordCons (labelReplyPR index) (wordCons oneLabel .zero))
  allPR [nonzeroBit (status p q),nonzeroBit (one Aperture.PRA.Rows.widthCode p),
    eqBit labels expected,nonzeroBit (lastLabelPR p)]

def canonicalChild : PR 2 := leastAccept childAccept

end NativeLongAsk.OrderSemantic.TraversalPath

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPath
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.MarkerAddress Aperture.MarkerAddress.Model
open NativeQuery.RawSourceOrder NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinReachability
noncomputable section
variable {B : Base}

theorem nonzeroModel {n : Nat} (p : PR n) (xs : Fin n → Q B) :
    Aperture.PRA.eval (nonzeroBit p) xs=O ↔ Aperture.PRA.eval p xs≠Z := by
  unfold nonzeroBit
  rw [chooseModel,numeralModel,Equations.zero]
  have nz : (O:Q B)≠Z := Equations.nz _
  have e : (Aperture.PRA.lit 1:Q B)=O := rfl
  rw [e]
  by_cases h:Aperture.PRA.eval p xs=Z
  · rw [ite_eq_left h]
    exact ⟨fun he=>(nz he.symm).elim,fun hn=>(hn h).elim⟩
  · rw [ite_eq_right h]
    exact ⟨fun _=>h,fun _=>rfl⟩

theorem andModel {n : Nat} (p q : PR n) (xs : Fin n → Q B) :
    Aperture.PRA.eval (andPR p q) xs=O ↔ Aperture.PRA.eval p xs=O ∧ Aperture.PRA.eval q xs=O := by
  unfold andPR
  rw [eqIfModel,numeralModel,Equations.zero]
  have e : (Aperture.PRA.lit 1:Q B)=O := rfl
  rw [e]
  by_cases h : Aperture.PRA.eval p xs=O
  · rw [ite_eq_left h]
    exact ⟨fun e=>⟨h,e⟩,fun e=>e.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun e=>(Equations.nz _ e.symm).elim,fun e=>(h e.1).elim⟩

theorem tagRange {n : Nat} (tag v labels : PR n) (xs : Fin n → Q B)
    (h : Aperture.PRA.eval (testTag tag v labels) xs=O) :
    ∃ k : Nat, k≤5 ∧ Aperture.PRA.eval tag xs=Aperture.PRA.lit k := by
  unfold testTag at h
  simp only [eqIfModel,constantModel,Equations.zero] at h
  split at h
  next e => exact ⟨0,by decide,e⟩
  next _ =>
    split at h
    next e => exact ⟨1,by decide,e⟩
    next _ =>
      split at h
      next e => exact ⟨2,by decide,e⟩
      next _ =>
        split at h
        next e => exact ⟨3,by decide,e⟩
        next _ =>
          split at h
          next e => exact ⟨4,by decide,e⟩
          next _ =>
            split at h
            next e => exact ⟨5,by decide,e⟩
            next _ => exact False.elim (Equations.nz _ h.symm)

theorem leastUnique {p : PR 2} {a b q : Q B}
    (h : at2 (leastAccept p) a q=O) (k : at2 (leastAccept p) b q=O) : a=b := by
  obtain ⟨ha,ah⟩ := (leastModel p a q).mp h
  obtain ⟨hb,bh⟩ := (leastModel p b q).mp k
  by_cases e : a=b
  · exact e
  by_cases ab : a≤b
  · exact False.elim (earlierSound p b q bh a ((praLtBridge _ _).mpr (lt_of_le ab e)) ha)
  · exact False.elim (earlierSound p a q ah b ((praLtBridge _ _).mpr (not_le.mp ab)) hb)

def Tag (q o : Q B) := at2 canonicalTag o q=O
def Child (q arity index p : Q B) := at2 canonicalChild p (pairN q (pairN arity index))=O
def childTarget (q p : Q B) := Aperture.PRA.P (ck sourceI p q)

theorem tagUnique {q a b : Q B} (h : Tag q a) (k : Tag q b) : a=b := leastUnique h k
theorem childUnique {q arity index p s : Q B} (h : Child q arity index p) (k : Child q arity index s) : p=s := leastUnique h k

theorem tagSound {q o : Q B} (h : Tag q o) :
    ck sourceI (Aperture.PRA.G o) q≠Z ∧ ∃ k : Nat, k≤5 ∧ Aperture.PRA.F o=Aperture.PRA.lit k := by
  have ha := (leastModel tagAccept o q).mp h |>.1
  unfold tagAccept at2 at ha
  rw [andModel,nonzeroModel] at ha
  obtain ⟨h,r⟩ := ha
  obtain ⟨n,hn,e⟩ := tagRange _ _ _ _ r
  simp only [status,twoE,oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,gE] at h
  simp only [oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,fE] at e
  exact ⟨h,n,hn,e⟩

theorem childSound {q arity index p : Q B} (h : Child q arity index p) :
    ck sourceI p q≠Z ∧ Aperture.PRA.Rows.width p≠Z := by
  have ha := (leastModel childAccept p (pairN q (pairN arity index))).mp h |>.1
  unfold childAccept at2 at ha
  rw [allModel] at ha
  have s := ha (nonzeroBit (status (.proj 0) (Aperture.Code.one Aperture.Code.first (.proj 1)))) (by simp)
  have w := ha (nonzeroBit (Aperture.Code.one Aperture.PRA.Rows.widthCode (.proj 0))) (by simp)
  rw [nonzeroModel] at s w
  simp only [status,twoE,oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,fE,fstPair] at s
  simp only [oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero] at w
  change at2 (checkStatusPR sourceI) p (Aperture.PRA.F (pairN q (pairN arity index)))≠Z at s
  rw [fstPair] at s
  exact ⟨s,w⟩

theorem childRun {q arity index p : Q B} (h : Child q arity index p) :
    StrictReach B NativeLongAsk.FinitePlan.Numeric.CStep q (childTarget q p) :=
  let s := childSound h
  (NativeQuery.PathReachability.acceptedPathReach p q s.1).2 s.2

#print axioms tagSound
#print axioms childSound
#print axioms childRun
end
end NativeLongAsk.OrderSemantic.TraversalPath
