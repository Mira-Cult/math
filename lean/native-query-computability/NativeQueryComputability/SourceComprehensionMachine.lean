import NativeQueryComputability.SourceComprehensionEvents
import NativeQueryComputability.SourceExchangeCompilerMachine
import NativeQueryComputability.SourceExchangeLeaf
/-! Computability of the final two source inference leaves, using the
actual Exchange compiler and exact comprehension templates. -/
namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents NativeQuery.SourceNumberEvents
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceSignatureComputable
open NativeQuery.SourceEventComputable NativeQuery.SourceStableMachine
open NativeQuery.SourceWalkFinish NativeQuery.SourceWalkState NativeQuery.SourceAxiomEvents
open NativeQuery.FrameAddressMachine (History)
open NativeQuery.AddressedTypeCoding
open Aperture.ComputabilityBridge Aperture.ComputabilityBridge.CanonicalStockCoding
open Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

variable {X : Type} [Primcodable X]
theorem levelC {t : X→SortTy} (ht : Computable t) : Computable (fun x=>(t x).level) := Computable.encode.comp ht
theorem forSetC {t : X→SortTy} {i j : X→Nat} (ht : Computable t) (hi : Computable i) (hj : Computable j) :
    Computable (fun x=>forSetEnv (t x) (i x) (j x)) :=
  (ht.pair ((Computable.const 0).pair (Computable.option_some.comp hi))).pair
    (ht.pair ((Computable.const 0).pair (Computable.option_some.comp hj)))
theorem twoC {t : X→SortTy} (ht : Computable t) : Computable (fun x=>twoEnv (t x)) :=
  (ht.pair (Computable.const (0,none))).pair (ht.pair (Computable.const (1,none)))
theorem transportC {t : X→SortTy} {n i j f x k : X→Nat} {h : X→History}
    (ht : Computable t) (hn : Computable n) (hi : Computable i) (hj : Computable j) (hh : Computable h)
    (hf : Computable f) (hx : Computable x) (hk : Computable k) :
    Computable (fun y=>transportEvents (t y) (n y) (i y) (j y) (h y) (f y) (x y) (k y)) := by
  let p:=Computable.fst.comp (compilePlanComputable.comp (forSetC ht hi hj) hn)
  exact bindC (Computable.snd.comp (Computable.snd.comp p)) (Computable.const G)
    (emitCodeComputable.comp (hh.pair (hf.pair hx)) (Computable.fst.comp p))
    (callC (plusC hk 1) (Computable.const 0))
theorem pairRouteC {a b : X→Ty} {p q : X→Events} (ha : Computable a) (hb : Computable b)
    (hp : Computable p) (hq : Computable q) : Computable (fun x=>pairRouteE (a x) (b x) (p x) (q x)) :=
  lamC (biArgC ha hb) (Computable.const G) (bindC (fnC ha hb) (Computable.const G)
    (lamC ha hb hp) (bindC (fnC hb ha) (Computable.const G) (lamC hb ha hq)
      (bindC (dualC (fnC hb ha)) (Computable.const G) (Computable.const (callE 2 1)) (Computable.const (callE 0 1)))))
theorem prependC {h : X→History} (hh : Computable h) : Computable (fun x=>(0,0)::h x) := Computable.list_cons.comp (Computable.const (0,0)) hh
theorem positiveGuardC {t : X→SortTy} {n : X→Nat} {h : X→History}
    (ht : Computable t) (hn : Computable n) (hh : Computable h) :
    Computable (fun x=>positiveGuardE (t x) (n x) (h x)) := by
  let j:=levelC ht
  let p:=compilePlanComputable.comp (twoC ht) hn
  let p1:=Computable.fst.comp p; let p2:=Computable.snd.comp p
  let A:=Computable.fst.comp (Computable.snd.comp p1)
  let B:=Computable.snd.comp (Computable.snd.comp p1)
  let C:=biC A B
  let z0 : Computable (fun _ : X=>0) := Computable.const 0
  let sb {g : X→History} (hg : Computable g) : Computable (fun x=>(2,(t x).level)::g x) := Computable.list_cons.comp ((Computable.const 2).pair j) hg
  let H:=prependC (sb (sb hh))
  let l1:=prependC (prependC H)
  let l2:=prependC (prependC (prependC H))
  let eq:=eqTC j (Computable.const 1) z0
  let Y:=fnC eq C
  let X':=allC j Y
  let v:=emitCodeComputable.comp (l1.pair (Computable.const (2,0))) (Computable.fst.comp p1)
  let w:=emitCodeComputable.comp (l2.pair (Computable.const (3,0))) (Computable.fst.comp p2)
  exact genC j (methodsC j z0 X') (lamC (stC j z0) (fnC (gdC j z0) X')
    (lamC (gdC j z0) X' (genC j (methodsC j z0 Y) (lamC (stC j z0) (fnC (gdC j z0) Y)
      (lamC (gdC j z0) Y (lamC eq C (pairRouteC A B v w)))))))

theorem universalC {s : X→Nat} {a : X→Ty} {p : X→Events}
    (hs : Computable s) (ha : Computable a) (hp : Computable p) :
    Computable (fun x=>universalE (s x) (a x) (p x)) := by
  let j:=Computable.pred.comp hs
  let z0 : Computable (fun _ : X=>0) := Computable.const 0
  exact ifEqAny hs 0 (lamC (Computable.const G) ha hp)
    (genC j (methodsC j z0 ha) (lamC (stC j z0) (fnC (gdC j z0) ha) (lamC (gdC j z0) ha hp)))
theorem twinC {a : X→Ty} (ha : Computable a) : Computable (fun x=>twinE (a x)) :=
  bindC (fnC ha ha) (biC ha ha) (lamC ha ha (retC ha (Computable.const 0)))
    (pairC (fnC ha ha) (fnC ha ha) (Computable.const 0) (Computable.const 0))
theorem carryC {a : X→Ty} {s f i : X→Nat} (ha : Computable a) (hs : Computable s) (hf : Computable f) (hi : Computable i) :
    Computable (fun x=>carryE (a x) (s x) (f x) (i x)) :=
  lamC ha ha (bindC (styC ha) ha (callC (plusC hs 1) (plusC hi 1))
    (bindC (jtC ha) ha (lamC (dualC ha) (Computable.const G)
      (bindC (Computable.const (fn G G)) (Computable.const G)
        (Computable.const (lamE G G (callE 1 3))) (callC (plusC hf 4) (Computable.const 0)))) (Computable.const (callE 1 0))))
theorem zeroGuardC {a : X→Ty} (ha : Computable a) : Computable (fun x=>zeroGuardE (a x)) := by
  let G' : Computable (fun _ : X=>G) := Computable.const G
  let B:=biC ha ha; let C:=fnC G' (fnC G' (fnC (jtC G') B)); let D:=fnC G' (styC ha)
  let constN (n : Nat) : Computable (fun _ : X=>n) := Computable.const n
  let q:=bindC (dualC (fnC ha ha)) G' (Computable.const (callE 2 1)) (Computable.const (callE 0 1))
  let r:=bindC (fnC ha ha) G' (carryC ha (constN 5) (constN 2) (constN 4)) q
  let u:=bindC (fnC ha ha) G' (carryC ha (constN 4) (constN 1) (constN 2)) r
  let v:=lamC (biArgC ha ha) G' u
  let w:=lamC (jtC G') B v
  let y:=lamC G' (fnC (jtC G') B) w
  let z:=lamC G' (fnC G' (fnC (jtC G') B)) y
  let p:=lamC D C z
  exact bindC (fnC D C) C p (Computable.const (callE 0 1))
theorem handlerC {a b c : X→Ty} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable (fun x=>Comprehension.handler (a x) (b x) (c x)) := fnC ha (fnC hb (dualC hc))
theorem deliverC {j : X→Nat} {operand raw st gd cert : X→Ty} {s d b : X→Events}
    (hj : Computable j) (ho : Computable operand) (hr : Computable raw)
    (hs : Computable st) (hg : Computable gd) (hc : Computable cert)
    (hp : Computable s) (hq : Computable d) (hw : Computable b) :
    Computable (fun x=>deliverE (j x) (operand x) (raw x) (st x) (gd x) (cert x) (s x) (d x) (b x)) := by
  let G' : Computable (fun _ : X=>G) := Computable.const G
  let H:=handlerC hs hg hc
  let c1:=bindC (dualC hc) G' (Computable.const (callE 0 3)) (Computable.const (callE 0 3))
  let c2:=bindC (fnC hg (dualC hc)) G' (Computable.const (callE 0 3)) c1
  let c3:=bindC H G' (specC hj ho H (retC (allPrim.to_comp.comp hj hr) (Computable.const 3))) c2
  exact bindC hs G' hp (bindC hg G' hq (bindC hc G' hw c3))

theorem universalTC {s : X→SortTy} {a : X→Ty} (hs : Computable s) (ha : Computable a) :
    Computable (fun x=>universalT (s x) (a x)) := by
  refine (ifEqAny (levelC hs) 0 (fnC (Computable.const G) ha) (allC (Computable.pred.comp (levelC hs)) ha)).of_eq ?_
  intro x
  cases s x <;> rfl
theorem tyC {a : X→Fm} (ha : Computable a) : Computable (fun x=>ty (a x)) := formulaTypePrim.to_comp.comp ha
theorem gapFormulaC {s : X→SortTy} {n : X→Nat} {a : X→Fm} (hs : Computable s) (hn : Computable n) (ha : Computable a) :
    Computable (fun x=>(a x).lift (.set (s x)) (n x)) :=
  applyFormulaPrim.to_comp.comp (hs.pair (hn.pair (Computable.const none))) ha
theorem bodyC {s : X→SortTy} {a : X→Fm} (hs : Computable s) (ha : Computable a) :
    Computable (fun x=>Comprehension.body (s x) (a x)) := by
  let j:=levelC hs
  let z0 : Computable (fun _ : X=>0) := Computable.const 0
  let A:=tyC (gapFormulaC hs z0 ha)
  have sp:=universalTC hs (biC (longPrim.to_comp.comp j z0) A)
  refine (handlerC (stC j z0) (gdC j z0) sp).of_eq ?_
  intro x
  simp only [Comprehension.body]
  congr 1
  unfold specFormula
  change _=universalT (s x) (biT (ty (.mem (s x) (Tm.var0 (s x)) (.setVar (s x) 0))) (ty ((a x).lift (.set (s x)) 0)))
  rw [Comprehension.atom]
theorem consumerC {s : X→SortTy} {a : X→Fm} (hs : Computable s) (ha : Computable a) :
    Computable (fun x=>Comprehension.consumer (s x) (a x)) := allPrim.to_comp.comp (levelC hs) (bodyC hs ha)
theorem stableAtC {s : X→SortTy} {a : X→Fm} (hs : Computable s) (ha : Computable a) :
    Computable (fun x=>Comprehension.stableAt (s x) (a x)) := universalTC hs (styC (tyC ha))
theorem evidenceAtC {s : X→SortTy} {a : X→Fm} (hs : Computable s) (ha : Computable a) :
    Computable (fun x=>Comprehension.evidenceAt (s x) (a x)) := universalTC hs (biC (tyC ha) (tyC ha))
def sortPred (s : SortTy) : SortTy := match s with | .nat=>.nat | .set t=>t
theorem readSortC {n : X→Nat} (hn : Computable n) : Computable (fun x=>readSort (n x)) :=
  ((Primrec.option_casesOn (Primrec.decode (α:=SortTy)) (Primrec.const SortTy.nat) Primrec₂.right).to_comp.comp hn).of_eq fun x=>by
    unfold readSort;cases Encodable.decode (α:=SortTy) (n x) <;> rfl
theorem sortPredC {s : X→SortTy} (hs : Computable s) : Computable (fun x=>sortPred (s x)) := by
  refine (readSortC (Computable.pred.comp (levelC hs))).of_eq ?_
  intro x
  cases s x with
  | nat=>
    simpa only [SortTy.level,Nat.pred_zero,sortPred] using readSortExact .nat
  | set t=>exact readSortExact t
theorem guardAtC {s : X→SortTy} {a : X→Fm} (hs : Computable s) (ha : Computable a) :
    Computable (fun x=>Comprehension.guardAt (s x) (a x)) := by
  let G' : Computable (fun _ : X=>G) := Computable.const G
  let z0 : Computable (fun _ : X=>0) := Computable.const 0
  let z1 : Computable (fun _ : X=>1) := Computable.const 1
  let t:=sortPredC hs; let j:=levelC t
  let C:=biC (tyC ha) (tyC ha)
  let P:=biC (tyC (gapFormulaC t z0 ha)) (tyC (gapFormulaC t z1 ha))
  refine (ifEqAny (levelC hs) 0 (fnC G' (fnC G' (fnC (jtC G') C)))
    (allC j (allC j (fnC (eqTC j z1 z0) P)))).of_eq ?_
  intro x
  cases h:s x with
  | nat=>simp [SortTy.level,Comprehension.atRealGuard]
  | set t=>
    simp [SortTy.level,sortPred,Comprehension.atSetGuard]
    rw [lifted,lifted]
theorem compMethodC {s : X→SortTy} {a : X→Fm} {h : X→History}
    (hs : Computable s) (ha : Computable a) (hh : Computable h) :
    Computable (fun x=>compMethodE (s x) (a x) (h x)) := by
  refine (ifEqAny (levelC hs) 0 (zeroGuardC (tyC ha))
    (positiveGuardC (sortPredC hs) (Computable.encode.comp ha) (prependC hh))).of_eq ?_
  intro x
  cases s x <;> rfl
theorem compIntroC {s : X→SortTy} {a : X→Fm} {h : X→History}
    (hs : Computable s) (ha : Computable a) (hh : Computable h) :
    Computable (fun x=>compIntroE (s x) (a x) (h x)) :=
  universalC (levelC hs) (styC (tyC ha))
    (stableC (enterSortPrim.to_comp.comp (levelC hs) hh) (Computable.encode.comp ha))
theorem compLeafC {s : X→SortTy} {a : X→Fm} {h : X→History} {k : X→Nat}
    (hs : Computable s) (ha : Computable a) (hh : Computable h) (hk : Computable k) :
    Computable (fun x=>compLeafE (s x) (a x) (h x) (k x)) := by
  let C:=consumerC hs ha
  let f:=prependC hh
  let A:=tyC ha
  let G' : Computable (fun _ : X=>G) := Computable.const G
  let D:=deliverC (levelC hs) A (bodyC hs ha) (stableAtC hs ha) (guardAtC hs ha) (evidenceAtC hs ha)
    (compIntroC hs ha f) (compMethodC hs ha f) (universalC (levelC hs) (biC A A) (twinC A))
  exact bindC (fnC C G') G' (lamC C G' D) (callC (plusC hk 1) (Computable.const 0))

def readFm (n : Nat) : Fm := (Encodable.decode n).getD .bot
theorem readFmExact (a : Fm) : readFm (Aperture.Graded.PrimitiveDescent.Walk.form a)=a := by
  change readFm (Encodable.encode a)=a
  simp [readFm,Encodable.encodek]
theorem readFmC {n : X→Nat} (hn : Computable n) : Computable (fun x=>readFm (n x)) :=
  ((Primrec.option_casesOn (Primrec.decode (α:=Fm)) (Primrec.const Fm.bot) Primrec₂.right).to_comp.comp hn).of_eq fun x=>by
    unfold readFm;cases Encodable.decode (α:=Fm) (n x) <;> rfl

def complexLeaf (p : NativeQuery.SourceWalkState.Env) (n : Nat) : Events :=
  let h:=p.2.1; let l:=p.2.2.1; let k:=p.2.2.2
  let z:=NativeQuery.ComputableSourceWalk.data n
  let s:=(Aperture.Batch.decode z).1; let v:=(Aperture.Batch.decode z).2
  let b:=(Aperture.Batch.decode v).1; let x:=(Aperture.Batch.decode v).2
  if NativeQuery.ComputableSourceWalk.rule n=24 then compLeafE (readSort s) (readFm v) h (top k)
  else if NativeQuery.ComputableSourceWalk.rule n=28 then
    transportEvents (readSort (s-1)) (Aperture.Batch.decode x).2 (Aperture.Batch.decode b).2 (Aperture.Batch.decode (Aperture.Batch.decode x).1).2 h
      (top l) (top l.tail) (top k)
  else []
theorem complexLeafComputable : Computable₂ complexLeaf := by
  let X:=NativeQuery.SourceWalkState.Env×Nat
  let h : Computable (fun p : X=>p.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  let l : Computable (fun p : X=>p.1.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  let k : Computable (fun p : X=>p.1.2.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  let n : Computable (fun p : X=>p.2) := Computable.snd
  let z:=NativeQuery.ComputableSourceWalk.dataPrim.to_comp.comp n
  let s:=firstPrim.to_comp.comp z; let v:=secondPrim.to_comp.comp z
  let b:=firstPrim.to_comp.comp v; let x:=secondPrim.to_comp.comp v
  let k0:=topPrim.to_comp.comp k; let l0:=topPrim.to_comp.comp l; let l1:=topPrim.to_comp.comp (Primrec.list_tail.to_comp.comp l)
  let r:=NativeQuery.ComputableSourceWalk.rulePrim.to_comp.comp n
  exact Computable₂.mk (ifEqAny r 24 (compLeafC (readSortC s) (readFmC v) h k0)
    (ifEqAny r 28 (transportC (readSortC (Computable.pred.comp s)) (secondPrim.to_comp.comp x)
      (secondPrim.to_comp.comp b) (secondPrim.to_comp.comp (firstPrim.to_comp.comp x)) h l0 l1 k0)
      (Computable.const [])))
#print axioms complexLeafComputable
end NativeQuery.SourceExchangePlanCode
