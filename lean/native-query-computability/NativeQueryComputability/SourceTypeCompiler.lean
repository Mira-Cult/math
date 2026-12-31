import NativeQueryComputability.SourceTypeCoding
import ArithmeticCalculusComputability.Operations
import GradedClocks.Internal.ApertureTierSource


/-! The graded source signature is computable without encoding
higher-order function fields. Three actual types from the preceding
grade suffice to reconstruct every request at the next one. -/
namespace NativeQuery.SourceSignatureComputable
open Aperture.Tier.Source
open NativeQuery.AddressedTypeCoding
open Aperture.Tier (Ty)
open scoped NativeQuery.AddressedTypeCoding
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

variable {X : Type} [Primcodable X]
private theorem arrP {a b : X→Ty} (ha : Primrec a) (hb : Primrec b) : Primrec (fun x=>Ty.arr (a x) (b x)) := arrPrim.comp ha hb
private theorem allP {j : X→Nat} {a : X→Ty} (hj : Primrec j) (ha : Primrec a) : Primrec (fun x=>Ty.all (j x) (a x)) := allPrim.comp hj ha
private theorem appP {j f : X→Nat} {a : X→Ty} (hj : Primrec j) (hf : Primrec f) (ha : Primrec a) : Primrec (fun x=>Ty.app (j x) (f x) (a x)) := appPrim.comp (hj.pair (hf.pair ha))
private theorem nP : Primrec (fun _ : X=>N) := Primrec.const _
private theorem jtP {a : X→Ty} (ha : Primrec a) : Primrec (fun x=>jt (a x)) := arrP (arrP ha nP) nP
private theorem andP {a b : X→Ty} (ha : Primrec a) (hb : Primrec b) : Primrec (fun x=>andT (a x) (b x)) := arrP (arrP ha (arrP hb nP)) nP
private theorem biP {a b : X→Ty} (ha : Primrec a) (hb : Primrec b) : Primrec (fun x=>biT (a x) (b x)) := andP (arrP ha hb) (arrP hb ha)
private theorem styP {a : X→Ty} (ha : Primrec a) : Primrec (fun x=>sty (a x)) := arrP (jtP ha) ha

def longZero (j : Nat) : Ty := j.rec (.var 0) fun k a=>.app k 0 a

theorem longZeroExact (j : Nat) : longZero j=Aperture.Tier.Alias.long j 0 := by
  induction j with |zero=>rfl |succ j ih=>exact congrArg (Ty.app j 0) ih

theorem longZeroPrim : Primrec longZero := by
  have h := Primrec.nat_rec (Primrec.const (α:=Unit) (Ty.var 0))
    ((appP (Primrec.fst.comp Primrec.snd) (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).to₂)
  exact h.comp (Primrec.const ()) Primrec.id

theorem longPrim : Primrec₂ Aperture.Tier.Alias.long := by
  apply Primrec₂.mk
  refine (Primrec.nat_casesOn Primrec.fst (varPrim.comp Primrec.snd)
    (Primrec.to₂ (appP Primrec.snd (Primrec.snd.comp Primrec.fst) (longZeroPrim.comp Primrec.snd)))).of_eq ?_
  intro p
  cases p.1 with
  | zero=>rfl
  | succ j=>
    change Ty.app j p.2 (longZero j)=Ty.app j p.2 (Aperture.Tier.Alias.long j 0)
    rw [longZeroExact]

theorem pointPrim : Primrec (fun p : Nat×Nat×Nat=>point p.1 p.2.1 p.2.2) :=
  appP Primrec.fst (Primrec.fst.comp Primrec.snd) (longPrim.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
private theorem pointP {j f i : X→Nat} (hj : Primrec j) (hf : Primrec f) (hi : Primrec i) : Primrec (fun x=>point (j x) (f x) (i x)) :=
  pointPrim.comp (hj.pair (hf.pair hi))

abbrev SigData := Ty×Ty×Ty

def bindData (j : Nat) (d : SigData) (a : Ty) : Ty := .all j (.arr d.1 (.arr d.2.1 a))
private theorem bindP {j : X→Nat} {d : X→SigData} {a : X→Ty} (hj : Primrec j) (hd : Primrec d) (ha : Primrec a) :
    Primrec (fun x=>bindData (j x) (d x) (a x)) := allP hj (arrP (Primrec.fst.comp hd) (arrP (Primrec.fst.comp (Primrec.snd.comp hd)) ha))

def nextData (j : Nat) (d : SigData) : SigData :=
  (bindData j d (sty (point j 0 0)),
    bindData j d (bindData j d (fn d.2.2 (biT (point j 0 1) (point j 0 0)))),
    bindData j d (biT (point j 1 0) (point j 0 0)))
def sigData (j : Nat) : SigData := j.rec (stT 0 0,gdT 0 0,eqT 0 1 0) nextData

theorem sigDataExact (j : Nat) : sigData j=(stT j 0,gdT j 0,eqT j 1 0) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change nextData j (sigData j)=(stT (j+1) 0,gdT (j+1) 0,eqT (j+1) 1 0)
    rw [ih]
    rfl

theorem nextDataPrim : Primrec₂ nextData := by
  let j : Nat×SigData→Nat := Prod.fst
  let d : Nat×SigData→SigData := Prod.snd
  have hj : Primrec j := Primrec.fst
  have hd : Primrec d := Primrec.snd
  have p00 := pointP hj (Primrec.const 0) (Primrec.const 0)
  have p01 := pointP hj (Primrec.const 0) (Primrec.const 1)
  have p10 := pointP hj (Primrec.const 1) (Primrec.const 0)
  exact Primrec₂.mk ((bindP hj hd (styP p00)).pair
    ((bindP hj hd (bindP hj hd (arrP (Primrec.snd.comp (Primrec.snd.comp hd)) (biP p01 p00)))).pair
      (bindP hj hd (biP p10 p00))))

theorem sigDataPrim : Primrec sigData := by
  have h := Primrec.nat_rec (Primrec.const (α:=Unit) (stT 0 0,gdT 0 0,eqT 0 1 0))
    ((nextDataPrim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  exact h.comp (Primrec.const ()) Primrec.id

theorem bindSigExact (j : Nat) (a : Ty) : bindData j (sigData j) a=allT j a := by rw [sigDataExact]; rfl

theorem allTPrim : Primrec₂ allT :=
  Primrec₂.mk <| (bindP Primrec.fst (sigDataPrim.comp Primrec.fst) Primrec.snd).of_eq fun p=>bindSigExact p.1 p.2

theorem stTPrim : Primrec₂ stT := by
  let base := fun i=>fn N (sty (.var i))
  let step := fun (j i : Nat)=>bindData j (sigData j) (sty (point j i 0))
  have hp : Primrec base := arrP nP (styP varPrim)
  have hs : Primrec (fun p : (Nat×Nat)×Nat=>step p.2 p.1.2) :=
    bindP Primrec.snd (sigDataPrim.comp Primrec.snd) (styP (pointP Primrec.snd (Primrec.snd.comp Primrec.fst) (Primrec.const 0)))
  refine Primrec₂.mk <| (Primrec.nat_casesOn Primrec.fst (hp.comp Primrec.snd) hs.to₂).of_eq ?_
  intro p
  cases e : p.1 with
  | zero=>rfl
  | succ j=>
    change bindData j (sigData j) (sty (point j p.2 0))=stT (j+1) p.2
    rw [sigDataExact]
    rfl

theorem gdTPrim : Primrec₂ gdT := by
  let base := fun i=>fn N (fn N (fn (jt N) (biT (.var i) (.var i))))
  have hp : Primrec base := arrP nP (arrP nP (arrP (Primrec.const (jt N)) (biP varPrim varPrim)))
  let Y := (Nat×Nat)×Nat
  have hj : Primrec (fun p : Y=>p.2) := Primrec.snd
  have hi : Primrec (fun p : Y=>p.1.2) := Primrec.snd.comp Primrec.fst
  have hd := sigDataPrim.comp hj
  have hs := bindP hj hd (bindP hj hd (arrP (Primrec.snd.comp (Primrec.snd.comp hd))
      (biP (pointP hj hi (Primrec.const 1)) (pointP hj hi (Primrec.const 0)))))
  refine Primrec₂.mk <| (Primrec.nat_casesOn Primrec.fst (hp.comp Primrec.snd) hs.to₂).of_eq ?_
  intro p
  cases e : p.1 with
  | zero=>rfl
  | succ j=>
    change bindData j (sigData j) (bindData j (sigData j) (fn (sigData j).2.2 (biT (point j p.2 1) (point j p.2 0))))=gdT (j+1) p.2
    rw [sigDataExact]
    rfl

theorem eqTPrim : Primrec (fun p : Nat×Nat×Nat=>eqT p.1 p.2.1 p.2.2) := by
  let X := Nat×Nat×Nat
  have hi : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  have hp := arrP nP (biP (varPrim.comp hi) (varPrim.comp hl))
  have hj : Primrec (fun p : X×Nat=>p.2) := Primrec.snd
  have hs := bindP hj (sigDataPrim.comp hj) (biP
    (pointP hj (hi.comp Primrec.fst) (Primrec.const 0)) (pointP hj (hl.comp Primrec.fst) (Primrec.const 0)))
  refine (Primrec.nat_casesOn Primrec.fst hp hs.to₂).of_eq ?_
  intro p
  cases e : p.1 with
  | zero=>rfl
  | succ j=>
    change bindData j (sigData j) (biT (point j p.2.1 0) (point j p.2.2 0))=eqT (j+1) p.2.1 p.2.2
    rw [sigDataExact]
    rfl

#print axioms sigDataExact
#print axioms sigDataPrim
#print axioms stTPrim
#print axioms gdTPrim
#print axioms eqTPrim
end NativeQuery.SourceSignatureComputable


/-! Primitive-recursive computation of the actual Stock formula's
addressed positive type, using its original formula coding. -/
namespace NativeQuery.SourceFormulaTypeComputable
open Aperture.Batch Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Tier.Source
open NativeQuery.AddressedTypeCoding NativeQuery.SourceSignatureComputable
open Z3Source
open scoped NativeQuery.AddressedTypeCoding Aperture.ComputabilityBridge.CanonicalStockCoding

abbrev A := Aperture.Tier.Ty

def eqCode (s x y : Nat) : A :=
  if s=0 then if (decode x).1=0 ∧ (decode y).1=0 then jt N else N
  else if (decode x).1=s ∧ (decode y).1=s then eqT (s-1) (decode x).2 (decode y).2 else N

def memCode (s x y : Nat) : A :=
  if s=0 then if (decode x).1=0 ∧ (decode y).1=1 then .var (decode y).2 else N
  else if (decode x).1=s ∧ (decode y).1=s+1 then point (s-1) (decode y).2 (decode x).2 else N

theorem eqCodeExact (s : SortTy) (x y : Tm) : eqCode s.level (term x) (term y)=eqTy s x y := by
  cases s <;> cases x <;> cases y <;>
    simp [eqCode,eqTy,term,decoded,SortTy.level ]

theorem memCodeExact (s : SortTy) (x y : Tm) : memCode s.level (term x) (term y)=memTy s x y := by
  have hz (s : SortTy) : s.level=0 ↔ s=.nat := ⟨fun h=>SortTy.level_injective h,fun h=>by cases h;rfl⟩
  have hs (s t : SortTy) : s.level=t.level+1 ↔ s=.set t := ⟨fun h=>SortTy.level_injective h,fun h=>by cases h;rfl⟩
  cases s <;> cases x <;> cases y <;>
    simp [memCode,memTy,term,decoded,SortTy.level,hz,hs]

private theorem eqCodePrim : Primrec (fun p : Nat×Nat×Nat=>eqCode p.1 p.2.1 p.2.2) := by
  let s := (Primrec.fst : Primrec (Prod.fst : Nat×Nat×Nat→Nat))
  let x : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.1).1) := firstPrim.comp (Primrec.fst.comp Primrec.snd)
  let y : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.2).1) := firstPrim.comp (Primrec.snd.comp Primrec.snd)
  let i : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.1).2) := secondPrim.comp (Primrec.fst.comp Primrec.snd)
  let j : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.2).2) := secondPrim.comp (Primrec.snd.comp Primrec.snd)
  unfold eqCode
  exact Primrec.ite (Primrec.eq.comp s (Primrec.const 0))
    (Primrec.ite ((Primrec.eq.comp x (Primrec.const 0)).and (Primrec.eq.comp y (Primrec.const 0)))
      (Primrec.const (jt N)) (Primrec.const N))
    (Primrec.ite ((Primrec.eq.comp x s).and (Primrec.eq.comp y s))
      (eqTPrim.comp ((Primrec.nat_sub.comp s (Primrec.const 1)).pair (i.pair j))) (Primrec.const N))

private theorem memCodePrim : Primrec (fun p : Nat×Nat×Nat=>memCode p.1 p.2.1 p.2.2) := by
  let s := (Primrec.fst : Primrec (Prod.fst : Nat×Nat×Nat→Nat))
  let x : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.1).1) := firstPrim.comp (Primrec.fst.comp Primrec.snd)
  let y : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.2).1) := firstPrim.comp (Primrec.snd.comp Primrec.snd)
  let i : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.1).2) := secondPrim.comp (Primrec.fst.comp Primrec.snd)
  let j : Primrec (fun p : Nat×Nat×Nat=>(decode p.2.2).2) := secondPrim.comp (Primrec.snd.comp Primrec.snd)
  unfold memCode
  exact Primrec.ite (Primrec.eq.comp s (Primrec.const 0))
    (Primrec.ite ((Primrec.eq.comp x (Primrec.const 0)).and (Primrec.eq.comp y (Primrec.const 1)))
      (varPrim.comp j) (Primrec.const N))
    (Primrec.ite ((Primrec.eq.comp x s).and (Primrec.eq.comp y (Primrec.succ.comp s)))
      (pointPrim.comp ((Primrec.nat_sub.comp s (Primrec.const 1)).pair (j.pair i))) (Primrec.const N))

def allCode (s : Nat) (a : A) : A :=
  match s with | 0=>fn N a | j+1=>allT j a

def exCode (s : Nat) (a : A) : A := fn (allCode s (fn a N)) N

theorem allCodeExact (s : SortTy) (a : A) : allCode s.level a=universalT s a := by cases s <;> rfl

theorem exCodeExact (s : SortTy) (a : A) : exCode s.level a=existentialT s a := by rw [exCode,allCodeExact,existentialT]

private theorem allCodePrim : Primrec₂ allCode :=
  Primrec₂.mk <| (Primrec.nat_casesOn Primrec.fst (arrPrim.comp (Primrec.const N) Primrec.snd)
    ((allTPrim.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)).of_eq fun p=>by cases p.1 <;> rfl
private theorem exCodePrim : Primrec₂ exCode :=
  Primrec₂.mk (arrPrim.comp (allCodePrim.comp Primrec.fst (arrPrim.comp Primrec.snd (Primrec.const N))) (Primrec.const N))
private theorem andTypePrim : Primrec₂ andT :=
  Primrec₂.mk (arrPrim.comp (arrPrim.comp Primrec.fst (arrPrim.comp Primrec.snd (Primrec.const N))) (Primrec.const N))
private theorem orTypePrim : Primrec₂ disT :=
  Primrec₂.mk (arrPrim.comp (arrPrim.comp Primrec.fst (Primrec.const N))
    (arrPrim.comp (arrPrim.comp Primrec.snd (Primrec.const N)) (Primrec.const N)))

def typeStep (l : List A) : A :=
  let t := (decode l.length).1; let v := (decode l.length).2
  let a := (decode v).1; let b := (decode v).2
  if t=1 then eqCode a (decode b).1 (decode b).2 else
  if t=2 then memCode a (decode b).1 (decode b).2 else
  if t=3 then fn (l.getD v N) N else
  if t=4 then fn (l.getD a N) (l.getD b N) else
  if t=5 then andT (l.getD a N) (l.getD b N) else
  if t=6 then disT (l.getD a N) (l.getD b N) else
  if t=7 then allCode a (l.getD b N) else
  if t=8 then exCode a (l.getD b N) else N

def typeFold (n : Nat) : A := typeStep (List.ofFn fun i : Fin n=>typeFold i.val)
termination_by n
decreasing_by exact i.isLt

theorem typeFoldEq (n : Nat) : typeFold n=typeStep ((List.range n).map typeFold) := by
  rw [typeFold]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem typeStepPrim : Primrec typeStep := by
  let t := firstPrim.comp (Primrec.list_length : Primrec (@List.length A))
  let v := secondPrim.comp (Primrec.list_length : Primrec (@List.length A))
  let a := firstPrim.comp v; let b := secondPrim.comp v
  let d {f : List A→Nat} (hf : Primrec f) : Primrec (fun l : List A=>l.getD (f l) N) := (Primrec.list_getD N).comp Primrec.id hf
  let p := a.pair ((firstPrim.comp b).pair (secondPrim.comp b))
  unfold typeStep
  exact Primrec.ite (Primrec.eq.comp t (Primrec.const 1)) (eqCodePrim.comp p)
    (Primrec.ite (Primrec.eq.comp t (Primrec.const 2)) (memCodePrim.comp p)
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 3)) (arrPrim.comp (d v) (Primrec.const N))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 4)) (arrPrim.comp (d a) (d b))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 5)) (andTypePrim.comp (d a) (d b))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 6)) (orTypePrim.comp (d a) (d b))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 7)) (allCodePrim.comp a (d b))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 8)) (exCodePrim.comp a (d b)) (Primrec.const N))))))))

theorem typeFoldPrim : Primrec typeFold :=
  (Primrec.nat_strong_rec (fun (_ : Unit) n=>typeFold n)
    (Primrec.to₂ (Primrec.option_some.comp (typeStepPrim.comp Primrec.snd))) (by intro _ n; rw [typeFoldEq])).comp (Primrec.const ()) Primrec.id

private theorem child {x n : Nat} (hx : x<n) : ((List.range n).map typeFold).getD x N=typeFold x := by simp [List.getD,hx]

theorem typeFoldExact (a : Fm) : typeFold (form a)=ty a := by
  induction a with
  | bot=>rw [typeFoldEq];rfl
  | eq s x y=>rw [typeFoldEq]; simp [form,typeStep,decoded,eqCodeExact,ty]
  | mem s x y=>rw [typeFoldEq]; simp [form,typeStep,decoded,memCodeExact,ty]
  | neg a ih=>
    rw [typeFoldEq]
    have h := FoldOps.pair_ge 3 (form a)
    simp only [typeStep,form,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_true,ite_false,ty]
    rw [child (by omega),ih]
  | imp a b ia ib=>
    rw [typeFoldEq]
    have h := FoldOps.pair_ge (form a) (form b)
    have e := FoldOps.pair_ge 4 (encode (form a) (form b))
    simp only [typeStep,form,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_true,ite_false,ty]
    rw [child (by omega),child (by omega),ia,ib]
  | and a b ia ib=>
    rw [typeFoldEq]
    have h := FoldOps.pair_ge (form a) (form b)
    have e := FoldOps.pair_ge 5 (encode (form a) (form b))
    simp only [typeStep,form,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_true,ite_false,ty]
    rw [child (by omega),child (by omega),ia,ib]
  | or a b ia ib=>
    rw [typeFoldEq]
    have h := FoldOps.pair_ge (form a) (form b)
    have e := FoldOps.pair_ge 6 (encode (form a) (form b))
    simp only [typeStep,form,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_true,ite_false,ty]
    rw [child (by omega),child (by omega),ia,ib]
  | all s a ih=>
    rw [typeFoldEq]
    have h := FoldOps.pair_ge s.level (form a)
    have e := FoldOps.pair_ge 7 (encode s.level (form a))
    simp only [typeStep,form,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_true,ite_false,ty]
    rw [child (by omega),ih,allCodeExact]
  | ex s a ih=>
    rw [typeFoldEq]
    have h := FoldOps.pair_ge s.level (form a)
    have e := FoldOps.pair_ge 8 (encode s.level (form a))
    simp only [typeStep,form,List.length_map,List.length_range,decoded,Nat.reduceEqDiff,ite_true,ite_false,ty]
    rw [child (by omega),ih,exCodeExact]

theorem formulaTypePrim : Primrec ty :=
  (typeFoldPrim.comp Primrec.encode).of_eq typeFoldExact

#print axioms formulaTypePrim
#print axioms typeFoldExact
end NativeQuery.SourceFormulaTypeComputable

