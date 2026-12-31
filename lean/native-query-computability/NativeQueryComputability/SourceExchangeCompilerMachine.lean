import NativeQueryComputability.SourceExchangeCompiler
import NativeQueryComputability.SourceExchangePlanMachine

namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents NativeQuery.SourceNumberEvents
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceSignatureComputable
open NativeQuery.SourceEventComputable NativeQuery.SourceStableMachine
open NativeQuery.SourceTypeRename NativeQuery.SourceWalkFinish
open NativeQuery.AddressedTypeCoding
open Aperture.Batch (encode decode decoded)
open Aperture.ComputabilityBridge Aperture.ComputabilityBridge.CanonicalStockCoding
open Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

variable {X : Type} [Primcodable X]
theorem pairC' {a b : X→Nat} (ha : Computable a) (hb : Computable b) : Computable (fun x=>encode (a x) (b x)) := pairPrim.to_comp.comp ha hb
theorem tcC {a : X→Ty} (ha : Computable a) : Computable (fun x=>tc (a x)) := Computable.encode.comp ha
theorem parcelC {t a b : X→Nat} {fs : X→Roster}
    (ht : Computable t) (hfs : Computable fs) (ha : Computable a) (hb : Computable b) :
    Computable (fun x=>parcel (t x) (fs x) (a x) (b x)) :=
  pairC' ht (pairC' (packPrim.to_comp.comp hfs) (pairC' ha hb))
theorem qKeepC {a : X→Ty} (ha : Computable a) : Computable (fun x=>qKeep (a x)) :=
  (parcelC (Computable.const 0) (Computable.list_cons.comp (tcC ha) (Computable.const [])) (Computable.const 0) (Computable.const 0)).pair (ha.pair ha)
theorem qArrowC {p q : X→Quote} (hp : Computable p) (hq : Computable q) : Computable (fun x=>qArrow (p x) (q x)) := by
  let a := Computable.snd.comp (Computable.snd.comp hp)
  let b := Computable.fst.comp (Computable.snd.comp hp)
  let u := Computable.fst.comp (Computable.snd.comp hq)
  let w := Computable.snd.comp (Computable.snd.comp hq)
  let fs:=Computable.list_cons.comp (tcC a) (Computable.list_cons.comp (tcC b)
    (Computable.list_cons.comp (tcC u) (Computable.list_cons.comp (tcC w) (Computable.const []))))
  exact (parcelC (Computable.const 3) fs (Computable.fst.comp hp) (Computable.fst.comp hq)).pair ((fnC a u).pair (fnC b w))
theorem qNumberC {p : X→Quote} (hp : Computable p) : Computable (fun x=>qNumber (p x)) := by
  let a:=Computable.fst.comp (Computable.snd.comp hp)
  let b:=Computable.snd.comp (Computable.snd.comp hp)
  let fs:=Computable.list_cons.comp (tcC a) (Computable.list_cons.comp (tcC b) (Computable.const []))
  exact (parcelC (Computable.const 4) fs (Computable.fst.comp hp) (Computable.const 0)).pair
    ((fnC (Computable.const G) a).pair (fnC (Computable.const G) b))
theorem qSetC {j : X→Nat} {p : X→Quote} (hj : Computable j) (hp : Computable p) : Computable (fun x=>qSet (j x) (p x)) := by
  let a:=Computable.fst.comp (Computable.snd.comp hp)
  let b:=Computable.snd.comp (Computable.snd.comp hp)
  let fs:=Computable.list_cons.comp hj (Computable.list_cons.comp (tcC a) (Computable.list_cons.comp (tcC b) (Computable.const [])))
  exact (parcelC (Computable.const 5) fs (Computable.fst.comp hp) (Computable.const 0)).pair
    ((allC hj a).pair (allC hj b))
theorem qAtomC (r : Bool) {a b : X→Nat} {p : X→EvidenceCode} (ha : Computable a) (hb : Computable b) (hp : Computable p) :
    Computable (fun x=>qAtom r (a x) (b x) (p x)) := by
  let k:=Computable.fst.comp hp
  let v:=Computable.fst.comp (Computable.snd.comp hp)
  let i:=Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hp))
  let j:=Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hp)))
  let x:=Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hp)))
  let fs:=Computable.list_cons.comp (Computable.const (if r then 1 else 0)) (Computable.list_cons.comp ha (Computable.list_cons.comp hb
    (Computable.list_cons.comp k (Computable.list_cons.comp v (Computable.list_cons.comp i (Computable.list_cons.comp j (Computable.list_cons.comp x (Computable.const []))))))))
  let A:=typeFoldPrim.to_comp.comp ha; let B:=typeFoldPrim.to_comp.comp hb
  exact (parcelC (Computable.const 1) fs (Computable.const 0) (Computable.const 0)).pair
    ((sideC (Computable.const r) A B).pair (sideC (Computable.const r) B A))
theorem qKeepPC {a : X→Ty} (ha : Computable a) : Computable (fun x=>qKeepP (a x)) := (qKeepC ha).pair (qKeepC ha)
theorem qImpC {p q : X→QPair} (hp : Computable p) (hq : Computable q) : Computable (fun x=>qImp (p x) (q x)) :=
  (qArrowC (Computable.snd.comp hp) (Computable.fst.comp hq)).pair (qArrowC (Computable.fst.comp hp) (Computable.snd.comp hq))
theorem qNegC {p : X→QPair} (hp : Computable p) : Computable (fun x=>qNeg (p x)) := qImpC hp (Computable.const (qKeepP G))
theorem qAndC {p q : X→QPair} (hp : Computable p) (hq : Computable q) : Computable (fun x=>qAnd (p x) (q x)) := qNegC (qImpC hp (qNegC hq))
theorem qOrC {p q : X→QPair} (hp : Computable p) (hq : Computable q) : Computable (fun x=>qOr (p x) (q x)) := qImpC (qNegC hp) (qNegC (qNegC hq))
theorem qIffC {p q : X→QPair} (hp : Computable p) (hq : Computable q) : Computable (fun x=>qIff (p x) (q x)) := qAndC (qImpC hp hq) (qImpC hq hp)
theorem ifEqAny {A : Type} [Primcodable A] {t : X→Nat} (ht : Computable t) (i : Nat) {a b : X→A}
    (ha : Computable a) (hb : Computable b) : Computable (fun x=>if t x=i then a x else b x) :=
  (Computable.cond ((Primrec.beq.comp Primrec.id (Primrec.const i)).to_comp.comp ht) ha hb).of_eq fun x=>by simp [beq_iff_eq]
theorem qAllC {s : X→Nat} {p : X→QPair} (hs : Computable s) (hp : Computable p) : Computable (fun x=>qAll (s x) (p x)) :=
  ifEqAny hs 0 ((qNumberC (Computable.fst.comp hp)).pair (qNumberC (Computable.snd.comp hp)))
    ((qSetC (Computable.pred.comp hs) (Computable.fst.comp hp)).pair (qSetC (Computable.pred.comp hs) (Computable.snd.comp hp)))
theorem qExC {s : X→Nat} {p : X→QPair} (hs : Computable s) (hp : Computable p) : Computable (fun x=>qEx (s x) (p x)) :=
  qNegC (qAllC hs (qNegC hp))
theorem qBothC {a b : X→Nat} {p : X→EvidenceCode} (ha : Computable a) (hb : Computable b) (hp : Computable p) :
    Computable (fun x=>qBoth (a x) (b x) (p x)) := (qAtomC false ha hb hp).pair (qAtomC true ha hb hp)
theorem memNC {n i : X→Nat} (hn : Computable n) (hi : Computable i) : Computable (fun x=>memNCode (n x) (i x)) :=
  pairC' (Computable.const 2) (pairC' (Computable.const 0) (pairC' (pairC' (Computable.const 0) hn) (pairC' (Computable.const 1) hi)))
theorem memberC {t i f : X→Nat} (ht : Computable t) (hi : Computable i) (hf : Computable f) : Computable (fun x=>memberCode (t x) (i x) (f x)) :=
  pairC' (Computable.const 2) (pairC' (plusC ht 1) (pairC' (pairC' (plusC ht 1) hi) (pairC' (plusC ht 2) hf)))
theorem eqC {a b : X→Nat} (ha : Computable a) (hb : Computable b) : Computable (fun x=>a x==b x) := Primrec.beq.to_comp.comp ha hb
theorem qLowC {i j n : X→Nat} (hi : Computable i) (hj : Computable j) (hn : Computable n) :
    Computable (fun x=>qLow (i x) (j x) (n x)) :=
  (Computable.cond (eqC hi hj) (qKeepPC (varPrim.to_comp.comp hi))
    (qBothC (memNC hn hi) (memNC hn hj) ((Computable.const 0).pair (hn.pair (hi.pair (hj.pair (Computable.const 0))))))).of_eq fun x=>by
      simp [qLow,beq_iff_eq]
theorem qHigherC {t i j x y : X→Nat} (ht : Computable t) (hi : Computable i) (hj : Computable j) (hx : Computable x) (hy : Computable y) :
    Computable (fun z=>qHigher (t z) (i z) (j z) (x z) (y z)) := by
  let a:=memberC ht hi hx
  let b:=memberC ht hj hy
  have h1:=qBothC a b ((Computable.const 1).pair (ht.pair (hx.pair (hy.pair hi))))
  have h2:=qBothC a b ((Computable.const 2).pair (ht.pair (hi.pair (hj.pair hx))))
  exact (Computable.cond (eqC hi hj) (Computable.cond (eqC hx hy) (qKeepPC (pointC ht hx hi)) h1) h2).of_eq fun z=>by
    simp [qHigher,beq_iff_eq]

theorem interpretPrim : Primrec (fun p : Env×Nat×Nat=>interpret p.1 p.2.1 p.2.2) := by
  have h : Primrec (fun p : Env×Nat×Nat=>((p.1.1.level,p.1.2.1,p.1.2.2),p.2.1,p.2.2)) :=
    (((Primrec.encode.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  refine (shiftPrim.comp h).of_eq ?_
  intro p
  rcases p with ⟨⟨t,c,k⟩,j,i⟩
  cases k <;> simp [shiftIndex,interpret,Aperture.Tier.Alias.gap,Aperture.Tier.Alias.replace,Aperture.Tier.lower]
  split <;> simp_all
theorem indexC {p : X→Env} {k i : X→Nat} (hp : Computable p) (hk : Computable k) (hi : Computable i) :
    Computable (fun x=>interpret (p x) (k x) (i x)) := interpretPrim.to_comp.comp (hp.pair (hk.pair hi))
theorem qEqLowC {p : X→PairEnv} {i j : X→Nat} (hp : Computable p) (hi : Computable i) (hj : Computable j) :
    Computable (fun x=>qEqLow (p x) (i x) (j x)) := by
  let z : Computable (fun _ : X=>0) := Computable.const 0
  let l:=Computable.fst.comp hp
  let r:=Computable.snd.comp hp
  exact qAllC z (qIffC (qLowC (indexC l z hi) (indexC r z hi) z) (qLowC (indexC l z hj) (indexC r z hj) z))
theorem qEqHighC {t : X→Nat} {p : X→PairEnv} {i j : X→Nat} (ht : Computable t) (hp : Computable p) (hi : Computable i) (hj : Computable j) :
    Computable (fun x=>qEqHigh (t x) (p x) (i x) (j x)) := by
  let z : Computable (fun _ : X=>0) := Computable.const 0
  let l:=Computable.fst.comp hp
  let r:=Computable.snd.comp hp
  let s:=plusC ht 1
  exact qAllC s (qIffC (qHigherC ht z z (indexC l s hi) (indexC r s hi))
    (qHigherC ht z z (indexC l s hj) (indexC r s hj)))
theorem nextComp : Computable₂ fNext := by
  let X:=PairEnv×Nat
  let p : Computable (fun x : X=>x.1) := Computable.fst
  let n : Computable (fun x : X=>x.2) := Computable.snd
  let s : Computable (fun x : X=>readSort (fsort x.2)) := ((Primrec.option_casesOn (Primrec.decode (α:=SortTy)) (Primrec.const SortTy.nat) Primrec₂.right).to_comp.comp (fsPrim.to_comp.comp n)).of_eq
    (fun x=>by unfold readSort;cases Encodable.decode (α:=SortTy) (fsort x.2) <;> rfl)
  exact Computable₂.mk ((Computable.cond ((Primrec.nat_le.comp (Primrec.const 7) ftPrim).decide.to_comp.comp n)
    ((belowPrim.to_comp.comp (Computable.fst.comp p) s).pair (belowPrim.to_comp.comp (Computable.snd.comp p) s)) p).of_eq fun x=>by simp [fNext,belowPair])
theorem finishComp : Computable (fun x : PairEnv×Nat×QPair×QPair=>fFinish x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let X:=PairEnv×Nat×QPair×QPair
  let p : Computable (fun x : X=>x.1) := Computable.fst
  let n : Computable (fun x : X=>x.2.1) := Computable.fst.comp Computable.snd
  let a : Computable (fun x : X=>x.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  let b : Computable (fun x : X=>x.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  let k:=ftPrim.to_comp.comp n
  let s:=fsPrim.to_comp.comp n
  let x:=firstPrim.to_comp.comp (fbPrim.to_comp.comp n)
  let y:=secondPrim.to_comp.comp (fbPrim.to_comp.comp n)
  let i:=secondPrim.to_comp.comp x
  let j:=secondPrim.to_comp.comp y
  let xv:=firstPrim.to_comp.comp x
  let yv:=firstPrim.to_comp.comp y
  let l:=Computable.fst.comp p
  let r:=Computable.snd.comp p
  let z0 : Computable (fun _ : X=>0) := Computable.const 0
  let eq0 {n : X→Nat} (hn : Computable n) := eqC hn z0
  let negB {q : X→Bool} (hq : Computable q) := Primrec.not.to_comp.comp hq
  let bothB {q r : X→Bool} (hq : Computable q) (hr : Computable r) := Primrec.and.to_comp.comp hq hr
  let bot : Computable (fun _ : X=>qKeepP G) := Computable.const (qKeepP G)
  have h1:=ifEqAny s 0 (Computable.const (qKeepP (jt G)))
    (Computable.cond (bothB (negB (eq0 xv)) (negB (eq0 yv)))
      (ifEqAny s 1 (qEqLowC p i j) (qEqHighC (Computable.pred.comp (Computable.pred.comp s)) p i j)) bot)
  let t:=Computable.pred.comp s
  have h2:=ifEqAny s 0
    (Computable.cond (bothB (eq0 xv) (negB (eq0 yv))) (qLowC (indexC l z0 j) (indexC r z0 j) i) bot)
    (Computable.cond (bothB (negB (eq0 xv)) (negB (eq0 yv)))
      (qHigherC t (indexC l t i) (indexC r t i) (indexC l s j) (indexC r s j)) bot)
  refine (ifEqAny k 1 h1 (ifEqAny k 2 h2 (ifEqAny k 3 (qNegC a) (ifEqAny k 4 (qImpC a b) (ifEqAny k 5 (qAndC a b)
    (ifEqAny k 6 (qOrC a b) (ifEqAny k 7 (qAllC s a) (ifEqAny k 8 (qExC s a) bot)))))))).of_eq ?_
  intro z
  simp [fFinish,beq_iff_eq,Nat.sub_sub,fsort,fb,lterm,rterm,fbody]
  rfl
theorem compilePlanComputable : Computable₂ compilePlan :=
  NativeQuery.NumericTreeWalk.walkComputable fShape fKit ⟨nextComp,Computable₂.mk Computable.fst,finishComp⟩
#print axioms compilePlanComputable
end NativeQuery.SourceExchangePlanCode
