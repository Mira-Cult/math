import NativeQueryComputability.SourceExchangePlanGood
/-! Total numerical machine for the exact Exchange plan interpreter. -/
namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment
open NativeQuery.SourceExchangeEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceLogicalEvents NativeQuery.SourceEventComputable
open NativeQuery.SourceStabilityEvents NativeQuery.SourceStableMachine
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceSignatureComputable
open NativeQuery.SourceTypeRename NativeQuery.SourceWalkFinish
open NativeQuery.FrameAddressMachine (History lookup)
open NativeQuery.AddressedTypeCoding
open Aperture.ComputabilityBridge Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

variable {X : Type} [Primcodable X]
theorem addC {a b : X→Nat} (ha : Computable a) (hb : Computable b) : Computable (fun x=>a x+b x) := Primrec.nat_add.to_comp.comp ha hb
theorem plusC {a : X→Nat} (ha : Computable a) (n : Nat) : Computable (fun x=>a x+n) := addC ha (Computable.const n)
theorem trC {a : X→Nat} (ha : Computable a) : Computable (fun x=>tr (a x)) :=
  ((Primrec.option_casesOn (Primrec.decode (α:=Ty)) (Primrec.const G) Primrec₂.right).to_comp.comp ha).of_eq fun x=>by
    unfold tr
    cases Encodable.decode (α:=Ty) (a x) <;> rfl
theorem sideC {A : Type} [Primcodable A] {b : X→Bool} {a d : X→A}
    (hb : Computable b) (ha : Computable a) (hd : Computable d) : Computable (fun x=>side (b x) (a x) (d x)) :=
  (Computable.cond hb hd ha).of_eq fun x=>by cases b x <;> rfl

theorem arrowC {a b u w : X→Ty} {x : X→Nat} {p q : X→Events}
    (ha : Computable a) (hb : Computable b) (hu : Computable u) (hw : Computable w)
    (hx : Computable x) (hp : Computable p) (hq : Computable q) :
    Computable (fun s=>arrowE (a s) (b s) (u s) (w s) (x s) (p s) (q s)) :=
  lamC hb hw (bindC ha hw hp (bindC hu hw (callC (plusC hx 2) (Computable.const 0)) hq))
theorem numbersC {a b : X→Ty} {x : X→Nat} {p : X→Events}
    (ha : Computable a) (hb : Computable b) (hx : Computable x) (hp : Computable p) :
    Computable (fun s=>numbersE (a s) (b s) (x s) (p s)) :=
  lamC (Computable.const G) hb (bindC ha hb (callC (plusC hx 1) (Computable.const 0)) hp)

theorem renameLiftBumpC {j : X→Nat} {a : X→Ty} (hj : Computable j) (ha : Computable a) :
    Computable (fun x=>Aperture.Tier.rename (Aperture.Tier.lift (Aperture.Tier.bump (j x)) (j x)) (a x)) := by
  refine (renameComputable.comp (hj.pair (Computable.const (1,none))) ha).of_eq ?_
  intro x
  congr 1
  have he : Aperture.Tier.bump (j x)=insertAt (j x) 0 := by
    funext k i; simp [Aperture.Tier.bump,insertAt]
  rw [he,liftInsert]
  simp [semEnv,Aperture.Tier.raised]

theorem setsC {j x : X→Nat} {a b : X→Ty} {p : X→Events}
    (hj : Computable j) (ha : Computable a) (hb : Computable b) (hx : Computable x) (hp : Computable p) :
    Computable (fun s=>setsE (j s) (a s) (b s) (x s) (p s)) :=
  genC hj (methodsC hj (Computable.const 0) hb)
    (lamC (stC hj (Computable.const 0)) (fnC (gdC hj (Computable.const 0)) hb)
      (lamC (gdC hj (Computable.const 0)) hb
        (bindC ha hb (useC hj (Computable.const 0) (renameLiftBumpC hj ha) ha (plusC hx 2)
          (Computable.const 1) (Computable.const 0)) hp)))

theorem endingC {k z a b : X→Nat} (hk : Computable k) (hz : Computable z)
    (ha : Computable a) (hb : Computable b) :
    Computable (fun x=>ending (k x) (z x) (a x) (b x)) :=
  fnC (eqTC hk ha hb) (biC (pointC hk hz ha) (pointC hk hz hb))

theorem evidenceC {p : X→EvidenceCode} {h : X→History} {f : X→Nat}
    (hp : Computable p) (hh : Computable h) (hf : Computable f) :
    Computable (fun x=>evidenceRaw (p x) (h x) (f x)) := by
  let k:=Computable.fst.comp hp
  let v:=Computable.fst.comp (Computable.snd.comp hp)
  let i:=Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hp))
  let j:=Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hp)))
  let x:=Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hp)))
  let z0 : Computable (fun _ : X=>0) := Computable.const 0
  let z1 : Computable (fun _ : X=>1) := Computable.const 1
  let z2 : Computable (fun _ : X=>2) := Computable.const 2
  have a:=bindC (Computable.const G) (biC (varPrim.to_comp.comp i) (varPrim.to_comp.comp j))
    (assignPrim.to_comp.comp hh (templateCodePrim.to_comp.comp v)) (callC (plusC hf 1) z0)
  have b:=useC v x (biC (pointC v i z0) (pointC v j z0)) (biC (pointC v i x) (pointC v j x))
    hf (lookupC z1 v hh x) (lookupC z2 v hh x)
  have bc:=biC (pointC v x i) (pointC v x j)
  have c:=bindC (allC v (endingC v x (plusC i 1) z0)) bc
    (useC v i (allC v (endingC v x z1 z0)) (allC v (endingC v x (plusC i 1) z0))
      (lookupC z2 (plusC v 1) hh x) (lookupC z1 v hh i) (lookupC z2 v hh i))
    (bindC (endingC v x i j) bc
      (useC v j (endingC v x (plusC i 1) z0) (endingC v x i j) z0
        (plusC (lookupC z1 v hh j) 1) (plusC (lookupC z2 v hh j) 1)) (callC z0 (plusC hf 2)))
  exact ifEqC k 0 a (ifEqC k 1 b c)

theorem projectC {r : X→Bool} {A B : X→Ty} {s f x : X→Nat}
    (hr : Computable r) (ha : Computable A) (hb : Computable B)
    (hs : Computable s) (hf : Computable f) (hx : Computable x) :
    Computable (fun y=>projectE (r y) (A y) (B y) (s y) (f y) (x y)) := by
  let C:=sideC hr hb ha
  exact bindC (jtC C) C
    (lamC (dualC C) (Computable.const G)
      (bindC (biArgC ha hb) (Computable.const G)
        (lamC (fnC ha hb) (dualC (fnC hb ha)) (lamC (fnC hb ha) (Computable.const G)
          (bindC C (Computable.const G) (callC (sideC hr (Computable.const 1) (Computable.const 0)) (plusC hx 3))
            (Computable.const (callE 3 0)))))
        (callC (plusC hf 2) (Computable.const 0))))
    (callC (plusC hs 1) (Computable.const 0))

theorem selectC {r : X→Bool} {A B : X→Ty} {x : X→Nat} {p s : X→Events}
    (hr : Computable r) (ha : Computable A) (hb : Computable B) (hx : Computable x)
    (hp : Computable p) (hs : Computable s) :
    Computable (fun y=>selectE (r y) (A y) (B y) (x y) (p y) (s y)) :=
  bindC (biC ha hb) (sideC hr hb ha) hp
    (bindC (styC (sideC hr hb ha)) (sideC hr hb ha) hs
      (projectC hr ha hb (Computable.const 0) (Computable.const 1) (plusC hx 2)))

theorem firstStatePrim : Primrec₂ firstState := by
  let X:=EState×Nat
  let h : Primrec (fun p : X=>p.1.1) := Primrec.fst.comp Primrec.fst
  let f : Primrec (fun p : X=>p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let n : Primrec (fun p : X=>p.2) := Primrec.snd
  let t : Primrec (fun p : X=>tag p.2) := tagPrim.comp n
  let z0 : Primrec (fun _ : X=>0) := Primrec.const 0
  let inc (k : Nat) : Primrec (fun p : X=>p.1.2.1+k) := Primrec.nat_add.comp f (Primrec.const k)
  let hh {g : X→History} (hg : Primrec g) : Primrec (fun p=>(0,0)::g p) := Primrec.list_cons.comp (Primrec.const (0,0)) hg
  let hn : Primrec (fun p : X=>field p.2 0) := fieldPrim.comp n z0
  have h1 : Primrec (fun p : X=>((0,0)::p.1.1,p.1.2.1+1,0)) := (hh h).pair ((inc 1).pair z0)
  have h2 : Primrec (fun p : X=>((0,0)::(1,0)::p.1.1,p.1.2.1+2,0)) :=
    (hh (Primrec.list_cons.comp (Primrec.const (1,0)) h)).pair ((inc 2).pair z0)
  have h3 : Primrec (fun p : X=>((0,0)::(2,field p.2 0)::p.1.1,p.1.2.1+3,0)) :=
    (hh (Primrec.list_cons.comp ((Primrec.const 2).pair hn) h)).pair ((inc 3).pair z0)
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp t (Primrec.const 3)) h1
    (Primrec.ite (Primrec.eq.comp t (Primrec.const 4)) h2 h3))
theorem firstC : Computable₂ firstState := firstStatePrim.to_comp
theorem secondC : Computable₂ secondState := by
  let X:=EState×Nat
  let h : Computable (fun p : X=>p.1.1) := Computable.fst.comp Computable.fst
  let f : Computable (fun p : X=>p.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hh {g : X→History} (hg : Computable g) : Computable (fun p=>(0,0)::g p) := Computable.list_cons.comp (Computable.const (0,0)) hg
  exact Computable₂.mk ((hh (hh (hh h))).pair ((plusC f 3).pair (Computable.const 0)))

theorem finishC : Computable (fun p : EState×Nat×Events×Events=>finish p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let X:=EState×Nat×Events×Events
  let h : Computable (fun p : X=>p.1.1) := Computable.fst.comp Computable.fst
  let f : Computable (fun p : X=>p.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  let x : Computable (fun p : X=>p.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  let n : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  let p : Computable (fun p : X=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  let q : Computable (fun p : X=>p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  let t:=tagPrim.to_comp.comp n
  let z (i : Nat) := fieldPrim.to_comp.comp n (Computable.const i)
  let a := trC (z 0); let b := trC (z 1); let u := trC (z 2); let w := trC (z 3)
  let r := (Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))).to_comp.comp (z 0)
  let ev := (z 3).pair ((z 4).pair ((z 5).pair ((z 6).pair (z 7))))
  let fa := typeFoldPrim.to_comp.comp (z 1); let fb := typeFoldPrim.to_comp.comp (z 2)
  let st := stableC (Computable.list_cons.comp (Computable.const (0,0)) h) (sideC r (z 2) (z 1))
  refine (ifEqC t 3 (arrowC a b u w x p q) (ifEqC t 4 (numbersC a b x p)
    (ifEqC t 5 (setsC (z 0) b u x p) (ifEqC t 1
      (selectC r fa fb x (evidenceC ev h f) st) (retC a x))))).of_eq ?_
  intro p
  have hb : (field p.2.1 0==0)=decide (field p.2.1 0=0) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [finish,side,hb]
theorem emitCodeComputable : Computable₂ emitCode :=
  NativeQuery.NumericTreeWalk.walkComputable shape eKit ⟨firstC,secondC,finishC⟩
#print axioms emitCodeComputable
end NativeQuery.SourceExchangePlanCode
