import NativeQueryComputability.SourceWalkState
import NativeQueryComputability.SourceStableMachine
import NativeQueryComputability.SourceEventComputable

/-! Local output templates for the actual 29-constructor proof walk.
The two formula-transport leaves receive the actual Exchange
compiler as a separate numerical operation. No proof checking,
candidate selection or proof enumeration occurs in these templates. -/
namespace NativeQuery.SourceWalkFinish
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceNumberEvents NativeQuery.SourceCheckEvents NativeQuery.AddressedTypeCoding
open NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open NativeQuery.SourceAxiomEvents NativeQuery.SourceStableMachine
open NativeQuery.SourceWalkState NativeQuery.ComputableSourceWalk
open NativeQuery.FrameAddressMachine (History lookup)
open NativeQuery.SourceEventComputable NativeQuery.SourceSignatureComputable NativeQuery.SourceFormulaTypeComputable
open Aperture.ComputabilityBridge.CanonicalStockCoding Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Walk (form)
open Aperture.Batch (decode)
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

-- Infer is the original verified source checker, not a new compiler.
def proofAt (n : Nat) : Pf := (Encodable.decode (α:=Pf) n).getD .botL
def seqAt (c : Ctx) (n : Nat) : Seq := (infer c (proofAt n)).getD ⟨[],[]⟩
def antAt (c : Ctx) (n : Nat) : Fm := (seqAt c n).ant.headD .bot
def sucAt (c : Ctx) (n : Nat) : Fm := (seqAt c n).suc.headD .bot

def actualNumber (h : History) (code : Nat) : Events := assign (lookup 0 0 h) (templateCode code)
def realizeE (a : Ty) (p s : Events) :=
  bindE (jt a) a (lamE (fn a G) G p) (bindE (sty a) a s (callE 0 1))
def numAllRBody (a : Ty) (k : Nat) (p s : Events) :=
  bindE (fn G a) G (lamE G a (realizeE a p s)) (callE (k+1) 0)
def setAllRBody (j : Nat) (a : Ty) (k : Nat) (p s : Events) :=
  bindE (allT j a) G (genE j (methods j 0 a)
    (lamE (stT j 0) (fn (gdT j 0) a) (lamE (gdT j 0) a (realizeE a p s)))) (callE (k+1) 0)

def paIndex (n : Nat) : PAAxiom :=
  match n with |0=>.succNeZero |1=>.succInj |2=>.addZero |3=>.addSucc |4=>.mulZero |_=>.mulSucc

def finishState (complex : Env→Nat→Events) (p : Env) (n : Nat) (v w : Events) : Events :=
  let c:=p.1; let h:=p.2.1; let l:=p.2.2.1; let k:=p.2.2.2
  let i:=top l; let j:=top k; let t:=rule n; let z:=data n
  let lc:=firstCode n; let rc:=secondCode n
  let A:=ty (antAt c lc); let B:=ty (sucAt c lc)
  let C:=ty (antAt c rc); let D:=ty (sucAt c rc)
  let F:=typeFold z
  let s:=(decode z).1; let b:=(decode (decode z).2).1; let x:=(decode (decode z).2).2
  let U:=typeFold b; let xi:=(decode x).2; let g:=s-1
  if t=1 then callE j i else
  if t=2 then retE G i else
  if t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=10 then v else
  if t=9 then bindE (fn F G) G (lamE F G w) v else
  if t=11 then bindE (fn A G) G (lamE A G v) (callE (j+1) 0) else
  if t=12 then bindE (fn B G) G (lamE B G (bindE C G (callE (i+1) 0) w)) v else
  if t=13 then bindE (fn A B) G (lamE A B (realizeE B v (stableCode (shift 2 h) (form (sucAt c lc))))) (callE (j+1) 0) else
  if t=14 then andOpenE A F i v else
  if t=15 then andOpenE F A i v else
  if t=16 then bindE (fn B G) G
    (lamE B G (bindE (fn D G) G (lamE D G (bindE (andT B D) G (pairE B D 1 0) (callE (j+3) 0))) w)) v else
  if t=17 then bindE (fn A G) G (lamE A G v)
    (bindE (fn C G) G (lamE C G w) (bindE (fn (fn C G) G) G (callE (i+2) 1) (callE 0 1))) else
  if t=18 then bindE (fn B G) G (lamE B G (bindE (disT B F) G (injectE B F 1) (callE (j+2) 0))) v else
  if t=19 then bindE (fn B G) G (lamE B G (bindE (disT F B) G (injectE F B 0) (callE (j+2) 0))) v else
  if t=20 then
    if s=0 then bindE G G (actualNumber h xi) (bindE A G (callE (i+1) 0) v)
    else bindE A G (useE g xi U A i (lookup 1 g h xi) (lookup 2 g h xi)) v else
  if t=22 then
    if s=0 then bindE (fn B G) G (lamE U G (bindE (existentialT .nat U) G
      (numPackageE U (actualNumber (shift 2 h) xi)) (callE (j+2) 0))) v
    else bindE (fn B G) G (lamE B G (bindE (fn (allT g (fn U G)) G) G
      (setPackageE g xi U B 0 (lookup 1 g h xi+1) (lookup 2 g h xi+1)) (callE (j+2) 0))) v else
  if t=21 then
    let st:=stableCode (shift 1 (enterSort s h)) b
    if s=0 then numAllRBody U j v st else setAllRBody g U j v st else
  if t=23 then
    if s=0 then bindE (fn G (fn U G)) G (lamE G (fn U G) (lamE U G v)) (callE (i+1) 0)
    else bindE (allT g (fn U G)) G (genE g (methods g 0 (fn U G))
      (lamE (stT g 0) (fn (gdT g 0) (fn U G)) (lamE (gdT g 0) (fn U G) (lamE U G v)))) (callE (i+1) 0) else
  if t=25 then offerE (allT z (allT z (fn (eqT z 1 0) (eqT z 1 0)))) j (extE z) else
  if t=26 then offerE (fn F (fn (fn G (fn F F)) (fn G F))) j (inductionE F) else
  if t=27 then
    let q:=(decode z).1; let w:=(decode (decode z).2).2
    if q=0 then offerE (jt G) j yesE else
    if q=1 then offerE (eqT 0 w w) j (equalXE w)
    else offerE (eqT (q-1) w w) j (equalFE (q-2) w) else
  if t=28 ∧ s=0 then bindE (fn G G) G (lamE G G (callE (j+1) (top l.tail+1))) (callE (i+1) 0) else
  if t=29 then offerE (ty (paIndex z).formula) j (axiomE (paIndex z)) else complex p n

theorem proofAtPrim : Primrec proofAt :=
  (Primrec.option_casesOn (Primrec.decode (α:=Pf)) (Primrec.const Pf.botL) Primrec₂.right).of_eq fun p=>by unfold proofAt; cases Encodable.decode (α:=Pf) p <;> rfl
theorem seqAtPrim : Primrec₂ seqAt :=
  Primrec₂.mk ((Primrec.option_casesOn (inferPrim.comp Primrec.fst (proofAtPrim.comp Primrec.snd)) (Primrec.const (⟨[],[]⟩:Seq)) Primrec₂.right).of_eq fun p=>by unfold seqAt; cases infer p.1 (proofAt p.2) <;> rfl)

theorem antAtPrim : Primrec₂ antAt := by
  apply Primrec₂.encode_iff.mp
  let h : Primrec (fun p : Ctx×Nat=>seqAt p.1 p.2) := seqAtPrim.comp Primrec.fst Primrec.snd
  refine Primrec₂.mk <| ((Primrec.list_getD (form Fm.bot)).comp (unpackPrim.comp (firstPrim.comp (Primrec.encode.comp h))) (Primrec.const 0)).of_eq ?_
  intro p
  change ((Aperture.KB.unpack (decode (Aperture.Graded.PrimitiveDescent.Walk.sequent (seqAt p.1 p.2))).1).getD 0 (form Fm.bot))=form (antAt p.1 p.2)
  simp only [Aperture.Graded.PrimitiveDescent.Walk.sequent,Aperture.Batch.decoded,Aperture.KB.unpack_pack,antAt]
  cases (seqAt p.1 p.2).ant <;> rfl
theorem sucAtPrim : Primrec₂ sucAt := by
  apply Primrec₂.encode_iff.mp
  let h : Primrec (fun p : Ctx×Nat=>seqAt p.1 p.2) := seqAtPrim.comp Primrec.fst Primrec.snd
  refine Primrec₂.mk <| ((Primrec.list_getD (form Fm.bot)).comp (unpackPrim.comp (secondPrim.comp (Primrec.encode.comp h))) (Primrec.const 0)).of_eq ?_
  intro p
  change ((Aperture.KB.unpack (decode (Aperture.Graded.PrimitiveDescent.Walk.sequent (seqAt p.1 p.2))).2).getD 0 (form Fm.bot))=form (sucAt p.1 p.2)
  simp only [Aperture.Graded.PrimitiveDescent.Walk.sequent,Aperture.Batch.decoded,Aperture.KB.unpack_pack,sucAt]
  cases (seqAt p.1 p.2).suc <;> rfl

variable {X : Type} [Primcodable X]

theorem andC {a b : X→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>andT (a x) (b x)) := dualC (fnC ha (dualC hb))
theorem disC {a b : X→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>disT (a x) (b x)) := fnC (dualC ha) (dualC (dualC hb))
theorem pairC {a b : X→Ty} {i j : X→Nat} (ha : Computable a) (hb : Computable b) (hi : Computable i) (hj : Computable j) :
    Computable (fun x=>pairE (a x) (b x) (i x) (j x)) :=
  lamC (fnC ha (dualC hb)) (Computable.const G)
    (bindC (dualC hb) (Computable.const G) (callC (Computable.const 0) (Computable.succ.comp hi))
      (callC (Computable.const 0) (Computable.succ.comp (Computable.succ.comp hj))))
theorem injectC {a b : X→Ty} {i : X→Nat} (ha : Computable a) (hb : Computable b) (hi : Computable i) :
    Computable (fun x=>injectE (a x) (b x) (i x)) :=
  lamC (dualC ha) (dualC (dualC hb)) (lamC (dualC hb) (Computable.const G) (callC hi (Computable.const 2)))
theorem andOpenC {a b : X→Ty} {i : X→Nat} {v : X→Events} (ha : Computable a) (hb : Computable b) (hi : Computable i) (hv : Computable v) :
    Computable (fun x=>andOpenE (a x) (b x) (i x) (v x)) :=
  bindC (fnC ha (dualC hb)) (Computable.const G)
    (lamC ha (dualC hb) (lamC hb (Computable.const G) hv)) (callC (Computable.succ.comp hi) (Computable.const 0))
theorem offerC {a : X→Ty} {j : X→Nat} {es : X→Events} (ha : Computable a) (hj : Computable j) (he : Computable es) :
    Computable (fun x=>offerE (a x) (j x) (es x)) :=
  bindC ha (Computable.const G) he (callC (Computable.succ.comp hj) (Computable.const 0))
theorem realizeC {a : X→Ty} {v w : X→Events} (ha : Computable a) (hv : Computable v) (hw : Computable w) :
    Computable (fun x=>realizeE (a x) (v x) (w x)) :=
  bindC (jtC ha) ha (lamC (dualC ha) (Computable.const G) hv)
    (bindC (styC ha) ha hw (Computable.const (callE 0 1)))
theorem numPackageC {a : X→Ty} {v : X→Events} (ha : Computable a) (hv : Computable v) :
    Computable (fun x=>numPackageE (a x) (v x)) :=
  lamC (fnC (Computable.const G) (dualC ha)) (Computable.const G)
    (bindC (Computable.const G) (Computable.const G) hv (bindC (dualC ha) (Computable.const G)
      (Computable.const (callE 1 0)) (Computable.const (callE 0 3))))
theorem setPackageC {j i : X→Nat} {a b : X→Ty} {f s d : X→Nat}
    (hj : Computable j) (hi : Computable i) (ha : Computable a) (hb : Computable b)
    (hf : Computable f) (hs : Computable s) (hd : Computable d) :
    Computable (fun x=>setPackageE (j x) (i x) (a x) (b x) (f x) (s x) (d x)) :=
  lamC (allC hj (dualC ha)) (Computable.const G)
    (bindC (dualC hb) (Computable.const G)
      (useC hj hi (dualC ha) (dualC hb) (Computable.const 0) (Computable.succ.comp hs) (Computable.succ.comp hd))
      (callC (Computable.const 0) (Computable.succ.comp (Computable.succ.comp hf))))
theorem recNEventC {a : X→Ty} {i j k : X→Nat} (ha : Computable a) (hi : Computable i) (hj : Computable j) (hk : Computable k) :
    Computable (fun x=>[event 6 (direct (a x)) none (i x) (j x) (k x)]) :=
  oneC (eventC (Computable.const 6) (directC ha) (Computable.const none) hi hj hk)
theorem inductionC {a : X→Ty} (ha : Computable a) : Computable (fun x=>inductionE (a x)) :=
  lamC ha (fnC (fnC (Computable.const G) (fnC ha ha)) (fnC (Computable.const G) ha))
    (lamC (fnC (Computable.const G) (fnC ha ha)) (fnC (Computable.const G) ha)
      (lamC (Computable.const G) ha (recNEventC ha (Computable.const 2) (Computable.const 1) (Computable.const 0))))
theorem twinsC {a : X→Ty} (ha : Computable a) : Computable (fun x=>twinsE (a x)) :=
  bindC (fnC ha ha) (biC ha ha) (lamC ha ha (retC ha (Computable.const 0)))
    (pairC (fnC ha ha) (fnC ha ha) (Computable.const 0) (Computable.const 0))
theorem equalXC {i : X→Nat} (hi : Computable i) : Computable (fun x=>equalXE (i x)) := by
  have ha := varPrim.to_comp.comp hi
  exact lamC (Computable.const G) (biC ha ha) (twinsC ha)
theorem equalFC {j i : X→Nat} (hj : Computable j) (hi : Computable i) : Computable (fun x=>equalFE (j x) (i x)) := by
  have h0 : Computable (fun _ : X=>0) := Computable.const 0
  have ha := pointC hj hi h0
  have hb := biC ha ha
  exact genC hj (methodsC hj h0 hb) (lamC (stC hj h0) (fnC (gdC hj h0) hb) (lamC (gdC hj h0) hb (twinsC ha)))
theorem eqTC {j i l : X→Nat} (hj : Computable j) (hi : Computable i) (hl : Computable l) : Computable (fun x=>eqT (j x) (i x) (l x)) :=
  eqTPrim.to_comp.comp (hj.pair (hi.pair hl))
theorem extC {j : X→Nat} (hj : Computable j) : Computable (fun x=>extE (j x)) := by
  have h0 : Computable (fun _ : X=>0) := Computable.const 0
  have ha := eqTC hj (Computable.const 1) h0
  have hb := fnC ha ha
  have hib := allC hj hb
  exact genC hj (methodsC hj h0 hib) (lamC (stC hj h0) (fnC (gdC hj h0) hib)
    (lamC (gdC hj h0) hib (genC hj (methodsC hj h0 hb)
      (lamC (stC hj h0) (fnC (gdC hj h0) hb) (lamC (gdC hj h0) hb (lamC ha ha (retC ha h0)))))))
theorem actualNumberC {h : X→History} {n : X→Nat} (hh : Computable h) (hn : Computable n) :
    Computable (fun x=>actualNumber (h x) (n x)) := assignPrim.to_comp.comp hh (templateCodePrim.to_comp.comp hn)
theorem stableC {h : X→History} {n : X→Nat} (hh : Computable h) (hn : Computable n) :
    Computable (fun x=>stableCode (h x) (n x)) := stableCodeComputable.comp hh hn

theorem numAllRC {a : X→Ty} {k : X→Nat} {p s : X→Events} (ha : Computable a) (hk : Computable k) (hp : Computable p) (hs : Computable s) :
    Computable (fun x=>numAllRBody (a x) (k x) (p x) (s x)) :=
  bindC (fnC (Computable.const G) ha) (Computable.const G) (lamC (Computable.const G) ha (realizeC ha hp hs))
    (callC (Computable.succ.comp hk) (Computable.const 0))
theorem setAllRC {j k : X→Nat} {a : X→Ty} {p s : X→Events} (hj : Computable j) (ha : Computable a) (hk : Computable k) (hp : Computable p) (hs : Computable s) :
    Computable (fun x=>setAllRBody (j x) (a x) (k x) (p x) (s x)) :=
  bindC (allC hj ha) (Computable.const G) (genC hj (methodsC hj (Computable.const 0) ha)
    (lamC (stC hj (Computable.const 0)) (fnC (gdC hj (Computable.const 0)) ha)
      (lamC (gdC hj (Computable.const 0)) ha (realizeC ha hp hs))))
    (callC (Computable.succ.comp hk) (Computable.const 0))

theorem ifEqC {t : X→Nat} (ht : Computable t) (i : Nat) {a b : X→Events}
    (ha : Computable a) (hb : Computable b) : Computable (fun x=>if t x=i then a x else b x) :=
  (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const i)).to_comp).comp ht) ha hb).of_eq fun p=>by simp [beq_iff_eq]

theorem paOutputC {t j : X→Nat} (ht : Computable t) (hj : Computable j) :
    Computable (fun x=>offerE (ty (paIndex (t x)).formula) (j x) (axiomE (paIndex (t x)))) := by
  let leaf (a : PAAxiom) := offerC (Computable.const (ty a.formula)) hj (Computable.const (axiomE a))
  refine (ifEqC ht 0 (leaf .succNeZero) (ifEqC ht 1 (leaf .succInj) (ifEqC ht 2 (leaf .addZero)
    (ifEqC ht 3 (leaf .addSucc) (ifEqC ht 4 (leaf .mulZero) (leaf .mulSucc)))))).of_eq ?_
  intro p
  rcases t p with _ | _ | _ | _ | _ | n <;> rfl

set_option maxHeartbeats 1000000 in
theorem finishStateComputable (complex : Env→Nat→Events) (hcomplex : Computable₂ complex) :
    Computable (fun p : Env×Nat×Events×Events=>finishState complex p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let X := Env×Nat×Events×Events
  let ep : Computable (fun p:X=>p.1) := Computable.fst
  let n : Computable (fun p:X=>p.2.1) := Computable.fst.comp Computable.snd
  let v : Computable (fun p:X=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  let w : Computable (fun p:X=>p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  let c := Computable.fst.comp ep
  let h := Computable.fst.comp (Computable.snd.comp ep)
  let l := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp ep))
  let k := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp ep))
  let hi := topPrim.to_comp.comp l
  let hj := topPrim.to_comp.comp k
  let t := rulePrim.to_comp.comp n
  let z := dataPrim.to_comp.comp n
  let lc := firstCodePrim.to_comp.comp n
  let rc := secondCodePrim.to_comp.comp n
  let A := formulaTypePrim.to_comp.comp (antAtPrim.to_comp.comp c lc)
  let B := formulaTypePrim.to_comp.comp (sucAtPrim.to_comp.comp c lc)
  let C := formulaTypePrim.to_comp.comp (antAtPrim.to_comp.comp c rc)
  let D := formulaTypePrim.to_comp.comp (sucAtPrim.to_comp.comp c rc)
  let F := typeFoldPrim.to_comp.comp z
  let s := firstPrim.to_comp.comp z
  let b := firstPrim.to_comp.comp (secondPrim.to_comp.comp z)
  let x := secondPrim.to_comp.comp (secondPrim.to_comp.comp z)
  let U := typeFoldPrim.to_comp.comp b
  let xi := secondPrim.to_comp.comp x
  let g := Computable.pred.comp s
  let hz0 : Computable (fun _ : X=>0) := Computable.const 0
  let hz1 : Computable (fun _ : X=>1) := Computable.const 1
  let ground : Computable (fun _ : X=>G) := Computable.const G
  let test (i:Nat) {f g : X→Events} (hf : Computable f) (hg : Computable g) := ifEqC t i hf hg
  have h1 := callC hj hi
  have h2 := retC ground hi
  have h9 := bindC (dualC F) ground (lamC F ground w) v
  have h11 := bindC (dualC A) ground (lamC A ground v) (callC (Computable.succ.comp hj) hz0)
  have h12 := bindC (dualC B) ground (lamC B ground (bindC C ground (callC (Computable.succ.comp hi) hz0) w)) v
  have h13 := bindC (fnC A B) ground (lamC A B
    (realizeC B v (stableC (shiftPrim.to_comp.comp (Computable.const 2) h) (Computable.encode.comp (sucAtPrim.to_comp.comp c lc)))))
    (callC (Computable.succ.comp hj) hz0)
  have h14 := andOpenC A F hi v
  have h15 := andOpenC F A hi v
  have h16 := bindC (dualC B) ground
    (lamC B ground (bindC (dualC D) ground (lamC D ground (bindC (andC B D) ground
      (pairC B D hz1 hz0) (callC (Computable.succ.comp (Computable.succ.comp (Computable.succ.comp hj))) hz0))) w)) v
  have h17 := bindC (dualC A) ground (lamC A ground v)
    (bindC (dualC C) ground (lamC C ground w) (bindC (dualC (dualC C)) ground
      (callC (Computable.succ.comp (Computable.succ.comp hi)) hz1) (Computable.const (callE 0 1))))
  have h18 := bindC (dualC B) ground (lamC B ground (bindC (disC B F) ground
    (injectC B F hz1) (callC (Computable.succ.comp (Computable.succ.comp hj)) hz0))) v
  have h19 := bindC (dualC B) ground (lamC B ground (bindC (disC F B) ground
    (injectC F B hz0) (callC (Computable.succ.comp (Computable.succ.comp hj)) hz0))) v
  have h20 := ifEqC s 0 (bindC ground ground (actualNumberC h xi) (bindC A ground (callC (Computable.succ.comp hi) hz0) v))
    (bindC A ground (useC g xi U A hi (lookupC hz1 g h xi) (lookupC (Computable.const 2) g h xi)) v)
  have h22 := ifEqC s 0 (bindC (dualC B) ground (lamC U ground (bindC (dualC (fnC ground (dualC U))) ground
    (numPackageC U (actualNumberC (shiftPrim.to_comp.comp (Computable.const 2) h) xi))
    (callC (Computable.succ.comp (Computable.succ.comp hj)) hz0))) v)
    (bindC (dualC B) ground (lamC B ground (bindC (dualC (allC g (dualC U))) ground
      (setPackageC g xi U B hz0 (Computable.succ.comp (lookupC hz1 g h xi)) (Computable.succ.comp (lookupC (Computable.const 2) g h xi)))
      (callC (Computable.succ.comp (Computable.succ.comp hj)) hz0))) v)
  have st := stableC (shiftPrim.to_comp.comp hz1 (enterSortPrim.to_comp.comp s h)) b
  have h21 := ifEqC s 0 (numAllRC U hj v st) (setAllRC g U hj v st)
  have h23 := ifEqC s 0 (bindC (fnC ground (dualC U)) ground
      (lamC ground (dualC U) (lamC U ground v)) (callC (Computable.succ.comp hi) hz0))
    (bindC (allC g (dualC U)) ground (genC g (methodsC g hz0 (dualC U))
      (lamC (stC g hz0) (fnC (gdC g hz0) (dualC U)) (lamC (gdC g hz0) (dualC U) (lamC U ground v))))
      (callC (Computable.succ.comp hi) hz0))
  have extA := eqTC z hz1 hz0
  have h25 := offerC (allC z (allC z (fnC extA extA))) hj (extC z)
  have h26 := offerC (fnC F (fnC (fnC ground (fnC F F)) (fnC ground F))) hj (inductionC F)
  let q := firstPrim.to_comp.comp z
  let u := secondPrim.to_comp.comp (secondPrim.to_comp.comp z)
  have h27 := ifEqC q 0 (offerC (jtC ground) hj (Computable.const yesE))
    (ifEqC q 1 (offerC (eqTC hz0 u u) hj (equalXC u))
      (offerC (eqTC (Computable.pred.comp q) u u) hj (equalFC (Computable.pred.comp (Computable.pred.comp q)) u)))
  have h28 := bindC (fnC ground ground) ground
    (lamC ground ground (callC (Computable.succ.comp hj) (Computable.succ.comp (topPrim.to_comp.comp ((Primrec.list_tail.to_comp).comp l)))))
    (callC (Computable.succ.comp hi) hz0)
  have h29 := paOutputC z hj
  have hrest := hcomplex.comp ep n
  let eqTest (f : X→Nat) (hf : Computable f) (k : Nat) := (((Primrec.beq.comp Primrec.id (Primrec.const k)).to_comp).comp hf)
  -- The two exceptional leaves are supplied by the actual source
  -- Exchange generator; every other case is accounted for here.
  have h28cond := Computable.cond (Primrec.and.to_comp.comp (eqTest _ t 28) (eqTest _ s 0)) h28 (test 29 h29 hrest)
  have hstruct := (test 3 v (test 4 v (test 5 v (test 6 v (test 7 v (test 8 v (test 10 v (test 9 h9 (test 11 h11 (test 12 h12 (test 13 h13 (test 14 h14 (test 15 h15 (test 16 h16 (test 17 h17 (test 18 h18 (test 19 h19 (test 20 h20 (test 22 h22 (test 21 h21 (test 23 h23 (test 25 h25 (test 26 h26 (test 27 h27 h28cond))))))))))))))))))))))))
  refine (test 1 h1 (test 2 h2 hstruct)).of_eq ?_
  intro p
  simp only [finishState]
  rcases htag : rule p.2.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [beq_iff_eq]
  all_goals rfl

#print axioms finishStateComputable
#print axioms setAllRC
#print axioms seqAtPrim
end NativeQuery.SourceWalkFinish
