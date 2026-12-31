import NativeQueryComputability.SourceEventComputable

/-! Literal recursive machine for the complete source stabilization
algorithm. It works on the original numerical formula codes and
finite address histories, and generates exactly the original
checked source stability events on valid inputs. -/
namespace NativeQuery.SourceStableMachine
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open NativeQuery.SourceEventComputable NativeQuery.SourceSignatureComputable NativeQuery.SourceFormulaTypeComputable
open NativeQuery.AddressedTypeCoding
open NativeQuery.FrameAddressMachine (History lookup Represents)
open Aperture.ComputabilityBridge Aperture.Graded.PrimitiveDescent.Index
open Aperture.Graded.PrimitiveDescent.Walk (form term)
open Aperture.Batch (decoded)
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

-- Numeric core of these templates: all sort and source variable
-- indices are obtained by the original canonical source decoder.
def biArg (a b : Ty) := fn (fn a b) (fn (fn b a) G)
def eqCodeE (s i l : Nat) : Events :=
  if s=0 then joinE G else
  if s=1 then let a:=Ty.var i; let b:=Ty.var l
    stepE G (biT a b) (stepE (biArg a b) G bottomE)
  else let j:=s-2; let a:=point j i 0; let b:=point j l 0
    everyE j (biT a b) (stepE (biArg a b) G bottomE)

def memCodeE (h : History) (s x y : Nat) : Events :=
  if s=0 then let i:=(Aperture.Batch.decode y).2
    bindE G (sty (.var i)) (assign (lookup 0 0 h) (templateCode (Aperture.Batch.decode x).2)) (callE (lookup 1 0 h i+1) 0)
  else let j:=s-1; let i:=(Aperture.Batch.decode x).2; let f:=(Aperture.Batch.decode y).2
    useE j i (sty (point j f 0)) (sty (point j f i))
      (lookup 1 (j+1) h f) (lookup 1 j h i) (lookup 2 j h i)

def exCodeE (s : Nat) (a : Ty) : Events :=
  stepE (if s=0 then fn G (fn a G) else allT (s-1) (fn a G)) G bottomE

def allCodeWrap (s : Nat) (a : Ty) (es : Events) : Events :=
  if s=0 then stepE G a es else everyE (s-1) a es

def allHistory (s : Nat) (h : History) : History :=
  if s=0 then (1,0)::(0,0)::h else (2,s-1)::(0,0)::h

variable {X : Type} [Primcodable X]

theorem biArgC {a b : X→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>biArg (a x) (b x)) :=
  fnC (fnC ha hb) (dualC (fnC hb ha))
theorem biC {a b : X→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>biT (a x) (b x)) :=
  dualC (biArgC ha hb)
theorem pointC {j f i : X→Nat} (hj : Computable j) (hf : Computable f) (hi : Computable i) :
    Computable (fun x=>point (j x) (f x) (i x)) := pointPrim.to_comp.comp (hj.pair (hf.pair hi))
section
attribute [local irreducible] lookup
set_option maxHeartbeats 1000000 in
theorem lookupC {m s i : X→Nat} {h : X→History} (hm : Computable m) (hs : Computable s) (hh : Computable h) (hi : Computable i) :
    Computable (fun x=>lookup (m x) (s x) (h x) (i x)) :=
  NativeQuery.FrameAddressMachine.lookupPrim.to_comp.comp (hm.pair (hs.pair (hh.pair hi)))
end

theorem eqCodeC {s i l : X→Nat} (hs : Computable s) (hi : Computable i) (hl : Computable l) :
    Computable (fun x=>eqCodeE (s x) (i x) (l x)) := by
  have ha := varPrim.to_comp.comp hi
  have hb := varPrim.to_comp.comp hl
  have hj := Computable.pred.comp (Computable.pred.comp hs)
  have hpa := pointC hj hi (Computable.const 0)
  have hpb := pointC hj hl (Computable.const 0)
  have h1 := stepC (Computable.const G) (biC ha hb) (stepC (biArgC ha hb) (Computable.const G) (Computable.const bottomE))
  have h2 := everyC hj (biC hpa hpb) (stepC (biArgC hpa hpb) (Computable.const G) (Computable.const bottomE))
  exact (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp).comp hs)
    (Computable.const (joinE G)) (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp).comp hs) h1 h2)).of_eq fun p=>by simp [eqCodeE,beq_iff_eq,Nat.sub_sub]

theorem memCodeC {h : X→History} {s x y : X→Nat} (hh : Computable h) (hs : Computable s) (hx : Computable x) (hy : Computable y) :
    Computable (fun p=>memCodeE (h p) (s p) (x p) (y p)) := by
  let hz0 : Computable (fun _ : X=>0) := Computable.const 0
  have hi := secondPrim.to_comp.comp hx
  have hf := secondPrim.to_comp.comp hy
  have hj := Computable.pred.comp hs
  have hn := templateCodePrim.to_comp.comp hi
  have hnum := assignPrim.to_comp.comp hh hn
  have h1 := bindC (Computable.const G) (styC (varPrim.to_comp.comp hf)) hnum
    (callC (Computable.succ.comp (lookupC (Computable.const 1) hz0 hh hf)) hz0)
  have h2 := useC hj hi (styC (pointC hj hf hz0)) (styC (pointC hj hf hi))
    (lookupC (Computable.const 1) (Computable.succ.comp hj) hh hf)
    (lookupC (Computable.const 1) hj hh hi) (lookupC (Computable.const 2) hj hh hi)
  exact (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp).comp hs) h1 h2).of_eq fun p=>by
    simp [memCodeE,beq_iff_eq]

theorem exCodeC {s : X→Nat} {a : X→Ty} (hs : Computable s) (ha : Computable a) :
    Computable (fun p=>exCodeE (s p) (a p)) :=
  (stepC (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp).comp hs)
    (fnC (Computable.const G) (dualC ha)) (allC (Computable.pred.comp hs) (dualC ha))) (Computable.const G) (Computable.const bottomE)).of_eq fun p=>by
      simp [exCodeE,beq_iff_eq]

theorem allWrapC {s : X→Nat} {a : X→Ty} {es : X→Events} (hs : Computable s) (ha : Computable a) (he : Computable es) :
    Computable (fun p=>allCodeWrap (s p) (a p) (es p)) :=
  (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp).comp hs)
    (stepC (Computable.const G) ha he) (everyC (Computable.pred.comp hs) ha he)).of_eq fun p=>by simp [allCodeWrap,beq_iff_eq]

theorem allHistoryC {s : X→Nat} {h : X→History} (hs : Computable s) (hh : Computable h) :
    Computable (fun p=>allHistory (s p) (h p)) :=
  (Computable.cond (((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp).comp hs)
    (Computable.list_cons.comp (Computable.const (1,0)) (Computable.list_cons.comp (Computable.const (0,0)) hh))
    (Computable.list_cons.comp ((Computable.const 2).pair (Computable.pred.comp hs)) (Computable.list_cons.comp (Computable.const (0,0)) hh))).of_eq fun p=>by simp [allHistory,beq_iff_eq]

abbrev SArg := History×Nat
open Encodable Nat.Partrec.Code

def evalStable (c : Nat.Partrec.Code) (p : SArg) : Part Events :=
  (eval c (Encodable.encode p)).bind fun n=>(Encodable.decode (α:=Events) n : Part Events)
theorem evalStablePartrec : Partrec₂ evalStable := by
  change Partrec (fun p : Nat.Partrec.Code×SArg=>evalStable p.1 p.2)
  exact Partrec.bind (eval_part.comp Computable.fst (Computable.encode.comp Computable.snd))
    ((Computable.ofOption (Computable.decode.comp (Computable.snd : Computable (Prod.snd : (Nat.Partrec.Code×SArg)×Nat→Nat)))).to₂)
theorem evalStableExact (c : Nat.Partrec.Code) (p : SArg) (es : Events)
    (h : eval c (Encodable.encode p)=Part.some (Encodable.encode es)) : evalStable c p=Part.some es := by simp [evalStable,h]

private theorem partCond {A B : Type} [Primcodable A] [Primcodable B]
    {c : A→Bool} {f g : A→Part B} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a=>if c a then f a else g a) := by
  obtain ⟨cf,ecf⟩ := exists_code.mp hf
  obtain ⟨cg,ecg⟩ := exists_code.mp hg
  have h := Partrec.bind (eval_part.comp (Computable.cond hc (Computable.const cf) (Computable.const cg)) Computable.encode)
    ((Computable.ofOption ((@Computable.decode B _).comp (Computable.snd : Computable (Prod.snd : A×Nat→Nat)))).to₂)
  refine h.of_eq fun a=>?_
  cases c a <;> simp [ecf,ecg,Part.bind_map,Part.coe_some,Part.bind_some_right,encodek]

def stableStep (c : Nat.Partrec.Code) (p : SArg) : Part Events :=
  let h:=p.1; let t:=(Aperture.Batch.decode p.2).1; let v:=(Aperture.Batch.decode p.2).2
  let a:=(Aperture.Batch.decode v).1; let b:=(Aperture.Batch.decode v).2
  let x:=(Aperture.Batch.decode b).1; let y:=(Aperture.Batch.decode b).2
  if t=1 then Part.some (eqCodeE a (Aperture.Batch.decode x).2 (Aperture.Batch.decode y).2) else
  if t=2 then Part.some (memCodeE h a x y) else
  if t=3 then Part.some (stepE (typeFold v) G bottomE) else
  if t=4 then (evalStable c ((0,0)::(0,0)::h,b)).map (stepE (typeFold a) (typeFold b)) else
  if t=5 then Part.some (stepE (fn (typeFold a) (fn (typeFold b) G)) G bottomE) else
  if t=6 then Part.some (stepE (fn (typeFold a) G) (fn (fn (typeFold b) G) G) (stepE (fn (typeFold b) G) G bottomE)) else
  if t=7 then (evalStable c (allHistory a h,b)).map (allCodeWrap a (typeFold b)) else
  if t=8 then Part.some (exCodeE a (typeFold b)) else Part.some bottomE

section
attribute [local irreducible] eqCodeE memCodeE exCodeE allCodeWrap allHistory stepE lookup evalStable
theorem stableStepPartrec : Partrec₂ stableStep := by
  let X := Nat.Partrec.Code×SArg
  let hc : Computable (fun p : X=>p.1) := Computable.fst
  let hh : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  let hn : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  let ht := firstPrim.comp hn
  let hv := secondPrim.comp hn
  let ha := firstPrim.comp hv
  let hb := secondPrim.comp hv
  let hx := firstPrim.comp hb
  let hy := secondPrim.comp hb
  let ca := typeFoldPrim.to_comp.comp ha.to_comp
  let cb := typeFoldPrim.to_comp.comp hb.to_comp
  let cv := typeFoldPrim.to_comp.comp hv.to_comp
  let ground : Computable (fun _ : X=>G) := Computable.const G
  let bot : Computable (fun _ : X=>bottomE) := Computable.const bottomE
  let h1 := (eqCodeC ha.to_comp ((secondPrim.comp hx).to_comp) ((secondPrim.comp hy).to_comp)).partrec
  let h2 := (memCodeC hh ha.to_comp hx.to_comp hy.to_comp).partrec
  let h3 := (stepC cv ground bot).partrec
  let h4a : Partrec (fun p : X=>evalStable p.1 ((0,0)::(0,0)::p.2.1,(Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).2)) :=
    evalStablePartrec.comp hc ((Computable.list_cons.comp (Computable.const (0,0)) (Computable.list_cons.comp (Computable.const (0,0)) hh)).pair hb.to_comp)
  let h4 := h4a.map (stepC (ca.comp Computable.fst) (cb.comp Computable.fst) Computable.snd).to₂
  let h5 := (stepC (fnC ca (dualC cb)) ground bot).partrec
  let h6 := (stepC (dualC ca) (dualC (dualC cb)) (stepC (dualC cb) ground bot)).partrec
  let h7a : Partrec (fun p : X=>evalStable p.1 (allHistory (Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).1 p.2.1,(Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).2)) :=
    evalStablePartrec.comp hc ((allHistoryC ha.to_comp hh).pair hb.to_comp)
  let h7 := h7a.map (allWrapC (ha.to_comp.comp Computable.fst) (cb.comp Computable.fst) Computable.snd).to₂
  let h8 := (exCodeC ha.to_comp cb).partrec
  let test (i : Nat) := (Primrec.beq.comp ht (Primrec.const i)).to_comp
  refine (partCond (test 1) h1 (partCond (test 2) h2 (partCond (test 3) h3 (partCond (test 4) h4
    (partCond (test 5) h5 (partCond (test 6) h6 (partCond (test 7) h7 (partCond (test 8) h8 bot.partrec)))))))).of_eq ?_
  intro p
  simp [stableStep,beq_iff_eq]
end

def phi (c : Nat.Partrec.Code) (n : Nat) : Part Nat :=
  ((Encodable.decode (α:=SArg) n : Option SArg):Part SArg).bind fun p=>(stableStep c p).map Encodable.encode
theorem phiPartrec : Partrec₂ phi := by
  change Partrec (fun p : Nat.Partrec.Code×Nat=>phi p.1 p.2)
  have h : Partrec (fun p : (Nat.Partrec.Code×Nat)×SArg=>stableStep p.1.1 p.2) :=
    stableStepPartrec.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.snd))
    (h.map (Computable.encode.comp Computable.snd).to₂).to₂

-- A direct finite recursive producer; malformed numeric syntax
-- follows the same default branches as the machine.
def stableCode (h : History) (n : Nat) : Events :=
  let t:=(Aperture.Batch.decode n).1; let v:=(Aperture.Batch.decode n).2
  let a:=(Aperture.Batch.decode v).1; let b:=(Aperture.Batch.decode v).2
  let x:=(Aperture.Batch.decode b).1; let y:=(Aperture.Batch.decode b).2
  if t=1 then eqCodeE a (Aperture.Batch.decode x).2 (Aperture.Batch.decode y).2 else
  if t=2 then memCodeE h a x y else
  if t=3 then stepE (typeFold v) G bottomE else
  if _ht:t=4 then stepE (typeFold a) (typeFold b) (stableCode ((0,0)::(0,0)::h) b) else
  if t=5 then stepE (fn (typeFold a) (fn (typeFold b) G)) G bottomE else
  if t=6 then stepE (fn (typeFold a) G) (fn (fn (typeFold b) G) G) (stepE (fn (typeFold b) G) G bottomE) else
  if _ht:t=7 then allCodeWrap a (typeFold b) (stableCode (allHistory a h) b) else
  if t=8 then exCodeE a (typeFold b) else bottomE
termination_by n
decreasing_by
  all_goals
    have he:=FoldOps.pair_ge (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2
    have hv:=FoldOps.pair_ge (Aperture.Batch.decode (Aperture.Batch.decode n).2).1 (Aperture.Batch.decode (Aperture.Batch.decode n).2).2
    rw [Aperture.Batch.encoded] at he hv
    omega

theorem stableMachine : ∃ c : Nat.Partrec.Code, ∀ p : SArg, eval c (Encodable.encode p)=Part.some (Encodable.encode (stableCode p.1 p.2)) := by
  obtain ⟨c,hc⟩ := fixed_point₂ phiPartrec
  have hstep (p : SArg) : eval c (Encodable.encode p)=(stableStep c p).map Encodable.encode := by rw [hc,phi,encodek,Part.coe_some,Part.bind_some]
  refine ⟨c,fun p=>?_⟩
  obtain ⟨h,n⟩ := p
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih=>
    rw [hstep,stableCode]
    dsimp only [stableStep]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split
    · rename_i heq
      have he:=FoldOps.pair_ge (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2
      have hv:=FoldOps.pair_ge (Aperture.Batch.decode (Aperture.Batch.decode n).2).1 (Aperture.Batch.decode (Aperture.Batch.decode n).2).2
      rw [Aperture.Batch.encoded] at he hv
      rw [heq] at he
      rw [evalStableExact _ _ _ (ih _ (by omega) _)]
      rfl
    · split <;> try rfl
      split <;> try rfl
      split
      · rename_i heq
        have he:=FoldOps.pair_ge (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2
        have hv:=FoldOps.pair_ge (Aperture.Batch.decode (Aperture.Batch.decode n).2).1 (Aperture.Batch.decode (Aperture.Batch.decode n).2).2
        rw [Aperture.Batch.encoded] at he hv
        rw [heq] at he
        rw [evalStableExact _ _ _ (ih _ (by omega) _)]
        rfl
      · split <;> rfl

theorem stableCodeComputable : Computable₂ stableCode := by
  obtain ⟨c,hc⟩ := stableMachine
  have h := evalStablePartrec.comp (Computable.const c) (Computable.id : Computable (fun p:SArg=>p))
  apply h.of_eq_tot
  intro p
  change stableCode p.1 p.2 ∈ evalStable c p
  rw [evalStableExact _ _ _ (hc p)]
  exact Part.mem_some _

theorem stableCodeExact (c : Ctx) (h : History) (a : Fm) (ok : a.wf c=true) :
    stableCode h (form a)=stableEvents h a := by
  induction a generalizing c h with
  | bot=>rw [stableCode];rfl
  | eq s x y=>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,hx⟩ := Bool.and_eq_true_iff.mp hx
    cases s with
    | nat=>rw [stableCode]; simp [form,decoded,eqCodeE,stableEvents,SortTy.level]
    | set t=>
      obtain ⟨i,rfl,_⟩ := namedCell c t x hx
      obtain ⟨l,rfl,_⟩ := namedCell c t y hy
      cases t <;> rw [stableCode] <;> simp [form,term,decoded,eqCodeE,stableEvents,SortTy.level,eqSetE,biArg]
  | mem s x y=>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,hx⟩ := Bool.and_eq_true_iff.mp hx
    obtain ⟨f,rfl,_⟩ := namedCell c s y hy
    cases s with
    | nat=>
      obtain ⟨t,rfl,_⟩ := numericCell c x hx
      rw [stableCode]
      simp [form,term,decoded,memCodeE,stableEvents,SortTy.level,memNumberE,numberEvents,templateExact]
    | set t=>
      obtain ⟨i,rfl,_⟩ := namedCell c t x hx
      rw [stableCode]
      simp [form,term,decoded,memCodeE,stableEvents,SortTy.level,memSetE]
  | neg a ih=>rw [stableCode];simp [form,decoded,typeFoldExact,stableEvents]
  | imp a b ia ib=>
    rw [stableCode]
    simp only [form,decoded,Nat.reduceEqDiff,ite_false,dite_true,typeFoldExact,stableEvents]
    rw [ib c _ (Bool.and_eq_true_iff.mp ok).2]
  | and a b ia ib=>rw [stableCode];simp [form,decoded,typeFoldExact,stableEvents]
  | or a b ia ib=>rw [stableCode];simp [form,decoded,typeFoldExact,stableEvents]
  | ex s a ih=>cases s <;> rw [stableCode] <;> simp [form,decoded,typeFoldExact,stableEvents,exCodeE,SortTy.level,universalT,dual]
  | all s a ih=>
    obtain ⟨allow,ha⟩ := Bool.and_eq_true_iff.mp ok
    cases s with
    | nat=>
      rw [stableCode]
      simp only [form,decoded,Nat.reduceEqDiff,ite_false,dite_false,dite_true,typeFoldExact,stableEvents,SortTy.level,allCodeWrap,allHistory,ite_true]
      rw [ih _ _ ha]
    | set t=>
      rw [stableCode]
      simp only [form,decoded,Nat.reduceEqDiff,ite_false,dite_false,dite_true,typeFoldExact,stableEvents,SortTy.level,allCodeWrap,allHistory,Nat.add_one_ne_zero,Nat.add_sub_cancel,ite_false]
      rw [ih _ _ ha]

theorem stableCodeFrame {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ) (a : Fm) (ok : a.wf c=true) :
    stableCode h (form a)=emitStable (stable numeric c a ok) Δ := by
  rw [stableCodeExact c h a ok,stableExact R a ok]

#print axioms stableCodeExact
#print axioms stableCodeFrame
#print axioms stableStepPartrec
#print axioms stableCodeComputable
end NativeQuery.SourceStableMachine
