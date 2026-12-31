import NativeQueryComputability.TypeTranslation

/-! Reusable total recursive folding on canonical addressed type
syntax with an explicit state update at either binder. -/
namespace NativeQuery.AddressedTypeFold
open Aperture.Tier (Ty)
open NativeQuery.AddressedTypeCoding
open Aperture.Batch Aperture.ComputabilityBridge
open Encodable Nat.Partrec.Code
open scoped NativeQuery.AddressedTypeCoding

variable {Env Out : Type} [Primcodable Env] [Primcodable Out]

structure Spec (Env Out : Type) where
  ground : Env→Out
  var : Env→Nat→Out
  arr : Env→Out→Out→Out
  allEnv : Env→Nat→Env
  all : Env→Nat→Out→Out
  appEnv : Env→Nat→Env
  app : Env→Nat→Nat→Out→Out

structure Effective (s : Spec Env Out) : Prop where
  ground : Computable s.ground
  var : Computable₂ s.var
  arr : Computable (fun p : Env×Out×Out=>s.arr p.1 p.2.1 p.2.2)
  allEnv : Computable₂ s.allEnv
  all : Computable (fun p : Env×Nat×Out=>s.all p.1 p.2.1 p.2.2)
  appEnv : Computable₂ s.appEnv
  app : Computable (fun p : Env×Nat×Nat×Out=>s.app p.1 p.2.1 p.2.2.1 p.2.2.2)

def fold (s : Spec Env Out) (e : Env) : Ty→Out
  | .ground=>s.ground e
  | .var i=>s.var e i
  | .arr u v=>s.arr e (fold s e u) (fold s e v)
  | .all j u=>s.all e j (fold s (s.allEnv e j) u)
  | .app j f u=>s.app e j f (fold s (s.appEnv e j) u)

abbrev Arg (Env : Type) := Env×Nat

private theorem partCond {A B : Type} [Primcodable A] [Primcodable B]
    {c : A→Bool} {f g : A→Part B} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a=>if c a then f a else g a) := by
  obtain ⟨cf,ecf⟩ := exists_code.mp hf
  obtain ⟨cg,ecg⟩ := exists_code.mp hg
  have h := Partrec.bind (eval_part.comp (Computable.cond hc (Computable.const cf) (Computable.const cg)) Computable.encode)
    ((Computable.ofOption ((@Computable.decode B _).comp (Computable.snd : Computable (Prod.snd : A×Nat→Nat)))).to₂)
  refine h.of_eq fun a=>?_
  cases c a <;> simp [ecf,ecg,Part.bind_map,Part.coe_some,Part.bind_some_right,encodek]

def evalFold (c : Nat.Partrec.Code) (a : Arg Env) : Part Out :=
  (eval c (Encodable.encode a)).bind fun n=>(Encodable.decode (α:=Out) n : Part Out)

theorem evalFoldPartrec : Partrec₂ (@evalFold Env Out _ _) := by
  change Partrec (fun p : Nat.Partrec.Code×Arg Env=>evalFold p.1 p.2)
  exact Partrec.bind (eval_part.comp Computable.fst (Computable.encode.comp Computable.snd))
    ((Computable.ofOption (Computable.decode.comp (Computable.snd : Computable (Prod.snd : (Nat.Partrec.Code×Arg Env)×Nat→Nat)))).to₂)

theorem evalFoldExact (c : Nat.Partrec.Code) (a : Arg Env) (t : Out)
    (h : eval c (Encodable.encode a)=Part.some (Encodable.encode t)) : evalFold c a=Part.some t := by simp [evalFold,h]

def step (s : Spec Env Out) (c : Nat.Partrec.Code) (p : Arg Env) : Part Out :=
  let e:=p.1; let t:=(Aperture.Batch.decode p.2).1; let v:=(Aperture.Batch.decode p.2).2
  let a:=(Aperture.Batch.decode v).1; let b:=(Aperture.Batch.decode v).2
  if t=1 then Part.some (s.var e v) else
  if t=2 then (evalFold c (e,a)).bind fun u=>(evalFold c (e,b)).map fun w=>s.arr e u w else
  if t=3 then (evalFold c (s.allEnv e a,b)).map (s.all e a) else
  if t=4 then (evalFold c (s.appEnv e a,(Aperture.Batch.decode b).2)).map (s.app e a (Aperture.Batch.decode b).1) else Part.some (s.ground e)

theorem stepPartrec (s : Spec Env Out) (hs : Effective s) : Partrec₂ (step s) := by
  let X := Nat.Partrec.Code×Arg Env
  have hc : Computable (fun p : X=>p.1) := Computable.fst
  have he : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  have ht := firstPrim.comp hn
  have hv := secondPrim.comp hn
  have ha := firstPrim.comp hv
  have hb := secondPrim.comp hv
  have hf := firstPrim.comp hb
  have hw := secondPrim.comp hb
  have h1 := (hs.var.comp he.to_comp hv.to_comp).partrec
  have h2a : Partrec (fun p : X=>evalFold (Out:=Out) p.1 (p.2.1,(Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).1)) :=
    evalFoldPartrec.comp hc (he.to_comp.pair ha.to_comp)
  have h2b : Partrec (fun p : X×Out=>evalFold (Out:=Out) p.1.1 (p.1.2.1,(Aperture.Batch.decode (Aperture.Batch.decode p.1.2.2).2).2)) :=
    evalFoldPartrec.comp (hc.comp Computable.fst) ((he.to_comp.comp Computable.fst).pair (hb.to_comp.comp Computable.fst))
  have h2 := Partrec.bind h2a (h2b.map (hs.arr.comp ((he.to_comp.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂).to₂
  have h3a : Partrec (fun p : X=>evalFold (Out:=Out) p.1 (s.allEnv p.2.1 (Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).1,(Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).2)) :=
    evalFoldPartrec.comp hc ((hs.allEnv.comp he.to_comp ha.to_comp).pair hb.to_comp)
  have h3 := h3a.map (hs.all.comp ((he.to_comp.comp Computable.fst).pair ((ha.to_comp.comp Computable.fst).pair Computable.snd))).to₂
  have h4a : Partrec (fun p : X=>evalFold (Out:=Out) p.1 (s.appEnv p.2.1 (Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).1,(Aperture.Batch.decode (Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).2).2)) :=
    evalFoldPartrec.comp hc ((hs.appEnv.comp he.to_comp ha.to_comp).pair hw.to_comp)
  have h4 := h4a.map (hs.app.comp ((he.to_comp.comp Computable.fst).pair ((ha.to_comp.comp Computable.fst).pair ((hf.to_comp.comp Computable.fst).pair Computable.snd)))).to₂
  let test (i : Nat) := (Primrec.beq.comp ht (Primrec.const i)).to_comp
  refine (partCond (test 1) h1 (partCond (test 2) h2 (partCond (test 3) h3 (partCond (test 4) h4 (hs.ground.comp he.to_comp).partrec)))).of_eq ?_
  intro p
  simp [step,beq_iff_eq]

def phi (s : Spec Env Out) (c : Nat.Partrec.Code) (n : Nat) : Part Nat :=
  ((Encodable.decode (α:=Arg Env) n : Option (Arg Env)) : Part (Arg Env)).bind fun p=>(step s c p).map Encodable.encode

theorem phiPartrec (s : Spec Env Out) (hs : Effective s) : Partrec₂ (phi s) := by
  change Partrec (fun p : Nat.Partrec.Code×Nat=>phi s p.1 p.2)
  have h : Partrec (fun p : (Nat.Partrec.Code×Nat)×Arg Env=>step s p.1.1 p.2) :=
    (stepPartrec s hs).comp (Computable.fst.comp Computable.fst) Computable.snd
  exact Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.snd))
    (h.map (Computable.encode.comp Computable.snd).to₂).to₂

theorem foldMachine (s : Spec Env Out) (hs : Effective s) : ∃ c : Nat.Partrec.Code, ∀ e a,
    eval c (Encodable.encode (e,AddressedTypeCoding.code a))=Part.some (Encodable.encode (fold s e a)) := by
  obtain ⟨c,hc⟩ := fixed_point₂ (phiPartrec s hs)
  have hstep (e : Env) (a : Nat) : eval c (Encodable.encode (e,a))=(step s c (e,a)).map Encodable.encode := by
    rw [hc,phi,encodek,Part.coe_some,Part.bind_some]
  refine ⟨c,fun e a=>?_⟩
  induction a generalizing e with
  | ground=>rw [hstep];rfl
  | var i=>rw [hstep];simp [step,AddressedTypeCoding.code,decoded,fold]
  | arr a b ia ib=>
    rw [hstep]
    simp only [step,AddressedTypeCoding.code,decoded,Nat.reduceEqDiff,ite_true,ite_false]
    rw [evalFoldExact _ _ _ (ia e),evalFoldExact _ _ _ (ib e)]
    simp [fold,Part.bind_some,Part.map_some]
  | all j b ih=>
    rw [hstep]
    simp only [step,AddressedTypeCoding.code,decoded,Nat.reduceEqDiff,ite_true,ite_false]
    rw [evalFoldExact _ _ _ (ih (s.allEnv e j))]
    simp [fold]
  | app j f b ih=>
    rw [hstep]
    simp only [step,AddressedTypeCoding.code,decoded,Nat.reduceEqDiff,ite_true,ite_false]
    rw [evalFoldExact _ _ _ (ih (s.appEnv e j))]
    simp [fold]

theorem foldComputable (s : Spec Env Out) (hs : Effective s) : Computable₂ (fold s) := by
  obtain ⟨c,hc⟩ := foldMachine s hs
  have h : Partrec (fun p : Env×Ty=>evalFold (Out:=Out) c (p.1,AddressedTypeCoding.code p.2)) :=
    evalFoldPartrec.comp (Computable.const c) (Computable.fst.pair (Computable.encode.comp Computable.snd))
  apply h.of_eq_tot
  intro p
  rw [evalFoldExact _ _ _ (hc p.1 p.2)]
  exact Part.mem_some _

#print axioms foldMachine
#print axioms foldComputable
end NativeQuery.AddressedTypeFold
