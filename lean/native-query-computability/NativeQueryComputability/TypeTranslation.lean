import NativeQueryComputability.SourceTypeCoding
import NativeQueryComputability.NumericalAssembly


/-! Recursive machine for the original context-sensitive addressed
kind translation. The fixed-point interpreter recurses only on
strictly smaller source type subtrees on well-formed inputs. -/
namespace NativeQuery.AddressedTypeTranslationMachine
open NativeLongAsk (Ty CN levelKind)
open NativeQuery.AddressedTypeCoding NativeQuery.AddressedContextComputable NativeQuery.AddressedTypeTranslation
open NativeQuery.NativeSyntaxPrimcodable
open Aperture.Batch Aperture.ComputabilityBridge
open Encodable Nat.Partrec.Code
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
abbrev Env := Nat×List Nat
abbrev Arg := Env×Nat
abbrev Machine := Nat.Partrec.Code

private theorem partCond {A B : Type} [Primcodable A] [Primcodable B]
    {c : A→Bool} {f g : A→Part B} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a=>if c a then f a else g a) := by
  obtain ⟨cf,ecf⟩ := exists_code.mp hf
  obtain ⟨cg,ecg⟩ := exists_code.mp hg
  have h := Partrec.bind (eval_part.comp (Computable.cond hc (Computable.const cf) (Computable.const cg)) Computable.encode)
    ((Computable.ofOption ((@Computable.decode B _).comp (Computable.snd : Computable (Prod.snd : A×Nat→Nat)))).to₂)
  refine h.of_eq fun a=>?_
  cases c a <;> simp [ecf,ecg,Part.bind_map,Part.coe_some,Part.bind_some_right,encodek]

def evalTy (c : Machine) (a : Arg) : Part Ty :=
  (eval c (Encodable.encode a)).bind fun n=>(Encodable.decode (α:=Ty) n : Part Ty)

theorem evalTyPartrec : Partrec₂ evalTy := by
  change Partrec (fun p : Machine×Arg=>evalTy p.1 p.2)
  exact Partrec.bind (eval_part.comp Computable.fst (Computable.encode.comp Computable.snd))
    ((Computable.ofOption (Computable.decode.comp (Computable.snd : Computable (Prod.snd : (Machine×Arg)×Nat→Nat)))).to₂)

theorem evalTyExact (c : Machine) (a : Arg) (t : Ty)
    (h : eval c (Encodable.encode a)=Part.some (Encodable.encode t)) : evalTy c a=Part.some t := by simp [evalTy,h]

def allEnv (e : Env) (j : Nat) : Env := (e.1,if j≤e.1 then j::e.2 else e.2)
def allResult (e : Env) (j : Nat) (a : Ty) : Ty := if j≤e.1 then .all (levelKind j) a else a

def appEnv (e : Env) (j : Nat) : Env := (e.1,if j=0 then e.2 else (j-1)::e.2)
def appResult (e : Env) (j f : Nat) (a : Ty) : Ty :=
  if j+1≤e.1 then .app (typeVar e.2 (j+1) f) (if j=0 then a else .lam (levelKind (j-1)) a) else CN

private theorem allEnvPrim : Primrec₂ allEnv :=
  Primrec₂.mk (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)))
private theorem allResultPrim : Primrec (fun p : Env×Nat×Ty=>allResult p.1 p.2.1 p.2.2) :=
  Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    (allPR.comp (levelKindPR.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
private theorem appEnvPrim : Primrec₂ appEnv :=
  Primrec₂.mk (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.pred.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))))
private theorem appResultPrim : Primrec (fun p : Env×Nat×Nat×Ty=>appResult p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let j := (Primrec.fst.comp Primrec.snd : Primrec (fun p : Env×Nat×Nat×Ty=>p.2.1))
  let f := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd) : Primrec (fun p : Env×Nat×Nat×Ty=>p.2.2.1))
  let a := (Primrec.snd.comp (Primrec.snd.comp Primrec.snd) : Primrec (fun p : Env×Nat×Nat×Ty=>p.2.2.2))
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.succ.comp j) (Primrec.fst.comp Primrec.fst))
    (tyAppPrim.comp (typeVarPrim.comp ((Primrec.snd.comp Primrec.fst).pair ((Primrec.succ.comp j).pair f)))
      (Primrec.ite (Primrec.eq.comp j (Primrec.const 0)) a (tyLamPrim.comp (levelKindPR.comp (Primrec.pred.comp j)) a)))
    (Primrec.const CN)

def typeStep (c : Machine) (p : Arg) : Part Ty :=
  let e := p.1; let t := (Aperture.Batch.decode p.2).1; let v := (Aperture.Batch.decode p.2).2
  let a := (Aperture.Batch.decode v).1; let b := (Aperture.Batch.decode v).2
  if t=1 then Part.some (typeVar e.2 0 v) else
  if t=2 then (evalTy c (e,a)).bind fun u=>(evalTy c (e,b)).map fun w=>.arr u (M w) else
  if t=3 then (evalTy c (allEnv e a,b)).map (allResult e a) else
  if t=4 then (evalTy c (appEnv e a,(Aperture.Batch.decode b).2)).map (appResult e a (Aperture.Batch.decode b).1) else Part.some CN

section
attribute [local irreducible] typeVar allEnv allResult appEnv appResult evalTy
set_option maxHeartbeats 200000 in
theorem typeStepPartrec : Partrec₂ typeStep := by
  let X := Machine×Arg
  have hc : Computable (fun p : X=>p.1) := Computable.fst
  have he : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  have ht := firstPrim.comp hn
  have hv := secondPrim.comp hn
  have ha := firstPrim.comp hv
  have hb := secondPrim.comp hv
  have hf := firstPrim.comp hb
  have hw := secondPrim.comp hb
  have h1 := (typeVarPrim.comp ((Primrec.snd.comp he).pair (Primrec.pair (Primrec.const 0) hv))).to_comp.partrec
  have h2a : Partrec (fun p : X=>evalTy p.1 (p.2.1,(Aperture.Batch.decode (Aperture.Batch.decode p.2.2).2).1)) :=
    evalTyPartrec.comp hc (he.to_comp.pair ha.to_comp)
  have h2b : Partrec (fun p : X×Ty=>evalTy p.1.1 (p.1.2.1,(Aperture.Batch.decode (Aperture.Batch.decode p.1.2.2).2).2)) :=
    evalTyPartrec.comp (hc.comp Computable.fst) ((he.to_comp.comp Computable.fst).pair (hb.to_comp.comp Computable.fst))
  have hM : Primrec M := arrPR.comp (Primrec.const CN) (arrPR.comp (arrPR.comp Primrec.id (Primrec.const (Ty.arr CN CN))) (Primrec.const CN))
  have h2 := Partrec.bind h2a (h2b.map (arrPR.to_comp.comp (Computable.snd.comp Computable.fst) (hM.to_comp.comp Computable.snd)).to₂).to₂
  have h3a := evalTyPartrec.comp hc ((allEnvPrim.comp he ha).to_comp.pair hb.to_comp)
  have h3 := h3a.map (allResultPrim.to_comp.comp ((he.to_comp.comp Computable.fst).pair ((ha.to_comp.comp Computable.fst).pair Computable.snd))).to₂
  have h4a := evalTyPartrec.comp hc ((appEnvPrim.comp he ha).to_comp.pair hw.to_comp)
  have h4 := h4a.map (appResultPrim.to_comp.comp ((he.to_comp.comp Computable.fst).pair ((ha.to_comp.comp Computable.fst).pair ((hf.to_comp.comp Computable.fst).pair Computable.snd)))).to₂
  let test (i : Nat) := (Primrec.beq.comp ht (Primrec.const i)).to_comp
  refine (partCond (test 1) h1 (partCond (test 2) h2 (partCond (test 3) h3 (partCond (test 4) h4 (Computable.const CN).partrec)))).of_eq ?_
  intro p
  simp [typeStep,beq_iff_eq]
end

def phi (c : Machine) (n : Nat) : Part Nat :=
  ((Encodable.decode (α:=Arg) n : Option Arg) : Part Arg).bind fun p=>(typeStep c p).map encode

theorem phiPartrec : Partrec₂ phi := by
  change Partrec (fun p : Machine×Nat=>phi p.1 p.2)
  have h : Partrec (fun p : (Machine×Nat)×Arg=>typeStep p.1.1 p.2) :=
    typeStepPartrec.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.snd))
    (h.map (Computable.encode.comp Computable.snd).to₂).to₂

theorem translateMachine : ∃ c : Machine, ∀ (g : Nat) (κ : List Nat) (a : ATy),
    eval c (Encodable.encode ((g,κ),code a))=Part.some (Encodable.encode (translate g κ a)) := by
  obtain ⟨c,hc⟩ := fixed_point₂ phiPartrec
  have step (e : Env) (a : Nat) : eval c (Encodable.encode (e,a))=(typeStep c (e,a)).map Encodable.encode := by
    rw [hc,phi,encodek,Part.coe_some,Part.bind_some]
  refine ⟨c,fun g κ a=>?_⟩
  induction a generalizing κ with
  | ground=>rw [step];rfl
  | var i=>rw [step];simp [typeStep,AddressedTypeCoding.code,decoded,translate]
  | arr a b ia ib=>
    rw [step]
    simp only [typeStep,AddressedTypeCoding.code,decoded,Nat.reduceEqDiff,ite_true,ite_false]
    rw [evalTyExact _ _ _ (ia κ),evalTyExact _ _ _ (ib κ)]
    simp [translate,Part.bind_some,Part.map_some]
  | all j b ih=>
    rw [step]
    simp only [typeStep,AddressedTypeCoding.code,decoded,Nat.reduceEqDiff,ite_true,ite_false]
    simp only [allEnv]
    rw [evalTyExact _ _ _ (ih (if j≤g then j::κ else κ))]
    by_cases h : j≤g <;> simp [allResult,translate,h]
  | app j f b ih=>
    rw [step]
    simp only [typeStep,AddressedTypeCoding.code,decoded,Nat.reduceEqDiff,ite_true,ite_false]
    simp only [appEnv]
    rw [evalTyExact _ _ _ (ih (if j=0 then κ else (j-1)::κ))]
    cases j <;> simp [appResult,translate]

theorem translateComputable : Computable (fun p : Nat×List Nat×ATy=>translate p.1 p.2.1 p.2.2) := by
  obtain ⟨c,hc⟩ := translateMachine
  have h : Partrec (fun p : Nat×List Nat×ATy=>evalTy c ((p.1,p.2.1),code p.2.2)) :=
    evalTyPartrec.comp (Computable.const c) ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.encode.comp (Computable.snd.comp Computable.snd)))
  apply h.of_eq_tot
  intro p
  rw [evalTyExact _ _ _ (hc p.1 p.2.1 p.2.2)]
  exact Part.mem_some _

#print axioms translateMachine
#print axioms translateComputable
end NativeQuery.AddressedTypeTranslationMachine

