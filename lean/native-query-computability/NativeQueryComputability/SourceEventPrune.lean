import NativeQueryComputability.SourceCheckEvents

/-! Grade pruning on raw constructor event streams, agreeing with the
original dependent checked derivation prune. -/
namespace NativeQuery.SourceEventPrune
open Aperture.Tier (Ty)
open NativeQuery.AddressedGradePrune NativeQuery.AddressedTypeCoding
open NativeQuery.SourceCheckEvents
open Aperture.Pure.Oracle (E)
open Aperture.Tier.Native.Ask (Check requests)
open Aperture.Batch Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

def pruneStep (g : Nat) (l : List Nat) : Nat :=
  let t := (decode l.length).1; let v := (decode l.length).2
  let a := (decode v).1; let b := (decode v).2
  if t=1 then encode 1 v else
  if t=2 then encode 2 (encode (l.getD a 0) (l.getD b 0)) else
  if t=3 then if a≤g then encode 3 (encode a (l.getD b 0)) else l.getD b 0 else
  if t=4 then if a+1≤g then encode 4 (encode a (encode (decode b).1 (l.getD (decode b).2 0))) else 0 else 0

def pruneCode (g n : Nat) : Nat := pruneStep g (List.ofFn fun i : Fin n=>pruneCode g i.val)
termination_by n
decreasing_by exact i.isLt

theorem pruneCodeEq (g n : Nat) : pruneCode g n=pruneStep g ((List.range n).map (pruneCode g)) := by
  rw [pruneCode]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem pruneStepPrim : Primrec₂ pruneStep := by
  let X := Nat×List Nat
  let t := firstPrim.comp (Primrec.list_length.comp (Primrec.snd : Primrec (fun p : X=>p.2)))
  let v := secondPrim.comp (Primrec.list_length.comp (Primrec.snd : Primrec (fun p : X=>p.2)))
  let a := firstPrim.comp v; let b := secondPrim.comp v
  let d {f : X→Nat} (hf : Primrec f) : Primrec (fun p : X=>p.2.getD (f p) 0) := (Primrec.list_getD 0).comp Primrec.snd hf
  unfold pruneStep
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp t (Primrec.const 1)) (pairPrim.comp (Primrec.const 1) v)
    (Primrec.ite (Primrec.eq.comp t (Primrec.const 2)) (pairPrim.comp (Primrec.const 2) (pairPrim.comp (d a) (d b)))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 3))
        (Primrec.ite (Primrec.nat_le.comp a Primrec.fst) (pairPrim.comp (Primrec.const 3) (pairPrim.comp a (d b))) (d b))
        (Primrec.ite (Primrec.eq.comp t (Primrec.const 4))
          (Primrec.ite (Primrec.nat_le.comp (Primrec.succ.comp a) Primrec.fst)
            (pairPrim.comp (Primrec.const 4) (pairPrim.comp a (pairPrim.comp (firstPrim.comp b) (d (secondPrim.comp b))))) (Primrec.const 0))
          (Primrec.const 0)))))

theorem pruneCodePrim : Primrec₂ pruneCode :=
  Primrec.nat_strong_rec pruneCode
    (Primrec.to₂ (Primrec.option_some.comp pruneStepPrim)) (by intro g n; rw [pruneCodeEq])

theorem pruneCodeExact (g : Nat) (a : Ty) : pruneCode g (AddressedTypeCoding.code a)=AddressedTypeCoding.code (prune g a) := by
  induction a with
  | ground=>rw [pruneCodeEq]; rfl
  | var i=>rw [pruneCodeEq]; simp [AddressedTypeCoding.code,pruneStep,decoded,prune]
  | arr a b ia ib=>
    have h1:=FoldOps.pair_ge (AddressedTypeCoding.code a) (AddressedTypeCoding.code b)
    have h2:=FoldOps.pair_ge 2 (encode (AddressedTypeCoding.code a) (AddressedTypeCoding.code b))
    rw [pruneCodeEq]
    have ha : AddressedTypeCoding.code a<encode 2 (encode (AddressedTypeCoding.code a) (AddressedTypeCoding.code b)) := by omega
    have hb : AddressedTypeCoding.code b<encode 2 (encode (AddressedTypeCoding.code a) (AddressedTypeCoding.code b)) := by omega
    simp [AddressedTypeCoding.code,pruneStep,decoded,prune,List.getD,ha,hb,ia,ib]
  | all j a ih=>
    have h1:=FoldOps.pair_ge j (AddressedTypeCoding.code a)
    have h2:=FoldOps.pair_ge 3 (encode j (AddressedTypeCoding.code a))
    rw [pruneCodeEq]
    have ha : AddressedTypeCoding.code a<encode 3 (encode j (AddressedTypeCoding.code a)) := by omega
    by_cases hj:j≤g <;> simp [AddressedTypeCoding.code,pruneStep,decoded,prune,List.getD,ha,hj,ih]
  | app j f a ih=>
    have h1:=FoldOps.pair_ge f (AddressedTypeCoding.code a)
    have h2:=FoldOps.pair_ge j (encode f (AddressedTypeCoding.code a))
    have h3:=FoldOps.pair_ge 4 (encode j (encode f (AddressedTypeCoding.code a)))
    rw [pruneCodeEq]
    have ha : AddressedTypeCoding.code a<encode 4 (encode j (encode f (AddressedTypeCoding.code a))) := by omega
    by_cases hj:j+1≤g <;> simp [AddressedTypeCoding.code,pruneStep,decoded,prune,List.getD,ha,hj,ih]

theorem prunePrim : Primrec₂ prune := by
  apply Primrec₂.encode_iff.mp
  exact (pruneCodePrim.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun p=>pruneCodeExact p.1 p.2

def pruneOperand (g : Nat) (o : RawOperand) : RawOperand := o.map fun p=>(prune g p.1,p.2)

def pruneEvent (g : Nat) (e : Event) : List Event :=
  if (e.1=9 ∨ e.1=10) ∧ ¬ e.2.2.2.1≤g then [] else
  if e.1=7 ∧ ¬ e.2.2.2.2.1≤g then [] else
  [(e.1,pruneOperand g e.2.1,pruneOperand g e.2.2.1,e.2.2.2)]

def pruneEvents (g : Nat) (es : List Event) : List Event := es.flatMap (pruneEvent g)

theorem pruneDirect (g : Nat) (a : Ty) : pruneOperand g (direct a)=direct (prune g a) := rfl
theorem pruneSpecOperand (g j : Nat) (a : Ty) : pruneOperand g (specOperand j a)=specOperand j (prune g a) := by cases j <;> rfl

theorem pruneOperandPrim : Primrec₂ pruneOperand :=
  Primrec₂.mk (Primrec.option_map (Primrec.snd : Primrec (fun p : Nat×RawOperand=>p.2))
    ((prunePrim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂)

theorem pruneEventPrim : Primrec₂ pruneEvent := by
  let X := Nat×Event
  let hg : Primrec (fun p : X=>p.1) := Primrec.fst
  let he : Primrec (fun p : X=>p.2) := Primrec.snd
  let ht := Primrec.fst.comp he
  let ha := pruneOperandPrim.comp hg (Primrec.fst.comp (Primrec.snd.comp he))
  let hb := pruneOperandPrim.comp hg (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he)))
  let hijk := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))
  let hi := Primrec.fst.comp hijk
  let hj := Primrec.fst.comp (Primrec.snd.comp hijk)
  let hb1 := (Primrec.eq.comp ht (Primrec.const 9)).or (Primrec.eq.comp ht (Primrec.const 10))
  let hb1 := hb1.and (Primrec.nat_le.comp hi hg).not
  let hb2 := (Primrec.eq.comp ht (Primrec.const 7)).and (Primrec.nat_le.comp hj hg).not
  exact Primrec₂.mk (Primrec.ite hb1 (Primrec.const []) (Primrec.ite hb2 (Primrec.const [])
    (Primrec.list_cons.comp (ht.pair (ha.pair (hb.pair hijk))) (Primrec.const []))))

theorem pruneEventsPrim : Primrec₂ pruneEvents := by
  let X := Nat×List Event
  have h : Primrec (fun p : X=>p.2.foldr (fun e l=>pruneEvent p.1 e++l) []) :=
    Primrec.list_foldr Primrec.snd (Primrec.const []) ((Primrec.list_append.comp
      (pruneEventPrim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂)
  refine Primrec₂.mk (h.of_eq fun p=>?_)
  induction p.2 with
  | nil=>rfl
  | cons a l ih=>simp [pruneEvents,List.flatMap_cons,List.foldr_cons,ih]

theorem eventsHEq {g : Nat} {Γ Γ' : List Ty} {t t' : E} {a a' : Ty}
    {d : Check g Γ t a} {d' : Check g Γ' t' a'} (hΓ : Γ=Γ') (ht : t=t') (ha : a=a') (hd : HEq d d') :
    events d=events d' := by subst Γ'; subst t'; subst a'; cases hd; rfl

@[simp] theorem eventsCastContext {g : Nat} {Γ Γ' : List Ty} {t : E} {a : Ty}
    (e : Γ=Γ') (d : Check g Γ t a) :
    events (cast (congrArg (fun Γ=>Check g Γ t a) e) d)=events d := by cases e; rfl
@[simp] theorem eventsCastType {g : Nat} {Γ : List Ty} {t : E} {a a' : Ty}
    (e : a=a') (d : Check g Γ t a) :
    events (cast (congrArg (fun a=>Check g Γ t a) e) d)=events d := by cases e; rfl
@[simp] theorem eventsMprType {g : Nat} {Γ : List Ty} {t : E} {a a' : Ty}
    (e : a'=a) (d : Check g Γ t a) :
    events ((congrArg (fun a=>Check g Γ t a) e).mpr d)=events d := by cases e; rfl

-- Event extraction does not read type context or proof fields.
theorem eventsPrune {g h : Nat} {Γ : List Ty} {t : E} {a : Ty} (d : Check g Γ t a)
    (bound : requests d≤h) :
    events (pruneCheck d bound)=pruneEvents h (events d) := by
  induction d with
  | ret e=>rfl
  | lam d ih=>simp [pruneCheck,events,pruneEvents,List.flatMap_append,ih bound,pruneEvent,event,pruneDirect]
  | zero=>rfl
  | succ e=>rfl
  | call f x=>rfl
  | bind p q ip iq=>
    simp [pruneCheck,events,pruneEvents,List.flatMap_append,ip (Nat.max_le.mp bound).1,iq (Nat.max_le.mp bound).2,pruneEvent,event,pruneDirect]
  | recN z f n=>rfl
  | gen v d ih=>
    rename_i Γ j t a
    have hb : requests d≤h := bound
    have hEq := ih hb
    unfold pruneEvents at hEq
    by_cases hj:j≤h
    · simp [pruneCheck,hj,events,pruneEvents,List.flatMap_append,pruneEvent,event,prune,SourceCheckEvents.direct,pruneOperand]
      rw [← hEq]
      congr 1
      · exact (eraseContext _ _ _).symm
      · exact cast_heq _ _
    · simp [pruneCheck,hj,events,pruneEvents,List.flatMap_append,pruneEvent,event,prune]
      rw [← hEq]
      apply eventsHEq
      · rw [eraseContext,highContext _ _ hj]
      · rfl
      · simp [hj]
      · exact cast_heq _ _
  | spec x e v d ih=>
    have hj := (Nat.max_le.mp bound).1
    simp [pruneCheck,hj,events,pruneEvents,List.flatMap_append,pruneEvent,event,pruneDirect,pruneSpecOperand,eraseInst _ _ hj]
    have hEq := ih (Nat.max_le.mp bound).2
    unfold pruneEvents at hEq
    rw [← hEq]
    apply eventsHEq
    · rfl
    · rfl
    · simp [prune,hj]
    · exact cast_heq _ _

open Nat.Partrec.Code

def sourceEvents {n : Nat} (i : Aperture.Tier.Source.Target.Input n) : List Event :=
  events (Aperture.Tier.Source.Target.oracle i).typed

theorem readerEventsPrune {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    readerEvents i=pruneEvents (n-2) (sourceEvents i) :=
  eventsPrune (Aperture.Tier.Source.Target.oracle i).typed (sourceRequests i)

theorem fromUnprunedEventsMachine : ∃ c : Nat.Partrec.Code, ∀ {n : Nat} (i : Aperture.Tier.Source.Target.Input n),
    eval c (Encodable.encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,n-2,sourceEvents i))=
      Part.some (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode (NativeQuery.NativeChronologicalOracle.proofReader i).term) := by
  obtain ⟨c,hc⟩ := fromEventsMachine
  let P := Nat×Nat×List Event
  have hp : Primrec (fun p : P=>pruneEvents p.2.1 p.2.2) :=
    pruneEventsPrim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h : Computable (fun p : P=>Encodable.encode (p.1,p.2.1,pruneEvents p.2.1 p.2.2)) :=
    Computable.encode.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair hp.to_comp))
  have h' : Partrec (fun p : P=>eval c (Encodable.encode (p.1,p.2.1,pruneEvents p.2.1 p.2.2))) :=
    eval_part.comp (Computable.const c) h
  obtain ⟨d,hd⟩ := exists_code.mp h'
  refine ⟨d,fun i=>?_⟩
  rw [hd]
  change ((Encodable.decode (α:=P) (Encodable.encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,_,sourceEvents i)):Option P):Part P).bind _=_
  rw [Encodable.encodek,Part.coe_some,Part.bind_some]
  change (eval c (Encodable.encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,_,pruneEvents _ (sourceEvents i)))).map Encodable.encode=_
  rw [←readerEventsPrune,hc,Part.map_some]
  rfl

#print axioms eventsPrune
#print axioms pruneEventsPrim
#print axioms fromUnprunedEventsMachine
#print axioms pruneCodeExact
#print axioms prunePrim
end NativeQuery.SourceEventPrune
