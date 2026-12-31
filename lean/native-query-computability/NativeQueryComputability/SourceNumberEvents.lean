import NativeQueryComputability.SourceLogicalEvents
import NativeQueryComputability.SourceTypeCompiler

/-! Original source numerical term compilation: a finite syntax
template for events, with explicit physical-address offsets. The
template is independent of the caller frame, whose finite history
is substituted primitive recursively. -/
namespace NativeQuery.SourceNumberEvents
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.FrameAddressMachine
open Aperture.Batch Aperture.ComputabilityBridge
open Aperture.Graded.PrimitiveDescent.Index

open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

abbrev G := Ty.ground
def plusE (i j : Nat) : Events :=
  bindE (fn G (fn G G)) G (lamE G (fn G G) (lamE G G [event 3 none none 0])) [event 6 (direct G) none (i+1) 0 (j+1)]

def timesE : Events :=
  bindE G G [event 2] (bindE (fn G (fn G G)) G
    (lamE G (fn G G) (lamE G G (plusE 0 4))) [event 6 (direct G) none 1 0 2])

-- Tag 11 denotes an occurrence whose address must be supplied by
-- the caller's frame. Its second numerical field is a private shift.
def shiftEvent (e : Event) : Event :=
  if e.1=11 then (e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1+1,e.2.2.2.2.2) else e

def numTemplate : NumTm→Events
  | .zero => [event 2]
  | .var i => [event 11 none none i]
  | .succ a => bindE G G (numTemplate a) [event 3 none none 0]
  | .add a b => bindE G G (numTemplate a) (bindE G G ((numTemplate b).map shiftEvent) (plusE 1 0))
  | .mul a b => bindE G G (numTemplate a) (bindE G G ((numTemplate b).map shiftEvent) timesE)

def assignEvent (f : Nat→Nat) (e : Event) : Event :=
  if e.1=11 then event 0 (direct G) none (f e.2.2.2.1+e.2.2.2.2.1) else e

def assign (f : Nat→Nat) (es : Events) : Events := es.map (assignEvent f)

theorem assignShift (f : Nat→Nat) (es : Events) :
    assign f (es.map shiftEvent)=assign (fun i=>f i+1) es := by
  rw [assign,assign,List.map_map]
  apply List.map_congr_left
  intro e _
  by_cases h:e.1=11 <;> simp [shiftEvent,assignEvent,h,event,Nat.add_comm,Nat.add_left_comm]

theorem assignLam (f : Nat→Nat) (a b : Ty) (es : Events) :
    assign f (lamE a b es)=lamE a b (assign f es) := by simp [assign,lamE,assignEvent,event]

theorem assignBind (f : Nat→Nat) (a b : Ty) (es ds : Events) :
    assign f (bindE a b es ds)=bindE a b (assign f es) (assign f ds) := by simp [assign,bindE,assignEvent,event]

theorem assignPlus (f : Nat→Nat) (i j : Nat) : assign f (plusE i j)=plusE i j := by
  simp [plusE,assign,lamE,bindE,assignEvent,event]

theorem assignTimes (f : Nat→Nat) : assign f timesE=timesE := by
  simp [timesE,plusE,assign,lamE,bindE,assignEvent,event]

theorem numberEventsExact {c : Ctx} (t : NumTm) (Δ : Frame c) (h : t.wf c=true) :
    events (numberTyped t Δ h).typing=assign Δ.nums (numTemplate t) := by
  induction t generalizing Δ with
  | zero=>rfl
  | var i=>rfl
  | succ t ih=>simp [numberTyped,Tame.Check.bind,Tame.Check.succ,events,numTemplate,ih Δ h,assign,assignEvent,event,bindE]
  | add a b ia ib=>
    simp only [numberTyped,Tame.Check.bind,events,numTemplate,assignBind,assignShift,assignPlus]
    rw [ia]
    erw [ib]
    rfl
  | mul a b ia ib=>
    simp only [numberTyped,Tame.Check.bind,events,numTemplate,assignBind,assignShift,assignTimes]
    rw [ia]
    erw [ib]
    rfl

theorem shiftPrim : Primrec shiftEvent := by
  let ht : Primrec (fun e : Event=>e.1) := Primrec.fst
  let ha : Primrec (fun e : Event=>e.2.1) := Primrec.fst.comp Primrec.snd
  let hb : Primrec (fun e : Event=>e.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hi : Primrec (fun e : Event=>e.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let hj : Primrec (fun e : Event=>e.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let hk : Primrec (fun e : Event=>e.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 11)) (ht.pair (ha.pair (hb.pair (hi.pair ((Primrec.succ.comp hj).pair hk))))) Primrec.id

theorem shiftListPrim : Primrec (fun es : Events=>es.map shiftEvent) :=
  Primrec.list_map Primrec.id (shiftPrim.comp Primrec.snd).to₂

theorem assignEventPrim : Primrec (fun p : FrameAddressMachine.History×Event=>assignEvent (lookup 0 0 p.1) p.2) := by
  let X := FrameAddressMachine.History×Event
  let hh : Primrec (fun p : X=>p.1) := Primrec.fst
  let he : Primrec (fun p : X=>p.2) := Primrec.snd
  let ht := Primrec.fst.comp he
  let hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he)))
  let hj := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))))
  let ha := lookupPrim.comp ((Primrec.const 0).pair ((Primrec.const 0).pair (hh.pair hi)))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 11))
    (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const (direct G)) (Primrec.pair (Primrec.const none)
      (Primrec.pair (Primrec.nat_add.comp ha hj) (Primrec.const (0,0)))))) he

theorem assignPrim : Primrec₂ (fun h es=>assign (lookup 0 0 h) es) :=
  Primrec₂.mk (Primrec.list_map Primrec.snd ((assignEventPrim.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂))

def templateStep (l : List Events) : Events :=
  let n:=l.length; let t:=(decode n).1; let v:=(decode n).2
  let a:=(decode v).1; let b:=(decode v).2
  if t=0 then [event 11 none none v] else
  if t=1 then [event 2] else
  if t=2 then bindE G G (l.getD v []) [event 3 none none 0] else
  if t=3 then bindE G G (l.getD a []) (bindE G G ((l.getD b []).map shiftEvent) (plusE 1 0)) else
  if t=4 then bindE G G (l.getD a []) (bindE G G ((l.getD b []).map shiftEvent) timesE) else []

def templateCode (n : Nat) : Events := templateStep (List.ofFn fun i : Fin n=>templateCode i.val)
termination_by n
decreasing_by exact i.isLt

theorem templateCodeEq (n : Nat) : templateCode n=templateStep ((List.range n).map templateCode) := by
  rw [templateCode]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem bindConstPrim (a b : Ty) : Primrec₂ (bindE a b) :=
  Primrec₂.mk (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const _))

theorem templateStepPrim : Primrec templateStep := by
  let X := List Events
  let t := firstPrim.comp (Primrec.list_length : Primrec (@List.length Events))
  let v := secondPrim.comp (Primrec.list_length : Primrec (@List.length Events))
  let a := firstPrim.comp v; let b := secondPrim.comp v
  let d {f : X→Nat} (hf : Primrec f) : Primrec (fun l : X=>l.getD (f l) []) := (Primrec.list_getD []).comp Primrec.id hf
  have hsv : Primrec (fun l : X=>[event 11 none none (decode l.length).2]) :=
    Primrec.list_cons.comp ((Primrec.const 11).pair ((Primrec.const none).pair ((Primrec.const none).pair (v.pair (Primrec.const (0,0)))))) (Primrec.const [])
  exact Primrec.ite (Primrec.eq.comp t (Primrec.const 0)) hsv
    (Primrec.ite (Primrec.eq.comp t (Primrec.const 1)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 2)) ((bindConstPrim G G).comp (d v) (Primrec.const _))
        (Primrec.ite (Primrec.eq.comp t (Primrec.const 3))
          ((bindConstPrim G G).comp (d a) ((bindConstPrim G G).comp (shiftListPrim.comp (d b)) (Primrec.const _)))
          (Primrec.ite (Primrec.eq.comp t (Primrec.const 4))
            ((bindConstPrim G G).comp (d a) ((bindConstPrim G G).comp (shiftListPrim.comp (d b)) (Primrec.const _)))
            (Primrec.const [])))))

theorem templateCodePrim : Primrec templateCode :=
  (Primrec.nat_strong_rec (fun (_ : Unit) n=>templateCode n)
    (Primrec.to₂ (Primrec.option_some.comp (templateStepPrim.comp Primrec.snd))) (by intro _ n; rw [templateCodeEq])).comp (Primrec.const ()) Primrec.id

theorem templateExact (t : NumTm) : templateCode (Aperture.Graded.PrimitiveDescent.Walk.num t)=numTemplate t := by
  induction t with
  | zero=>rw [templateCodeEq]; simp [templateStep,Aperture.Graded.PrimitiveDescent.Walk.num,decoded,numTemplate]
  | var i=>rw [templateCodeEq]; simp [templateStep,Aperture.Graded.PrimitiveDescent.Walk.num,decoded,numTemplate]
  | succ a ih=>
    have h:=FoldOps.pair_ge 2 (Aperture.Graded.PrimitiveDescent.Walk.num a)
    have ha : Aperture.Graded.PrimitiveDescent.Walk.num a<encode 2 (Aperture.Graded.PrimitiveDescent.Walk.num a) := by omega
    rw [templateCodeEq]; simp [templateStep,Aperture.Graded.PrimitiveDescent.Walk.num,decoded,numTemplate,List.getD,ha,ih]
  | add a b ia ib=>
    have h1:=FoldOps.pair_ge (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b); have h2:=FoldOps.pair_ge 3 (encode (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b))
    have ha : Aperture.Graded.PrimitiveDescent.Walk.num a<encode 3 (encode (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b)) := by omega
    have hb : Aperture.Graded.PrimitiveDescent.Walk.num b<encode 3 (encode (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b)) := by omega
    rw [templateCodeEq]; simp [templateStep,Aperture.Graded.PrimitiveDescent.Walk.num,decoded,numTemplate,List.getD,ha,hb,ia,ib]
  | mul a b ia ib=>
    have h1:=FoldOps.pair_ge (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b); have h2:=FoldOps.pair_ge 4 (encode (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b))
    have ha : Aperture.Graded.PrimitiveDescent.Walk.num a<encode 4 (encode (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b)) := by omega
    have hb : Aperture.Graded.PrimitiveDescent.Walk.num b<encode 4 (encode (Aperture.Graded.PrimitiveDescent.Walk.num a) (Aperture.Graded.PrimitiveDescent.Walk.num b)) := by omega
    rw [templateCodeEq]; simp [templateStep,Aperture.Graded.PrimitiveDescent.Walk.num,decoded,numTemplate,List.getD,ha,hb,ia,ib]

theorem numTemplatePrim : Primrec numTemplate :=
  (templateCodePrim.comp Primrec.encode).of_eq templateExact

def numberEvents (h : FrameAddressMachine.History) (t : NumTm) := assign (lookup 0 0 h) (numTemplate t)

theorem numberEventsPrim : Primrec₂ numberEvents :=
  Primrec₂.mk (assignPrim.comp Primrec.fst (numTemplatePrim.comp Primrec.snd))

theorem numberEventsFrame {c : Ctx} {h : FrameAddressMachine.History} {Δ : Frame c} (R : Represents h Δ) (t : NumTm) (ok : t.wf c=true) :
    numberEvents h t=events (numberTyped t Δ ok).typing := by
  rw [numberEventsExact]
  have he : lookup 0 0 h=Δ.nums := by funext i; rw [lookupExact,R.nums]
  simp [numberEvents,he]

#print axioms numberEventsFrame
#print axioms numberEventsPrim
end NativeQuery.SourceNumberEvents
