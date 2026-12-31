import NativeQueryComputability.SourceInstructionTranslation

/-! The finite typed addressed derivation is represented by local
constructor events. Kind contexts are reconstructed by a literal
primitive-recursive stack machine; no context-indexed proof objects
are passed into the recursive reader assembly backend. -/
namespace NativeQuery.SourceCheckEvents
open NativeQuery.AddressedTypeCoding NativeQuery.AddressedTypeTranslation
open NativeQuery.SourceInstructionTranslation NativeQuery.NativeRecipeAssembly
open Aperture.Pure.Oracle (E)
open Aperture.Tier.Native.Ask (Check)
open Encodable Nat.Partrec.Code
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

abbrev RawOperand := Option (ATy×Option Nat)
abbrev Event := Nat×RawOperand×RawOperand×Nat×Nat×Nat
abbrev State := List Nat×List SrcInstruction

def direct (a : ATy) : RawOperand := some (a,none)
def specOperand (j : Nat) (a : ATy) : RawOperand := match j with |0=>direct a |k+1=>some (a,some k)
def event (tag : Nat) (a b : RawOperand := none) (i j k : Nat := 0) : Event := (tag,a,b,i,j,k)

def attach (g : Nat) (κ : List Nat) (o : RawOperand) : Operand :=
  match o with
  | none=>none
  | some (a,none)=>src g κ a
  | some (a,some k)=>some (g,k::κ,a,some k)

def emit (g : Nat) (κ : List Nat) (e : Event) : SrcInstruction :=
  (e.1,attach g κ e.2.1,attach g κ e.2.2.1,
    if e.1=7 then if e.2.2.2.2.1≤g then 1 else 0 else e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2)

def runEvent (g : Nat) (s : State) (e : Event) : State :=
  if e.1=9 then (if e.2.2.2.1≤g then e.2.2.2.1::s.1 else s.1,s.2)
  else if e.1=10 then (if e.2.2.2.1≤g then s.1.tail else s.1,s.2)
  else (s.1,s.2++[emit g s.1 e])

def runEvents (g : Nat) (κ : List Nat) (es : List Event) : State := es.foldl (runEvent g) (κ,[])

def events {g : Nat} {Γ : List ATy} {t : E} {a : ATy} (d : Check g Γ t a) : List Event :=
  match d with
  | .ret (i:=i) _=>[event 0 (direct a) none i]
  | .lam (a:=a) (b:=b) d=>events d++[event 1 (direct a) (direct b)]
  | .zero=>[event 2]
  | .succ (i:=i) _=>[event 3 none none i]
  | .call (i:=i) (j:=j) _ _=>[event 4 none none i j]
  | .bind (a:=a) (c:=c) d e=>events d++events e++[event 5 (direct a) (direct c)]
  | .recN (a:=a) (i:=i) (j:=j) (l:=l) _ _ _=>[event 6 (direct a) none i j l]
  | .gen (j:=j) (a:=a) _ d=>[event 9 none none j]++events d++[event 10 none none j,event 7 (direct (.all j a)) none 0 j]
  | .spec (j:=j) (a:=a) x _ _ d=>events d++[event 8 (direct (Aperture.Tier.inst j 0 x a)) (specOperand j x)]
termination_by structural d

theorem attachArg (g : Nat) (κ : List Nat) (j : Nat) (a : ATy) : attach g κ (specOperand j a)=arg g κ j a := by cases j <;> rfl

theorem eventsExactAux {g : Nat} {Γ : List ATy} {t : E} {a : ATy} (d : Check g Γ t a) (κ : List Nat) (out : List SrcInstruction) :
    (events d).foldl (runEvent g) (κ,out)=(κ,out++sourceInstructions d κ) := by
  induction d generalizing κ out with
  | ret _=>rfl
  | lam d ih=>simp [events,sourceInstructions,List.foldl_append,ih,runEvent,emit,event,direct,attach,src,instr,List.append_assoc]
  | zero=>rfl
  | succ _=>rfl
  | call _ _=>rfl
  | bind d e hd he=>simp [events,sourceInstructions,List.foldl_append,hd,he,runEvent,emit,event,direct,attach,src,instr,List.append_assoc]
  | recN _ _ _=>rfl
  | gen hv d ih=>
    rename_i Γ j m a
    by_cases h : j≤g <;> simp [events,sourceInstructions,List.foldl_append,ih,runEvent,emit,event,direct,attach,src,instr,h,List.append_assoc]
  | spec x hj hv d ih=>
    simp [events,sourceInstructions,List.foldl_append,ih,runEvent,emit,event,direct,attach,src,instr,List.append_assoc]
    exact attachArg _ _ _ _

theorem eventsExact {g : Nat} {Γ : List ATy} {t : E} {a : ATy} (d : Check g Γ t a) (κ : List Nat) :
    runEvents g κ (events d)=(κ,sourceInstructions d κ) := by simpa [runEvents] using eventsExactAux d κ []

-- All context reconstruction and labeling operations are PR.
theorem attachPrim : Primrec (fun p : Nat×List Nat×RawOperand=>attach p.1 p.2.1 p.2.2) := by
  let X := Nat×List Nat×RawOperand
  let Y := X×(ATy×Option Nat)
  have hg : Primrec (fun p : Y=>p.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun p : Y=>p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun p : Y=>p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : Y=>p.2.2) := Primrec.snd.comp Primrec.snd
  have h : Primrec (fun p : Y=>match p.2.2 with |none=>src p.1.1 p.1.2.1 p.2.1 |some k=>some (p.1.1,k::p.1.2.1,p.2.1,some k)) :=
    (Primrec.option_casesOn hb (Primrec.option_some.comp (hg.pair (hk.pair (ha.pair (Primrec.const none)))))
      ((Primrec.option_some.comp ((hg.comp Primrec.fst).pair
        ((Primrec.list_cons.comp Primrec.snd (hk.comp Primrec.fst)).pair ((ha.comp Primrec.fst).pair (Primrec.option_some.comp Primrec.snd))))).to₂)).of_eq fun p=>by cases p.2.2 <;> rfl
  exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none) h.to₂).of_eq fun p=>by
    cases p.2.2 with |none=>rfl |some q=>rcases q with ⟨u,k⟩; cases k <;> rfl

theorem emitPrim : Primrec (fun p : Nat×List Nat×Event=>emit p.1 p.2.1 p.2.2) := by
  let X := Nat×List Nat×Event
  have hg : Primrec (fun p : X=>p.1) := Primrec.fst
  have hk : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  have ht := Primrec.fst.comp he
  have ha := attachPrim.comp (hg.pair (hk.pair (Primrec.fst.comp (Primrec.snd.comp he))))
  have hb := attachPrim.comp (hg.pair (hk.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he)))))
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he)))
  have hj := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))))
  have hz := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))))
  exact ht.pair (ha.pair (hb.pair ((Primrec.ite (Primrec.eq.comp ht (Primrec.const 7))
    (Primrec.ite (Primrec.nat_le.comp hj hg) (Primrec.const 1) (Primrec.const 0)) hi).pair (hj.pair hz))))

theorem runEventPrim : Primrec (fun p : Nat×State×Event=>runEvent p.1 p.2.1 p.2.2) := by
  let X := Nat×State×Event
  have hg : Primrec (fun p : X=>p.1) := Primrec.fst
  have hs : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  have hk := Primrec.fst.comp hs
  have ho := Primrec.snd.comp hs
  have ht := Primrec.fst.comp he
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he)))
  have htest := Primrec.nat_le.comp hi hg
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 9))
    ((Primrec.ite htest (Primrec.list_cons.comp hi hk) hk).pair ho)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 10))
      ((Primrec.ite htest (Primrec.list_tail.comp hk) hk).pair ho)
      (hk.pair ((Primrec.list_concat.comp ho (emitPrim.comp (hg.pair (hk.pair he)))))))

theorem runEventsPrim : Primrec (fun p : Nat×List Nat×List Event=>runEvents p.1 p.2.1 p.2.2) := by
  let X := Nat×List Nat×List Event
  have hg : Primrec (fun p : X=>p.1) := Primrec.fst
  have hk : Primrec (fun p : X=>p.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun p : X=>p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.list_foldl he (hk.pair (Primrec.const [])) ((runEventPrim.comp ((hg.comp Primrec.fst).pair Primrec.snd)).to₂)

def readerEvents {n : Nat} (i : Aperture.Tier.Source.Target.Input n) : List Event :=
  events (NativeQuery.AddressedGradePrune.gradeRestricted i).typed

theorem readerEventsExact {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    (runEvents (n-2) [] (readerEvents i)).2=sourceReaderInstructions i :=
  congrArg Prod.snd (eventsExact (NativeQuery.AddressedGradePrune.gradeRestricted i).typed [])

theorem fromEventsMachine : ∃ c : Nat.Partrec.Code, ∀ {n : Nat} (i : Aperture.Tier.Source.Target.Input n),
    eval c (encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,n-2,readerEvents i))=
      Part.some (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode (NativeQuery.NativeChronologicalOracle.proofReader i).term) := by
  obtain ⟨c,hc⟩ := fromSourceInstructionsMachine
  let P := Nat×Nat×List Event
  let Q := Nat×List SrcInstruction
  have hp : Primrec (fun p : P=>runEvents p.2.1 [] p.2.2) :=
    runEventsPrim.comp ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const []).pair (Primrec.snd.comp Primrec.snd)))
  have h : Computable (fun p : P=>encode (p.1,(runEvents p.2.1 [] p.2.2).2)) :=
    Computable.encode.comp (Computable.fst.pair (Primrec.snd.comp hp).to_comp)
  have h' : Partrec (fun p : P=>eval c (encode (p.1,(runEvents p.2.1 [] p.2.2).2))) :=
    eval_part.comp (Computable.const c) h
  obtain ⟨d,hd⟩ := exists_code.mp h'
  refine ⟨d,fun i=>?_⟩
  rw [hd]
  change ((Encodable.decode (α:=P) (encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,_,readerEvents i)):Option P):Part P).bind _=_
  rw [encodek,Part.coe_some,Part.bind_some]
  change (eval c (encode (Aperture.Graded.PrimitiveDescent.Index.serial i.code,(runEvents _ [] (readerEvents i)).2))).map encode=_
  rw [readerEventsExact,hc,Part.map_some]
  rfl

#print axioms eventsExact
#print axioms fromEventsMachine
#print axioms runEventsPrim
end NativeQuery.SourceCheckEvents
