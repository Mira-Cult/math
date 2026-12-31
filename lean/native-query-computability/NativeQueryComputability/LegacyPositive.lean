import NativeQueryComputability.LegacyTypes

/-! The positive relation realizer has an intrinsic constructor walk
over the comparator PR syntax. Its scalar and logical pieces share
one symbolic free-slot representation. -/
namespace NativeQuery.LegacyPositiveTemplates
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates NativeQuery.LegacyImageTypes
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.AddressedTypeCoding
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation level)
open Aperture.Bridge (PR)
open Aperture.ComputabilityBridge
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
abbrev C := constSlot
abbrev I := inputSlot

def call (i j : Nat) : Template := callT (C i) (C j)
def pairT (a b : Ty) (i j : Nat) : Template :=
  lamT (fn a (fn b G)) G (bindT (fn b G) G (call 0 (i+1)) (call 0 (j+2)))
def joinT (a b : Ty) (p q : Template) : Template :=
  bindT a (andTy a b) p (bindT b (andTy a b) q (pairT a b 1 0))
def offerT (a : Ty) (i : Nat) (p : Template) : Template :=
  bindT a (exTy a) p
    (lamT (fn G (fn a G)) G (bindT (fn a G) G (call 0 (i+2)) (call 0 2)))

def nestT (l : List Nat) (t : Ty×Template) : Ty×Template :=
  match l with
  | []=>t
  | i::is=>nestT is (exTy t.1,offerT t.1 i t.2)

def manyT (l : List (Ty×Template)) : Ty×Template :=
  match l with
  | []=>(fn G G,lamT G G (retT G (C 0)))
  | (a,p)::ts=>let (b,q):=manyT ts
              (andTy a b,joinT a b p (subT (offset 1) q))

def atomT : Template := lamT (fn G G) G (bindT G G zeroT (call 1 0))

def genT (j : Nat) (a : Ty) (t : Template) : Template :=
  [tEvent 9 none none (C j)]++t++[tEvent 10 none none (C j),tEvent 7 (direct (.all j a)) none (C 0) (C j)]

abbrev Payload := Ty×Template×Template
def image (p : Payload) := p.1
def arithmetic (p : Payload) := p.2.1
def positive (p : Payload) := p.2.2

def compT (m : Nat) (f : Payload) (ps : List Payload) : Template :=
  let (a,p) := manyT (ps.map fun q=>(image q,positive q))
  let (b,q) := nestT (List.range m)
    (andTy a (image f),joinT a (image f) (subT (offset m) p) (subT (fixed 1) (positive f)))
  fillT b (ps.map arithmetic) q

-- The recursion templates follow the addressed compiler's exact slots.
def currSlots (i : Nat) : Slot := if i=0 then C 1 else I (i-1) 0
def argsSlots (i : Nat) : Slot := if i=0 then C 0 else if i=1 then C 2 else I (i-2) 1
def bumpedArgsSlots (i : Nat) : Slot := if i=0 then C 1 else if i=1 then C 3 else I (i-2) 2

def startT (b : Payload) : Template :=
  bindT G x0 (arithmetic b) (bindT (image b) x0 (subT (offset 1) (positive b))
    (bindT (fn (image b) x0) x0 (call 3 1) (call 0 1)))

def stepT (b s : Payload) : Template :=
  let endTy := fn (andTy x0 (image s)) x0
  bindT G x0 (subT currSlots (arithOps.recN (arithmetic b) (arithmetic s)))
    (bindT G x0 (subT argsSlots (arithmetic s))
      (bindT (image s) x0 (subT bumpedArgsSlots (positive s))
        (bindT (fn G (fn G endTy)) x0 (call 6 4)
          (bindT (fn G endTy) x0 (call 0 3)
            (bindT endTy x0 (call 0 3)
              (bindT (andTy x0 (image s)) x0 (pairT x0 (image s) 6 3) (call 1 0)))))))

def goT (b s : Payload) : Template :=
  bindT x0 G (subT (skip 1) (startT b))
    (bindT (fn G (fn x0 x0)) G
      (lamT G (fn x0 x0) (lamT x0 x0
        (subT (fun i=>I (i+1) 3) (stepT b s))))
      (bindT x0 G (recT x0 (C 1) (C 0) (I 0 2)) (call 5 0)))

def ptrT (b s : Payload) : Template :=
  arithOps.comp 2 (arithOps.direct Aperture.Bridge.Positive.key)
    [arithOps.proj 0,arithOps.recN (arithmetic b) (arithmetic s)]
def recBodyT (b s : Payload) : Template :=
  let kT:=fn (baseTy (image b)) (fn (stepTy (image s)) G)
  bindT G x0 (ptrT b s)
    (bindT (fn (jt x0) x0) x0 (call 3 0)
      (bindT (jt x0) x0
        (lamT (fn x0 G) G (bindT kT G (lamT (baseTy (image b)) (fn (stepTy (image s)) G)
          (lamT (stepTy (image s)) G (subT (offset 5) (goT b s)))) (call 4 0)))
        (call 1 0)))

def recurT (b s : Payload) : Template :=
  let rule:=andTy (baseTy (image b)) (stepTy (image s))
  genT 0 (fn (stTy x0) (fn (gdTy x0) (fn rule x0)))
    (lamT (stTy x0) (fn (gdTy x0) (fn rule x0))
      (lamT (gdTy x0) (fn rule x0) (lamT rule x0 (subT (offset 3) (recBodyT b s)))))

def payloadOps : FoldOps Payload where
  zero := (jt G,arithOps.zero,atomT)
  succ := (jt G,arithOps.succ,atomT)
  proj i := (jt G,arithOps.proj i,atomT)
  comp m f ps := (imageOps.comp m f.1 (ps.map image),arithOps.comp m f.2.1 (ps.map arithmetic),compT m f ps)
  recN b s := (recursionTy b.1 s.1,arithOps.recN b.2.1 s.2.1,recurT b s)

theorem payloadImageExact (p : PR n) : image (payloadOps.direct p)=annotation (Aperture.Bridge.Positive.imageTy p) := by
  rw [←imageOpsExact]
  induction p with
  | zero|succ|proj=>rfl
  | @comp n m f gs hf hg=>
    change imageOps.comp m (image (payloadOps.direct f)) ((List.ofFn fun i=>payloadOps.direct (gs i)).map image) = _
    rw [hf,List.map_ofFn]
    simp only [Function.comp_def,hg,FoldOps.direct]
  | recN b s hb hs=>
    change recursionTy (image (payloadOps.direct b)) (image (payloadOps.direct s))=_
    rw [hb,hs];rfl

theorem payloadArithExact (p : PR n) : arithmetic (payloadOps.direct p)=arithOps.direct p := by
  induction p with
  | zero|succ|proj=>rfl
  | @comp n m f gs hf hg=>
    change arithOps.comp m (arithmetic (payloadOps.direct f)) ((List.ofFn fun i=>payloadOps.direct (gs i)).map arithmetic)=_
    rw [hf,List.map_ofFn]
    simp only [Function.comp_def,hg,FoldOps.direct]
  | recN b s hb hs=>
    change arithOps.recN (arithmetic (payloadOps.direct b)) (arithmetic (payloadOps.direct s))=_
    rw [hb,hs];rfl

theorem evalGen (v : Nat→Nat) (j : Nat) (a : Ty) (t : Template) :
    evalT v (genT j a t)=genE j a (evalT v t) := by simp [evalT,genT,genE,tEvent,tEval,event,slotVal,constSlot]

theorem evalPair (v : Nat→Nat) (a b : Ty) (i j : Nat) :
    evalT v (pairT a b i j)=pairE a b i j := by
  rw [pairT,pairE,evalLam,evalBind]
  simp only [call,evalCall,slotVal,C,constSlot,Option.map_none,Option.getD_none,Nat.zero_add]
theorem evalJoin (v : Nat→Nat) (a b : Ty) (p q : Template) :
    evalT v (joinT a b p q)=bindE a (andTy a b) (evalT v p)
      (bindE b (andTy a b) (evalT v q) (pairE a b 1 0)) := by
  rw [joinT,evalBind,evalBind,evalPair]
theorem evalOffer (v : Nat→Nat) (a : Ty) (i : Nat) (p : Template) :
    evalT v (offerT a i p)=bindE a (exTy a) (evalT v p)
      (lamE (fn G (fn a G)) G (bindE (fn a G) G (callE 0 (i+2)) (callE 0 2))) := by
  rw [offerT,evalBind,evalLam,evalBind]
  simp only [call,evalCall,slotVal,C,constSlot,Option.map_none,Option.getD_none,Nat.zero_add]

#print axioms payloadImageExact
#print axioms payloadArithExact
end NativeQuery.LegacyPositiveTemplates

namespace NativeQuery.LegacyPositiveTemplates
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates NativeQuery.LegacyImageTypes
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.LegacyEventCasts
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation)
open Aperture.Tier.Native.Ask (legacy)
open Aperture.Bridge (PR)
open Aperture.Bridge.Arith (NatFlow N)
open Aperture.Bridge.Positive (Forward imageTy bundleT packedT manyTyped nestTyped fillTyped
  joinTyped pairTyped offerTyped compile up startTyped stepTyped goTyped recTyped)
open Aperture.Pure.Oracle (E)
open Aperture.Syntax (Proper)
open Aperture.ComputabilityBridge
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

variable {g : Nat} (one : 1≤g)
abbrev oldCheck := Aperture.Pure.Oracle.Check
def MatchesEvents (p : PR n) (w : Forward p) (t : Template) : Prop :=
  ∀ (Γ : List Proper) (v : Nat→Nat) (h : NatFlow Γ (fun i=>v i)),
    events (legacy one (w.checked Γ (fun i=>v i) h))=evalT v t

theorem pairExact {Γ : List Proper} {a b : Proper} {i j : Nat}
    (hi : Γ[i]?=some a) (hj : Γ[j]?=some b) (v : Nat→Nat) :
    events (legacy one (pairTyped hi hj))=evalT v (pairT (annotation a) (annotation b) i j) := by
  rw [evalPair];rfl

theorem manyType (ps : Fin m→PR n) (ts : Fin m→Template) :
    (manyT (List.ofFn fun i=>(annotation (imageTy (ps i)),ts i))).1=
      annotation (bundleT m fun i=>imageTy (ps i)) := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [List.ofFn_succ]; simp only [manyT,ih];rfl

theorem manyExact (ps : Fin m→PR n) (ws : ∀ i, Forward (ps i)) (ts : Fin m→Template)
    (hs : ∀ i, MatchesEvents one (ps i) (ws i) (ts i)) (Γ : List Proper) (v : Nat→Nat)
    (h : NatFlow Γ (fun i=>v i)) :
    events (legacy one (manyTyped m ps ws Γ (fun i=>v i) h)) =
      evalT v (manyT (List.ofFn fun i=>(annotation (imageTy (ps i)),ts i))).2 := by
  induction m generalizing Γ v with
  | zero=>rfl
  | succ m ih=>
    change bindE (annotation (imageTy (ps 0))) (annotation (bundleT (m+1) fun i=>imageTy (ps i)))
      (events (legacy one ((ws 0).checked Γ (fun i=>v i) h)))
      (bindE (annotation (bundleT m fun i=>imageTy (ps i.succ))) (annotation (bundleT (m+1) fun i=>imageTy (ps i)))
        (events (legacy one (manyTyped m (fun i=>ps i.succ) (fun i=>ws i.succ)
          (imageTy (ps 0)::Γ) (fun i=>v i+1) (fun i=>h i))))
        (pairE (annotation (imageTy (ps 0))) (annotation (bundleT m fun i=>imageTy (ps i.succ))) 1 0)) = _
    rw [hs 0,ih (fun i=>ps i.succ) (fun i=>ws i.succ) (fun i=>ts i.succ)
      (fun i=>hs i.succ) _ (fun i=>v i+1) (fun i=>h i)]
    rw [List.ofFn_succ]
    simp only [manyT,evalJoin,evalSub,offset,inputSlot,slotVal,Option.map_some,Option.getD_some]
    rw [manyType]
    rfl

theorem nestType (m : Nat) (v : Fin m→Nat) (a : Proper) (p : Template) :
    (nestT (List.ofFn v) (annotation a,p)).1=annotation (packedT m a) := by
  induction m generalizing a p with
  | zero=>rfl
  | succ m ih=>rw [List.ofFn_succ]; change (nestT _ (annotation (Aperture.Bridge.Positive.exT a),_)).1=_; rw [ih];rfl

theorem nestExact (m : Nat) (v : Fin m→Nat) {Γ : List Proper} {a : Proper} {t : E}
    (h : NatFlow Γ v) (d : oldCheck Γ t a) (p : Template) (u : Nat→Nat)
    (hp : events (legacy one d)=evalT u p) :
    events (legacy one (nestTyped m v h d))=evalT u (nestT (List.ofFn v) (annotation a,p)).2 := by
  induction m generalizing a t p with
  | zero=>exact hp
  | succ m ih=>
    change events (legacy one (nestTyped m (fun i=>v i.succ) (fun i=>h i.succ) (offerTyped (h 0) d)))=_
    rw [List.ofFn_succ]
    change _ = evalT u (nestT (List.ofFn fun i=>v i.succ) (annotation (Aperture.Bridge.Positive.exT a),offerT (annotation a) (v 0) p)).2
    apply ih
    rw [evalOffer]
    change bindE (annotation a) (annotation (Aperture.Bridge.Positive.exT a)) (events (legacy one d)) _=_
    rw [hp]
    rfl

theorem fillPositiveExact (m : Nat) (ps : Fin m→(Fin n→Nat)→E) (Γ : List Proper) (v : Fin n→Nat) (b : E)
    {A : Proper} (hv : NatFlow Γ v)
    (hp : ∀ j Γ' v',NatFlow Γ' v'→ oldCheck Γ' (ps j v') N)
    (hb : oldCheck (List.replicate m N++Γ) b A)
    (cs : Fin m→Nat→Events)
    (hc : ∀ j Γ' k (h : NatFlow Γ' (fun i=>v i+k)), events (legacy one (hp j Γ' (fun i=>v i+k) h))=cs j k) :
    events (legacy one (fillTyped m ps Γ v b hv hp hb))=
      fillE m (annotation A) cs (events (legacy one hb)) := by
  induction m generalizing b with
  | zero=>rfl
  | succ m ih=>
    change events (legacy one (fillTyped m (fun i=>ps i.succ) Γ v _ hv
      (fun i=>hp i.succ) (.bind (hp 0 _ (fun i=>v i+m)
        (fun i=>(Aperture.Bridge.Arith.oldTy m _ _).trans (hv i))) hb))) = _
    rw [ih (fun i=>ps i.succ) _ (fun i=>hp i.succ) _ (fun i=>cs i.succ) (fun j Γ' k h=>hc j.succ Γ' k h)]
    change fillE m (annotation A) (fun i=>cs i.succ)
      (bindE G (annotation A) (events (legacy one (hp 0 _ (fun i=>v i+m) _))) (events (legacy one hb))) = _
    rw [hc];rfl

-- Exact component equations, used for the recursion proof below.
theorem arithmeticAsPayload (p : PR n) (Γ : List Proper) (v : Nat→Nat) (hv : NatFlow Γ (fun i=>v i)) :
    events (legacy one (Aperture.Bridge.Arith.checked p Γ (fun i=>v i) hv))=
      evalT v (arithmetic (payloadOps.direct p)) := by
  rw [arithExact,payloadArithExact,arithOpsExact]

theorem startExact {b : PR n} (B : Forward b) (hb : MatchesEvents one b B (positive (payloadOps.direct b)))
    (Γ : List Proper) (v : Nat→Nat)
    (hbase : Γ[1]?=some (Aperture.Bridge.Positive.baseT (imageTy b)))
    (hv : NatFlow Γ (fun i=>v i)) :
    events (legacy one (startTyped B (fun i=>v i) hbase hv))=
      evalT v (startT (payloadOps.direct b)) := by
  change bindE G x0 (events (legacy one (Aperture.Bridge.Arith.checked b Γ (fun i=>v i) hv)))
    (bindE (annotation (imageTy b)) x0 (events (legacy one
      (B.checked (N::Γ) (fun i=>v i+1) (fun i=>hv i))))
      (bindE (fn (annotation (imageTy b)) x0) x0 (callE 3 1) (callE 0 1)))=_
  rw [arithmeticAsPayload]
  erw [hb (N::Γ) (fun i=>v i+1) (fun i=>hv i)]
  rw [startT,evalBind,evalBind,evalBind,evalSub,payloadImageExact]
  rfl

theorem stepExact {b : PR n} {s : PR (n+2)} (S : Forward s)
    (hs : MatchesEvents one s S (positive (payloadOps.direct s)))
    (Γ : List Proper) (v : Nat→Nat) (h0 : Γ[0]?=some Aperture.Bridge.Positive.X0)
    (h1 : Γ[1]?=some N) (h3 : Γ[3]?=some (Aperture.Bridge.Positive.stepT (imageTy s)))
    (hv : NatFlow Γ (fun i=>v i)) :
    events (legacy one (stepTyped b S (fun i=>v i) h0 h1 h3 hv)) =
      evalT v (stepT (payloadOps.direct b) (payloadOps.direct s)) := by
  let currV : Nat→Nat := fun i=>slotVal v (currSlots i)
  let argsV : Nat→Nat := fun i=>slotVal v (argsSlots i)
  let bumpV : Nat→Nat := fun i=>slotVal v (bumpedArgsSlots i)
  have e1 : (fun i : Fin (n+1)=>currV i)=Aperture.Bridge.Positive.curr (fun i=>v i) := by
    funext i
    exact Fin.cases rfl (fun j=>by
      change slotVal v (currSlots (j.val+1))=v j
      simp [currSlots,slotVal,I,inputSlot]) i
  have e2 : (fun i : Fin (n+2)=>argsV i)=Aperture.Bridge.Positive.args (fun i=>v i) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>by
      change slotVal v (argsSlots (k.val+2))=v k+1
      simp [argsSlots,slotVal,I,inputSlot]) j) i
  have e3 : (fun i : Fin (n+2)=>bumpV i)=up 1 (Aperture.Bridge.Positive.args (fun i=>v i)) := by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>by
      change slotVal v (bumpedArgsSlots (k.val+2))=v k+1+1
      simp [bumpedArgsSlots,slotVal,I,inputSlot,Nat.add_assoc]) j) i
  let cv : Fin (n+1)→Nat := Aperture.Bridge.Positive.curr (fun i=>v i)
  let av : Fin (n+2)→Nat := Aperture.Bridge.Positive.args (fun i=>v i)
  have hc : NatFlow Γ cv := fun i=>Fin.cases h1 hv i
  have ha : NatFlow (N::Γ) av := by intro i;exact Fin.cases rfl (fun j=>Fin.cases h1 hv j) i
  have hb : NatFlow (N::N::Γ) (up 1 av) := fun i=>ha i
  have ac {k : Nat} (p : PR k) (Γ' : List Proper) (w : Fin k→Nat) (u : Nat→Nat)
      (e : w=(fun (i : Fin k)=>u i)) (h : NatFlow Γ' w) :
      events (legacy one (Aperture.Bridge.Arith.checked p Γ' w h))=evalT u (arithmetic (payloadOps.direct p)) := by
    subst w
    exact arithmeticAsPayload one p Γ' u h
  have sp (w : Fin (n+2)→Nat) (u : Nat→Nat) (e : w=(fun (i : Fin (n+2))=>u i)) (h : NatFlow (N::N::Γ) w) :
      events (legacy one (S.checked (N::N::Γ) w h))=evalT u (positive (payloadOps.direct s)) := by
    subst w
    exact hs _ u h
  have hca := ac (.recN b s) Γ cv currV e1.symm hc
  have haa := ac s (N::Γ) av argsV e2.symm ha
  have hba := sp (up 1 av) bumpV e3.symm hb
  let im:=annotation (imageTy s)
  let endTy := fn (andTy x0 im) x0
  change bindE G x0 (events (legacy one (Aperture.Bridge.Arith.checked (.recN b s) Γ cv hc)))
    (bindE G x0 (events (legacy one (Aperture.Bridge.Arith.checked s (N::Γ) av ha)))
      (bindE im x0 (events (legacy one (S.checked (N::N::Γ) (up 1 av) hb)))
        (bindE (fn G (fn G endTy)) x0 (callE 6 4)
          (bindE (fn G endTy) x0 (callE 0 3)
            (bindE endTy x0 (callE 0 3)
              (bindE (andTy x0 im) x0 (pairE x0 im 6 3) (callE 1 0))))))) = _
  rw [hca,haa,hba]
  rw [stepT,evalBind,evalSub,evalBind,evalSub,evalBind,evalSub]
  rw [payloadImageExact]
  change _=bindE G x0 (evalT currV (arithmetic (payloadOps.direct (.recN b s))))
    (bindE G x0 (evalT argsV (arithmetic (payloadOps.direct s)))
      (bindE im x0 (evalT bumpV (positive (payloadOps.direct s))) _))
  simp only [evalBind,evalPair,call,evalCall,slotVal,C,constSlot,Option.map_none,Option.getD_none,Nat.zero_add]
  rfl

theorem goExact {b : PR n} {s : PR (n+2)} (B : Forward b) (S : Forward s)
    (hb : MatchesEvents one b B (positive (payloadOps.direct b)))
    (hs : MatchesEvents one s S (positive (payloadOps.direct s)))
    (Γ : List Proper) (v : Nat→Nat)
    (hstep : Γ[0]?=some (Aperture.Bridge.Positive.stepT (imageTy s)))
    (hbase : Γ[1]?=some (Aperture.Bridge.Positive.baseT (imageTy b)))
    (hk : Γ[2]?=some (Aperture.Bridge.Positive.fn Aperture.Bridge.Positive.X0 N))
    (hv : NatFlow Γ (fun i : Fin (n+1)=>v i)) :
    events (legacy one (goTyped B S (fun i=>v i) hstep hbase hk hv))=
      evalT v (goT (payloadOps.direct b) (payloadOps.direct s)) := by
  let P:=Aperture.Bridge.Positive.X0
  let vp : Nat→Nat := fun i=>v (i+1)
  let vs : Nat→Nat := fun i=>v (i+1)+3
  change bindE x0 G (events (legacy one (startTyped B (fun i=>vp i) hbase (fun i=>hv i.succ))))
    (bindE (fn G (fn x0 x0)) G (lamE G (fn x0 x0) (lamE x0 x0
      (events (legacy one (stepTyped b S (fun i=>vs i) (Γ:=P::N::P::Γ) rfl rfl hstep (fun i=>hv i.succ))))))
      (bindE x0 G (recE x0 1 0 (v 0+2)) (callE 5 0)))=_
  erw [startExact one B hb Γ vp hbase (fun i=>hv i.succ),
    stepExact one S hs (P::N::P::Γ) vs rfl rfl hstep (fun i=>hv i.succ)]
  rw [goT,evalBind,evalSub,evalBind,evalLam,evalLam,evalSub,evalBind,evalRec]
  simp [vp,vs,skip,I,inputSlot,slotVal,call,evalCall,constSlot,C]

theorem ptrExact (b : PR n) (s : PR (n+2)) :
    ptrT (payloadOps.direct b) (payloadOps.direct s)=
      arithOps.direct (Aperture.Bridge.Positive.pointer (.recN b s)) := by
  rw [ptrT,payloadArithExact,payloadArithExact]
  rfl

theorem recBodyExact {b : PR n} {s : PR (n+2)} (B : Forward b) (S : Forward s)
    (hb : MatchesEvents one b B (positive (payloadOps.direct b)))
    (hs : MatchesEvents one s S (positive (payloadOps.direct s)))
    (Γ : List Proper) (v : Nat→Nat)
    (hr : Γ[0]?=some (Aperture.Bridge.Positive.RuleT b s))
    (hst : Γ[2]?=some (Aperture.Bridge.Positive.stT Aperture.Bridge.Positive.X0))
    (hv : NatFlow Γ (fun i : Fin (n+1)=>v i)) :
    events (legacy one (recTyped B S (fun i=>v i) hr hst hv)) =
      evalT v (recBodyT (payloadOps.direct b) (payloadOps.direct s)) := by
  let vp : Nat→Nat := fun i=>v i+5
  let P:=Aperture.Bridge.Positive.X0
  let bt:=Aperture.Bridge.Positive.baseT (imageTy b)
  let st:=Aperture.Bridge.Positive.stepT (imageTy s)
  let ctx:=st::bt::Aperture.Bridge.Positive.fn P N::Aperture.Bridge.Positive.fn (Aperture.Bridge.Positive.jt P) P::N::Γ
  let bk:=baseTy (annotation (imageTy b))
  let sk:=stepTy (annotation (imageTy s))
  let kt:=fn bk (fn sk G)
  change bindE G x0 (events (legacy one (Aperture.Bridge.Arith.checked
    (Aperture.Bridge.Positive.pointer (.recN b s)) Γ (fun i=>v i) hv)))
    (bindE (fn (jt x0) x0) x0 (callE 3 0)
      (bindE (jt x0) x0 (lamE (fn x0 G) G (bindE kt G
        (lamE bk (fn sk G) (lamE sk G (events (legacy one (goTyped B S (Γ:=ctx)
          (fun i=>vp i) rfl rfl rfl (fun i=>hv i)))))) (callE 4 0))) (callE 1 0)))=_
  erw [arithExact,goExact one B S hb hs ctx vp rfl rfl rfl (fun i=>hv i)]
  rw [recBodyT,evalBind,ptrExact,arithOpsExact,evalBind,evalBind,evalLam,evalBind,evalLam,evalLam,evalSub]
  rw [payloadImageExact,payloadImageExact]
  simp [vp,offset,inputSlot,slotVal,call,evalCall,C,constSlot]
  rfl

theorem recurExact {b : PR n} {s : PR (n+2)} (B : Forward b) (S : Forward s)
    (hb : MatchesEvents one b B (positive (payloadOps.direct b)))
    (hs : MatchesEvents one s S (positive (payloadOps.direct s))) :
    MatchesEvents one (.recN b s) (Aperture.Bridge.Positive.recursion b s B S)
      (recurT (payloadOps.direct b) (payloadOps.direct s)) := by
  intro Γ v hv
  let P:=Aperture.Bridge.Positive.X0
  let rule:=Aperture.Bridge.Positive.RuleT b s
  let stable:=Aperture.Bridge.Positive.stT P
  let guard:=Aperture.Bridge.Positive.gdT P
  let vp : Nat→Nat := fun i=>v i+3
  let ctx:=rule::guard::stable::Γ.map (Aperture.Pure.bump false)
  have hctx : NatFlow ctx (fun i : Fin (n+1)=>vp i) := by
    intro i
    change (List.map (Aperture.Pure.bump false) Γ)[v i]?=some N
    rw [List.getElem?_map,hv];rfl
  change events (legacy one (Aperture.Pure.Oracle.Check.gen (op:=false) (by trivial)
    (.lam (.lam (.lam (recTyped B S (Γ:=ctx) (fun i=>vp i) rfl rfl hctx))))))=_
  erw [genExact]
  change genE 0 (annotation (Aperture.Bridge.Positive.fn stable (Aperture.Bridge.Positive.fn guard
    (Aperture.Bridge.Positive.fn rule P)))) (lamE (annotation stable)
    (annotation (Aperture.Bridge.Positive.fn guard (Aperture.Bridge.Positive.fn rule P)))
    (lamE (annotation guard) (annotation (Aperture.Bridge.Positive.fn rule P)) (lamE (annotation rule) x0
      (events (legacy one (recTyped B S (Γ:=ctx) (fun i=>vp i) rfl rfl hctx))))))=_
  erw [recBodyExact one B S hb hs ctx vp rfl rfl hctx]
  rw [recurT,evalGen,evalLam,evalLam,evalLam,evalSub,payloadImageExact,payloadImageExact]
  simp [vp,offset,inputSlot,slotVal]
  rfl

theorem compExact (f : PR m) (ps : Fin m→PR n) (F : Forward f) (S : ∀ i, Forward (ps i))
    (hf : MatchesEvents one f F (positive (payloadOps.direct f)))
    (hs : ∀ i, MatchesEvents one (ps i) (S i) (positive (payloadOps.direct (ps i)))) :
    MatchesEvents one (.comp f ps) (Aperture.Bridge.Positive.combine f ps F S)
      (compT m (payloadOps.direct f) (List.ofFn fun i=>payloadOps.direct (ps i))) := by
  intro Γ v hv
  let Γ' := List.replicate m N++Γ
  let a := bundleT m fun i=>imageTy (ps i)
  let b := imageTy f
  let aT:=annotation a
  let bT:=annotation b
  let pT:=manyT (List.ofFn fun i=>(annotation (imageTy (ps i)),positive (payloadOps.direct (ps i))))
  have hpt : pT.1=aT := manyType _ _
  let qT:=joinT aT bT (subT (offset m) pT.2) (subT (fixed 1) (positive (payloadOps.direct f)))
  let vp : Nat→Nat := fun i=>v i+m
  let vf : Nat→Nat := fun i=>i+1
  have hp : NatFlow Γ' (fun i : Fin n=>vp i) := fun i=>(Aperture.Bridge.Arith.oldTy m _ _).trans (hv i)
  have hq : NatFlow (a::Γ') (fun i : Fin m=>vf i) := fun i=>Aperture.Bridge.Arith.newTy m Γ i
  let P := manyTyped m ps S Γ' (fun i=>vp i) hp
  let Q := F.checked (a::Γ') (fun i=>vf i) hq
  let J := joinTyped P Q
  have hJ : events (legacy one J)=evalT v qT := by
    change bindE aT (andTy aT bT) (events (legacy one P))
      (bindE bT (andTy aT bT) (events (legacy one Q)) (pairE aT bT 1 0))=_
    have hp' : events (legacy one P)=evalT vp pT.2 := manyExact one ps S _ hs Γ' vp hp
    have hq' : events (legacy one Q)=evalT vf (positive (payloadOps.direct f)) := hf _ vf hq
    rw [hp',hq']
    change _=evalT v (joinT aT bT (subT (offset m) pT.2) (subT (fixed 1) (positive (payloadOps.direct f))))
    rw [evalJoin,evalSub,evalSub]
    simp [vp,vf,offset,fixed,constSlot,inputSlot,slotVal]
  let nd := nestTyped m Fin.val (Aperture.Bridge.Arith.newTy m Γ) J
  let nestedT := nestT (List.ofFn (Fin.val : Fin m→Nat)) (andTy aT bT,qT)
  have hn : events (legacy one nd)=evalT v nestedT.2 :=
    nestExact one m Fin.val (Aperture.Bridge.Arith.newTy m Γ) J qT v hJ
  have hnType : nestedT.1=annotation (packedT m (Aperture.Bridge.Positive.andT a b)) := by
    exact nestType m Fin.val (Aperture.Bridge.Positive.andT a b) qT
  change events (legacy one (fillTyped m (fun i=>Aperture.Bridge.Arith.emit (ps i))
    Γ (fun i=>v i) _ hv (fun i=>Aperture.Bridge.Arith.checked (ps i)) nd))=_
  rw [fillPositiveExact one m _ _ _ _ hv _ nd (fun i k=>evalT (fun j=>v j+k) (arithmetic (payloadOps.direct (ps i))))
    (fun i Γ' k h=>arithmeticAsPayload one (ps i) Γ' (fun j=>v j+k) h)]
  rw [hn,←hnType]
  have hrange : List.range m=List.ofFn (Fin.val : Fin m→Nat) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  change _=evalT v (fillT _ _ _)
  simp only [List.map_ofFn,Function.comp_def,payloadImageExact]
  change _=evalT v (fillT _ (List.ofFn fun i=>arithmetic (payloadOps.direct (ps i))) _)
  rw [hrange]
  change _=evalT v (fillT (nestT (List.ofFn (Fin.val : Fin m→Nat))
    (andTy pT.1 bT,joinT pT.1 bT (subT (offset m) pT.2) (subT (fixed 1) (positive (payloadOps.direct f))))).1
    (List.ofFn fun i=>arithmetic (payloadOps.direct (ps i)))
    (nestT (List.ofFn (Fin.val : Fin m→Nat))
      (andTy pT.1 bT,joinT pT.1 bT (subT (offset m) pT.2) (subT (fixed 1) (positive (payloadOps.direct f))))).2)
  rw [hpt]
  change _=evalT v (fillT nestedT.1 (List.ofFn fun i=>arithmetic (payloadOps.direct (ps i))) nestedT.2)
  rw [fillEval]

theorem positiveExact (p : PR n) : MatchesEvents one p (compile p) (positive (payloadOps.direct p)) := by
  induction p with
  | zero|succ|proj=>intro Γ v h; rfl
  | @comp n m f gs hf hg=>exact compExact one f gs (compile f) (fun i=>compile (gs i)) hf hg
  | recN b s hb hs=> exact recurExact one (compile b) (compile s) hb hs

#print axioms manyExact
#print axioms nestExact
#print axioms fillPositiveExact
#print axioms startExact
#print axioms stepExact
#print axioms goExact
#print axioms recBodyExact
#print axioms recurExact
#print axioms compExact
#print axioms positiveExact
end NativeQuery.LegacyPositiveTemplates

namespace NativeQuery.LegacyPositiveTemplates
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates NativeQuery.LegacyImageTypes
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open Aperture.Tier (Ty)
open Aperture.ComputabilityBridge
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
set_option synthInstance.maxSize 1024
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
local instance : Inhabited Ty := ⟨Ty.ground⟩

variable {X : Type} [Primcodable X]
theorem cp {i : X→Nat} (hi : Primrec i) : Primrec (fun x=>C (i x)) :=
  (Primrec.const none).pair hi
theorem callPrim {i j : X→Nat} (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x=>call (i x) (j x)) :=
  Primrec.list_cons.comp (tEventPrim (Primrec.const 4) (Primrec.const none) (Primrec.const none)
    (cp hi) (cp hj) (Primrec.const (C 0))) (Primrec.const [])
theorem pairTPrim {a b : X→Ty} {i j : X→Nat} (ha : Primrec a) (hb : Primrec b)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x=>pairT (a x) (b x) (i x) (j x)) :=
  lamTPrim (fnPrim ha (fnPrim hb (Primrec.const G))) (Primrec.const G)
    (bindTPrim (fnPrim hb (Primrec.const G)) (Primrec.const G)
      (callPrim (Primrec.const 0) (Primrec.succ.comp hi))
      (callPrim (Primrec.const 0) (Primrec.nat_add.comp hj (Primrec.const 2))))
theorem joinTPrim {a b : X→Ty} {p q : X→Template} (ha : Primrec a) (hb : Primrec b)
    (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x=>joinT (a x) (b x) (p x) (q x)) :=
  bindTPrim ha (andTyPrim ha hb) hp
    (bindTPrim hb (andTyPrim ha hb) hq (pairTPrim ha hb (Primrec.const 1) (Primrec.const 0)))
theorem offerTPrim {a : X→Ty} {i : X→Nat} {p : X→Template}
    (ha : Primrec a) (hi : Primrec i) (hp : Primrec p) :
    Primrec (fun x=>offerT (a x) (i x) (p x)) :=
  bindTPrim ha (exTyPrim.comp ha) hp
    (lamTPrim (fnPrim (Primrec.const G) (fnPrim ha (Primrec.const G))) (Primrec.const G)
      (bindTPrim (fnPrim ha (Primrec.const G)) (Primrec.const G)
        (callPrim (Primrec.const 0) (Primrec.nat_add.comp hi (Primrec.const 2)))
        (Primrec.const (call 0 2))))

theorem nestRun (l : List Nat) (p : Ty×Template) :
    l.foldl (fun q i=>(exTy q.1,offerT q.1 i q.2)) p=nestT l p := by
  induction l generalizing p with
  | nil=>rfl
  | cons i is ih=>exact ih _
theorem nestTPrim : Primrec₂ nestT := by
  let h : Primrec (fun p : (Ty×Template)×Nat => (exTy p.1.1,offerT p.1.1 p.2 p.1.2)) :=
    (exTyPrim.comp (Primrec.fst.comp Primrec.fst)).pair
      (offerTPrim (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact Primrec₂.mk <| (Primrec.list_foldl Primrec.fst Primrec.snd ((h.comp Primrec.snd).to₂)).of_eq fun p=>nestRun p.1 p.2

theorem manyStepPrim : Primrec (fun p : (Ty×Template)×(Ty×Template) =>
    (andTy p.1.1 p.2.1,joinT p.1.1 p.2.1 p.1.2 (subT (offset 1) p.2.2))) := by
  let ha : Primrec (fun p : (Ty×Template)×(Ty×Template)=>p.1.1) := Primrec.fst.comp Primrec.fst
  let hb : Primrec (fun p : (Ty×Template)×(Ty×Template)=>p.2.1) := Primrec.fst.comp Primrec.snd
  let ht : Primrec (fun p : (Ty×Template)×(Ty×Template)=>p.1.2) := Primrec.snd.comp Primrec.fst
  let hq : Primrec (fun p : (Ty×Template)×(Ty×Template)=>subT (offset 1) p.2.2) :=
    (subTPrim offsetPrim).comp ((Primrec.const 1).pair (Primrec.snd.comp Primrec.snd))
  exact (andTyPrim ha hb).pair (joinTPrim ha hb ht hq)
theorem manyRun (l : List (Ty×Template)) :
    l.foldr (fun p q=>(andTy p.1 q.1,joinT p.1 q.1 p.2 (subT (offset 1) q.2)))
      (fn G G,lamT G G (retT G (C 0)))=manyT l := by
  induction l with |nil=>rfl |cons p l ih=>simp [manyT,ih]
theorem manyTPrim : Primrec manyT :=
  (Primrec.list_foldr Primrec.id (Primrec.const (fn G G,lamT G G (retT G (C 0))))
    (manyStepPrim.comp Primrec.snd).to₂).of_eq manyRun
theorem genTPrim {j : X→Nat} {a : X→Ty} {t : X→Template}
    (hj : Primrec j) (ha : Primrec a) (ht : Primrec t) :
    Primrec (fun x=>genT (j x) (a x) (t x)) := by
  have h1 := tEventPrim (Primrec.const 9) (Primrec.const none) (Primrec.const none) (cp hj) (Primrec.const (C 0)) (Primrec.const (C 0))
  have h2 := tEventPrim (Primrec.const 10) (Primrec.const none) (Primrec.const none) (cp hj) (Primrec.const (C 0)) (Primrec.const (C 0))
  have h3 := tEventPrim (Primrec.const 7) (directPrim (NativeQuery.AddressedTypeCoding.allPrim.comp hj ha))
    (Primrec.const none) (Primrec.const (C 0)) (cp hj) (Primrec.const (C 0))
  exact (Primrec.list_concat.comp (Primrec.list_concat.comp (Primrec.list_cons.comp h1 ht) h2) h3).of_eq fun x=>by simp [genT,List.append_assoc]

theorem compTPrim : Primrec (fun p : Nat×Payload×List Payload=>compT p.1 p.2.1 p.2.2) := by
  let Y:=Nat×Payload×List Payload
  let hm : Primrec (fun p : Y=>p.1) := Primrec.fst
  let hf : Primrec (fun p : Y=>p.2.1) := Primrec.fst.comp Primrec.snd
  let hp : Primrec (fun p : Y=>p.2.2) := Primrec.snd.comp Primrec.snd
  have hmany : Primrec (fun p :Y=>manyT (p.2.2.map fun q=>(image q,positive q))) :=
    manyTPrim.comp (Primrec.list_map hp (((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂))
  have hq : Primrec (fun p :Y=>subT (fixed 1) (positive p.2.1)) :=
    (subTPrim fixedPrim).comp ((Primrec.const 1).pair (Primrec.snd.comp (Primrec.snd.comp hf)))
  have ht : Primrec (fun p :Y=>subT (offset p.1) (manyT (p.2.2.map fun q=>(image q,positive q))).2) :=
    (subTPrim offsetPrim).comp (hm.pair (Primrec.snd.comp hmany))
  have hb := andTyPrim (Primrec.fst.comp hmany) (Primrec.fst.comp hf)
  have hj := joinTPrim (Primrec.fst.comp hmany) (Primrec.fst.comp hf) ht hq
  have hn : Primrec (fun p:Y=>nestT (List.range p.1)
      (andTy (manyT (p.2.2.map fun q=>(image q,positive q))).1 (image p.2.1),
        joinT (manyT (p.2.2.map fun q=>(image q,positive q))).1 (image p.2.1)
          (subT (offset p.1) (manyT (p.2.2.map fun q=>(image q,positive q))).2)
          (subT (fixed 1) (positive p.2.1)))) :=
    nestTPrim.comp (Primrec.list_range.comp hm) (hb.pair hj)
  have hl : Primrec (fun p:Y=>p.2.2.map arithmetic) :=
    Primrec.list_map hp (((Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂)
  exact fillTPrim.comp ((Primrec.fst.comp hn).pair (hl.pair (Primrec.snd.comp hn)))

theorem currSlotsPrim : Primrec currSlots :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (C 1))
    ((Primrec.option_some.comp Primrec.pred).pair (Primrec.const 0))
theorem argsSlotsPrim : Primrec argsSlots :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (C 0))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (C 2))
      ((Primrec.option_some.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))).pair (Primrec.const 1)))
theorem bumpedArgsSlotsPrim : Primrec bumpedArgsSlots :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (C 1))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (C 3))
      ((Primrec.option_some.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))).pair (Primrec.const 2)))

theorem subConstPrim (u : Nat→Slot) (hu : Primrec u) : Primrec (subT u) :=
  (subTPrim (X:=Unit) (u:=fun _=>u) (Primrec₂.mk (hu.comp Primrec.snd))).comp ((Primrec.const ()).pair Primrec.id)

theorem startTPrim : Primrec startT := by
  let ha : Primrec (fun b:Payload=>image b) := Primrec.fst
  let hp : Primrec (fun b:Payload=>subT (offset 1) (positive b)) :=
    (subTPrim offsetPrim).comp ((Primrec.const 1).pair (Primrec.snd.comp Primrec.snd))
  exact bindTPrim (Primrec.const G) (Primrec.const x0) (Primrec.fst.comp Primrec.snd)
    (bindTPrim ha (Primrec.const x0) hp (bindTPrim (fnPrim ha (Primrec.const x0)) (Primrec.const x0)
      (Primrec.const (call 3 1)) (Primrec.const (call 0 1))))

theorem stepTPrim : Primrec₂ stepT := by
  let Y := Payload×Payload
  let hs : Primrec (fun p:Y=>image p.2) := Primrec.fst.comp Primrec.snd
  let ha : Primrec (fun p:Y=>andTy x0 (image p.2)) := andTyPrim (Primrec.const x0) hs
  let hend := fnPrim ha (Primrec.const x0)
  let hrec : Primrec (fun p:Y=>arithOps.recN (arithmetic p.1) (arithmetic p.2)) :=
    arithRecPrim.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  let h1 : Primrec (fun p:Y=>subT currSlots (arithOps.recN (arithmetic p.1) (arithmetic p.2))) := (subConstPrim currSlots currSlotsPrim).comp hrec
  let h2 : Primrec (fun p:Y=>subT argsSlots (arithmetic p.2)) := (subConstPrim argsSlots argsSlotsPrim).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  let h3 : Primrec (fun p:Y=>subT bumpedArgsSlots (positive p.2)) := (subConstPrim bumpedArgsSlots bumpedArgsSlotsPrim).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (bindTPrim (Primrec.const G) (Primrec.const x0) h1
    (bindTPrim (Primrec.const G) (Primrec.const x0) h2
      (bindTPrim hs (Primrec.const x0) h3
        (bindTPrim (fnPrim (Primrec.const G) (fnPrim (Primrec.const G) hend)) (Primrec.const x0) (Primrec.const (call 6 4))
          (bindTPrim (fnPrim (Primrec.const G) hend) (Primrec.const x0) (Primrec.const (call 0 3))
            (bindTPrim hend (Primrec.const x0) (Primrec.const (call 0 3))
              (bindTPrim ha (Primrec.const x0) (pairTPrim (Primrec.const x0) hs (Primrec.const 6) (Primrec.const 3))
                (Primrec.const (call 1 0)))))))))

theorem goTPrim : Primrec₂ goT := by
  let Y := Payload×Payload
  have h1 : Primrec (fun p:Y=>subT (skip 1) (startT p.1)) :=
    (subTPrim skipPrim).comp ((Primrec.const 1).pair (startTPrim.comp Primrec.fst))
  have hsub : Primrec (fun i=>I (i+1) 3) :=
    (Primrec.option_some.comp Primrec.succ).pair (Primrec.const 3)
  have h2 : Primrec (fun p:Y=>subT (fun i=>I (i+1) 3) (stepT p.1 p.2)) :=
    (subConstPrim _ hsub).comp stepTPrim
  exact Primrec₂.mk (bindTPrim (Primrec.const x0) (Primrec.const G) h1
    (bindTPrim (Primrec.const (fn G (fn x0 x0))) (Primrec.const G)
      (lamTPrim (Primrec.const G) (Primrec.const (fn x0 x0))
        (lamTPrim (Primrec.const x0) (Primrec.const x0) h2))
      (Primrec.const (bindT x0 G (recT x0 (C 1) (C 0) (I 0 2)) (call 5 0)))))

theorem ptrTPrim : Primrec₂ ptrT := by
  let Y := Payload×Payload
  have hrec : Primrec (fun p:Y=>arithOps.recN (arithmetic p.1) (arithmetic p.2)) :=
    arithRecPrim.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (arithCompPrim.comp ((Primrec.const 2).pair
    ((Primrec.const (arithOps.direct Aperture.Bridge.Positive.key)).pair
      (Primrec.list_cons.comp (Primrec.const (arithOps.proj 0)) (Primrec.list_cons.comp hrec (Primrec.const []))))))

theorem baseTyPrim {a : X→Ty} (ha : Primrec a) : Primrec (fun x=>baseTy (a x)) :=
  fnPrim (Primrec.const G) (fnPrim ha (Primrec.const x0))
theorem stepTyPrim {a : X→Ty} (ha : Primrec a) : Primrec (fun x=>stepTy (a x)) :=
  fnPrim (Primrec.const G) (fnPrim (Primrec.const G) (fnPrim (Primrec.const G)
    (fnPrim (andTyPrim (Primrec.const x0) ha) (Primrec.const x0))))

theorem recBodyTPrim : Primrec₂ recBodyT := by
  let Y:=Payload×Payload
  let hb : Primrec (fun p:Y=>baseTy (image p.1)) := baseTyPrim (Primrec.fst.comp Primrec.fst)
  let hs : Primrec (fun p:Y=>stepTy (image p.2)) := stepTyPrim (Primrec.fst.comp Primrec.snd)
  let hk := fnPrim hb (fnPrim hs (Primrec.const G))
  have hg : Primrec (fun p:Y=>subT (offset 5) (goT p.1 p.2)) :=
    (subTPrim offsetPrim).comp ((Primrec.const 5).pair goTPrim)
  exact Primrec₂.mk (bindTPrim (Primrec.const G) (Primrec.const x0) ptrTPrim
    (bindTPrim (Primrec.const (fn (jt x0) x0)) (Primrec.const x0) (Primrec.const (call 3 0))
      (bindTPrim (Primrec.const (jt x0)) (Primrec.const x0)
        (lamTPrim (Primrec.const (fn x0 G)) (Primrec.const G)
          (bindTPrim hk (Primrec.const G)
            (lamTPrim hb (fnPrim hs (Primrec.const G)) (lamTPrim hs (Primrec.const G) hg))
              (Primrec.const (call 4 0))))
        (Primrec.const (call 1 0)))))

theorem recurTPrim : Primrec₂ recurT := by
  let Y:=Payload×Payload
  let hb : Primrec (fun p:Y=>baseTy (image p.1)) := baseTyPrim (Primrec.fst.comp Primrec.fst)
  let hs : Primrec (fun p:Y=>stepTy (image p.2)) := stepTyPrim (Primrec.fst.comp Primrec.snd)
  let hr := andTyPrim hb hs
  let hk := fnPrim hr (Primrec.const x0)
  have hbody : Primrec (fun p:Y=>subT (offset 3) (recBodyT p.1 p.2)) :=
    (subTPrim offsetPrim).comp ((Primrec.const 3).pair recBodyTPrim)
  exact Primrec₂.mk (genTPrim (Primrec.const 0)
    (fnPrim (Primrec.const (stTy x0)) (fnPrim (Primrec.const (gdTy x0)) hk))
    (lamTPrim (Primrec.const (stTy x0)) (fnPrim (Primrec.const (gdTy x0)) hk)
      (lamTPrim (Primrec.const (gdTy x0)) hk (lamTPrim hr (Primrec.const x0) hbody))))

theorem payloadCompPrim : Primrec (fun p : Nat×Payload×List Payload=>payloadOps.comp p.1 p.2.1 p.2.2) := by
  let Y:=Nat×Payload×List Payload
  let hm : Primrec (fun p:Y=>p.1) := Primrec.fst
  let hf : Primrec (fun p:Y=>p.2.1) := Primrec.fst.comp Primrec.snd
  let hp : Primrec (fun p:Y=>p.2.2) := Primrec.snd.comp Primrec.snd
  have hi : Primrec (fun p:Y=>imageOps.comp p.1 (image p.2.1) (p.2.2.map image)) :=
    imageCompPrim.comp (hm.pair ((Primrec.fst.comp hf).pair (Primrec.list_map hp (Primrec.fst.comp Primrec.snd).to₂)))
  have ha : Primrec (fun p:Y=>arithOps.comp p.1 (arithmetic p.2.1) (p.2.2.map arithmetic)) :=
    arithCompPrim.comp (hm.pair ((Primrec.fst.comp (Primrec.snd.comp hf)).pair
      (Primrec.list_map hp ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂)))
  exact hi.pair (ha.pair compTPrim)
theorem payloadProjPrim : Primrec payloadOps.proj :=
  (Primrec.const (jt G)).pair (arithProjPrim.pair (Primrec.const atomT))
theorem payloadRecPrim : Primrec₂ payloadOps.recN := by
  let Y := Payload×Payload
  have hi : Primrec (fun p:Y=>recursionTy (image p.1) (image p.2)) :=
    imageRecPrim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec (fun p:Y=>arithOps.recN (arithmetic p.1) (arithmetic p.2)) :=
    arithRecPrim.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (hi.pair (ha.pair recurTPrim))

def payloadNumeric (p : Nat) := payloadOps.fold p
theorem payloadNumericPrim : Primrec payloadNumeric :=
  payloadOps.foldPrim payloadProjPrim payloadCompPrim payloadRecPrim

def positiveNumeric (p : Nat) (v : List Nat) := evalSlots v (positive (payloadNumeric p))
theorem positiveNumericPrim : Primrec₂ positiveNumeric :=
  Primrec₂.mk (evalSlotsPrim.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp (payloadNumericPrim.comp Primrec.fst))))

#print axioms payloadNumericPrim
#print axioms positiveNumericPrim
end NativeQuery.LegacyPositiveTemplates
