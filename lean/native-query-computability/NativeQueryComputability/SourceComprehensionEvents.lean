import NativeQueryComputability.SourceExchangeCompiler
import NativeQueryComputability.SourceExchangePlanGood
import NativeQueryComputability.SourceExchangeEnvironment
/-! Event templates for the original impredicative comprehension
compiler. Its genuine guard is the Exchange plan already verified;
no satisfaction oracle or replacement proof system is introduced. -/
namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment NativeQuery.SourceExchangeEvents
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents NativeQuery.SourceNumberEvents
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceStabilityEvents NativeQuery.SourceStableMachine
open NativeQuery.SourceQuantifierEvents
open NativeQuery.FrameAddressMachine (History Represents)
open Aperture.Graded.PrimitiveDescent.Walk (form)
local infixr:67 " +: " => Frame.push

def pairRouteE (A B : Ty) (p q : Events) : Events :=
  lamE (biArg A B) G (bindE (fn A B) G (lamE A B p)
    (bindE (fn B A) G (lamE B A q) (bindE (fn (fn B A) G) G (callE 2 1) (callE 0 1))))
theorem pairRouteExact {c : Ctx} {e a b : Fm} (p : Change c e a b) (Δ : Frame c) (f : Nat)
    (hf : Δ.types[f]?=some (ty e)) :
    events (pairTyped (Δ:=Δ) (f:=f) p hf).typing=
      pairRouteE (ty a) (ty b)
        (emitRoute p.1 (ty a+:handlers a b+:Δ) (f+2) 0 hf rfl)
        (emitRoute p.2 (ty b+:fn (ty a) (ty b)+:handlers a b+:Δ) (f+3) 0 hf rfl) := rfl

def positiveGuardE (t : SortTy) (n : Nat) (h : History) : Events :=
  let j:=t.level; let p:=compilePlan (twoEnv t) n
  let A:=p.1.2.1; let B:=p.1.2.2
  let X:=allT j (fn (eqT j 1 0) (biT A B))
  let Y:=fn (eqT j 1 0) (biT A B)
  let h':=(0,0)::(2,j)::(2,j)::h
  genE j (methods j 0 X)
    (lamE (stT j 0) (fn (gdT j 0) X) (lamE (gdT j 0) X
      (genE j (methods j 0 Y) (lamE (stT j 0) (fn (gdT j 0) Y) (lamE (gdT j 0) Y
        (lamE (eqT j 1 0) (biT A B)
          (pairRouteE A B (emitCode ((0,0)::(0,0)::h',2,0) p.1.1)
            (emitCode ((0,0)::(0,0)::(0,0)::h',3,0) p.2.1))))))))

theorem positiveGuardExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (allow : c.allows (.set t)=true)
    (ha : a.wf (c.push (.set t))=true) :
    positiveGuardE t (form a) h=events ((Exchange.guard c t a allow ha).typed Δ).typing := by
  let env:=twoEnv t
  let p:=changeP env a
  let ca:=act (interpret env.1) a
  let cb:=act (interpret env.2) a
  let q:=Exchange.change (twoExact c t allow) a ha
  have M:=changeMatches (twoExact c t allow) env rfl rfl a ha
  let D:=eqT t.level 1 0 +: (Δ.enter t allow).enter t (again t allow)
  have RH := NativeQuery.FrameAddressMachine.push
    (NativeQuery.FrameAddressMachine.enter (NativeQuery.FrameAddressMachine.enter R t allow) t (again t allow)) (eqT t.level 1 0)
  have hf : D.types[0]?=some (ty (equation t 1 0)) := by rw [equationTy];rfl
  have M1:=M.1.events (ty ca+:handlers ca cb+:D) _
    (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push RH (handlers ca cb)) (ty ca)) 2 0 hf rfl
  have M2:=M.2.events (ty cb+:fn (ty ca) (ty cb)+:handlers ca cb+:D) _
    (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push RH
      (handlers ca cb)) (fn (ty ca) (ty cb))) (ty cb)) 3 0 hf rfl
  unfold positiveGuardE
  rw [compilePlanExact]
  change _=events ((Exchange.guard c t a allow ha).typed Δ).typing
  simp only [quotes,quoteTypes]
  rw [emitCodeExact _ (changeGood env a).1,emitCodeExact _ (changeGood env a).2,M.1.source,M.1.target,M1,M2]
  -- Remove the original type and fixed-grade transports.
  unfold Exchange.guard
  erw [eventsTameMprOf _ _ (Comprehension.atSetGuard t a)]
  simp only [Tame.Check.gen,Tame.Check.lam,events,genE,lamE]
  congr 6
  -- The Pair term is checked at the same grade under two entries.
  have pe := pairRouteExact q D 0 hf
  simp only [emitRoute] at pe
  rw [←pe]
  congr 3
  apply eventsTameGradeHEq
  · rw [gradePush,gradePush]
  · rfl
  · rfl
  · rfl
  · exact HEq.trans (cast_heq _ _).symm (cast_heq _ _).symm
  exact congrArg (fun A=>Tame.Check (grade c) Δ.types ((Exchange.guard c t a allow ha).term Δ) A) (Comprehension.atSetGuard t a)

def universalE (s : Nat) (A : Ty) (p : Events) : Events :=
  if s=0 then lamE G A p else
    let j:=s-1
    genE j (methods j 0 A) (lamE (stT j 0) (fn (gdT j 0) A) (lamE (gdT j 0) A p))

theorem introExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (allow : c.allows t=true) (ha : a.wf (c.push t)=true) :
    universalE t.level (sty (ty a)) (stableCode (if t.level=0 then (1,0)::h else (2,t.level-1)::h) (form a))=
      events (Comprehension.introTyped allow (stable numeric _ a ha) Δ).typing := by
  cases t with
  | nat=>
    simp only [SortTy.level,universalE,ite_true,Comprehension.introTyped,lamE]
    rw [stableCodeFrame (NativeQuery.FrameAddressMachine.pushNum R allow) a ha]
    unfold emitStable
    congr 1
    apply eventsTameGradeHEq <;> first | rfl | rw [gradePush] | exact (cast_heq _ _).symm
  | set t=>
    simp only [SortTy.level,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,universalE,Comprehension.introTyped,genE,lamE]
    rw [stableCodeFrame (NativeQuery.FrameAddressMachine.enter R t allow) a ha]
    unfold emitStable
    congr 4
    apply eventsTameGradeHEq <;> first | rfl | rw [gradePush] | exact (cast_heq _ _).symm

def twinE (A : Ty) : Events :=
  bindE (fn A A) (biT A A) (lamE A A (retE A 0)) (pairE (fn A A) (fn A A) 0 0)
theorem attestsExact (a : Fm) (t : SortTy) (Γ : List Ty) (r : Nat) :
    events (Comprehension.attestsTyped a t Γ (r:=r)).typing=
      universalE t.level (biT (ty a) (ty a)) (twinE (ty a)) := by cases t <;> rfl

def carryE (A : Ty) (s f i : Nat) : Events :=
  lamE A A (bindE (sty A) A (callE (s+1) (i+1))
    (bindE (jt A) A (lamE (fn A G) G (bindE (fn G G) G (lamE G G (callE 1 3)) (callE (f+4) 0))) (callE 1 0)))
def zeroGuardE (A : Ty) : Events :=
  let B:=biT A A
  let C:=fn G (fn G (fn (jt G) B))
  let D:=fn G (sty A)
  let p:=lamE D C (lamE G (fn G (fn (jt G) B))
    (lamE G (fn (jt G) B) (lamE (jt G) B
      (lamE (biArg A A) G (bindE (fn A A) G (carryE A 4 1 2)
        (bindE (fn A A) G (carryE A 5 2 4) (bindE (fn (fn A A) G) G (callE 2 1) (callE 0 1))))))))
  bindE (fn D C) C p (callE 0 1)
theorem zeroGuardExact (A : Ty) (Γ : List Ty) (r : Nat) :
    events (Comprehension.Zero.typed A Γ (r:=r)).typing=zeroGuardE A := rfl

def deliverE (j : Nat) (operand raw st gd cert : Ty) (s d b : Events) : Events :=
  let H:=Comprehension.handler st gd cert
  bindE st G s (bindE gd G d (bindE cert G b
    (bindE H G (specE j operand H (retE (.all j raw) 3))
      (bindE (fn gd (fn cert G)) G (callE 0 3)
        (bindE (fn cert G) G (callE 0 3) (callE 0 3))))))

theorem deliverExact {s d b : Aperture.Pure.Oracle.E} {Γ : List Ty} {r j : Nat}
    (x : Ty) (hj : j≤r) {a st gd cert : Ty}
    (eq : Aperture.Tier.inst j 0 x a=Comprehension.handler st gd cert)
    (clean : Plain a)
    (hs : Tame.Check r ((Ty.all j a)::Γ) s st)
    (hd : Tame.Check r (st::(Ty.all j a)::Γ) d gd)
    (hb : Tame.Check r (gd::st::(Ty.all j a)::Γ) b cert) :
    events (Comprehension.deliverTyped x hj eq clean hs hd hb).typing=
      deliverE j x a st gd cert (events hs.typing) (events hd.typing) (events hb.typing) := by
  simp only [Comprehension.deliverTyped,Tame.Check.bind,events,deliverE,bindE]
  erw [eventsTameMpOf _ _ eq]
  simp only [Tame.Check.spec,Tame.Check.ret,events,specE,retE,Tame.Check.call,callE]
  rw [eq]

def compMethodE (t : SortTy) (a : Fm) (h : History) : Events :=
  match t with
  | .nat=>zeroGuardE (ty a)
  | .set u=>positiveGuardE u (form a) ((0,0)::h)
def compIntroE (t : SortTy) (a : Fm) (h : History) : Events :=
  universalE t.level (sty (ty a))
    (stableCode (if t.level=0 then (1,0)::h else (2,t.level-1)::h) (form a))
def compLeafE (t : SortTy) (a : Fm) (h : History) (k : Nat) : Events :=
  let C:=Comprehension.consumer t a
  let h':=(0,0)::h
  bindE (fn C G) G (lamE C G
    (deliverE t.level (ty a) (Comprehension.body t a) (Comprehension.stableAt t a)
      (Comprehension.guardAt t a) (Comprehension.evidenceAt t a)
      (compIntroE t a h') (compMethodE t a h')
      (universalE t.level (biT (ty a) (ty a)) (twinE (ty a))))) (callE (k+1) 0)

def methodChoice (c : Ctx) (a : Fm) (t : SortTy) :
    c.allows (.set t)=true→a.wf (c.push t)=true→Comprehension.Method c t a :=
  match t with
  | .nat=>fun _ _=>Comprehension.fromStability c a
  | .set u=>fun h' h''=>Comprehension.fromGuard (Exchange.guard c u a (inner h') h'')

theorem methodExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (allow : c.allows (.set t)=true) (ha : a.wf (c.push t)=true) :
    compMethodE t a h=events ((methodChoice c a t allow ha).typed Δ).typing := by
  cases t with
  | nat=>exact (zeroGuardExact _ _ _).symm
  | set t=>exact positiveGuardExact (NativeQuery.FrameAddressMachine.push R (Comprehension.stableAt (.set t) a)) t a (inner allow) ha

theorem compLeafExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (hw : (c.allows (.set t) && a.wf (c.push t))=true)
    (l : Ls Δ []) (k : Rs Δ [compFormula t a]) :
    compLeafE t a h k.top=emitProof (Comprehension.create c (Exchange.guard c) t a hw) Δ l k := by
  obtain ⟨allow,ha⟩:=Bool.and_eq_true_iff.mp hw
  have RH:=NativeQuery.FrameAddressMachine.push R (Comprehension.consumer t a)
  have hi := introExact RH t a (inner allow) ha
  have hm := methodExact RH t a allow ha
  unfold compLeafE compIntroE
  dsimp only
  erw [hi,hm,←attestsExact a t ((Comprehension.guardAt t a)::(Comprehension.stableAt t a)::(Comprehension.consumer t a)::Δ.types) (grade c)]
  unfold emitProof Comprehension.create Comprehension.issue
  simp only [Tame.Check.bind,Tame.Check.lam,events,bindE,lamE]
  erw [deliverExact]
  cases t <;> rfl

#print axioms compLeafExact
#print axioms positiveGuardExact
#print axioms introExact
#print axioms zeroGuardExact
end NativeQuery.SourceExchangePlanCode
