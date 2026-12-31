import NativeQueryComputability.LegacyArithmetic
import ArithmeticCodingMathlib.SerializedComparator
import NativeQueryComputability.LegacyTypes
import NativeQueryComputability.LegacyPositive
import NativeQueryComputability.SourceEventPrune

/-! Literal outer failure-handler event serializer. -/
namespace NativeQuery.LegacyCounterEvents
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
open Aperture.Bridge (PR)
open Aperture.Bridge.Counter (respondTyped probeTyped mask)
open Aperture.Tier (Ty)
open Aperture.Tier.Native.Ask (legacy)
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates
open NativeQuery.AddressedTypeCoding
open Aperture.Graded.PrimitiveDescent.Index
open Aperture.ComputabilityBridge.SerializedComparator Aperture.ComputabilityBridge
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

abbrev J := fn (fn G G) G
abbrev Bad := fn J G
abbrev Guard := fn G (fn Bad G)
abbrev Pre := fn Guard G

def probeE (es : Events) : Events :=
  bindE G G (succE 1) (bindE G G (callE 4 2) (bindE G G (callE 5 1) es))

def onceE : Events := bindE J G
  (lamE (fn G G) G (bindE G G zeroE (callE 1 0))) (callE 4 0)
def responseE (es : Events) : Events :=
  bindE G G (probeE es)
    (bindE meth G (lamE G (fn G G) (lamE G G onceE)) (recE G 3 0 1))

theorem probeExact {g : Nat} (h : 1≤g) (p : PR 2) :
    events (legacy h (probeTyped p))=probeE (arithE (mask p) Fin.val) := by
  change probeE (events (legacy h (Aperture.Bridge.Arith.checked (mask p) _ Fin.val _)))=_
  rw [arithExact]

theorem responseExact {g : Nat} (h : 1≤g) (p : PR 2) :
    events (legacy h (respondTyped p))=responseE (arithE (mask p) Fin.val) := by
  change bindE G G (events (legacy h (probeTyped p)))
    (bindE meth G (lamE G (fn G G) (lamE G G onceE)) (recE G 3 0 1))=_
  rw [probeExact]
  rfl

def maskCode (p : Nat) : Nat := eqS p (conS 1) (conS 1) z
theorem maskCodeExact (p : PR 2) : maskCode (serial p)=serial (mask p) := by
  unfold maskCode mask
  have h : conS 1=serial (Aperture.Code.inc (.zero : PR 2)) := by
    exact (constantSerial (n:=2) 1).symm
  rw [h,z2,eqSExact]
attribute [local irreducible] serial eqS conS z
theorem maskCodePrim : Primrec maskCode :=
  eqSPR.comp (Primrec.id.pair ((Primrec.const (conS 1)).pair ((Primrec.const (conS 1)).pair (Primrec.const z))))

def responseNumeric (p : Nat) : Events := responseE (arithNumeric (maskCode p) [0,1])
theorem responseNumericComputable : Computable responseNumeric := by
  have ha : Computable (fun p=>arithNumeric (maskCode p) [0,1]) :=
    arithNumericPrim.to_comp.comp maskCodePrim.to_comp (Computable.const [0,1])
  exact bindC (Computable.const G) (Computable.const G)
    (bindC (Computable.const G) (Computable.const G) (Computable.const (succE 1))
      (bindC (Computable.const G) (Computable.const G) (Computable.const (callE 4 2))
        (bindC (Computable.const G) (Computable.const G) (Computable.const (callE 5 1)) ha)))
    (Computable.const (bindE meth G (lamE G (fn G G) (lamE G G onceE)) (recE G 3 0 1)))

theorem responseNumericExact {g : Nat} (h : 1≤g) (p : PR 2) :
    responseNumeric (serial p)=events (legacy h (respondTyped p)) := by
  rw [responseNumeric,maskCodeExact,←show List.ofFn (Fin.val : Fin 2→Nat)=[0,1] from rfl,arithNumericExact,responseExact]

#print axioms responseNumericComputable
#print axioms responseNumericExact
end NativeQuery.LegacyCounterEvents

/-! The proof consumer is a fixed addressed template. Only the actual
independently computed relation realizer type varies. -/
namespace NativeQuery.LegacyAnalysisEvents
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacyImageTypes NativeQuery.LegacyCounterEvents
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.SourceEventTemplates NativeQuery.LegacyEventCasts
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation)
open Aperture.Tier.Native.Ask (legacy)
open Aperture.Bridge (PR)
open Aperture.Bridge
open Aperture.Graded.PrimitiveDescent.Index
open NativeQuery.AddressedTypeCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
set_option maxRecDepth 2048
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

abbrev T := jt G
abbrev op := fn G G
abbrev track := annotation Track.typ
abbrev unopenTrack := annotation (Positive.ty Track.pack)
def guardTy (a : Ty) := fn G (jt a)
def preTy (a : Ty) := fn (guardTy a) G
def failureTy (t a : Ty) := andTy t (andTy t (fn a G))
def resultTy (t a : Ty) := exTy (exTy (exTy (failureTy t a)))
def sentenceTy (a : Ty) := realTy (fn unopenTrack (resultTy x0 a))
def openedTy (a : Ty) := fn (stTy T) (fn (gdTy T) (fn track (resultTy T a)))

def joinWitness : Events := events (legacy (g:=1) (by decide) (Stable.joinTyped [] Aperture.Bridge.Arith.N))
def guardWitness : Events := events (legacy (g:=1) (by decide) (Stable.guardTyped [] Analysis.T))
def trackWitness : Events :=
  events (legacy (g:=1) (by decide)
    (Track.checked (Γ:=List.replicate 8 Aperture.Bridge.Arith.N++[Aperture.Bridge.Counter.Op]) (q:=8) rfl))

def syncE (a : Ty) : Events :=
  bindE op G (lamE G G (bindE op G (lamE G G
    (bindE (jt a) G (callE 20 11) (callE 0 3))) (callE 3 0))) (callE 4 0)
def takeE (a : Ty) (b : Events) : Events :=
  bindE (fn G (fn a G)) G (lamE G (fn a G) (lamE a G b)) (callE 1 0)
def consumeE (a : Ty) : Events :=
  takeE (exTy (exTy (failureTy T a))) (takeE (exTy (failureTy T a))
    (takeE (failureTy T a) (andOpenE T (andTy T (fn a G)) 0
      (andOpenE T (fn a G) 0 (syncE a)))))
def specializeE (a : Ty) : Events := specE 0 T (openedTy a) (retE (sentenceTy a) 1)
def bodyE (a : Ty) : Events :=
  let q:=resultTy T a
  bindE (openedTy a) G (specializeE a)
    (bindE (stTy T) G (lamE G (fn (jt T) T) joinWitness)
      (bindE (fn (stTy T) (gdTy T)) G guardWitness
        (bindE (gdTy T) G (callE 0 1)
          (bindE (fn (gdTy T) (fn track q)) G (callE 3 2)
            (bindE (fn track q) G (callE 0 1)
              (bindE track G trackWitness (bindE q G (callE 1 0) (consumeE a))))))))

theorem sentenceExact (p : PR 2) : sentenceTy (annotation (Positive.imageTy p))=annotation (Positive.ty (Analysis.sentence p)) := by
  simp only [sentenceTy,realTy,resultTy,failureTy,Analysis.sentence,Aperture.Bridge.WO,Positive.ty,
    Aperture.Bridge.graph,Aperture.Formula.formula,Positive.matchesTy]
  rfl

theorem specializeExact {g : Nat} (one : 1≤g) (p : PR 2) :
    events (legacy one (Analysis.specialize p (Γ:=[Positive.GuardT p,Positive.ty (Analysis.sentence p),Aperture.Bridge.Counter.Op]) (i:=1) rfl)) =
      specializeE (annotation (Positive.imageTy p)) := by
  let Γ := [Positive.GuardT p,Positive.ty (Analysis.sentence p),Aperture.Bridge.Counter.Op]
  let a := Positive.fn (Positive.stT Positive.X0) (Positive.fn (Positive.gdT Positive.X0)
      (Positive.fn (Positive.ty Track.pack) (Positive.ty (Analysis.failure p))))
  let x := Aperture.Syntax.Argument.proper Analysis.T
  let d : Aperture.Pure.Oracle.Check Γ (.ret 1) (Aperture.Syntax.normalize x a) :=
    .spec x trivial (.ret rfl)
  have h : Aperture.Syntax.normalize x a=Analysis.openedT p := by
    change Aperture.Syntax.insert Analysis.T 0 0 a=_
    simp only [a,Aperture.Syntax.insert,Analysis.failsType];rfl
  have same : Analysis.specialize p (Γ:=Γ) (i:=1) rfl=
      cast (congrArg (Aperture.Pure.Oracle.Check Γ (.ret 1)) h) d := by
    unfold Analysis.specialize
    change Eq.mp _ d=_
    rfl
  erw [same,oldTyCast h d one,specExact]
  change specE 0 T (annotation (Aperture.Syntax.normalize x a))
    (retE (annotation (Positive.ty (Analysis.sentence p))) 1)=_
  rw [h,←sentenceExact]
  rfl

theorem bodyExact {g : Nat} (one : 1≤g) (p : PR 2) :
    events (legacy one (Analysis.bodyTyped p))=bodyE (annotation (Positive.imageTy p)) := by
  change bindE (annotation (Analysis.openedT p)) G (events (legacy one (Analysis.specialize p _))) _=_
  rw [specializeExact]
  rfl

#print axioms sentenceExact
#print axioms specializeExact
#print axioms bodyExact
end NativeQuery.LegacyAnalysisEvents

namespace NativeQuery.LegacyAnalysisEvents
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacyImageTypes
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.SourceEventTemplates
open Aperture.Tier (Ty)
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
set_option synthInstance.maxSize 1024
set_option maxRecDepth 2048

variable {X : Type} [Primcodable X]
theorem andTyC {a b : X→Ty} (ha : Computable a) (hb : Computable b) :
    Computable (fun x=>andTy (a x) (b x)) := fnC (fnC ha (fnC hb (Computable.const G))) (Computable.const G)
theorem exTyC {a : X→Ty} (ha : Computable a) : Computable (fun x=>exTy (a x)) := exTyPrim.to_comp.comp ha
theorem failureTyC {t a : X→Ty} (ht : Computable t) (ha : Computable a) :
    Computable (fun x=>failureTy (t x) (a x)) := andTyC ht (andTyC ht (fnC ha (Computable.const G)))
theorem resultTyC {t a : X→Ty} (ht : Computable t) (ha : Computable a) :
    Computable (fun x=>resultTy (t x) (a x)) := exTyC (exTyC (exTyC (failureTyC ht ha)))
theorem sentenceTyC : Computable sentenceTy :=
  NativeQuery.AddressedTypeCoding.allPrim.to_comp.comp (Computable.const 0)
    (fnC (Computable.const (stTy x0)) (fnC (Computable.const (gdTy x0))
      (fnC (Computable.const unopenTrack) (resultTyC (Computable.const x0) Computable.id))))
theorem openedTyC : Computable openedTy :=
  fnC (Computable.const (stTy T)) (fnC (Computable.const (gdTy T))
    (fnC (Computable.const track) (resultTyC (Computable.const T) Computable.id)))
theorem syncEC : Computable syncE :=
  bindC (Computable.const op) (Computable.const G)
    (lamC (Computable.const G) (Computable.const G) (bindC (Computable.const op) (Computable.const G)
      (lamC (Computable.const G) (Computable.const G) (bindC
        (fnC (fnC Computable.id (Computable.const G)) (Computable.const G))
        (Computable.const G) (Computable.const (callE 20 11)) (Computable.const (callE 0 3))))
      (Computable.const (callE 3 0))))
    (Computable.const (callE 4 0))
theorem takeEC {a : X→Ty} {b : X→Events} (ha : Computable a) (hb : Computable b) :
    Computable (fun x=>takeE (a x) (b x)) :=
  bindC (fnC (Computable.const G) (fnC ha (Computable.const G))) (Computable.const G)
    (lamC (Computable.const G) (fnC ha (Computable.const G)) (lamC ha (Computable.const G) hb))
    (Computable.const (callE 1 0))
theorem andOpenEC {a b : X→Ty} {e : X→Events} (ha : Computable a) (hb : Computable b) (he : Computable e) :
    Computable (fun x=>andOpenE (a x) (b x) 0 (e x)) :=
  bindC (fnC ha (fnC hb (Computable.const G))) (Computable.const G)
    (lamC ha (fnC hb (Computable.const G)) (lamC hb (Computable.const G) he))
    (Computable.const (callE 1 0))
theorem consumeEC : Computable consumeE := by
  let h := failureTyC (X:=Ty) (Computable.const T) Computable.id
  let hd := fnC (X:=Ty) Computable.id (Computable.const G)
  exact takeEC (exTyC (exTyC h)) (takeEC (exTyC h) (takeEC h
    (andOpenEC (Computable.const T) (andTyC (Computable.const T) hd)
      (andOpenEC (Computable.const T) hd syncEC))))
theorem specializeEC : Computable specializeE :=
  specC (Computable.const 0) (Computable.const T) openedTyC
    (retC sentenceTyC (Computable.const 1))
theorem bodyEC : Computable bodyE := by
  let q := resultTyC (X:=Ty) (Computable.const T) Computable.id
  exact bindC openedTyC (Computable.const G) specializeEC
    (bindC (Computable.const (stTy T)) (Computable.const G) (Computable.const (lamE G (fn (jt T) T) joinWitness))
      (bindC (Computable.const (fn (stTy T) (gdTy T))) (Computable.const G) (Computable.const guardWitness)
        (bindC (Computable.const (gdTy T)) (Computable.const G) (Computable.const (callE 0 1))
          (bindC (fnC (Computable.const (gdTy T)) (fnC (Computable.const track) q)) (Computable.const G) (Computable.const (callE 3 2))
            (bindC (fnC (Computable.const track) q) (Computable.const G) (Computable.const (callE 0 1))
              (bindC (Computable.const track) (Computable.const G) (Computable.const trackWitness)
                (bindC q (Computable.const G) (Computable.const (callE 1 0)) consumeEC)))))))

def bodyNumeric (p : Nat) : Events := bodyE (imageNumeric p)
theorem bodyNumericComputable : Computable bodyNumeric := bodyEC.comp imageNumericPrim.to_comp
theorem bodyNumericExact {g : Nat} (one : 1≤g) (p : Aperture.Bridge.PR 2) :
    bodyNumeric (Aperture.Graded.PrimitiveDescent.Index.serial p)=
      events (Aperture.Tier.Native.Ask.legacy one (Aperture.Bridge.Analysis.bodyTyped p)) := by
  rw [bodyNumeric,imageNumericExact,bodyExact]

#print axioms bodyNumericComputable
#print axioms bodyNumericExact
end NativeQuery.LegacyAnalysisEvents

/-! Complete outer constructor-stream composition. The proof's own
closed event stream is supplied by the independent source proof walk. -/
namespace NativeQuery.LegacyOracleEvents
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates NativeQuery.LegacyImageTypes
open NativeQuery.LegacyCounterEvents NativeQuery.LegacyAnalysisEvents NativeQuery.LegacyPositiveTemplates
open NativeQuery.LegacyEventCasts NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open NativeQuery.SourceEventTemplates
open Aperture.Bridge (PR)
open Aperture.Tier (Ty)
open Aperture.Tier.F3 (annotation)
open Aperture.Tier.Native.Ask (Check legacy)
open Aperture.Tier.Source.Target
open Aperture.Pure.Oracle (E)
open Aperture.Graded.PrimitiveDescent.Index
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
set_option maxRecDepth 2048
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

def presentE (a : Ty) (es : Events) : Events :=
  bindE G G (succE 4) (bindE G G (callE 8 5) (bindE G G (callE 9 1)
    (bindE a G es (callE 7 0))))
def handlerE (a : Ty) (es : Events) : Events :=
  bindE (fn Bad G) G (callE 2 1)
    (bindE Bad G (lamE J G (bindE op G (lamE G G (presentE a es)) (callE 1 0))) (callE 1 0))

def negativeE (a : Ty) (es : Events) : Events :=
  bindE (sentenceTy a) (preTy a) es (lamE (guardTy a) G (bodyE a))
def liftedE (a : Ty) (es ps : Events) : Events :=
  bindE (preTy a) Pre (negativeE a es)
    (lamE Guard G (bindE (guardTy a) G
      (lamE G (fn (fn a G) G) (lamE (fn a G) G (handlerE a ps))) (callE 2 0)))
def oracleE (a : Ty) (es ps rs : Events) : Events :=
  bindE Pre G (liftedE a es ps)
    (bindE Guard G (lamE G (fn Bad G) (lamE Bad G rs)) (callE 1 0))

theorem oldTyMpr {g : Nat} {Γ : List Aperture.Syntax.Proper} {m : E} {a b : Aperture.Syntax.Proper}
    (h : Aperture.Pure.Oracle.Check Γ m b=Aperture.Pure.Oracle.Check Γ m a) (e : a=b)
    (d : Aperture.Pure.Oracle.Check Γ m a) (one : 1≤g) :
    events (legacy one (h.mpr d))=events (legacy one d) := by cases e;rfl
theorem tyMp {g : Nat} {Γ : List Ty} {m : E} {a b : Ty}
    (h : Check g Γ m a=Check g Γ m b) (e : a=b) (d : Check g Γ m a) :
    events (h.mp d)=events d := by cases e;rfl

theorem weakenExact {r : Nat} {Γ : List Ty} {m : E} {a : Ty} (d : Check r Γ m a) (Δ : List Ty) :
    events (weaken d Δ)=events d := by
  induction d generalizing Δ with
  | ret _=>rfl
  | lam d ih=>simp only [weaken,events,ih]
  | zero=>rfl
  | succ _=>rfl
  | call _ _=>rfl
  | bind d e hd he=>simp only [weaken,events,hd,he]
  | recN _ _ _=>rfl
  | @gen Γ j m a hv d ih=>
    conv_lhs=>rw [weaken]
    simp only [events]
    erw [ctxMpr _ (List.map_append (f:=Aperture.Tier.rename (Aperture.Tier.bump j)) (l₁:=Γ) (l₂:=Δ)).symm]
    rw [ih]
  | spec x hj hv d ih=>simp only [weaken,events,ih]

theorem negativeExact {n : Nat} (i : Input n) :
    events (negativeTyped i)=negativeE (annotation (Aperture.Bridge.Positive.imageTy i.code))
      (events (proofTerm i).typed) := by
  unfold negativeTyped
  simp only [events,negativeE,bindE,lamE]
  rw [bodyExact]
  erw [tyMp _ (agreesTy (Aperture.Bridge.OpenLK.Model.Shared.target i.code))]
  erw [weakenExact,←sentenceExact]
  simp only [Aperture.Bridge.Positive.GuardT,Aperture.Bridge.Positive.PreT,Aperture.Bridge.Positive.RelT,Aperture.Formula.formula,Aperture.Bridge.Positive.matchesTy]
  rfl

-- Separate logical positive compiler proof from outer event composition.
theorem handlerExact {g : Nat} (one : 1≤g) (p : PR 2) (es : Events)
    (h : ∀ Γ (hv : Aperture.Bridge.Arith.NatFlow Γ (Fin.val : Fin 2→Nat)),
      events (legacy one ((Aperture.Bridge.Positive.compile p).checked Γ Fin.val hv))=es) :
    events (legacy one (Aperture.Bridge.Positive.handlerTyped p))=handlerE (annotation (Aperture.Bridge.Positive.imageTy p)) es := by
  unfold Aperture.Bridge.Positive.handlerTyped Aperture.Bridge.Positive.onEdgeTyped Aperture.Bridge.Positive.presentTyped
  simp only [legacy,events]
  -- The represented relation type is an equality transport around the
  -- original positive compiler, not a different term.
  erw [oldTyMpr _ (Aperture.Bridge.Positive.matchesTy _ _ _).symm _ one]
  rw [h]
  simp only [Aperture.Bridge.Positive.RelT,Aperture.Formula.formula,Aperture.Bridge.Positive.matchesTy]
  rfl
  rw [Aperture.Bridge.Positive.matchesTy]

theorem oracleExact {n : Nat} (i : Input n) (es : Events)
    (h : ∀ Γ (hv : Aperture.Bridge.Arith.NatFlow Γ (Fin.val : Fin 2→Nat)),
      events (legacy (one n) ((Aperture.Bridge.Positive.compile i.code).checked Γ Fin.val hv))=es) :
    events (oracle i).typed=oracleE (annotation (Aperture.Bridge.Positive.imageTy i.code))
      (events (proofTerm i).typed) es (responseE (arithE (Aperture.Bridge.Counter.mask i.code) Fin.val)) := by
  unfold oracle liftedTyped
  simp only [events,oracleE,liftedE,bindE,lamE]
  erw [negativeExact,handlerExact (one n) _ es h,responseExact]
  simp only [Aperture.Bridge.Positive.GuardT,Aperture.Bridge.Positive.PreT,Aperture.Bridge.Positive.RelT,Aperture.Formula.formula,Aperture.Bridge.Positive.matchesTy]
  rfl
#print axioms weakenExact
#print axioms negativeExact
#print axioms handlerExact
#print axioms oracleExact
end NativeQuery.LegacyOracleEvents

namespace NativeQuery.LegacyOracleEvents
open NativeQuery.LegacyArithmeticEvents NativeQuery.LegacySlotTemplates NativeQuery.LegacyImageTypes
open NativeQuery.LegacyCounterEvents NativeQuery.LegacyAnalysisEvents NativeQuery.LegacyPositiveTemplates
open NativeQuery.SourceCheckEvents NativeQuery.SourceEventTemplates
open Aperture.Tier (Ty)
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
set_option maxRecDepth 2048
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
local instance : Inhabited Ty := ⟨Ty.ground⟩

variable {X : Type} [Primcodable X]
theorem guardC {a : X→Ty} (ha : Computable a) : Computable (fun x=>guardTy (a x)) :=
  fnC (Computable.const G) (fnC (fnC ha (Computable.const G)) (Computable.const G))
theorem preC {a : X→Ty} (ha : Computable a) : Computable (fun x=>preTy (a x)) :=
  fnC (guardC ha) (Computable.const G)
theorem presentC {a : X→Ty} {es : X→Events} (ha : Computable a) (he : Computable es) :
    Computable (fun x=>presentE (a x) (es x)) :=
  bindC (Computable.const G) (Computable.const G) (Computable.const (succE 4))
    (bindC (Computable.const G) (Computable.const G) (Computable.const (callE 8 5))
      (bindC (Computable.const G) (Computable.const G) (Computable.const (callE 9 1))
        (bindC ha (Computable.const G) he (Computable.const (callE 7 0)))))
theorem handlerC {a : X→Ty} {es : X→Events} (ha : Computable a) (he : Computable es) :
    Computable (fun x=>handlerE (a x) (es x)) :=
  bindC (Computable.const (fn Bad G)) (Computable.const G) (Computable.const (callE 2 1))
    (bindC (Computable.const Bad) (Computable.const G)
      (lamC (Computable.const J) (Computable.const G)
        (bindC (Computable.const op) (Computable.const G) (lamC (Computable.const G) (Computable.const G) (presentC ha he))
          (Computable.const (callE 1 0)))) (Computable.const (callE 1 0)))
theorem negativeC {a : X→Ty} {es : X→Events} (ha : Computable a) (he : Computable es) :
    Computable (fun x=>negativeE (a x) (es x)) :=
  bindC (sentenceTyC.comp ha) (preC ha) he
    (lamC (guardC ha) (Computable.const G) (bodyEC.comp ha))
theorem liftedC {a : X→Ty} {es ps : X→Events} (ha : Computable a) (he : Computable es) (hp : Computable ps) :
    Computable (fun x=>liftedE (a x) (es x) (ps x)) :=
  bindC (preC ha) (Computable.const Pre) (negativeC ha he)
    (lamC (Computable.const Guard) (Computable.const G)
      (bindC (guardC ha) (Computable.const G)
        (lamC (Computable.const G) (fnC (fnC ha (Computable.const G)) (Computable.const G))
          (lamC (fnC ha (Computable.const G)) (Computable.const G) (handlerC ha hp)))
        (Computable.const (callE 2 0))))
theorem oracleC {a : X→Ty} {es ps rs : X→Events} (ha : Computable a) (he : Computable es) (hp : Computable ps) (hr : Computable rs) :
    Computable (fun x=>oracleE (a x) (es x) (ps x) (rs x)) :=
  bindC (Computable.const Pre) (Computable.const G) (liftedC ha he hp)
    (bindC (Computable.const Guard) (Computable.const G)
      (lamC (Computable.const G) (Computable.const (fn Bad G)) (lamC (Computable.const Bad) (Computable.const G) hr))
      (Computable.const (callE 1 0)))

def oracleNumeric (p : Nat) (es : Events) : Events :=
  oracleE (imageNumeric p) es (positiveNumeric p [0,1]) (responseNumeric p)
theorem oracleNumericComputable : Computable₂ oracleNumeric :=
  Computable₂.mk (oracleC (imageNumericPrim.to_comp.comp Computable.fst) Computable.snd
    (positiveNumericPrim.to_comp.comp Computable.fst (Computable.const [0,1]))
    (responseNumericComputable.comp Computable.fst))

theorem positiveNumericExact {g n : Nat} (one : 1≤g) (p : Aperture.Bridge.PR n)
    (Γ : List Aperture.Syntax.Proper) (v : Fin n→Nat) (hv : Aperture.Bridge.Arith.NatFlow Γ v) :
    positiveNumeric (Aperture.Graded.PrimitiveDescent.Index.serial p) (List.ofFn v)=
      events (Aperture.Tier.Native.Ask.legacy one ((Aperture.Bridge.Positive.compile p).checked Γ v hv)) := by
  let u : Nat→Nat := fun i=>(List.ofFn v).getD i 0
  have e : (fun (i : Fin n)=>u i)=v := by funext i;simp [u,List.getD,i.isLt]
  have hu : Aperture.Bridge.Arith.NatFlow Γ (fun (i : Fin n)=>u i) := e.symm ▸ hv
  have h := positiveExact one p Γ u hu
  rw [positiveNumeric,payloadNumeric,Aperture.ComputabilityBridge.FoldOps.fold_serial]
  change evalT u (positive (payloadOps.direct p))=_
  rw [←h]
  have he {w : Fin n→Nat} (eq : w=v) (hw : Aperture.Bridge.Arith.NatFlow Γ w) :
    events (Aperture.Tier.Native.Ask.legacy one ((Aperture.Bridge.Positive.compile p).checked Γ w hw))=
      events (Aperture.Tier.Native.Ask.legacy one ((Aperture.Bridge.Positive.compile p).checked Γ v hv)) := by subst w;rfl
  exact he e hu

theorem oracleNumericExact {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    oracleNumeric (Aperture.Graded.PrimitiveDescent.Index.serial i.code)
      (events (Aperture.Tier.Source.Target.proofTerm i).typed)=
        events (Aperture.Tier.Source.Target.oracle i).typed := by
  rw [oracleNumeric,imageNumericExact,responseNumericExact (Aperture.Tier.Source.Target.one n)]
  have h (Γ : List Aperture.Syntax.Proper) (hv : Aperture.Bridge.Arith.NatFlow Γ (Fin.val : Fin 2→Nat)) :
      events (Aperture.Tier.Native.Ask.legacy (Aperture.Tier.Source.Target.one n)
        ((Aperture.Bridge.Positive.compile i.code).checked Γ Fin.val hv))=
        positiveNumeric (Aperture.Graded.PrimitiveDescent.Index.serial i.code) [0,1] := by
    symm
    rw [←show List.ofFn (Fin.val : Fin 2→Nat)=[0,1] from rfl]
    exact positiveNumericExact _ _ Γ Fin.val hv
  rw [oracleExact i _ h,responseExact]

/-- Compose the actual outer source compiler with grade pruning and original
historical native assembly. This recursive machine consumes the closed
source proof event stream, before the comparator-dependent outer wrappers. -/
theorem fromClosedEventsMachine :
    ∃ c : Nat.Partrec.Code, ∀ {n : Nat} (i : Aperture.Tier.Source.Target.Input n),
      Nat.Partrec.Code.eval c (Encodable.encode
        (Aperture.Graded.PrimitiveDescent.Index.serial i.code,n-2,
          events (Aperture.Tier.Source.Target.proofTerm i).typed)) =
        Part.some (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode
          (NativeQuery.NativeChronologicalOracle.proofReader i).term) := by
  obtain ⟨c,hc⟩ := NativeQuery.SourceEventPrune.fromUnprunedEventsMachine
  let P := Nat×Nat×Events
  have h : Computable (fun p : P=>Encodable.encode (p.1,p.2.1,oracleNumeric p.1 p.2.2)) :=
    Computable.encode.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (oracleNumericComputable.comp Computable.fst (Computable.snd.comp Computable.snd))))
  have h' : Partrec (fun p : P=>Nat.Partrec.Code.eval c
    (Encodable.encode (p.1,p.2.1,oracleNumeric p.1 p.2.2))) :=
      Nat.Partrec.Code.eval_part.comp (Computable.const c) h
  obtain ⟨d,hd⟩ := Nat.Partrec.Code.exists_code.mp h'
  refine ⟨d,fun i=>?_⟩
  rw [hd]
  change ((Encodable.decode (α:=P) (Encodable.encode
    (Aperture.Graded.PrimitiveDescent.Index.serial i.code,_,
      events (Aperture.Tier.Source.Target.proofTerm i).typed)):Option P):Part P).bind _=_
  rw [Encodable.encodek,Part.coe_some,Part.bind_some]
  change (Nat.Partrec.Code.eval c (Encodable.encode
    (Aperture.Graded.PrimitiveDescent.Index.serial i.code,_,
      oracleNumeric (Aperture.Graded.PrimitiveDescent.Index.serial i.code)
      (events (Aperture.Tier.Source.Target.proofTerm i).typed)))).map Encodable.encode=_
  rw [oracleNumericExact,←show NativeQuery.SourceEventPrune.sourceEvents i=events (Aperture.Tier.Source.Target.oracle i).typed from rfl,hc,Part.map_some]
  rfl

#print axioms positiveNumericExact
#print axioms oracleNumericExact
#print axioms oracleNumericComputable
#print axioms fromClosedEventsMachine
end NativeQuery.LegacyOracleEvents
