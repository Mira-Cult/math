import PASigmaReceiptModel436.TermFormulaModel
import PRALogic.ModelAutomation.ReceiptGuardLocal
import PRALogic.ModelAutomation.WordIndex
import PRALogic.ModelAutomation.PackedRows
import PAAnalysis.SigmaReceipt.SigmaReceiptBuildBase

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.Code Aperture.Bridge
open Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
-- Separate unambiguous notation for the model meaning of a unary program.
local notation "⟦" f "," n "⟧" => at1 f n
@[simp] theorem runFM (p:E) (n:M) : ⟦F p,n⟧=Aperture.PRA.Packed.F ⟦p,n⟧ := by unfold F at1;rw [oneE];rfl
@[simp] theorem runTM (p:E) (n:M) : ⟦T p,n⟧=Aperture.PRA.Packed.G ⟦p,n⟧ := by unfold T at1;rw [oneE];rfl
@[simp] theorem runCM (k:Nat) (n:M) : ⟦C k,n⟧=lit k := constE _ _
@[simp] theorem runIM (n:M) : ⟦I,n⟧=n := Equations.proj _ _
@[simp] theorem runPM (a b:E) (n:M) : ⟦P a b,n⟧=pairN ⟦a,n⟧ ⟦b,n⟧ := pairE _ _ _
@[simp] theorem runIncM (a:E) (n:M) : ⟦incE a,n⟧=S ⟦a,n⟧ := Aperture.PRA.incE _ _
@[simp] theorem runValueM (a e:E) (n:M) : ⟦value a e,n⟧=at2 termEvalPR ⟦a,n⟧ ⟦e,n⟧ := twoE _ _ _ _
@[simp] theorem runUpM (a:E) (i n:M) : ⟦up a,pairN i n⟧=⟦a,n⟧ := by unfold up at1;rw [oneE];change at1 a (Aperture.PRA.Packed.G (pairN i n))=at1 a n;rw [sndPair]
@[simp] theorem runGetM (i e:E) (n:M) : ⟦get i e,n⟧=at2 wordGetDPR ⟦i,n⟧ ⟦e,n⟧ := twoE _ _ _ _
@[simp] theorem runLenM (e:E) (n:M) : ⟦len e,n⟧=at1 wordLengthPR ⟦e,n⟧ := by unfold len at1;rw [oneE];rfl
@[simp] theorem runAddM (a b:E) (n:M) : ⟦addE a b,n⟧=⟦a,n⟧ ⊕ₚ ⟦b,n⟧ := Aperture.PRA.addE _ _ _

def nodeM (k m f e p:M) := pairN k (pairN m (pairN f (pairN e p)))
@[simp] theorem nodeTag (k m f e p:M) : ⟦tag I,nodeM k m f e p⟧=k := by simp [tag,nodeM,fstPair,sndPair]
@[simp] theorem nodeMode (k m f e p:M) : ⟦mode I,nodeM k m f e p⟧=m := by simp [mode,nodeM,fstPair,sndPair]
@[simp] theorem nodeForm (k m f e p:M) : ⟦form I,nodeM k m f e p⟧=f := by simp [form,nodeM,fstPair,sndPair]
@[simp] theorem nodeEnv (k m f e p:M) : ⟦env I,nodeM k m f e p⟧=e := by simp [env,nodeM,fstPair,sndPair]
@[simp] theorem nodePayload (k m f e p:M) : ⟦payload I,nodeM k m f e p⟧=p := by simp [payload,nodeM,fstPair,sndPair]

def acceptedM (r:M) : Prop := at1 checkPR r=O

omit [Aperture.PRA.Model M] in
theorem holdsEither (gs:List G) (P:M→Prop) (owner:E) (n:M) : holdsM P owner n (either gs) ↔ ∃g∈gs,holdsM P owner n g := by
  induction gs with
  | nil => simp [either,holdsM]
  | cons g gs ih =>
    rw [either,holdsM,ih]
    constructor
    · rintro (h|⟨a,ha,h⟩)
      · exact ⟨g,List.mem_cons_self,h⟩
      · exact ⟨a,List.mem_cons_of_mem _ ha,h⟩
    · rintro ⟨a,ha,h⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · exact .inl h
      · exact .inr ⟨a,ha,h⟩

theorem admitM (r:M) (hm: ⟦mode I,r⟧<ₚ lit 2)
    (h: ∃ g∈[atomic 0 false false,atomic 1 true false,atomic 2 false true,atomic 3 true true,binary 4 false,binary 5 true,existential,universal],
       holdsM acceptedM I r g) : acceptedM r := by
  apply (acceptsLocalModel guard r).mpr
  change holdsM acceptedM I r guard
  unfold guard
  refine ⟨?_,?_⟩
  · simpa only [holdsM,runCM] using hm
  · exact (holdsEither _ _ _ _).mpr h

/-- Fixed external canonical formula code; environment and receipt are arbitrary model objects. -/
theorem verifyFixed (f:Form) (e r:M) :
    at3 verifyPR (lit (encodeFormula f)) e r=O ↔ ⟦mode I,r⟧=O ∧ ⟦form I,r⟧=lit (formCode f) ∧ ⟦env I,r⟧=e ∧ acceptedM r := by
  classical
  have good : at1 formValidPR (lit (encodeFormula f):M)=O := by
    have h := evalStandard (M:=M) formValidPR (fun _=>encodeFormula f)
    have eq : (fun _:Fin 1=>(lit (encodeFormula f):M))=push (lit (encodeFormula f)) Fin.elim0 := by
      funext i;exact Fin.cases rfl (fun j=>j.elim0) i
    rw [eq] at h
    change at1 formValidPR (lit (encodeFormula f))=lit (unary formValidPR (encodeFormula f)) at h
    rw [(formValidExact (encodeFormula f)).mpr ⟨f,rfl⟩] at h
    exact h
  unfold verifyPR at3
  simp only [eqIfE',oneE,constE,Equations.proj,Equations.zero]
  change (if at1 formValidPR (lit (encodeFormula f))=O then if ⟦mode I,r⟧=O then if ⟦form I,r⟧=Aperture.PRA.Packed.G (lit (encodeFormula f)) then if ⟦env I,r⟧=e then at1 checkPR r else Z else Z else Z else Z)=O ↔ _
  simp only [encodeFormula,PALogic.Spec.PA.NumericSyntax.Model.literalPair,sndPair] at good ⊢
  by_cases a:⟦mode I,r⟧=O <;> by_cases b:⟦form I,r⟧=lit (formCode f) <;> by_cases c:⟦env I,r⟧=e <;> simp [good,a,b,c,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]
#print axioms admitM
#print axioms verifyFixed
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard SigmaWitness
open PALogic.Spec.PA.NumericSyntax.Model (literalPair fixedTermValue termValueM)
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

def HasM (b:Body) (e m:M) : Prop := ∃ r:M, acceptedM r ∧ ⟦mode I,r⟧=m ∧ ⟦form I,r⟧=lit (formCode b.form) ∧ ⟦env I,r⟧=e

@[simp] theorem runHeightM (a:E) (n:M) : ⟦one termHeightPR a,n⟧=at1 termHeightPR ⟦a,n⟧ := oneE _ _ _
theorem heightLiteral (t:Term) : at1 termHeightPR (lit (termCode t):M)=lit (termHeight t) := by
  have h := evalStandard (M:=M) termHeightPR (fun _=>termCode t)
  have eq:(fun _:Fin 1=>(lit (termCode t):M))=push (lit (termCode t)) Fin.elim0 := by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [eq] at h
  change at1 termHeightPR (lit (termCode t))=lit (unary termHeightPR (termCode t)) at h
  rwa [termHeightExact] at h

theorem heightPositive (t:Term) : (Z:M)<ₚ at1 termHeightPR (lit (termCode t)) := by
  rw [heightLiteral]
  have h:0<termHeight t := by cases t <;> simp [termHeight]
  cases e:termHeight t with
  | zero => simp [e] at h
  | succ k => change S Z ≤ₚ S (lit k);exact leSucc (leZ _)

def atomTruth (l n:Bool) (a b:M) : Prop :=
  if l then if n then b<ₚ S a else a<ₚ b else if n then a<ₚ b∨b<ₚ a else a=b

theorem modeSmall (m:M) (hm:m=Z∨m=O) : m<ₚ lit 2 := by
  rcases hm with e|e
  · rw [e];exact leStep _
  · rw [e];exact leR _

theorem buildAtomM (l n:Bool) (t u:Term) (e m:M) (hm:m=Z∨m=O)
    (h:m=O→atomTruth l n (at2 termEvalPR (lit (termCode t)) e) (at2 termEvalPR (lit (termCode u)) e)) : HasM (atomBody l n t u) e m := by
  let b := atomBody l n t u
  let k := atomTag l n
  let r := nodeM (lit k) m (lit (formCode b.form)) e (pairN (lit (termCode t)) (lit (termCode u)))
  refine ⟨r,?_,nodeMode ..,nodeForm ..,nodeEnv ..⟩
  apply admitM r (by rw [nodeMode];exact modeSmall m hm)
  refine ⟨atomic k l n,?_,?_⟩
  · cases l <;> cases n <;> simp [k,atomTag]
  · have ht := heightPositive (M:=M) t
    have hu := heightPositive (M:=M) u
    cases l <;> cases n <;>
      simp only [atomic,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,atom,neg,runPM,runIncM,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true,r,nodeTag,nodePayload,runFM,runTM,
        fstPair,sndPair,nodeMode,nodeForm,nodeEnv,k,b,atomTag,atomBody,Body.form,formCode,literalPair,atomTruth] at *
    all_goals
      refine ⟨ht,hu,?_⟩
      rcases hm with z|o
      · exact .inl z
      · exact .inr (h o)
#print axioms buildAtomM
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard Aperture.PRA.Packed.WordIndex Aperture.PRA.Packed.Rows
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

/-- Finite external variable name update, with arbitrary model values and
arbitrary model-valued environment. Codes beyond the original word are
filled with zeroes. -/
def setM : Nat→M→M→M
  | 0,v,e => consN v (tail e)
  | k+1,v,e => consN (head e) (setM k v (tail e))

theorem getNilM (i:M) : at2 wordGetDPR i Z=Z := by rw [wordGetE];exact slotNil i

theorem getHeadM (e:M) : at2 wordGetDPR Z e=head e := by rw [wordGetE,runZ]

theorem getTailM (i e:M) : at2 wordGetDPR (S i) e=at2 wordGetDPR i (tail e) := by
  rcases splitWord e with rfl|⟨a,w,rfl⟩
  · rw [getNilM,tail,predZ,sndZ,getNilM]
  · rw [getSucc,tailCons]

theorem setMExact (x:Nat) (v e i:M) : at2 wordGetDPR i (setM x v e)=open Classical in if i=lit x then v else at2 wordGetDPR i e := by
  classical
  induction x generalizing e i with
  | zero =>
    rcases casesZS i with rfl|⟨j,rfl⟩
    · rw [setM,getZero,lit,ite_eq_left rfl]
    · rw [setM,getSucc,getTailM,lit,ite_eq_right (Equations.nz j)]
  | succ k ih =>
    rcases casesZS i with rfl|⟨j,rfl⟩
    · rw [setM,getZero,getHeadM,lit,ite_eq_right (Ne.symm (Equations.nz (lit k)))]
    · rw [setM,getSucc,getTailM,ih,show (lit (k+1):M)=S (lit k) from rfl]
      by_cases h:j=lit k
      · rw [ite_eq_left h,ite_eq_left (congrArg S h)]
      · rw [ite_eq_right h,ite_eq_right (fun q=>h (Equations.inj _ _ q))]

/-- An actual environment guard is satisfied by the finite-name update in
an arbitrary model; proof uses even the nonstandard indices in its scan. -/
theorem envCheckModelIntro (P:M→Prop) (owner x v e f:E) (n:M) (k:Nat)
    (hx:⟦x,n⟧=lit k) (hf:⟦f,n⟧=setM k ⟦v,n⟧ ⟦e,n⟧) :
    holdsM P owner n (envCheck x v e f) := by
  classical
  unfold envCheck
  rw [holdsM]
  intro i _
  change ⟦get (F I) (up f),pairN i n⟧=⟦eqIf (F I) (up x) (up v) (get (F I) (up e)),pairN i n⟧
  simp only [runGetM,runFM,runIM,fstPair,runUpM,hf,setMExact]
  unfold at1
  rw [eqIfE']
  change (if i=lit k then at1 v n else at2 wordGetDPR i (at1 e n)) = _
  simp only [show eval (F I) (push (pairN i n) Fin.elim0)=i from by change at1 (F I) (pairN i n)=i;simp [fstPair],
    show eval (up x) (push (pairN i n) Fin.elim0)=lit k from (runUpM x i n).trans hx,
    show eval (up v) (push (pairN i n) Fin.elim0)=at1 v n from runUpM v i n,
    show eval (get (F I) (up e)) (push (pairN i n) Fin.elim0)=at2 wordGetDPR i (at1 e n) from by change at1 (get (F I) (up e)) (pairN i n)=_;simp [fstPair]]
#print axioms setMExact
#print axioms envCheckModelIntro
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.PRA.Packed.Course.ParamRow
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard SigmaWitness
open PALogic.Spec.PA.NumericSyntax.Model (literalPair)
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

theorem payloadStrictM (k m f e p:M) (hk:k≠Z) : p<ₚ nodeM k m f e p := by
  unfold nodeM
  exact leTrans (leSucc (leTrans (sndSmall e p) (leTrans (sndSmall f _) (sndSmall m _)))) (rightStrict k _ hk)

@[simp] theorem fieldMode (a:E) (r:M) : ⟦mode a,r⟧=⟦mode I,⟦a,r⟧⟧ := by simp [mode]
@[simp] theorem fieldForm (a:E) (r:M) : ⟦form a,r⟧=⟦form I,⟦a,r⟧⟧ := by simp [form]
@[simp] theorem fieldEnv (a:E) (r:M) : ⟦env a,r⟧=⟦env I,⟦a,r⟧⟧ := by simp [env]

def binaryBody (disj:Bool) (p q:Body) : Body := if disj then .or p q else .and p q

theorem buildBinaryM (disj:Bool) (p q:Body) (e m pMode qMode:M)
    (hm:m=Z∨m=O) (hp:HasM p e pMode) (hq:HasM q e qMode)
    (h:m=O→if disj then pMode=O∨qMode=O else pMode=O∧qMode=O) : HasM (binaryBody disj p q) e m := by
  obtain ⟨a,aa,am,af,ae⟩:=hp
  obtain ⟨b,ba,bm,bf,be⟩:=hq
  let k:Nat := if disj then 5 else 4
  let c:=binaryBody disj p q
  let r:=nodeM (lit k) m (lit (formCode c.form)) e (pairN a b)
  have knz : (lit k:M)≠Z := by intro z;have :=litInjective k 0 z;cases disj <;> contradiction
  have pl : pairN a b<ₚ r:=payloadStrictM _ _ _ _ _ knz
  have al : a<ₚ r := leTrans (leSucc (fstSmall a b)) pl
  have bl : b<ₚ r := leTrans (leSucc (sndSmall a b)) pl
  refine ⟨r,?_,nodeMode ..,nodeForm ..,nodeEnv ..⟩
  apply admitM r (by rw [nodeMode];exact modeSmall m hm)
  refine ⟨binary k disj,?_,?_⟩
  · cases disj <;> simp [k]
  · cases disj <;>
      simp only [binary,both,holdsM,unlessSyntax,runCM,runIM,runPM,runFM,runTM,truth,orE,andE,implies,neg,
        r,nodeTag,nodeMode,nodeForm,nodeEnv,nodePayload,fstPair,sndPair,mode,form,env,payload,tag,nodeM,af,bf,am,bm,ae,be,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,c,binaryBody,Body.form,Form.and,Form.or,formCode,literalPair,true_and,and_true] at *
    all_goals
      try simp only [af,bf,am,bm,ae,be,true_and,and_true]
      refine ⟨⟨al,aa⟩,⟨bl,ba⟩,?_⟩
      rcases hm with z|o
      · exact .inl z
      · exact .inr (h o)

theorem buildExM (p:Body) (x:Nat) (e m v:M) (hm:m=Z∨m=O)
    (h0:HasM p (setM x v e) m) : HasM (.ex x p) e m := by
  obtain ⟨a,aa,am,af,ae⟩:=h0
  let payloadM := pairN (lit x) (pairN v a)
  let r:=nodeM (lit 6) m (lit (formCode (Form.ex x p.form))) e payloadM
  have pl : payloadM<ₚ r := payloadStrictM _ _ _ _ _ (fun z=>by have h := litInjective 6 0 z;contradiction)
  have al : a<ₚ r := leTrans (leSucc (leTrans (sndSmall v a) (sndSmall (lit x) (pairN v a)))) pl
  refine ⟨r,?_,nodeMode ..,nodeForm ..,nodeEnv ..⟩
  apply admitM r (by rw [nodeMode];exact modeSmall m hm)
  refine ⟨existential,by simp,?_⟩
  simp only [existential,both,holdsM,unlessSyntax,runCM,runIM,runFM,runTM,runPM,r,nodeTag,nodeMode,nodeForm,nodeEnv,nodePayload,
    payloadM,fstPair,sndPair,mode,form,env,payload,tag,nodeM,af,am,existsE,forallE,neg,Form.ex,formCode,literalPair,true_and,and_true]
  have af' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G a))=lit (formCode p.form) := by simpa only [form,runFM,runTM,runIM] using af
  have am' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G a)=m := by simpa only [mode,runFM,runTM,runIM] using am
  try simp only [af',am',true_and,and_true]
  refine ⟨⟨by simpa only [r,payloadM,Form.ex,formCode,literalPair,nodeM] using al,aa⟩,?_⟩
  rcases hm with z|o
  · exact .inl z
  · right
    refine ⟨o,?_⟩
    apply envCheckModelIntro _ _ _ _ _ _ _ x
    · simp [r,payloadM,fstPair,sndPair]
    · simpa [env,runFM,runTM,runIM,fstPair,sndPair] using ae
#print axioms buildBinaryM
#print axioms buildExM
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

theorem tailLe (w:M) : tail w≤ₚ w := by
  rcases splitWord w with rfl|⟨a,b,rfl⟩
  · rw [tail,predZ,sndZ];exact leR _
  · rw [tailCons];exact leTrans (leStep _) (consGrows _ _)

theorem headLe (w:M) : head w≤ₚ w := by
  rcases splitWord w with rfl|⟨a,b,rfl⟩
  · rw [head,predZ,fstZ];exact leR _
  · rw [headCons];exact leTrans (leStep _) (consHeadGrows _ _)

theorem dropLe (i w:M) : drop i w≤ₚ w := by
  apply (Model.induction (fun j=>drop j w≤ₚ w) (by unfold drop run LEq subM;pra_matrix)) _ _ i
  · rw [dropZ];exact leR _
  · intro j ih;rw [dropS];exact leTrans (tailLe _) ih

theorem getLe (i w:M) : at2 wordGetDPR i w≤ₚ w := by
  rw [wordGetE]
  exact leTrans (headLe _) (dropLe _ _)

/-- Actual PR graph for the finite-name environment update; variable name is
fixed, values and environment are arbitrary model elements. -/
def setPR : Nat→PR 2
  | 0 => inc (Aperture.Code.pair (.proj 0) (tl (.proj 1)))
  | k+1 => inc (Aperture.Code.pair (hd (.proj 1)) (two (setPR k) (.proj 0) (tl (.proj 1))))

theorem setPRExact (x:Nat) (v e:M) : at2 (setPR x) v e=setM x v e := by
  induction x generalizing e with
  | zero => unfold at2 setPR;rw [Aperture.PRA.incE,pairE,Equations.proj,tailE,Equations.proj];rfl
  | succ k ih=>unfold at2 setPR;rw [Aperture.PRA.incE,pairE,headE,twoE,tailE,Equations.proj,Equations.proj];change S (pairN (head e) (at2 (setPR k) v (tail e)))=_;rw [ih];rfl
#print axioms getLe
#print axioms setPRExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard SigmaWitness
open PALogic.Spec.PA.NumericSyntax.Model (literalPair)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

theorem literalVarAbsent (t:Term) (x:Nat) (h:x∉t.vars) : at2 varPR (lit (termCode t):M) (lit x)=Z := by
  have p := evalStandard (M:=M) varPR (Aperture.Bridge.cons (termCode t) (Aperture.Bridge.cons x Fin.elim0))
  have vv : (fun i:Fin 2=>(lit (Aperture.Bridge.cons (termCode t) (Aperture.Bridge.cons x Fin.elim0) i):M))=push (lit (termCode t)) (push (lit x) Fin.elim0) := by funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [vv] at p
  change at2 varPR (lit (termCode t):M) (lit x)=lit (test varPR (termCode t) x) at p
  rwa [(varAbsent t x).mpr h] at p

/-- Each child checks the exact requested body and exact updated model
numeral environment. This is a fixed, total PR test. -/
def childReqPR (p:Body) (x:Nat) : PR 3 :=
  let i:=PR.proj (0:Fin 3)
  let r:=PR.proj (1:Fin 3)
  let e:=PR.proj (2:Fin 3)
  eqIf (one (mode I) r) (constant 1)
    (eqIf (one (form I) r) (constant (formCode p.form))
      (eqIf (one (env I) r) (two (setPR x) i e) (one checkPR r) .zero) .zero) .zero

theorem childReqExact (p:Body) (x:Nat) (i r e:M) : at3 (childReqPR p x) i r e=O ↔
    acceptedM r ∧ ⟦mode I,r⟧=O ∧ ⟦form I,r⟧=lit (formCode p.form) ∧ ⟦env I,r⟧=setM x i e := by
  classical
  unfold childReqPR at3
  simp only [eqIfE',oneE,twoE,constE,Equations.proj,Equations.zero]
  change (if ⟦mode I,r⟧=O then if ⟦form I,r⟧=lit (formCode p.form) then if ⟦env I,r⟧=at2 (setPR x) i e then at1 checkPR r else Z else Z else Z)=O ↔ _
  simp only [setPRExact,mode,form,env,runFM,runTM,runIM]
  by_cases a:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G r)=O <;> by_cases b:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r))=lit (formCode p.form) <;> by_cases c:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G r)))=setM x i e <;> simp [runIM,a,b,c,acceptedM,show (Z:M)≠O from Ne.symm (Equations.nz Z)]

theorem buildAllM (p:Body) (x:Nat) (bound:Term) (fresh:x∉bound.vars) (e rows m:M)
    (hm:m=Z∨m=O) (hp:HasM p e Z)
    (hw:m=O→at1 wordLengthPR rows=at2 termEvalPR (lit (termCode bound)) e ∧
      ∀ i,i<ₚ at1 wordLengthPR rows→at3 (childReqPR p x) i (at2 wordGetDPR i rows) e=O) :
    HasM (.bAll x bound p fresh) e m := by
  obtain ⟨a,aa,am,af,ae⟩:=hp
  let payloadM:=pairN (lit x) (pairN (lit (termCode bound)) (pairN a rows))
  let r:=nodeM (lit 7) m (lit (formCode (Form.bAll x bound p.form))) e payloadM
  have pl : payloadM<ₚ r:=payloadStrictM _ _ _ _ _ (fun z=>by have h:=litInjective 7 0 z;contradiction)
  have rl : rows<ₚ r:=leTrans (leSucc (leTrans (sndSmall a rows) (leTrans (sndSmall (lit (termCode bound)) _) (sndSmall (lit x) _)))) pl
  have al : a<ₚ r:=leTrans (leSucc (leTrans (fstSmall a rows) (leTrans (sndSmall (lit (termCode bound)) _) (sndSmall (lit x) _)))) pl
  refine ⟨r,?_,nodeMode ..,nodeForm ..,nodeEnv ..⟩
  apply admitM r (by rw [nodeMode];exact modeSmall m hm)
  refine ⟨universal,by simp,?_⟩
  have af' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G a))=lit (formCode p.form) := by simpa only [form,runFM,runTM,runIM] using af
  simp only [universal,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,boundedE,forallE,implies,atom,runPM,runFM,runTM,runLenM,
    r,nodeTag,nodeMode,nodeForm,nodeEnv,nodePayload,payloadM,fstPair,sndPair,mode,form,env,tag,payload,nodeM,af',Form.bAll,formCode,termCode,literalPair,true_and,and_true]
  -- The fixed binder and term codes are standard, but every child index is arbitrary.
  refine ⟨heightPositive (M:=M) bound,?_,?_,?_⟩
  · simp only [at1,twoE,oneE,Equations.proj,fE,gE,fstPair,sndPair]
    change at2 varPR (at1 (F (T (T (T (T (T I)))))) _) (at1 (F (T (T (T (T I))))) _)=_
    have vh : at2 varPR (lit (termCode bound):M) (lit x)=lit 0 := literalVarAbsent (M:=M) bound x fresh
    simpa only [runFM,runTM,runIM,fstPair,sndPair] using vh
  · exact ⟨by simpa only [r,payloadM,Form.bAll,formCode,termCode,literalPair,nodeM] using al,aa⟩
  · rcases hm with z|o
    · exact .inl z
    · right
      obtain ⟨wl,wr⟩:=hw o
      refine ⟨wl,?_⟩
      intro i hi
      let c:=at2 wordGetDPR i rows
      have ic : i<ₚ at1 wordLengthPR rows := wl.symm ▸ hi
      obtain ⟨ca,cm,cf,ce⟩ := (childReqExact p x i c e).mp (wr i ic)
      have cl : c<ₚ r:=leTrans (leSucc (getLe i rows)) rl
      refine ⟨?_,?_,?_,?_⟩
      · exact ⟨by simpa [r,payloadM,c,show one I second=up I from rfl,runUpM,runGetM,fstPair,sndPair,Form.bAll,formCode,termCode,literalPair,nodeM] using cl,by simpa [r,payloadM,c,runUpM,runGetM,fstPair,sndPair] using ca⟩
      · have cm' : Aperture.PRA.Packed.F (Aperture.PRA.Packed.G c)=lit 1 := by change _=O;simpa only [mode,runFM,runTM,runIM] using cm
        simpa [r,payloadM,c,runUpM,runGetM,fstPair,sndPair,mode,runFM,runTM,runIM] using cm'
      · simpa [r,payloadM,c,runUpM,runGetM,fstPair,sndPair,form,runFM,runTM,runIM,af'] using cf
      · apply envCheckModelIntro _ _ _ _ _ _ _ x
        · simp [r,payloadM,fstPair,sndPair]
        · simpa [r,payloadM,c,runUpM,runGetM,fstPair,sndPair,env,runFM,runTM,runIM] using ce
#print axioms childReqExact
#print axioms buildAllM
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
