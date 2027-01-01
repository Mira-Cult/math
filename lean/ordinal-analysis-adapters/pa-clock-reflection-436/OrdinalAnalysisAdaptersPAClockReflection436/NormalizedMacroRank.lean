import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroValidity
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
local notation "oneOrd"=>consN (Z:M) Z

def rawChildCountPR (f:RawFamily):PR 2:=
  let z:=f.step
  chooseZero (one first z) (one f.count (one second z)) (one Identity.countPR (one second z))
def rawChildCount (f:RawFamily)(p i:M):M:=at2 (rawChildCountPR f) p i
theorem rawChildCountExact (f:RawFamily)(p i:M):rawChildCount f p i=cond (F (f.stepM p i)) (f.countM (G (f.stepM p i))) (Identity.countM (G (f.stepM p i))):=by
  unfold rawChildCount rawChildCountPR at2
  simp only [chooseE,oneE,fE,gE];rfl
theorem rawChildCountStrict (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):rawChildCount f p i<ₚf.countM p:=by
  rw [rawChildCountExact]
  rcases (L.localRule p i h).2.2.2 with ⟨t,_,_,lt⟩|⟨t,_,_,lt⟩
  · rw [t,condZ];exact lt
  · rw [t,condNZ (show (O:M)≠Z from Equations.nz _)];exact lt

/-- A finite ordinal tail. The two-disjunct intermediate pays one
additional unit above its actual selected raw child. -/
def tailPR (f:RawFamily):PR 1:=
  chooseZero modeP (triplePR (one f.count originalP)) (inc (triplePR (two (rawChildCountPR f) originalP replyP)))
def tailM (f:RawFamily)(s:M):M:=at1 (tailPR f) s
def rankPR (f:RawFamily):PR 1:=rankExpr .zero (tailPR f)
def rankM (f:RawFamily)(s:M):M:=at1 (rankPR f) s
theorem rankExact (f:RawFamily)(s:M):rankM f s=SmallRank.rank Z (tailM f s):=by unfold rankM rankPR rankExpr at1;rw [twoE,Equations.zero];rfl
theorem tailNormal (f:RawFamily)(p r:M):tailM f (normalM p r)=triple (f.countM p):=by
  unfold tailM tailPR at1
  rw [chooseE];change cond (mode (normalM p r)) _ _=_
  rw [(normalFields p r).1,condZ,tripleExact,oneE]
  change triple (f.countM (original (normalM p r)))=_
  rw [(normalFields p r).2.1]
theorem tailPending (f:RawFamily)(p r i:M):tailM f (pendingM p r i)=S (triple (rawChildCount f p i)):=by
  unfold tailM tailPR at1
  rw [chooseE];change cond (mode (pendingM p r i)) _ _=_
  rw [(pendingFields p r i).1,condNZ (show (O:M)≠Z from Equations.nz _),incE,tripleExact,twoE]
  change S (triple (rawChildCount f (original (pendingM p r i)) (reply (pendingM p r i))))=_
  rw [(pendingFields p r i).2.1,(pendingFields p r i).2.2.2]

def outputRankPR (f:RawFamily):PR 1:=
  chooseZero first (one (rankPR f) second)
    (eqIf first (constant 1) (one NormalizedIdentity.rankPR second) (one Preproof.ordP second))
def outputRank (f:RawFamily)(a:M):M:=at1 (outputRankPR f) a
theorem outputRankMacro (f:RawFamily)(p:M):outputRank f (pairN Z p)=rankM f p:=by
  unfold outputRank outputRankPR at1
  rw [chooseE];change cond (F (pairN Z p)) _ _=_
  rw [fstPair,condZ,oneE];change rankM f (G (pairN Z p))=_;rw [sndPair]
theorem outputRankIdentity (f:RawFamily)(p:M):outputRank f (pairN O p)=NormalizedIdentity.rankM p:=by
  unfold outputRank outputRankPR at1
  rw [chooseE];change cond (F (pairN O p)) _ _=_
  rw [fstPair,condNZ (show (O:M)≠Z from Equations.nz _),eqIfE',constE]
  change (if F (pairN O p)=lit 1 then _ else _)=_
  rw [fstPair,ite_eq_left (show (O:M)=lit 1 from rfl),oneE];change NormalizedIdentity.rankM (G (pairN O p))=_;rw [sndPair]
theorem outputRankResource (f:RawFamily)(p:M):outputRank f (pairN (lit 2) p)=Preproof.ordM p:=by
  unfold outputRank outputRankPR at1
  rw [chooseE];change cond (F (pairN (lit 2) p)) _ _=_
  rw [fstPair,condNZ (nonzeroLit 2 (by decide)),eqIfE',constE]
  change (if F (pairN (lit 2) p)=lit 1 then _ else _)=_
  rw [fstPair,ite_eq_right (litNe 2 1 (by decide)),oneE];change Preproof.ordM (G (pairN (lit 2) p))=_;rw [sndPair]

theorem finishRank (f:RawFamily)(L:Law f M)(p i r:M)(h:f.valid p):
    outputRank f (finishM (f.stepM p i) r)=SmallRank.rank Z (triple (rawChildCount f p i)):=by
  rcases (L.localRule p i h).2.2.2 with ⟨t,_,_,lt⟩|⟨t,_,_,lt⟩
  · unfold finishM;rw [ite_eq_left t,outputRankMacro,rankExact,tailNormal,rawChildCountExact,t,condZ]
  · unfold finishM;rw [ite_eq_right (fun e=>Equations.nz _ (t.symm.trans e)),outputRankIdentity,NormalizedIdentity.rankNormal,scaledRankExact,attachCount,rawChildCountExact,t,condNZ (show (O:M)≠Z from Equations.nz _)]

def childTailPR (f:RawFamily):PR 2:=
  let s:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let p:=one originalP s
  let j:=one replyP s
  let t:=one first (two f.rule p i)
  let c:=triplePR (two (rawChildCountPR f) p i)
  chooseZero (one modeP s)
    (eqIf t (constant 8) (inc c) (eqIf t (constant 4) (chooseZero i (constant 2) c) c))
    (triplePR (two (rawChildCountPR f) p j))
def childTail (f:RawFamily)(s i:M):M:=at2 (childTailPR f) s i
theorem childTailNormal (f:RawFamily)(p r i:M):childTail f (normalM p r) i=
    if f.tagM p i=lit 8 then S (triple (rawChildCount f p i)) else
    if f.tagM p i=lit 4∧i=Z then lit 2 else triple (rawChildCount f p i):=by
  unfold childTail childTailPR at2
  rw [chooseE,oneE,Equations.proj];change cond (mode (normalM p r)) _ _=_
  rw [(normalFields p r).1,condZ]
  simp only [eqIfE',oneE,twoE,fE,constE,Equations.proj,chooseE,incE,tripleExact]
  change (if f.tagM (original (normalM p r)) i=lit 8 then S (triple (rawChildCount f (original (normalM p r)) i)) else
    if f.tagM (original (normalM p r)) i=lit 4 then cond i (lit 2) (triple (rawChildCount f (original (normalM p r)) i)) else triple (rawChildCount f (original (normalM p r)) i))=_
  rw [(normalFields p r).2.1]
  by_cases d:f.tagM p i=lit 8 <;> by_cases e:f.tagM p i=lit 4 <;> by_cases z:i=Z <;> simp [d,e,z,condZ,condNZ]
theorem childTailPending (f:RawFamily)(p r i j:M):childTail f (pendingM p r i) j=triple (rawChildCount f p i):=by
  unfold childTail childTailPR at2
  rw [chooseE,oneE,Equations.proj];change cond (mode (pendingM p r i)) _ _=_
  rw [(pendingFields p r i).1,condNZ (show (O:M)≠Z from Equations.nz _),tripleExact,twoE]
  simp only [oneE,Equations.proj]
  change triple (rawChildCount f (original (pendingM p r i)) (reply (pendingM p r i)))=_
  rw [(pendingFields p r i).2.1,(pendingFields p r i).2.2.2]

theorem outputRankExact (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s):
    outputRank f (advance f s i)=SmallRank.rank Z (childTail f s i):=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · rw [advanceNormal,childTailNormal]
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d,ite_eq_left d,outputRankMacro,rankExact,tailPending]
    · rw [ite_eq_right d,ite_eq_right d]
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e,ite_eq_left e,outputRankResource,(ResourceIdentity.resourceLeafFields _).2.2.1,ResourceIdentity.resourceRankExact]
      · rw [ite_eq_right e,ite_eq_right e,finishRank f L p i _ hp]
  · rw [advancePending,childTailPending,finishRank f L p j r hp]

theorem rawTailStrict (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s):childTail f s i<ₚtailM f s:=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · rw [childTailNormal,tailNormal]
    have lt:=rawChildCountStrict f L p i hp
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d];exact tripleRoom lt
    · rw [ite_eq_right d]
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e];have hh:=tripleMono (L.countRoom p hp)
        have e2:triple (lit 2:M)=lit 6:=by
          change triple (S (S Z))=lit 6
          rw [tripleSucc,tripleSucc]
          unfold triple
          rw [addZ,addZ];rfl
        rw [e2] at hh
        exact leTrans (macroLitLe 3 6 (by decide)) hh
      · rw [ite_eq_right e];exact leTrans (leStep _) (tripleRoom lt)
  · rw [childTailPending,tailPending];exact leR _
#print axioms outputRankExact
#print axioms rawTailStrict
end PALogic.Spec.PA.Signed.NormalizedMacro
