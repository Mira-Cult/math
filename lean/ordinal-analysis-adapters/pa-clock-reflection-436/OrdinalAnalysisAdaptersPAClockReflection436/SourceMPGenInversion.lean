import OrdinalAnalysisAdaptersPAClockReflection436.SourceRowInversion
import OrdinalAnalysisAdaptersPAModel436.PALeafProofConstructorModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] checkedPR formHeightPR formValidPR

private theorem eqGuard {k:Nat}(a b:PR k)(v:Fin k→M)(h:eval (eqBit a b) v≠Z):eval a v=eval b v := by
  rw [eqBit,eqIfE'] at h
  by_cases e:eval a v=eval b v
  · exact e
  · rw [ite_eq_right e,Equations.zero] at h;exact False.elim (h rfl)

/-- Literal source fields and canonical child wrapper. The latter uses
the original checker row's actual stored height. -/
def sourceFieldPR (i:Nat):PR 1:=two wordGetDPR (constant i) (one second second)
def sourceField (i:Nat)(d:M):M:=at1 (sourceFieldPR i) d
def sourceChildPR (i:Nat):PR 1:=pair (one first (one rows (sourceFieldPR i))) (sourceFieldPR i)
def sourceChild (i:Nat)(d:M):M:=at1 (sourceChildPR i) d
theorem sourceFieldOn (i tag:Nat)(d:M)(xs:List M)(h:G d=parentCode tag xs):
    sourceField i d=(xs[i]?).getD Z := by
  unfold sourceField sourceFieldPR at1
  simp only [twoE,constE,oneE,gE]
  change at2 wordGetDPR (lit i) (G (G d))=_
  rw [h,parentCode,sndPair,wordGet]
theorem sourceChildOn (i tag:Nat)(d:M)(xs:List M)(h:G d=parentCode tag xs):
    sourceChild i d=pairN (F (at1 rows ((xs[i]?).getD Z))) ((xs[i]?).getD Z) := by
  unfold sourceChild sourceChildPR at1
  simp only [pairE,oneE,fE]
  change pairN (F (at1 rows (sourceField i d))) (sourceField i d)=_
  rw [sourceFieldOn i tag d xs h];rfl
/-- Arbitrary accepted source tag 1 has its actual accepted
generalization child at strictly smaller original proof height. -/
theorem acceptedGenMachine (d f:M)(h:VProof d f)(tag:F (G d)=lit 1):
    let x:=sourceField 0 d
    let q:=sourceField 1 d
    let c:=sourceChild 2 d
    VForm q∧G f=allN x (G q)∧VProof c q∧F d=S (F c)∧G c<ₚG d := by
  dsimp only
  obtain ⟨hd,hr,hf⟩:=proofRead h
  let w:=G (G d)
  have dw:pairN (lit 1) w=G d:=by rw [←tag];exact decodePair _
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 1) w)
  let v:=vec (pairN (lit 1) w) s
  have er:eval (rule 1) v=pairN (F d) (G f):=by
    dsimp [v,s];rw [←rawRowRuleModel 1 (by decide),dw,hr]
  have ok:eval (rule 1) v≠Z:=by
    intro z
    have e':=congrArg F (er.symm.trans z);rw [fstPair,fstZ] at e';exact hd e'
  let C:=lookupPrev (.proj 1) (.proj 0) (fld 2)
  let b:=raw (fld 1:PR 2)
  change eval (checked 3 [formOK (fld 1),ht C,eqBit (raw C) b] (inc (ht C)) (all (fld 0) b)) v≠Z at ok
  obtain ⟨len,gs,row⟩:=checkedRawRead 1 3 w s _ _ _ ok
  obtain ⟨x,q,c,eq⟩:=wordLengthThree w len
  have ve:v=rowVec 1 [x,q,c]:=by dsimp [v,s,rowVec,parentCode];rw [eq]
  have qv:VForm q:=by
    have g:=gs (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) v≠Z at g
    rw [ve,formOKModel,rowFld] at g
    exact canonicalFormNonzero q g
  have ce:eval C v=at1 rows c:=by rw [ve];exact priorFieldModel 1 2 [x,q,c] (by simp)
  have cg:F (at1 rows c)≠Z:=by
    have g:=gs (ht C) (by simp)
    change eval (ht C) v≠Z at g;rw [htModel,ce] at g;exact g
  have cb:G (at1 rows c)=G q:=by
    have g:=gs (eqBit (raw C) b) (by simp)
    have z:=eqGuard _ _ v g
    rw [rawModel,ce] at z
    unfold b at z
    rw [rawModel,ve,rowFld] at z
    exact z
  let child:=pairN (F (at1 rows c)) c
  have ca:VProof child q:=acceptRow c (F (at1 rows c)) q cg (by rw [←cb,decodePair]) qv
  have E:at1 rows (G d)=pairN (S (F (at1 rows c))) (allN x (G q)):=by
    rw [←dw,eq]
    exact genRow x q c _ qv cg (by rw [←cb,decodePair])
  rw [hr] at E
  have hh:=congrArg F E
  have ff:=congrArg G E
  rw [fstPair,fstPair] at hh
  rw [sndPair,sndPair] at ff
  have par:G d=parentCode 1 [x,q,c]:=by rw [←dw,eq];rfl
  have sx:sourceField 0 d=x:=sourceFieldOn 0 1 _ _ par
  have sq:sourceField 1 d=q:=sourceFieldOn 1 1 _ _ par
  have sc:sourceChild 2 d=child:=sourceChildOn 2 1 _ _ par
  rw [sx,sq,sc]
  refine ⟨qv,ff,ca,?_,?_⟩
  · change F d=S (F (pairN (F (at1 rows c)) c));rw [fstPair];exact hh
  · change G (pairN (F (at1 rows c)) c)<ₚG d
    rw [sndPair,←dw,eq]
    exact leTrans (wordMemberLt c [x,q,c] (by simp)) (sndSmall _ _)

/-- Arbitrary accepted MP source row exposes both actual accepted
children, their canonical formulas, exact maximum child height, and
strict raw-code decrease. -/
theorem acceptedMPMachine (d f:M)(h:VProof d f)(tag:F (G d)=Z):
    let p:=sourceField 0 d
    let q:=sourceField 1 d
    let c:=sourceChild 2 d
    let e:=sourceChild 3 d
    VForm p∧VForm q∧G f=G q∧
      VProof c (at2 (mkImp (.proj 0) (.proj 1)) p q)∧VProof e p∧
      F d=S (mmax (F c) (F e))∧G c<ₚG d∧G e<ₚG d := by
  dsimp only
  obtain ⟨hd,hr,hf⟩:=proofRead h
  let w:=G (G d)
  have dw:pairN (lit 0) w=G d:=by change pairN Z w=_;rw [←tag];exact decodePair _
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 0) w)
  let v:=vec (pairN (lit 0) w) s
  have er:eval (rule 0) v=pairN (F d) (G f):=by
    dsimp [v,s];rw [←rawRowRuleModel 0 (by decide),dw,hr]
  have ok:eval (rule 0) v≠Z:=by
    intro z
    have e':=congrArg F (er.symm.trans z);rw [fstPair,fstZ] at e';exact hd e'
  let C:=lookupPrev (.proj 1) (.proj 0) (fld 2)
  let D:=lookupPrev (.proj 1) (.proj 0) (fld 3)
  let a:=raw (fld 0:PR 2)
  let b:=raw (fld 1:PR 2)
  change eval (checked 4 [formOK (fld 0),formOK (fld 1),ht C,ht D,eqBit (raw C) (imp a b),eqBit (raw D) a]
    (inc (maxPR (ht C) (ht D))) b) v≠Z at ok
  obtain ⟨len,gs,row⟩:=checkedRawRead 0 4 w s _ _ _ ok
  obtain ⟨p,q,c,e,eq⟩:=wordLengthFour w len
  have ve:v=rowVec 0 [p,q,c,e]:=by dsimp [v,s,rowVec,parentCode];rw [eq]
  have pv:VForm p:=by
    have g:=gs (formOK (fld 0)) (by simp)
    change eval (formOK (fld 0)) v≠Z at g
    rw [ve,formOKModel,rowFld] at g
    exact canonicalFormNonzero p g
  have qv:VForm q:=by
    have g:=gs (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) v≠Z at g
    rw [ve,formOKModel,rowFld] at g
    exact canonicalFormNonzero q g
  have ce:eval C v=at1 rows c:=by rw [ve];exact priorFieldModel 0 2 [p,q,c,e] (by simp)
  have de:eval D v=at1 rows e:=by rw [ve];exact priorFieldModel 0 3 [p,q,c,e] (by simp)
  have cg:F (at1 rows c)≠Z:=by
    have g:=gs (ht C) (by simp)
    change eval (ht C) v≠Z at g;rw [htModel,ce] at g;exact g
  have dg:F (at1 rows e)≠Z:=by
    have g:=gs (ht D) (by simp)
    change eval (ht D) v≠Z at g;rw [htModel,de] at g;exact g
  have cb:G (at1 rows c)=impN (G p) (G q):=by
    have g:=gs (eqBit (raw C) (imp a b)) (by simp)
    have z:=eqGuard _ _ v g
    rw [rawModel,ce,imp,binModel] at z
    unfold a b at z
    rw [rawModel,rawModel,ve,rowFld,rowFld] at z
    exact z
  have db:G (at1 rows e)=G p:=by
    have g:=gs (eqBit (raw D) a) (by simp)
    have z:=eqGuard _ _ v g
    rw [rawModel,de] at z
    unfold a at z
    rw [rawModel,ve,rowFld] at z
    exact z
  let c':=pairN (F (at1 rows c)) c
  let e':=pairN (F (at1 rows e)) e
  let pq:=at2 (mkImp (.proj 0) (.proj 1)) p q
  let u:=vec p q
  have vu0:eval (PR.proj 0) u=p:=by rw [Equations.proj];rfl
  have vu1:eval (PR.proj 1) u=q:=by rw [Equations.proj];rfl
  have pqv:VForm pq:=validImp (.proj 0) (.proj 1) u (vu0.symm ▸ pv) (vu1.symm ▸ qv)
  have pqraw:G pq=impN (G p) (G q):=by
    change G (eval (mkImp (.proj 0) (.proj 1)) u)=_
    rw [rawImp,vu0,vu1]
  have ca:VProof c' pq:=acceptRow c _ pq cg (by rw [pqraw,←cb,decodePair]) pqv
  have da:VProof e' p:=acceptRow e _ p dg (by rw [←db,decodePair]) pv
  have E:at1 rows (G d)=pairN (S (mmax (F (at1 rows c)) (F (at1 rows e)))) (G q):=by
    rw [←dw,eq]
    exact mpRow p q c e _ _ pv qv cg dg (by change at1 rows c=pairN (F (at1 rows c)) (impN (G p) (G q));rw [←cb,decodePair]) (by rw [←db,decodePair])
  rw [hr] at E
  have hh:=congrArg F E
  have ff:=congrArg G E
  rw [fstPair,fstPair] at hh
  rw [sndPair,sndPair] at ff
  have par:G d=parentCode 0 [p,q,c,e]:=by rw [←dw,eq];rfl
  have sp:sourceField 0 d=p:=sourceFieldOn 0 0 _ _ par
  have sq:sourceField 1 d=q:=sourceFieldOn 1 0 _ _ par
  have sc:sourceChild 2 d=c':=sourceChildOn 2 0 _ _ par
  have se:sourceChild 3 d=e':=sourceChildOn 3 0 _ _ par
  rw [sp,sq,sc,se]
  refine ⟨pv,qv,ff,ca,da,?_,?_,?_⟩
  · change F d=S (mmax (F (pairN (F (at1 rows c)) c)) (F (pairN (F (at1 rows e)) e)))
    rw [fstPair,fstPair];exact hh
  · change G (pairN (F (at1 rows c)) c)<ₚG d
    rw [sndPair,←dw,eq]
    exact leTrans (wordMemberLt c [p,q,c,e] (by simp)) (sndSmall _ _)
  · change G (pairN (F (at1 rows e)) e)<ₚG d
    rw [sndPair,←dw,eq]
    exact leTrans (wordMemberLt e [p,q,c,e] (by simp)) (sndSmall _ _)
theorem acceptedGenRead (d f:M)(h:VProof d f)(tag:F (G d)=lit 1):
    ∃ x q c:M,VForm q∧G f=allN x (G q)∧VProof c q∧F d=S (F c)∧G c<ₚG d :=
  ⟨sourceField 0 d,sourceField 1 d,sourceChild 2 d,acceptedGenMachine d f h tag⟩
theorem acceptedMPRead (d f:M)(h:VProof d f)(tag:F (G d)=Z):
    ∃ p q c e:M,VForm p∧VForm q∧G f=G q∧
      VProof c (at2 (mkImp (.proj 0) (.proj 1)) p q)∧VProof e p∧
      F d=S (mmax (F c) (F e))∧G c<ₚG d∧G e<ₚG d :=
  ⟨sourceField 0 d,sourceField 1 d,sourceChild 2 d,sourceChild 3 d,acceptedMPMachine d f h tag⟩
#print axioms acceptedGenMachine
#print axioms acceptedMPMachine
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
