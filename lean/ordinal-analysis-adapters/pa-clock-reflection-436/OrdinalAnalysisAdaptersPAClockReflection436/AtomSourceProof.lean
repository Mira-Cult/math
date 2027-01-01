import OrdinalAnalysisAdaptersPAClockReflection436.AtomProofInputs
import OrdinalAnalysisAdaptersPAClockReflection436.ProfileTermProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate directLawInstance positionalTermProof termCourseProof

theorem atomNativeValid (l neg:Bool)(u w:PR k)(v:Fin k→M)(hu:VTerm (eval u v))(hw:VTerm (eval w v)):
    VForm (eval (atomNativeTemplate l neg u w) v):=by
  cases l <;> cases neg <;> simp only [atomNativeTemplate,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
  · exact validEq _ _ _ hu hw
  · exact validNeg _ _ (validEq _ _ _ hu hw)
  · exact validLt _ _ _ hu hw
  · exact validNeg _ _ (validLt _ _ _ hu hw)

theorem heightFormulaValid (o t:PR k)(v:Fin k→M):VForm (eval (heightFormula o t) v):=
  graphTemplateValid _ _ _ _ _ (fun _=>numeralAtValid _ _) (validSucc _ _ (validZero _))

def atomProfileRows (prof:TermContextProfile)(maskData:PR k)(terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge:Nat)(o e n a b:PR k):List (PR k×PR k):=
  let g:=prof.context o e n maskData
  let u:=canonT a
  let w:=canonT b
  let p:=atomNativeTemplate l neg u w
  let h:=mkAnd g p
  let F:=graphValueCode (atomCtorPR l neg) o (args2 a b)
  let A:=heightFormula o a
  let B:=heightFormula o b
  let U:=termGraph o a e u
  let W:=termGraph o b e w
  let C:=atomTruthCode l neg o u w
  [(F,weakenCode h F (ctor.compile k o (args2 a b))),
   (A,weakenCode h A (heightProof height o a)),(B,weakenCode h B (heightProof height o b)),
   (U,impChainProof h g U (andLeftProof g p) (profileTermProof terms prof o e n maskData a)),
   (W,impChainProof h g W (andLeftProof g p) (profileTermProof terms prof o e n maskData b)),
   (C,impChainProof h p C (andRightProof g p) (atomBridgeProof l neg bridge o u w))]

theorem atomProfileRowsFormulas (prof:TermContextProfile)(maskData:PR k)(terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge:Nat)(o e n a b:PR k):
    (atomProfileRows prof maskData terms l neg ctor height bridge o e n a b).map Prod.fst=
      atomAnte l neg o a b e (canonT a) (canonT b) (PR.comp (atomCtorPR l neg) (args2 a b)) :=rfl

def atomProfileProof (prof:TermContextProfile)(maskData:PR k)(terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge lawCert:Nat)(o e n a b:PR k):PR k:=
  let f:=PR.comp (atomCtorPR l neg) (args2 a b)
  let g:=prof.context o e n maskData
  let u:=canonT a
  let w:=canonT b
  let p:=atomNativeTemplate l neg u w
  let h:=mkAnd g p
  let rows:=atomProfileRows prof maskData terms l neg ctor height bridge o e n a b
  let P:=graphConjCode (rows.map Prod.fst)
  let R:=rawWitnessCode true o f e
  let law:=directLawInstance (atomDirectBody l neg) lawCert o
    (args6 (numeralAt a) (numeralAt b) e u w (numeralAt f))
  curryProof g p R (ctxLaw1 h P R (ctxConjProof h rows) law)

theorem atomProfileProofValid (prof:TermContextProfile)(maskData:PR k)
    (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge lawCert:Nat)(o e n a b:PR k)(v:Fin k→M)
    (hd:terms.Valid)(hb:terms.Bounded (eval o v))
    (hc:ctor.Valid)(hcb:ctor.Bounded (eval o v))(hh:height.Valid)(hhb:height.Bounded (eval o v))
    (hbridge:test checkedPR bridge (encodeFormula (atomGraphBridgeLaw l neg))=1)
    (hbridgeB:lit (formCode (atomGraphBridgeLaw l neg))<ₚeval o v)
    (hlaw:test checkedPR lawCert (encodeFormula (positionalLaw (atomDirectBody l neg)))=1)
    (hlawB:lit (formCode (positionalLaw (atomDirectBody l neg)))<ₚeval o v)
    (he:LowTerm o e v)(hn:eval n v≤ₚeval o v)
    (ha:at1 termHeightPR (eval a v)≠Z)(haN:eval a v<ₚeval n v)
    (hb':at1 termHeightPR (eval b v)≠Z)(hbN:eval b v<ₚeval n v)
    (sa:SupportOk prof.maskPR (eval n v) (eval a v) (prof.liveData (eval maskData v)))
    (sb:SupportOk prof.maskPR (eval n v) (eval b v) (prof.liveData (eval maskData v))):
    VProof (eval (atomProfileProof prof maskData terms l neg ctor height bridge lawCert o e n a b) v)
      (eval (mkImp (prof.context o e n maskData) (mkImp (atomNativeTemplate l neg (canonT a) (canonT b))
        (rawWitnessCode true o (PR.comp (atomCtorPR l neg) (args2 a b)) e))) v):=by
  let f:=PR.comp (atomCtorPR l neg) (args2 a b)
  let g:=prof.context o e n maskData
  let u:=canonT a
  let w:=canonT b
  let p:=atomNativeTemplate l neg u w
  let h:=mkAnd g p
  let rows:=atomProfileRows prof maskData terms l neg ctor height bridge o e n a b
  let P:=graphConjCode (rows.map Prod.fst)
  let R:=rawWitnessCode true o f e
  let xs:=args6 (numeralAt a) (numeralAt b) e u w (numeralAt f)
  let law:=directLawInstance (atomDirectBody l neg) lawCert o xs
  have hu:=lowCanonTerm o a v ha (leTrans (leTrans (leStep _) haN) hn)
  have hw:=lowCanonTerm o b v hb' (leTrans (leTrans (leStep _) hbN) hn)
  have hg:=profileContextValid prof o e n maskData v he.1
  have hp:=atomNativeValid l neg u w v hu.1 hw.1
  have hH:=andCodeValid g p v hg hp
  have hr:=rawWitnessCodeValid true o f e v he.1
  have hrows:∀ x∈rows,VForm (eval x.1 v) ∧ VProof (eval x.2 v) (eval (mkImp h x.1) v):=by
    intro x hx
    unfold rows atomProfileRows at hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|hnil
    · have hf:=graphNumeralValid (atomCtorPR l neg) o (args2 a b) f v
      exact ⟨hf,weakenValid _ _ _ v hH hf (ctor.compileValid hc k o (args2 a b) v hcb)⟩
    · have hf:=heightFormulaValid o a v
      exact ⟨hf,weakenValid _ _ _ v hH hf (heightProofValid height o a v hh hhb ha)⟩
    · have hf:=heightFormulaValid o b v
      exact ⟨hf,weakenValid _ _ _ v hH hf (heightProofValid height o b v hh hhb hb')⟩
    · have hf:=termGraphValid o a e u v he.1 hu.1
      exact ⟨hf,impChainValid _ _ _ _ _ v hH hg hf (andLeftValid g p v hg hp)
        (profileTermProofValid terms prof o e n maskData a v hd hb he hn ha haN sa)⟩
    · have hf:=termGraphValid o b e w v he.1 hw.1
      exact ⟨hf,impChainValid _ _ _ _ _ v hH hg hf (andLeftValid g p v hg hp)
        (profileTermProofValid terms prof o e n maskData b v hd hb he hn hb' hbN sb)⟩
    · have hf:VForm (eval (atomTruthCode l neg o u w) v):=by
        apply templateValid
        intro j;refine Fin.cases hu.1 (fun _=>hw.1) j
      exact ⟨hf,impChainValid _ _ _ _ _ v hH hp hf (andRightValid g p v hg hp)
        (atomBridgeProofValid l neg bridge o u w v hbridge hbridgeB hu hw)⟩
    · cases hnil
  have hP:=graphConjCodeValid (rows.map Prod.fst) v (fun q hq=>by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
    exact (hrows x hx).1)
  have hC:=ctxConjValid h rows v hH hrows
  have hx:∀i,LowTerm o (xs i) v:=by
    intro i
    refine Fin.cases (lowNumeral _ _ _) (fun j=>Fin.cases (lowNumeral _ _ _) (fun j=>Fin.cases he
      (fun j=>Fin.cases hu (fun j=>Fin.cases hw (fun _=>lowNumeral _ _ _) j) j) j) j) i
  have hL:=directLawInstanceValid (atomDirectBody l neg) lawCert o xs v hlaw hlawB hx
  unfold xs at hL
  rw [atomLawParity,←atomProfileRowsFormulas prof maskData terms l neg ctor height bridge o e n a b] at hL
  have hc':VProof (eval (ctxLaw1 h P R (ctxConjProof h rows) law) v) (eval (mkImp h R) v):=
    ctxLaw1Valid _ _ _ _ _ v hH hP hr hC hL
  exact curryValid g p R _ v hg hp hr hc'
def atomProofRows (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge:Nat)(o e n a b:PR k):List (PR k×PR k):=
  atomProfileRows .full .zero terms l neg ctor height bridge o e n a b

theorem atomProofRowsFormulas (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge:Nat)(o e n a b:PR k):
    (atomProofRows terms l neg ctor height bridge o e n a b).map Prod.fst=
      atomAnte l neg o a b e (canonT a) (canonT b) (PR.comp (atomCtorPR l neg) (args2 a b)) :=rfl

def atomSourceProof (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge lawCert:Nat)(o e n a b:PR k):PR k:=
  atomProfileProof .full .zero terms l neg ctor height bridge lawCert o e n a b

theorem atomSourceProofValid
    (terms:TermSourceData)(l neg:Bool)(ctor:GraphProofData (atomCtorPR l neg))
    (height:GraphProofData heightFlagPR)(bridge lawCert:Nat)(o e n a b:PR k)(v:Fin k→M)
    (hd:terms.Valid)(hb:terms.Bounded (eval o v))
    (hc:ctor.Valid)(hcb:ctor.Bounded (eval o v))(hh:height.Valid)(hhb:height.Bounded (eval o v))
    (hbridge:test checkedPR bridge (encodeFormula (atomGraphBridgeLaw l neg))=1)
    (hbridgeB:lit (formCode (atomGraphBridgeLaw l neg))<ₚeval o v)
    (hlaw:test checkedPR lawCert (encodeFormula (positionalLaw (atomDirectBody l neg)))=1)
    (hlawB:lit (formCode (positionalLaw (atomDirectBody l neg)))<ₚeval o v)
    (he:LowTerm o e v)(hn:eval n v≤ₚeval o v)
    (ha:at1 termHeightPR (eval a v)≠Z)(haN:eval a v<ₚeval n v)
    (hb':at1 termHeightPR (eval b v)≠Z)(hbN:eval b v<ₚeval n v):
    VProof (eval (atomSourceProof terms l neg ctor height bridge lawCert o e n a b) v)
      (eval (mkImp (agreementContext o e n) (mkImp (atomNativeTemplate l neg (canonT a) (canonT b))
        (rawWitnessCode true o (PR.comp (atomCtorPR l neg) (args2 a b)) e))) v):=by
  exact atomProfileProofValid .full .zero terms l neg ctor height bridge lawCert o e n a b v hd hb hc hcb hh hhb
    hbridge hbridgeB hlaw hlawB he hn ha haN hb' hbN (supportFull _ _ _) (supportFull _ _ _)

#print axioms atomProfileProofValid
#print axioms atomSourceProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
