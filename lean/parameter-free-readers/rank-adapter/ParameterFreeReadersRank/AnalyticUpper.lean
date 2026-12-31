import ParameterFreeReadersCoding.AnalyticTypedCompiler
import ParameterFreeReadersRank.ConventionalUpper
import ParameterFreeReadersRank.FiniteCutCofinality
import ParameterFreeReadersRank.PositiveFullRank

namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric Ordinal
open Buchholz.ID Buchholz.ID.Candidates

/-- The source-selected conventional cutoff has exactly the order
type of the independently coded finite Buchholz cut presentation. -/
noncomputable def Buchholz.ID.RootCut.presentationIso {B truth} (d : StandardProof B truth [pointAtom 0]) :
    Buchholz.presentationRelation B.operators.length (3+d.compileClosed.degree) ≃r RootCut.rel d where
  toEquiv := Equiv.ofBijective (Buchholz.presentationElement _ _ (by omega))
    ⟨fun _ _ h=>Buchholz.presentationInj _ _ (by omega) h,fun a=>Buchholz.presentationSurj _ _ (by omega) a⟩
  map_rel_iff' := by
    intro x y
    exact (Buchholz.presentationOrder _ _ (by omega) x y).symm

theorem Buchholz.ID.RootCut.presentationType {B truth r} (d : StandardProof B truth [pointAtom 0])
    (hOp : B.operator 0=accessibilityOperator r) :
    let := Buchholz.presentationWellOrder B.operators.length (3+d.compileClosed.degree) (B.accessibilityNonempty r hOp) (by omega)
    let := RootCut.wo d hOp
    Ordinal.type (Buchholz.presentationRelation B.operators.length (3+d.compileClosed.degree))=
      Ordinal.type (RootCut.rel d) := by
  let := Buchholz.presentationWellOrder B.operators.length (3+d.compileClosed.degree) (B.accessibilityNonempty r hOp) (by omega)
  let := RootCut.wo d hOp
  exact (RootCut.presentationIso d).ordinalType_congr

theorem presentationOrdinalEq (m n k : Nat) (h : m=n) (hm : 0<m) (hn : 0<n) (hk : 0<k) :
    let := Buchholz.presentationWellOrder m k hm hk
    let l := Ordinal.type (Buchholz.presentationRelation m k)
    let := Buchholz.presentationWellOrder n k hn hk
    l=Ordinal.type (Buchholz.presentationRelation n k) := by subst n; rfl

theorem NamedCompilation.analyticHistoryTypeBound {t a} (c : NamedCompilation t a) (p : PR 3) :
    let := positivePRHistoryWO p c.acyclic c.positive
    let d:=c.analyticSource p
    let := Buchholz.presentationWellOrder (3+c.bank.length) (3+d.compileClosed.degree) (by omega) (by omega)
    Ordinal.type (PRHistoryRelation p t)<
      Ordinal.type (Buchholz.presentationRelation (3+c.bank.length) (3+d.compileClosed.degree)) := by
  let := positivePRHistoryWO p c.acyclic c.positive
  let d:=c.analyticSource p
  let := Buchholz.presentationWellOrder (3+c.bank.length) (3+d.compileClosed.degree) (by omega) (by omega)
  have hOp : (analyticBank c.acyclic).operator 0=accessibilityOperator 0:=analyticBankOld c.acyclic 0 (by decide)
  let := RootCut.wo d hOp
  have h:=readerHistoryTypeBound p c.acyclic c.positive (analyticBank c.acyclic) (analyticBankScoped c.acyclic)
    _ 0 (truthHistory _ _) hOp d
  have he:=RootCut.presentationType d hOp
  have hh:=presentationOrdinalEq (analyticBank c.acyclic).operators.length (3+c.bank.length) (3+d.compileClosed.degree)
    (analyticBankLength c.acyclic) (Bank.accessibilityNonempty _ _ hOp) (by omega) (by omega)
  exact h.trans_eq (he.symm.trans hh)

theorem Typed.analyticHistoryBelowCountable {t a} (h : Typed [] t a) (p : PR 3) :
    let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
    Ordinal.type (PRHistoryRelation p t)<Buchholz.countableBuchholzOrdinal := by
  let c:=h.analyticCompilation
  let := positivePRHistoryWO p c.acyclic c.positive
  let d:=c.analyticSource p
  let := Buchholz.presentationWellOrder (3+c.bank.length) (3+d.compileClosed.degree) (by omega) (by omega)
  exact (c.analyticHistoryTypeBound p).trans (Buchholz.cutStrictBound _ _ (by omega) (by omega))

theorem LevelTyped.analyticHistoryBelowCountable {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    let c:=h.analyticCompilation.val
    let := positivePRHistoryWO p c.acyclic c.positive
    Ordinal.type (PRHistoryRelation p t)<Buchholz.countableBuchholzOrdinal := by
  let c:=h.analyticCompilation.val
  let := positivePRHistoryWO p c.acyclic c.positive
  let d:=c.analyticSource p
  let := Buchholz.presentationWellOrder (3+c.bank.length) (3+d.compileClosed.degree) (by omega) (by omega)
  exact (c.analyticHistoryTypeBound p).trans (Buchholz.cutStrictBound _ _ (by omega) (by omega))

theorem Typed.analyticLegalHistoryLePR {t a} (h : Typed [] t a) (p : PR 3) :
    let := historyKBWellOrder h (dispatch p)
    let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
    Ordinal.type (historyKB (dispatch p) t)≤Ordinal.type (PRHistoryRelation p t) := by
  let := historyKBWellOrder h (dispatch p)
  let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
  let e : historyKB (dispatch p) t ↪r PRHistoryRelation p t := {
    toFun u:=pack u.val
    inj' := by intro u v he; apply Subtype.ext; have hh:=congrArg unpack he; simpa [unpack_pack] using hh
    map_rel_iff' := by
      intro u v
      obtain ⟨c,hc,hcv⟩:=decodeLegal_complete u.property
      obtain ⟨d,hd,hdv⟩:=decodeLegal_complete v.property
      unfold PRHistoryRelation historyKB
      rw [historyPRExact]
      change Numeric.compare (dispatch p) t (pack u.val) (pack v.val)=true ↔ KB u.val v.val
      unfold Numeric.compare Numeric.decode
      rw [unpack_pack,unpack_pack,hc,hd,ParameterFreeReaders.KB.lt_iff,hcv,hdv] }
  exact e.ordinal_type_le

theorem Typed.analyticLegalHistoryUpper {t a} (h : Typed [] t a) (p : PR 3) :
    let := historyKBWellOrder h (dispatch p)
    Ordinal.type (historyKB (dispatch p) t)<Buchholz.countableBuchholzOrdinal := by
  let := historyKBWellOrder h (dispatch p)
  let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
  exact (h.analyticLegalHistoryLePR p).trans_lt (h.analyticHistoryBelowCountable p)

theorem Typed.analyticFullRankUpper {t a} (h : Typed [] t a) (p : PR 3) :
    fullRootRank h (dispatch p)<Buchholz.countableBuchholzOrdinal := by
  let := historyKBWellOrder h (dispatch p)
  exact (fullRankBelowKB h (dispatch p)).trans (h.analyticLegalHistoryUpper p)

#print axioms NamedCompilation.analyticHistoryTypeBound
#print axioms Typed.analyticHistoryBelowCountable
#print axioms Typed.analyticFullRankUpper
end ParameterFreeReaders
