import ParameterFreeReadersCoding.AnalyticAliasBank
import ParameterFreeReadersCoding.HistoryVirtualClosure
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND
  (reachOK reachOKLower reachOKUnary compressedBank compressedBankLength
   compressedBankScoped compressedHistoryOperator)
def virtualAnalyticBank {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) : Bank where
  operators:=(analyticBank bank).operators.set 2 (reachOK p t)
  positive:=by
    intro i F hf
    by_cases hi:i=2
    · subst i
      rw [List.getElem?_set_self (by rw [analyticBankLength];omega)] at hf
      have he:F=reachOK p t:=(Option.some.inj hf).symm
      subst F
      exact Formula.lower_pos _ _ (reachOKLower p t 2 (by decide))
    · exact (analyticBank bank).positive _ _ (by
        rw [List.getElem?_set_ne (Ne.symm hi)] at hf; exact hf)

theorem virtualAnalyticLength {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    (virtualAnalyticBank bank p t).operators.length=3+D.length := by
  simp [virtualAnalyticBank,analyticBankLength]

theorem virtualAnalyticOperator {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term)
    (i : Nat) (hi:i≠2) :
    (virtualAnalyticBank bank p t).operator i=(analyticBank bank).operator i := by
  unfold Bank.operator virtualAnalyticBank
  rw [List.getElem?_set_ne (Ne.symm hi)]

theorem virtualAnalyticConstant {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    (virtualAnalyticBank bank p t).operator 2=reachOK p t := by
  unfold Bank.operator virtualAnalyticBank
  rw [List.getElem?_set_self (by rw [analyticBankLength];omega)]
  rfl

theorem virtualAnalyticScoped {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    (virtualAnalyticBank bank p t).scoped := by
  intro i F hf
  change ((analyticBank bank).operators.set 2 (reachOK p t))[i]?=some F at hf
  by_cases hi:i=2
  · subst i
    rw [List.getElem?_set_self (by rw [analyticBankLength];omega)] at hf
    have he:F=reachOK p t:=(Option.some.inj hf).symm
    subst F
    exact reachOKUnary p t
  · rw [List.getElem?_set_ne (Ne.symm hi)] at hf
    exact analyticBankScoped bank i F hf

def virtualCompressedBank {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) : Bank :=
  compressedBank (virtualAnalyticBank bank p t) p t eqSymbol

theorem virtualCompressedLength {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    (virtualCompressedBank bank p t).operators.length=1+D.length := by
  rw [virtualCompressedBank,compressedBankLength _ _ _ _ (by rw [virtualAnalyticLength];omega),
    virtualAnalyticLength]
  omega

theorem virtualCompressedScoped {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    (virtualCompressedBank bank p t).scoped :=
  compressedBankScoped _ _ _ _ (virtualAnalyticScoped bank p t)

#print axioms virtualCompressedLength
#print axioms virtualCompressedScoped
end ParameterFreeReaders.Buchholz.ID.Candidates
