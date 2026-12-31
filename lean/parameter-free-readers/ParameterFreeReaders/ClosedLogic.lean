import ParameterFreeReaders.EqualityRules
import ParameterFreeReaders.UnaryTemplate

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

def allClose : Nat → Formula → Formula
  | 0,p => p
  | n+1,p => .all (allClose n p)

def lamClose : Nat → Term → Term
  | 0,t => t
  | n+1,t => .lam (lamClose n t)

theorem lamCloseLevel {m A t p} (h : LevelTyped m [] t (p.readerType A)) (n : Nat) :
    LevelTyped m [] (lamClose n t) ((allClose n p).readerType A) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .lam (natAtLevel m) (ih.closedInContext _)

theorem lamCloseReal {op R A t p}
    (h : ∀ ν E, RealComp op (p.real op R A ν) t E) (n : Nat) (ν : Nat → Nat) (E : List Value) :
    RealComp op ((allClose n p).real op R A ν) (lamClose n t) E := by
  induction n generalizing ν E with
  | zero => exact h ν E
  | succ n ih =>
    apply evalNumLam
    intro k
    exact ih (numExtend k ν) (.num k::E)

def closedDNEProgram (n : Nat) (Q : Formula) : Term := lamClose n Q.stabilityTerm

theorem closedDNELevel {m} (A : Nat → Ty) (h : ∀ s, AtLevel m (A s)) (n : Nat) (Q : Formula) :
    LevelTyped m [] (closedDNEProgram n Q)
      ((allClose n (dneStatement Q)).readerType (fun s => J (A s))) :=
  lamCloseLevel (dneLevelTyped A h Q) n

theorem closedDNEReal (op : Op) (R : Candidate) (A : AtomReal)
    (n : Nat) (Q : Formula) (ν : Nat → Nat) :
    RealComp op ((allClose n (dneStatement Q)).real op R (fun s xs => RowRealizability.J op R (A s xs)) ν)
      (closedDNEProgram n Q) [] :=
  lamCloseReal (fun ν E => dneReal op R A ν Q E) n ν []

theorem unaryAtRealEq (op : Op) (R : Candidate) (A : AtomReal)
    (P : Formula) (ν : Nat → Nat) (k v w : Nat) (h : ν v=ν w) :
    (unaryAt P k v).real op R A ν=(unaryAt P k w).real op R A ν := by
  unfold unaryAt
  rw [Formula.realRename,Formula.realRename]
  congr 1
  funext i
  cases i with
  | zero => exact h
  | succ i => rfl

/-- Equality transport at arbitrary local argument positions. The
term is independent of numeric indices and the surrounding row bank. -/
def eqAtTerm (P : Formula) : Term :=
  .lam (.lam (.app P.stabilityTerm
    (.lam (.app (.var 2) (.lam (.app (.var 1) (.var 2)))))))

theorem eqAtLevel {m} (A : Nat → Ty) (h : ∀ s, AtLevel m (A s)) (eqSym : Nat)
    (P : Formula) (k v w : Nat) :
    LevelTyped m [] (eqAtTerm P) ((.imp (eqGraph eqSym 0 (.var v) (.var w))
      (.imp (unaryAt P k v) (unaryAt P k w)) : Formula).readerType (fun s => J (A s))) := by
  simp only [Formula.readerType,eqGraph,unaryAt,Formula.readerTypeRename]
  let N := natAtLevel m
  let EP := J_atLevel (h eqSym)
  let AP := P.readerTypeAtLevel (fun s => J (A s)) (fun s => J_atLevel (h s))
  unfold eqAtTerm
  apply LevelTyped.lam EP
  apply LevelTyped.lam AP
  apply LevelTyped.app ((P.stabilityLevelTyped A h).closedInContext _)
  apply LevelTyped.lam (arrowAtLevel AP N)
  apply LevelTyped.app (.var rfl EP)
  apply LevelTyped.lam (h eqSym)
  exact .app (.var rfl (arrowAtLevel AP N)) (.var rfl AP)

theorem eqAtReal (op : Op) (R : Candidate) (A : AtomReal) (eqSym : Nat)
    (P : Formula) (ν : Nat → Nat) (k v w : Nat)
    (he : ∀ a, A eqSym [0,ν v,ν w] a → ν v=ν w) (E : List Value) :
    RealComp op (((.imp (eqGraph eqSym 0 (.var v) (.var w))
      (.imp (unaryAt P k v) (unaryAt P k w)) : Formula)).real op R
      (fun s xs => RowRealizability.J op R (A s xs)) ν) (eqAtTerm P) E := by
  unfold eqAtTerm
  apply evalLam
  intro eq hEq
  apply evalLam
  intro x hx
  have hh := P.stabilityReal op R A (ν ∘ unaryMap k w) (x::eq::E)
  rw [← Formula.realRename] at hh
  apply evalApp hh
  apply evalLam
  intro cont hcont
  apply evalApp (evalVar rfl hEq)
  apply evalLam
  intro token ht
  have hv := he token ht
  have hsame := unaryAtRealEq op R (fun s xs => RowRealizability.J op R (A s xs)) P ν k v w hv
  rw [hsame] at hx
  exact evalApp (evalVar rfl hcont) (evalVar rfl hx)

/-- Equality is usable in either orientation; the literal continuation
does not depend on which endpoint is displayed first. -/
def eqTransportFormula (eqSym : Nat) (P : Formula) (k e f v w : Nat) : Formula :=
  .imp (eqGraph eqSym 0 (.var e) (.var f)) (.imp (unaryAt P k v) (unaryAt P k w))

theorem eqTransportLevel {m} (A : Nat → Ty) (h : ∀ s, AtLevel m (A s)) (eqSym : Nat)
    (P : Formula) (k e f v w : Nat) :
    LevelTyped m [] (eqAtTerm P)
      ((eqTransportFormula eqSym P k e f v w).readerType (fun s => J (A s))) := by
  simpa only [Formula.readerType,eqTransportFormula,eqGraph,unaryAt,Formula.readerTypeRename]
    using eqAtLevel A h eqSym P k v w

theorem eqTransportReal (op : Op) (R : Candidate) (A : AtomReal) (eqSym : Nat)
    (P : Formula) (ν : Nat → Nat) (k e f v w : Nat)
    (he : ∀ a, A eqSym [0,ν e,ν f] a → ν v=ν w) (E : List Value) :
    RealComp op ((eqTransportFormula eqSym P k e f v w).real op R
      (fun s xs => RowRealizability.J op R (A s xs)) ν) (eqAtTerm P) E := by
  unfold eqAtTerm
  apply evalLam
  intro eq hEq
  apply evalLam
  intro x hx
  have hh := P.stabilityReal op R A (ν ∘ unaryMap k w) (x::eq::E)
  rw [← Formula.realRename] at hh
  apply evalApp hh
  apply evalLam
  intro cont hcont
  apply evalApp (evalVar rfl hEq)
  apply evalLam
  intro token ht
  have hv := he token ht
  have hsame := unaryAtRealEq op R (fun s xs => RowRealizability.J op R (A s xs)) P ν k v w hv
  rw [hsame] at hx
  exact evalApp (evalVar rfl hcont) (evalVar rfl hx)

#print axioms eqTransportReal
#print axioms closedDNEReal
#print axioms eqAtReal

end ParameterFreeReaders.ObjectID
