import ParameterFreeReadersCoding.HistoryCompressedMap
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem mapRowsLowerFixed (φ : Nat→Formula) (i : Nat)
    (h : ∀ j<i,φ j=.row j (.var 0) true) (F : Formula) (hl : F.lower i) :
    F.mapRows φ=F := by
  induction F with
  | arith=>rfl
  | row j t b=>cases b <;> simp [Formula.mapRows,h j hl,Formula.at,Formula.subst,NTerm.subst,argSub,Formula.neg]
  | conj F G ih jh | disj F G ih jh=>simp [Formula.mapRows,ih hl.1,jh hl.2]
  | all F ih | ex F ih=>simp [Formula.mapRows,ih hl]

theorem reachOKFixed (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) :
    (reachOK p t).mapRows (historyPhi p t eq)=reachOK p t :=
  mapRowsLowerFixed _ 1 (fun j hj=>by
    have e:j=0:=by omega
    subst j
    rfl)
    _ (reachOKLower p t 1 (by decide))

/-- Constant predicates have a literal leastness instance that is
pure first-order logic. No induction or row leastness is required. -/
def constantLeast (R F : Formula) (u : NTerm) :
    StandardProof B truth [(R.at u).neg,.ex (.conj R F.neg),F.at u] := by
  apply StandardProof.weaken (Γ:=[.ex (.conj R F.neg),(R.at u).neg,F.at u]) (by simp [Sequent.Sub])
  apply StandardProof.ex _ _ u
  simp only [Formula.at,Formula.subst,Formula.neg_subst]
  apply StandardProof.conj
  · exact .weaken (by simp [Sequent.Sub,Formula.at]) (.identity (R.at u))
  · exact .weaken (by simp [Sequent.Sub,Formula.neg_neg,Formula.at]) (.identity (F.at u).neg)

/-- The virtual constant row is exactly the intended history-cone
predicate. Unlike a transition-defined row, its leastness can be
interpreted in the compressed bank without a proof-safety condition. -/
def constantVirtualLeast (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (eq : Nat) (hC : B.operator 2=reachOK p t) (F : Formula) (u : NTerm) :
    StandardProof (compressedBank B p t eq) truth
      ([.row 2 u false,B.closureFailure 2 F,F.at u].map (Formula.mapRows (historyPhi p t eq))) := by
  let φ:=historyPhi p t eq
  have hφ:=historyPhiUnary p t eq
  rw [Bank.closureFailure,hC,Formula.replaceLower _ _ _ (reachOKLower p t 2 (by decide))]
  simp only [List.map_cons,List.map_nil,Formula.mapRows,Formula.mapRowsNeg,←Formula.mapRowsAt φ hφ,
    reachOKFixed]
  rw [←Formula.mapRowsAt (historyPhi p t eq) hφ]
  exact constantLeast (reachOK p t) (F.mapRows φ) u

def constantCompressedClosure (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (hLen : 3≤B.operators.length)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hC : B.operator 2=reachOK p t)
    (i : Nat) (u : NTerm) (hi : i<B.operators.length) :
    StandardProof (compressedBank B p t eq) truth
      [(Formula.row i u true).mapRows (historyPhi p t eq),
        ((B.operator i).at u).neg.mapRows (historyPhi p t eq)] := by
  let C := compressedBank B p t eq
  let φ := historyPhi p t eq
  have hφ := historyPhiUnary p t eq
  have h₀ : 0<C.operators.length := by rw [compressedBankLength _ _ _ _ hLen]; omega
  have hc₀ : C.operator 0=accessibilityOperatorAt 0 0 := rfl
  rw [Formula.mapRowsNeg,←Formula.mapRowsAt φ hφ]
  cases i with
  | zero =>
    change StandardProof C truth [.row 0 u true,((B.operator 0).mapRows φ |>.at u).neg]
    rw [hB,historyPhiAccess0]
    exact .closure [_] 0 u h₀ (by rw [hc₀]; exact .identity _)
  | succ i =>
    cases i with
    | zero =>
      have d : StandardProof C truth [.arith eq [u,u] true] :=
        .arithmetic eq [u,u] true (fun env=>(hEq _ _).mpr rfl)
      have he : (Formula.row 1 u true).mapRows φ=.arith eq [u,u] true := rfl
      rw [he]
      exact .weaken (by simp [Sequent.Sub]) d
    | succ i =>
      cases i with
      | zero =>
        rw [hC,reachOKFixed]
        exact .identity (reachOK p t |>.at u)
      | succ i =>
        let k := i+3
        have hk : 3≤k := by omega
        have hkt : k-2<C.operators.length := by rw [compressedBankLength _ _ _ _ hLen]; change i+3<B.operators.length at hi; omega
        change StandardProof C truth [((φ k).at u),(((B.operator k).mapRows φ).at u).neg]
        change StandardProof C truth [((historyPhi p t eq k).at u),(((B.operator k).mapRows (historyPhi p t eq)).at u).neg]
        rw [historyPhiAlias p t eq k hk,compressedAliasOperator B p t eq k hk]
        change StandardProof C truth [.row (k-2) u true,((C.operator (k-2)).at u).neg]
        exact .closure [_] _ _ hkt (.identity _)

def constantCompressedLeast (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hN : B.operator 1=accessibilityOperatorAt 1 lt) (hC : B.operator 2=reachOK p t)
    (i : Nat) (F : Formula) (u : NTerm) (hi : i<B.operators.length) :
    Option (StandardProof (compressedBank B p t eq) truth
      ([.row i u false,B.closureFailure i F,F.at u].map (Formula.mapRows (historyPhi p t eq)))) :=
  if he:i=2 then by subst i; exact some (constantVirtualLeast B p t eq hC F u)
  else compressedLeast B p t lt eq hLt hLen hB hN i F u hi

theorem constantCompressedLeastSome (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hN : B.operator 1=accessibilityOperatorAt 1 lt) (hC : B.operator 2=reachOK p t)
    (i : Nat) (F : Formula) (u : NTerm) (hi : i<B.operators.length) :
    (constantCompressedLeast B p t lt eq hLt hLen hB hN hC i F u hi).isSome=true := by
  unfold constantCompressedLeast
  split
  · subst i; rfl
  · exact compressedLeastSome B p t lt eq hLt hLen hB hN i F u hi (by assumption)

def constantCompressedMap (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hN : B.operator 1=accessibilityOperatorAt 1 lt) (hC : B.operator 2=reachOK p t) :
    SourceRowMap B (compressedBank B p t eq) truth where
  φ:=historyPhi p t eq
  unary:=historyPhiUnary p t eq
  eqSymbol:=eq
  eqParity:=hEq
  closure:=constantCompressedClosure B p t eq hEq hLen hB hC
  least:=constantCompressedLeast B p t lt eq hLt hLen hB hN hC

theorem allLeastAllowed {Γ : Sequent} (d : StandardProof B truth Γ) :
    d.leastAllowed (fun _=>true)=true := by
  induction d <;> simp_all [StandardProof.leastAllowed]

/-- No syntactic support assumption is needed for an auxiliary bank
whose third row is the constant reachability predicate. -/
def constantCompressedProof (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hN : B.operator 1=accessibilityOperatorAt 1 lt) (hC : B.operator 2=reachOK p t)
    {Γ : Sequent} (d : StandardProof B truth Γ) :
    StandardProof (compressedBank B p t eq) truth (Γ.map (Formula.mapRows (historyPhi p t eq))) := by
  let M:=constantCompressedMap B p t lt eq hLt hEq hLen hB hN hC
  exact (d.mapRows M).get (StandardProof.mapRowsSome M (fun _=>true)
    (fun i F u hi _=>constantCompressedLeastSome B p t lt eq hLt hLen hB hN hC i F u hi)
    d (allLeastAllowed d))

#print axioms constantVirtualLeast
#print axioms constantCompressedProof
end ParameterFreeReaders.Buchholz.ID.ND
