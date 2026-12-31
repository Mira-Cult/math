import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReaders.UnaryTemplate
import ParameterFreeReadersCoding.RepeatArithmetic
import ParameterFreeReadersCoding.SmallCaseProof

namespace ParameterFreeReaders.ObjectID

/-- Repetition invariant in free context n,a,u, followed by the
parameters of the unary domain and goal templates M,G. -/
def repeatInvariantBody (M G : Formula) : Formula :=
  .imp (repeatGraph (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (unaryAt M 4 0) (unaryAt G 4 0))

def repeatInvariant (M G : Formula) : Formula := .all (repeatInvariantBody M G)

theorem repeatInvariantZero (M G : Formula) :
    (repeatInvariant M G).atNumeral 0 =
      .all (.imp (repeatGraph (.var 2) (.var 1) (.lit 0) (.var 0))
        (.imp (unaryAt M 3 0) (unaryAt G 3 0))) := by
  unfold repeatInvariant repeatInvariantBody Formula.atNumeral
  simp only [Formula.subst,repeatGraph,List.map_cons,List.map_nil,Argument.subst,
    liftArgSub,numeralSub,Argument.rename]
  rw [unaryAtUnderNumeral M 3 0 (by decide),unaryAtUnderNumeral G 3 0 (by decide)]

theorem repeatInvariantSucc (M G : Formula) :
    underY (repeatInvariant M G) =
      .all (.imp (repeatGraph (.var 4) (.var 3) (.var 1) (.var 0))
        (.imp (unaryAt M 5 0) (unaryAt G 5 0))) := by
  unfold underY repeatInvariant repeatInvariantBody
  simp only [Formula.rename,repeatGraph,List.map_cons,List.map_nil,Argument.rename,liftRen]
  have h (P : Formula) : (unaryAt P 4 0).rename (liftRen (liftRen Nat.succ))=unaryAt P 5 0 := by
    apply unaryAtRename
    · rfl
    · intro i; change i+5=i+5; rfl
  rw [h M,h G]

def repeatIHBody (M G : Formula) : Formula :=
  (((repeatInvariantBody M G).rename (liftRen Nat.succ)).rename (liftRen Nat.succ)).rename (liftRen Nat.succ)

theorem repeatInvariantIHAtV (M G : Formula) :
    (repeatIHBody M G).inst 0 =
      .imp (repeatGraph (.var 5) (.var 4) (.var 3) (.var 0))
        (.imp (unaryAt M 6 0) (unaryAt G 6 0)) := by
  unfold Formula.inst repeatIHBody repeatInvariantBody
  simp only [Formula.rename,repeatGraph,List.map_cons,List.map_nil,Argument.rename,liftRen,instRen]
  simp only [Formula.rename_comp]
  have he (P : Formula) :
      (unaryAt P 4 0).rename (instRen 0 ∘ (liftRen Nat.succ ∘ (liftRen Nat.succ ∘ liftRen Nat.succ))) =
        unaryAt P 6 0 := by
    apply unaryAtRename
    · rfl
    · intro i; change i+6=i+6; rfl
  rw [he M,he G]

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

def repeatBaseLocal : Formula :=
  .all (.imp (repeatGraph (.var 2) (.var 1) (.lit 0) (.var 0))
    (eqGraph 0 0 (.var 0) (.var 2)))

def repeatEqPrepared (G : Formula) : Formula :=
  .all (.imp (eqGraph 0 0 (.var 0) (.var 2))
    (.imp (unaryAt G 3 2) (unaryAt G 3 0)))

def repeatBaseContext (G : Formula) : List Formula :=
  [unaryAt G 2 1,repeatBaseLocal,repeatEqPrepared G]

def repeatStepLocal : Formula := allThree (existsF repeatStepMatrix)

def allFour (p : Formula) : Formula := .all (allThree p)

def repeatAppendClause : Formula := atPrefix (.var 0) (.var 4) (.var 1)

def repeatPrefixPrepared (M : Formula) : Formula :=
  allFour (.imp repeatAppendClause (.imp (unaryAt M 6 1) (unaryAt M 6 0)))

def repeatExtendPrepared (M G : Formula) : Formula :=
  allFour (.imp repeatAppendClause
    (.imp (unaryAt M 6 1) (.imp (unaryAt G 6 0) (unaryAt G 6 1))))

def repeatDNEPrepared (G : Formula) : Formula :=
  allThree (dneStatement (unaryAt G 5 0))

def repeatStepContext (M G : Formula) : List Formula :=
  [repeatStepLocal,repeatDNEPrepared G,repeatPrefixPrepared M,repeatExtendPrepared M G]

namespace ScopedProof

/-- Literal base of ordinary numerical induction on the length of the
leading repeated run. The equality transport premise is explicit. -/
def repeatBaseProof (M G : Formula) :
    ScopedProof (repeatBaseContext G) ((repeatInvariant M G).atNumeral 0) 0 := by
  rw [repeatInvariantZero]
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := repeatBaseContext G
  let R0 := repeatGraph (.var 2) (.var 1) (.lit 0) (.var 0)
  let Γ' := unaryAt M 3 0::R0::Γ.map Formula.shift
  change ScopedProof Γ' (unaryAt G 3 0) 1
  have hb : ScopedProof Γ' (.imp R0 (eqGraph 0 0 (.var 0) (.var 2))) 1 :=
    weakenLeft (weakenLeft (openShifted (show ScopedProof Γ repeatBaseLocal 0 from
      .hypMem (by simp [Γ,repeatBaseContext]))))
  have he : ScopedProof Γ' (.imp (eqGraph 0 0 (.var 0) (.var 2))
      (.imp (unaryAt G 3 2) (unaryAt G 3 0))) 1 :=
    weakenLeft (weakenLeft (openShifted (show ScopedProof Γ (repeatEqPrepared G) 0 from
      .hypMem (by simp [Γ,repeatBaseContext]))))
  have hg := weakenLeft (q:=unaryAt M 3 0) (weakenLeft (q:=R0)
    (shift (show ScopedProof Γ (unaryAt G 2 1) 0 from .hypMem (by simp [Γ,repeatBaseContext]))))
  rw [unaryAtShift] at hg
  exact .impE (.impE he (.impE hb (.hyp 1 rfl))) hg

/-- Actual ordinary-induction successor proof. The arithmetic
predecessor-prefix existence program is a literal first-order
premise. After unpacking v, the proof invokes the earlier repeated
prefix induction instance and the explicit one-letter extension. -/
def repeatStepProof (M G : Formula) :
    ScopedProof (repeatStepContext M G) (inductionStep 0 (repeatInvariant M G)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  rw [repeatInvariantSucc]
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := repeatStepContext M G
  let S := succGraph 0 (.var 1) (.var 0)
  let IH := (repeatInvariant M G).shift
  let Γnj := IH::S::(Γ.map Formula.shift).map Formula.shift
  let Rj := repeatGraph (.var 4) (.var 3) (.var 1) (.var 0)
  let Mw := unaryAt M 5 0
  let Γw := Mw::Rj::Γnj.map Formula.shift
  change ScopedProof Γw (unaryAt G 5 0) 3
  let lift3 {p : Formula} (h : ScopedProof Γ (allThree p) 0) : ScopedProof Γw p 3 :=
    weakenLeft (weakenLeft (openShifted (weakenLeft (weakenLeft (openShifted (openShifted h))))))
  have hstep : ScopedProof Γw (existsF repeatStepMatrix) 3 :=
    lift3 (show ScopedProof Γ repeatStepLocal 0 from .hypMem (by simp [Γ,repeatStepContext]))
  have hdne : ScopedProof Γw (dneStatement (unaryAt G 5 0)) 3 :=
    lift3 (show ScopedProof Γ (repeatDNEPrepared G) 0 from .hypMem (by simp [Γ,repeatStepContext]))
  have hprefix : ScopedProof Γw (.all (.imp repeatAppendClause
      (.imp (unaryAt M 6 1) (unaryAt M 6 0)))) 3 :=
    lift3 (show ScopedProof Γ (repeatPrefixPrepared M) 0 from .hypMem (by simp [Γ,repeatStepContext]))
  have hext : ScopedProof Γw (.all (.imp repeatAppendClause
      (.imp (unaryAt M 6 1) (.imp (unaryAt G 6 0) (unaryAt G 6 1))))) 3 :=
    lift3 (show ScopedProof Γ (repeatExtendPrepared M G) 0 from .hypMem (by simp [Γ,repeatStepContext]))
  have hS : ScopedProof Γw (succGraph 0 (.var 2) (.var 1)) 3 :=
    weakenLeft (weakenLeft (shift (show ScopedProof Γnj S 2 from .hyp 1 rfl)))
  have hRj : ScopedProof Γw Rj 3 := .hyp 1 rfl
  have hMw : ScopedProof Γw Mw 3 := .hyp 0 rfl
  have hIHw : ScopedProof Γw (repeatInvariant M G).shift.shift 3 :=
    weakenLeft (weakenLeft (shift (show ScopedProof Γnj IH 2 from .hyp 0 rfl)))
  apply existsElim hdne hstep
  let Γv := repeatStepMatrix::Γw.map Formula.shift
  change ScopedProof Γv (unaryAt G 5 0).shift 4
  rw [unaryAtShift]
  let Rp := repeatGraph (.var 5) (.var 4) (.var 3) (.var 0)
  have hmat : ScopedProof Γv repeatStepMatrix 4 := .hyp 0 rfl
  have hconj : ScopedProof Γv (Rp.conj repeatAppendClause) 4 :=
    .impE (.impE hmat (weakenLeft (shift hS))) (weakenLeft (shift hRj))
  have hMw' := weakenLeft (q:=repeatStepMatrix) (shift hMw)
  change ScopedProof Γv (unaryAt M 5 0).shift 4 at hMw'
  rw [unaryAtShift] at hMw'
  have hdnev := weakenLeft (q:=repeatStepMatrix) (shift hdne)
  change ScopedProof Γv (dneStatement (unaryAt G 5 0)).shift 4 at hdnev
  have hs' : (dneStatement (unaryAt G 5 0)).shift=dneStatement (unaryAt G 6 1) := by
    unfold dneStatement Formula.shift
    simp only [Formula.rename]
    rw [← Formula.shift,unaryAtShift]
  rw [hs'] at hdnev
  have hprev : ScopedProof Γv (.all (repeatIHBody M G)) 4 :=
    weakenLeft (shift hIHw)
  have hi := allE 0 (by decide) hprev
  rw [repeatInvariantIHAtV] at hi
  have hpv : ScopedProof Γv (.imp repeatAppendClause (.imp (unaryAt M 6 1) (unaryAt M 6 0))) 4 :=
    weakenLeft (openShifted hprefix)
  have hev : ScopedProof Γv (.imp repeatAppendClause (.imp (unaryAt M 6 1)
      (.imp (unaryAt G 6 0) (unaryAt G 6 1)))) 4 :=
    weakenLeft (openShifted hext)
  apply ScopedProof.impE hdnev
  apply ScopedProof.impI
  apply ScopedProof.impE (weakenLeft hconj)
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ' := repeatAppendClause::Rp::(.imp (unaryAt G 6 1) .bot)::Γv
  change ScopedProof Γ' .bot 4
  let lift {p} (h : ScopedProof Γv p 4) : ScopedProof Γ' p 4 :=
    weakenLeft (weakenLeft (weakenLeft h))
  have ha : ScopedProof Γ' repeatAppendClause 4 := .hyp 0 rfl
  have hr : ScopedProof Γ' Rp 4 := .hyp 1 rfl
  have hn : ScopedProof Γ' (.imp (unaryAt G 6 1) .bot) 4 := .hyp 2 rfl
  have hMv := ScopedProof.impE (ScopedProof.impE (lift hpv) ha) (lift hMw')
  have hGv := ScopedProof.impE (ScopedProof.impE (lift hi) hr) hMv
  exact .impE hn (.impE (.impE (.impE (lift hev) ha) (lift hMw')) hGv)

def repeatInductionContext (M G : Formula) : List Formula :=
  (repeatBaseContext G)++(repeatStepContext M G)++[inductionStatement 0 (repeatInvariant M G)]

/-- The actual first-order repetition induction instance. Only the
ordinary numerical induction axiom and displayed local arithmetic,
domain and one-letter-extension formulas are premises. -/
def repeatInductionProof (M G : Formula) :
    ScopedProof (repeatInductionContext M G) (.all (repeatInvariant M G)) 0 := by
  let Γ := repeatInductionContext M G
  have hb : ScopedProof Γ ((repeatInvariant M G).atNumeral 0) 0 :=
    .weaken (fun _ h => by simp [Γ,repeatInductionContext,h]) (repeatBaseProof M G)
  have hs : ScopedProof Γ (inductionStep 0 (repeatInvariant M G)) 0 :=
    .weaken (fun _ h => by simp [Γ,repeatInductionContext,h]) (repeatStepProof M G)
  have hi : ScopedProof Γ (inductionStatement 0 (repeatInvariant M G)) 0 :=
    .hypMem (by simp [Γ,repeatInductionContext])
  exact .impE (.impE hi hb) hs

end ScopedProof

def repeatInductionSource (M G : Formula) :
    Proof (ScopedProof.repeatInductionContext M G) (.all (repeatInvariant M G)) :=
  (ScopedProof.repeatInductionProof M G).proof

theorem repeatInductionNeed (M G : Formula) : (repeatInductionSource M G).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.repeatInductionProof M G).need

#print axioms ScopedProof.repeatBaseProof
#print axioms ScopedProof.repeatStepProof
#print axioms repeatInductionSource
#print axioms repeatInductionNeed

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

def repeatInductionClosed (M G : Formula) : Formula :=
  .all (.all (inductionStatement 0 (repeatInvariant M G)))

def repeatGlobalContext (M G : Formula) : List Formula :=
  [repeatBaseStatement,repeatStepStatement,repeatInductionClosed M G]

def repeatGlobalBody (M G : Formula) : Formula :=
  .imp (repeatExtendPrepared M G) (.imp (repeatPrefixPrepared M)
    (.imp (repeatDNEPrepared G) (.imp (repeatEqPrepared G)
      (.imp (unaryAt G 2 1) (.all (repeatInvariant M G))))))

def repeatGlobalStatement (M G : Formula) : Formula := .all (.all (repeatGlobalBody M G))

namespace ScopedProof

/-- Install both actual arithmetic repetition theorems and the
parameter-generalized ordinary-induction formula. The remaining
hypotheses are visibly the domain/equality/one-letter-extension
clauses, not an externally supplied induction or rank bound. -/
def repeatGlobalProof (M G : Formula) :
    ScopedProof (repeatGlobalContext M G) (repeatGlobalStatement M G) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ0 := repeatGlobalContext M G
  let Γ := unaryAt G 2 1::repeatEqPrepared G::repeatDNEPrepared G::
    repeatPrefixPrepared M::repeatExtendPrepared M G::(Γ0.map Formula.shift).map Formula.shift
  change ScopedProof Γ (.all (repeatInvariant M G)) 2
  let lift {p} (h : ScopedProof ((Γ0.map Formula.shift).map Formula.shift) p 2) : ScopedProof Γ p 2 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft (weakenLeft h))))
  have hb : ScopedProof Γ repeatBaseLocal 2 :=
    lift (openShifted (openShifted (show ScopedProof Γ0 repeatBaseStatement 0 from .hypMem (by simp [Γ0,repeatGlobalContext]))))
  have hs : ScopedProof Γ repeatStepLocal 2 :=
    lift (openShifted (openShifted (show ScopedProof Γ0 repeatStepStatement 0 from .hypMem (by simp [Γ0,repeatGlobalContext]))))
  have hi : ScopedProof Γ (inductionStatement 0 (repeatInvariant M G)) 2 :=
    lift (openShifted (openShifted (show ScopedProof Γ0 (repeatInductionClosed M G) 0 from .hypMem (by simp [Γ0,repeatGlobalContext]))))
  have h : ScopedProof Γ (dischargeFormula (repeatInductionContext M G) (.all (repeatInvariant M G))) 2 :=
    .weaken (by simp) (((repeatInductionProof M G).discharge).mono (by decide))
  have h1 := ScopedProof.impE h hi
  have h2 := ScopedProof.impE h1 (show ScopedProof Γ (repeatExtendPrepared M G) 2 from .hypMem (by simp [Γ]))
  have h3 := ScopedProof.impE h2 (show ScopedProof Γ (repeatPrefixPrepared M) 2 from .hypMem (by simp [Γ]))
  have h4 := ScopedProof.impE h3 (show ScopedProof Γ (repeatDNEPrepared G) 2 from .hypMem (by simp [Γ]))
  have h5 := ScopedProof.impE h4 hs
  have h6 := ScopedProof.impE h5 (show ScopedProof Γ (repeatEqPrepared G) 2 from .hypMem (by simp [Γ]))
  have h7 := ScopedProof.impE h6 hb
  exact .impE h7 (show ScopedProof Γ (unaryAt G 2 1) 2 from .hypMem (by simp [Γ]))

end ScopedProof

def repeatGlobalSource (M G : Formula) :
    Proof (repeatGlobalContext M G) (repeatGlobalStatement M G) :=
  (ScopedProof.repeatGlobalProof M G).proof

theorem repeatGlobalSourceNeed (M G : Formula) : (repeatGlobalSource M G).need=0 :=
  Nat.eq_zero_of_le_zero (ScopedProof.repeatGlobalProof M G).need

def closedInductionProgram : ParameterFreeReaders.Term :=
  .lam (.lam (inductionTerm prefixSignature.succCode trueAtomTerm))

theorem closedInductionLevel (m : Nat) (M G : Formula) :
    LevelTyped m [] closedInductionProgram
      ((repeatInductionClosed M G).readerType (rowAtomType arithmeticBaseTy m)) := by
  unfold repeatInductionClosed closedInductionProgram
  let A := rowAtomType arithmeticBaseTy m
  have h : LevelTyped m [] (inductionTerm prefixSignature.succCode trueAtomTerm)
      ((inductionStatement 0 (repeatInvariant M G)).readerType A) := by
    apply inductionStatementLevelTyped A (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
    have eq := rowAtomTypeStable arithmeticBaseTy (i:=0) (n:=m) (s:=0) (Nat.zero_le _) (by decide)
    change LevelTyped m [] trueAtomTerm (rowAtomType arithmeticBaseTy m 0)
    rw [eq]
    exact trueAtomLevelTyped m
  exact .lam (natAtLevel m) (.lam (natAtLevel m) (h.closedInContext _))

theorem closedInductionReal (m : Nat) (M G : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((repeatInductionClosed M G).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) closedInductionProgram [] := by
  apply evalNumLam
  intro u
  apply evalNumLam
  intro a
  exact inductionStatementReal Mdl.op R _ 0 (repeatInvariant M G)
    (numExtend a (numExtend u ν)) Mdl.signature.succCode trueAtomTerm Mdl.signature.succCorrect
    (fun i E => Mdl.signature.expandedSuccReal Mdl.external R m i E) _

def repeatGlobalProgram (m : Nat) (M G : Formula) : ParameterFreeReaders.Term :=
  (repeatGlobalSource M G).linked [(repeatBaseAxiom m).program,(repeatStepAxiom m).program,closedInductionProgram]

theorem repeatGlobalProgramLevel (m : Nat) (M G : Formula) :
    LevelTyped m [] (repeatGlobalProgram m M G)
      ((repeatGlobalStatement M G).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (repeatGlobalSource M G).linkedLevelTyped (repeatGlobalSourceNeed M G)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨(repeatBaseAxiom m).programLevelTyped,(repeatStepAxiom m).programLevelTyped,
    closedInductionLevel m M G,True.intro⟩

theorem repeatGlobalProgramReal (m : Nat) (M G : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((repeatGlobalStatement M G).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (repeatGlobalProgram m M G) [] := by
  apply (repeatGlobalSource M G).linkedReal (repeatGlobalSourceNeed M G)
  exact ⟨Mdl.axiomReal (repeatBaseAxiom m) (by prefix_bounded) R ν,Mdl.axiomReal (repeatStepAxiom m) (by prefix_bounded) R ν,
    closedInductionReal m M G Mdl R ν,True.intro⟩

#print axioms repeatGlobalSource
#print axioms repeatGlobalProgramLevel
#print axioms repeatGlobalProgramReal

end ParameterFreeReaders.ObjectID
