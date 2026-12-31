import ParameterFreeReaders.FormulaStability
import ParameterFreeReaders.ChronologicalCPS

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

/-- The literal object row operator orders the two predecessor
premises as L then B, whereas the intrinsic Church row orders them as
B then L. These explicit term adapters implement the exchange. -/
def HReverse (B L Y : Ty) : Ty :=
  .arr .nat (.arr L (.arr B Y))
def CReverse (B L Y : Ty) : Ty :=
  .arr .nat (.arr B (.arr (HReverse B L Y) Y))

def rowClosureTerm : Term :=
  .lam (.lam (.lam (app3 closureTerm (.var 2) (.var 1)
    (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1))))))))

/-- Stability is supplied by one closed explicitly compiled term.
The conclusion retains the numerical universal required by the
literal leastness axiom. -/
def rowLeastnessTerm (st : Term) : Term :=
  let flip := Term.lam (.lam (.lam (app3 (.var 5) (.var 2) (.var 1)
    (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1))))))))
  .lam (.lam (.lam (app3 leastnessTerm st flip (.var 0))))

theorem rowClosureTyped {B L : Ty}
    (bc : B.closedAt 0) (lc : L.closedAt 0)
    (bp : B.parameterFree) (lp : L.parameterFree) :
    Typed [] rowClosureTerm (CReverse B L (W B L)) := by
  let Y := W B L
  let Γ := [HReverse B L Y,B,.nat]
  have yp : Y.parameterFree := J_pf (P_pf bc lc bp lp)
  have hp : (HReverse B L Y).parameterFree := ⟨True.intro,lp,bp,yp⟩
  have pred : Typed Γ (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1)))))
      (H B L Y) :=
    .lam True.intro (.lam bp (.lam lp (.app (.app (.app (.var rfl hp)
      (.var rfl True.intro)) (.var rfl lp)) (.var rfl bp))))
  exact .lam True.intro (.lam bp (.lam hp
    (.app (.app (.app ((closureTyped bc lc bp lp).closedInContext Γ)
      (.var rfl True.intro)) (.var rfl bp)) pred)))

theorem rowLeastnessTyped {B L A : Ty} {st : Term}
    (bc : B.closedAt 0) (lc : L.closedAt 0) (bp : B.parameterFree)
    (lp : L.parameterFree) (ap : A.parameterFree)
    (hst : Typed [] st (.arr (J A) A)) :
    Typed [] (rowLeastnessTerm st) (.arr (CReverse B L A) (.arr .nat (.arr (W B L) A))) := by
  let Y := W B L
  let Γ := [Y,.nat,CReverse B L A]
  have yp : Y.parameterFree := J_pf (P_pf bc lc bp lp)
  have hp : (HReverse B L A).parameterFree := ⟨True.intro,lp,bp,ap⟩
  have hc : (H B L A).parameterFree := H_pf bp lp ap
  have cp : (CReverse B L A).parameterFree := ⟨True.intro,bp,hp,ap⟩
  let Γh := H B L A::B::Ty.nat::Γ
  have flipPred : Typed Γh
      (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1)))))
      (HReverse B L A) :=
    .lam True.intro (.lam lp (.lam bp
      (.app (.app (.app (.var rfl hc) (.var rfl True.intro))
        (.var rfl bp)) (.var rfl lp))))
  have flipStep : Typed Γ
      (.lam (.lam (.lam (app3 (.var 5) (.var 2) (.var 1)
        (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1)))))))))
      (C B L A) :=
    .lam True.intro (.lam bp (.lam hc
      (.app (.app (.app (.var rfl cp) (.var rfl True.intro)) (.var rfl bp)) flipPred)))
  exact .lam cp (.lam True.intro (.lam yp
    (.app (.app (.app ((leastnessTyped bc lc bp lp ap).closedInContext Γ)
      (hst.closedInContext Γ)) flipStep) (.var rfl yp))))

def HRev (op : Op) (B : Nat → Candidate) (L : Nat → Nat → Candidate)
    (Y : Nat → Candidate) (v : Nat) : Candidate :=
  NumAll op (fun u => Arr op (L u v) (Arr op (B u) (Y u)))

def CRev (op : Op) (B : Nat → Candidate) (L : Nat → Nat → Candidate)
    (Y : Nat → Candidate) : Candidate :=
  NumAll op (fun v => Arr op (B v) (Arr op (HRev op B L Y v) (Y v)))

theorem rowClosureReal (op : Op) (R : Candidate)
    (B : Nat → Candidate) (L : Nat → Nat → Candidate) (e : List Value) :
    RealComp op (CRev op B L (W op R B L)) rowClosureTerm e := by
  unfold rowClosureTerm CRev
  apply evalNumLam
  intro v
  apply evalLam
  intro b hb
  apply evalLam
  intro h hh
  apply evalApp
  · apply evalApp
    · exact evalNumApp (closureRealIn _ op R B L) (.var rfl)
    · exact evalVar rfl hb
  · apply evalNumLam
    intro u
    apply evalLam
    intro b' hb'
    apply evalLam
    intro l hl
    apply evalApp
    · exact evalApp (evalNumApp (evalVar rfl hh) (.var rfl)) (evalVar rfl hl)
    · exact evalVar rfl hb'

theorem rowLeastnessReal (op : Op) (R : Candidate)
    (B : Nat → Candidate) (L : Nat → Nat → Candidate) (F : Nat → Candidate)
    (st : Term) (hs : ∀ E, RealComp op (StableAll op R F) st E) (e : List Value) :
    RealComp op (Arr op (CRev op B L F) (NumAll op (fun v => Arr op (W op R B L v) (F v))))
      (rowLeastnessTerm st) e := by
  unfold rowLeastnessTerm
  apply evalLam
  intro step hstep
  apply evalNumLam
  intro v
  apply evalLam
  intro w hw
  apply evalApp
  · apply evalApp
    · exact evalApp (leastnessRealIn _ op R B L F v) (hs _)
    · apply evalNumLam
      intro x
      apply evalLam
      intro b hb
      apply evalLam
      intro h hh
      apply evalApp
      · exact evalApp (evalNumApp (evalVar rfl hstep) (.var rfl)) (evalVar rfl hb)
      · apply evalNumLam
        intro u
        apply evalLam
        intro l hl
        apply evalLam
        intro b' hb'
        apply evalApp
        · exact evalApp (evalNumApp (evalVar rfl hh) (.var rfl)) (evalVar rfl hb')
        · exact evalVar rfl hl
  · exact evalVar rfl hw

#print axioms rowClosureTyped
#print axioms rowLeastnessTyped
#print axioms rowClosureReal
#print axioms rowLeastnessReal

end ParameterFreeReaders.ObjectID
