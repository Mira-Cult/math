import SourceProofTransport.Source.StockIndOuterShell
import SourceProofTransport.Source.StockFiniteFormulaType
import SourceProofTransport.Source.StockPA6NumberTotal
import SourceProofTransport.Source.StockShapeWell

/-! Generic stationary branches of the actual symbolic Ind template.
Only typed authored matrix and signed outer base/step rows are needed.
No covariance answers or final proof audits enter either derivation. -/
namespace StockIndStationaryGeneral
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockIndMatrixEnvelope StockIndOuterShell StockIndPrepareTotal StockIndCovFrameWitness
open StockLocalNumberCheck StockTesterGoodGuards StockShapeWell
open StockPALeavesSymbolicThree (impF impT rightF leftT stepBody numberZero)
open StockPALeavesSymbolicSix (rightT stepRaw)
open StockTheoryLeafEnvelope (Request)

theorem actualYes {k : Nat} (r : Request) (P S Z : E)
    (hk : 1 < k) (scope : OK k [0] P .fm) :
    (yes r P S Z).check k (rightT (Guard P) (callA r P S Z) (StockIndOuterShell.V r P S Z)) = true := by
  let C := rightT (Guard P) (callA r P S Z) (V r P S Z)
  let a := sample r P S Z
  let n := na r P S Z
  let p := pa r P S Z
  let D := pos n::pos p::pos (.conj n p)::C
  have az : OK k [] a (.obj 0) := .p (by omega)
  have ty : OK k [] p .fm := plugGround scope az
  have posP : pos p ∈ D := List.Mem.tail _ (List.Mem.head _)
  have negP : neg p ∈ D := by
    unfold D C StockIndOuterShell.V H rightT rightF
    simp only [List.cons_append,List.nil_append]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  have ident := StockCanonicalSpec.identity_check ty posP negP
  have mem : pos (.ap (W P) a) ∈ C := List.Mem.head _
  have branch : (Tree.andT n p (StockCanonicalSpec.identity p D)).check k
      (pos (.conj n p)::C) = true :=
    StockLocalNumberCheck.andTChecked (List.Mem.head _) ident
  have opened : E.plug a 0 (WBody P) = .conj n p := StockIndDirectionShell.opens P a trivial
  change (decide (pos (.ap (W P) a) ∈ C) &&
    (Tree.andT n p (StockCanonicalSpec.identity p D)).check k
    (pos (E.plug a 0 (WBody P))::C)) = true
  simp only [opened,decide_eq_true mem,branch,Bool.and_self]

def stepHole (P : E) (C : Br) := E.p 0 (bound (neg (stepBody (W P))::C))

theorem actualStep {k : Nat} (ν : Names) (P S : E) (C : Br)
    (hk : 1 < k) (scope : OK k [0] P .fm)
    (principal : neg (.induct (W P)) ∈ C)
    (zero : pos (instBody P .zero) ∈ C)
    (succ : pos (Step P S) ∈ C)
    (inst : let a := stepHole P C
      instBody (E.arr (.number (.slot 0)) (.arr P S)) a =
        .arr (.number a) (.arr (instBody P a) (instBody P (.succ a)))) :
    ∃ t, stepCase ν P S C = some t ∧ t.check k C = true := by
  let W' := W P
  let body := WBody P
  let z := E.ap W' .zero
  let G := neg (stepBody W')::C
  let j := bound G
  let a := E.p 0 j
  let wa := E.ap W' a
  let ws := E.ap W' (.succ a)
  let n := E.number a
  let p := instBody P a
  let ns := E.number (.succ a)
  let ps := instBody P (.succ a)
  let old := E.arr (.number (.slot 0)) (.arr P S)
  let actual := E.arr n (.arr p ps)
  let F := [neg (.conj ns ps),pos n,pos p,pos (.conj n p)] ++ rightF wa ws (neg (.arr wa ws)::G)
  let Z := instBody P .zero
  let D := neg (.conj (.number .zero) Z)::neg z::C
  let doneZ : Tree := .andF (.number .zero) Z (numberZero (neg (.number .zero)::D))
    (StockCanonicalSpec.identity Z (neg Z::D))
  let doneN := StockScopedNumber.number (StockScopedNumber.openNat ν a) (.succ (.var 0)) (neg ns::F)
  let V' := pos actual::neg ps::F
  let Pstep := E.arr p ps
  let ng := StockCanonicalSpec.identity n (leftT n Pstep V')
  let H' := rightT n Pstep V'
  let qp := StockCanonicalSpec.identity p (leftT p ps H')
  let qs := StockCanonicalSpec.identity ps (rightT p ps H')
  let q := Tree.allT 0 old a (impT n Pstep ng (impT p ps qp qs))
  have k0 : 0 < k := by omega
  have aOK : OK k [] a (.obj 0) := .p k0
  have WOK : OK k [] W' (.obj 1) := .abs hk (.conj
    (StockFiniteFormulaType.number hk (.slot rfl k0)) scope)
  have zOK : OK k [] Z .fm := plugGround scope (.zero k0)
  have pOK : OK k [] p .fm := plugGround scope aOK
  have psOK : OK k [] ps .fm := plugGround scope (.succ aOK)
  have nOK : OK k [] n .fm := StockFiniteFormulaType.number hk aOK
  have zid : (StockCanonicalSpec.identity Z (neg Z::D)).check k (neg Z::D) = true :=
    StockCanonicalSpec.identity_check zOK (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ zero))) (List.Mem.head _)
  have Nzero : (numberZero (neg (.number .zero)::D)).check k (neg (.number .zero)::D) = true :=
    StockPA6NumberTotal.numberChecked hk .zero (List.Mem.head _)
  have zC : doneZ.check k D = true := andFChecked (List.Mem.head _) Nzero zid
  have zOpen : E.plug .zero 0 body = .conj (.number .zero) Z := StockIndDirectionShell.opens P .zero trivial
  have zFinal : (Tree.betaF 0 body .zero doneZ).check k (neg z::C) = true := by
    change (decide (neg z ∈ neg z::C) && doneZ.check k (neg (E.plug .zero 0 body)::neg z::C)) = true
    rw [zOpen]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (List.Mem.head _),zC⟩
  have oldN : pos n ∈ neg ns::F := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have checkN : doneN.check k (neg ns::F) = true := by
    change (StockPALeavesSymbolicSix.number (neg ns::F) (.succ (.p 0 j))).check k (neg ns::F) = true
    exact StockPA6NumberTotal.numberChecked hk (.succ (.var j oldN)) (List.Mem.head _)
  have ngOK : ng.check k (leftT n Pstep V') = true :=
    StockCanonicalSpec.identity_check nOK (by simp [leftT,V',F]) (List.Mem.head _)
  have qpOK : qp.check k (leftT p ps H') = true :=
    StockCanonicalSpec.identity_check pOK (by simp [leftT,H',rightT,V',F]) (List.Mem.head _)
  have qsOK : qs.check k (rightT p ps H') = true :=
    StockCanonicalSpec.identity_check psOK (List.Mem.head _) (by simp [H',rightT,V'])
  have qa : (impT p ps qp qs).check k H' = true :=
    impTChecked (List.Mem.head _) qpOK qsOK
  have qb : (impT n Pstep ng (impT p ps qp qs)).check k V' = true :=
    impTChecked (List.Mem.head _) ngOK qa
  have keepStep : pos (.all 0 old) ∈ neg ps::F := by
    exact List.mem_append_right [neg ps,neg (.conj ns ps),pos n,pos p,pos (.conj n p),neg ws,
      pos wa,pos (.neg ws),pos (.conj wa (.neg ws)),neg (.arr wa ws),neg (stepBody W')] succ
  have qOK : q.check k (neg ps::F) = true := by
    unfold q
    apply allTChecked keepStep aOK
    change (impT n Pstep ng (impT p ps qp qs)).check k (pos (instBody old a)::neg ps::F) = true
    rw [show instBody old a = actual from inst]
    exact qb
  have second : (Tree.andF ns ps doneN q).check k F = true := andFChecked (List.Mem.head _) checkN qOK
  let B := rightF wa ws (neg (.arr wa ws)::G)
  have aOpen : E.plug a 0 body = .conj n p := StockIndDirectionShell.opens P a trivial
  have sOpen : E.plug (.succ a) 0 body = .conj ns ps := StockIndDirectionShell.opens P (.succ a) trivial
  have negativeCall : neg ws ∈ pos n::pos p::pos (.conj n p)::B := by simp [B,rightF]
  have sCase : (Tree.betaF 0 body (.succ a) (.andF ns ps doneN q)).check k
      (pos n::pos p::pos (.conj n p)::B) = true := by
    change (decide (neg ws ∈ pos n::pos p::pos (.conj n p)::B) &&
      (Tree.andF ns ps doneN q).check k (neg (E.plug (.succ a) 0 body)::pos n::pos p::pos (.conj n p)::B)) = true
    rw [sOpen]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true negativeCall,second⟩
  have conjCase : (Tree.andT n p (.betaF 0 body (.succ a) (.andF ns ps doneN q))).check k
      (pos (.conj n p)::B) = true := andTChecked (List.Mem.head _) sCase
  have aCase : (Tree.betaT 0 body a (.andT n p (.betaF 0 body (.succ a) (.andF ns ps doneN q)))).check k B = true := by
    change (decide (pos wa ∈ B) &&
      (Tree.andT n p (.betaF 0 body (.succ a) (.andF ns ps doneN q))).check k (pos (E.plug a 0 body)::B)) = true
    rw [aOpen]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (List.Mem.tail _ (List.Mem.head _)),conjCase⟩
  let bodyCase := impF wa ws (.betaT 0 body a (.andT n p (.betaF 0 body (.succ a) (.andF ns ps doneN q))))
  have mainAt : bodyCase.check k (neg (.arr wa ws)::G) = true :=
    StockCanonicalSpec.impF_check (List.Mem.head _) aCase
  have wCl : ClosedAt 0 W' := closedOfOK WOK
  have stepOpen : E.plug a 0 (stepRaw W') = .arr wa ws := by
    simp [stepRaw,wa,ws,E.arr,E.plug,closedUp wCl,closedPlug wCl a]
  let f := Tree.fresh 0 (stepRaw W') j bodyCase
  have right : f.check k G = true := by
    unfold f
    apply freshChecked (List.Mem.head _) (Nat.le_refl _)
    change bodyCase.check k (neg (E.plug a 0 (stepRaw W'))::G) = true
    rw [stepOpen]
    exact mainAt
  let output := Tree.andF z (stepBody W') (.betaF 0 body .zero doneZ) f
  have checked : output.check k C = true := andFChecked principal zFinal right
  refine ⟨output,?_,checked⟩
  unfold stepCase
  change (if instBody old a ≠ actual then none else some output) = _
  rw [ite_eq_right (fun neg => neg inst)]


theorem originalStationary (r : Request) (a : Fm) (hk : 1 < r.context.length)
    (scope : a.wf (r.context.push .nat) = true) :
    let ν := StockTheoryLeafEnvelope.nominal r.scope
    let P := form (enter ν .nat) a
    let S := form (enter ν .nat) a.substSucc
    let Z := form ν (a.subst .nat 0 (.num .zero))
    let C := neg (.induct (W P))::invRoof r P S Z
    (OK r.context.length [] (W P) (.obj 1)) ∧
      ((yes r P S Z).check r.context.length
        (rightT (Guard P) (callA r P S Z) (StockIndOuterShell.V r P S Z)) = true) ∧
      ∃ T, stepCase ν P S C = some T ∧ T.check r.context.length C = true := by
  let ν := StockTheoryLeafEnvelope.nominal r.scope
  let P := form (enter ν .nat) a
  let S := form (enter ν .nat) a.substSucc
  let Z := form ν (a.subst .nat 0 (.num .zero))
  let C := neg (.induct (W P))::invRoof r P S Z
  let k := r.context.length
  have k0 : 0 < k := by change 1 < k at hk; omega
  have names : StockFiniteFormulaType.Fits k [] r.context ν := by
    intro t i fit _
    obtain ⟨n,e⟩ := StockKnownNumberTotal.nominalGround r.scope t i
    change OK k [] (StockTheoryLeafEnvelope.nominal r.scope t i) (.obj t.level)
    rw [e]
    exact .p (of_decide_eq_true fit)
  have to : OK k [0] P .fm :=
    (names.enter (s := .nat) k0).form hk (Ctx.push_length r.context .nat) scope
  have w := (show OK k [] (W P) (.obj 1) from .abs hk (.conj
    (StockFiniteFormulaType.number hk (.slot rfl k0)) to))
  have positiveZ : pos (instBody P .zero) ∈ C := by
    rw [groundBase ν (groundNominal r) a]
    exact StockLinkedNumberTotal.memAt (show C[14]? = some (pos Z) from rfl)
  have positiveS : pos (Step P S) ∈ C :=
    StockLinkedNumberTotal.memAt (show C[10]? = some (pos (Step P S)) from rfl)
  exact ⟨w,actualYes r P S Z hk to,actualStep ν P S C hk to (List.Mem.head _) positiveZ positiveS
    (groundStep ν (groundNominal r) (stepHole P C) trivial a)⟩

end StockIndStationaryGeneral
