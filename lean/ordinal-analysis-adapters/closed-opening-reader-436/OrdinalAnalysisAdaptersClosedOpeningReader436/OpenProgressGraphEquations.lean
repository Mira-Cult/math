import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressGraphModel
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol

include parity in
theorem thresholdGraphParity (w : Nat) : GraphParity (thresholdTruth R base 1 w) := by
  intro n p y xs hxs
  have h : graphSymbol p≠1 := by unfold graphSymbol;omega
  unfold thresholdTruth
  simp only [h,↓reduceIte]
  exact parity p y xs hxs

def uniformGraphAtomTrue {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm)
    (hxs : xs.length=n) (hv : ∀ env,y.eval env=p.eval (PRSource.valuation xs env n)) :
    ParametricProof B (thresholdTruth R base 1) [graphAtom p xs y] :=
  .arithmetic _ _ _ (fun w env=>(thresholdGraphParity (R:=R) parity w p _ _
    (by simp [hxs])).mpr (hv env))

theorem evalGraphAtom {n : Nat} (p : PR n) (xs : List NTerm) (t : NTerm)
    (ρ : Nat→M) (values : Fin n→M) (h : xs.map (fun z=>s.termValue ES HE z ρ)=List.ofFn values) :
    s.Eval ES HE (graphAtom p xs t) ρ↔modelGraph parity s p values (s.termValue ES HE t ρ) := by
  unfold graphAtom modelGraph
  rw [s.evalArith]
  simp only [List.map_cons,h]

theorem modelZero {n : Nat} (xs : Fin n→M) :
    modelEval parity s (.zero : PR n) xs=s.zero ES HE := by
  let ρ := envWith parity s xs (s.zero ES HE) (s.zero ES HE)
  have d := uniformGraphAtomTrue (R:=R) (B:=B) parity (.zero : PR n) (vars n) (.num 0)
    (by simp [vars]) (fun _=>rfl)
  have h := s.evalProof ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  have e := (evalGraphAtom parity s (.zero : PR n) (vars n) (.num 0) ρ xs
    (varsValue parity s xs _ _)).mp h
  rw [s.termValueNum] at e
  exact ((modelEvalGraph parity s (.zero : PR n) xs _).mp e).symm

theorem modelProj {n : Nat} (i : Fin n) (xs : Fin n→M) :
    modelEval parity s (.proj i) xs=xs i := by
  let ρ := envWith parity s xs (s.zero ES HE) (s.zero ES HE)
  have d := uniformGraphAtomTrue (R:=R) (B:=B) parity (.proj i) (vars n) (.var i.val)
    (by simp [vars]) (by
      intro env
      simp [PR.eval,PRSource.valuation,vars,List.map_ofFn,Function.comp_def])
  have h := s.evalProof ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  have e := (evalGraphAtom parity s (.proj i) (vars n) (.var i.val) ρ xs
    (varsValue parity s xs _ _)).mp h
  rw [s.termValueVar] at e
  have hρ : ρ i.val=xs i := envWithArg parity s xs _ _ i
  rw [hρ] at e
  exact ((modelEvalGraph parity s (.proj i) xs _).mp e).symm

theorem modelSucc (xs : Fin 1→M) :
    modelEval parity s .succ xs=s.successor ES HE (xs 0) := by
  let ρ := envWith parity s xs (s.zero ES HE) (s.zero ES HE)
  have d := uniformGraphAtomTrue (R:=R) (B:=B) parity .succ [.var 0] (.shifted 0 0) rfl (fun _=>rfl)
  have h := s.evalProof ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  have hh : ([NTerm.var 0].map (fun t=>s.termValue ES HE t ρ))=List.ofFn xs := by
    simpa [vars,List.ofFn_succ] using varsValue parity s xs (s.zero ES HE) (s.zero ES HE)
  have e := (evalGraphAtom parity s .succ [.var 0] (.shifted 0 0) ρ xs hh).mp h
  change modelGraph parity s .succ xs (s.termValue ES HE (NTerm.var 0).succ ρ) at e
  rw [s.termValueSucc,s.termValueVar] at e
  have hρ : ρ 0=xs 0 := envWithArg parity s xs _ _ 0
  rw [hρ] at e
  exact ((modelEvalGraph parity s .succ xs _).mp e).symm

theorem modelRecZero {n : Nat} (b : PR n) (r : PR (n+2)) (xs : Fin n→M) :
    modelEval parity s (.recN b r) (Aperture.PRA.push (s.zero ES HE) xs)=modelEval parity s b xs := by
  let y := modelEval parity s b xs
  let ρ := envWith parity s xs y (s.zero ES HE)
  have d := recZeroClause (B:=emptyBank) (stableGraphParity parity) b r (vars n)
    (by simp [vars]) (.var n)
  have q := d.relabelParametric (B:=B) (truth:=thresholdTruth R base 1) eraseExternal
    (thresholdRelabel (R:=R) (base:=base))
  have q' : ParametricProof B (thresholdTruth R base 1)
      [graphAtom (.recN b r) (.num 0::vars n) (.var n),(graphAtom b (vars n) (.var n)).neg] := by
    simpa only [List.map_cons,List.map_nil,Formula.mapSymbolsNeg,relabelGraphAtom] using q
  obtain ⟨a,ha,h⟩:=s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation q') ρ
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
  have hy : s.termValue ES HE (.var n) ρ=y := by rw [s.termValueVar];exact envWithY parity s xs _ _
  rcases ha with e|e
  · subst a
    have hv : (.num 0::vars n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn (Aperture.PRA.push (s.zero ES HE) xs) := by
      simp only [List.map_cons,s.termValueNum,ρ,varsValue,List.ofFn_succ]
      rfl
    have g := (evalGraphAtom parity s (.recN b r) (.num 0::vars n) (.var n) ρ _ hv).mp h
    rw [hy] at g
    exact ((modelEvalGraph parity s _ _ _).mp g).symm
  · subst a
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    apply (evalGraphAtom parity s b (vars n) (.var n) ρ xs (varsValue parity s xs _ _)).mpr
    rw [hy]
    exact (modelEvalGraph parity s b xs y).mpr rfl

def envWith3 {n : Nat} (xs : Fin n→M) (k a y : M) (i : Nat) : M :=
  if h:i<n then xs ⟨i,h⟩ else if i=n then k else if i=n+1 then a else y

theorem envWith3Arg {n : Nat} (xs : Fin n→M) (k a y : M) (i : Fin n) :
    envWith3 parity s xs k a y i.val=xs i := by simp [envWith3,i.isLt]
theorem envWith3K {n : Nat} (xs : Fin n→M) (k a y : M) :
    envWith3 parity s xs k a y n=k := by simp [envWith3]
theorem envWith3A {n : Nat} (xs : Fin n→M) (k a y : M) :
    envWith3 parity s xs k a y (n+1)=a := by
  simp [envWith3,show ¬n+1<n by omega]
theorem envWith3Y {n : Nat} (xs : Fin n→M) (k a y : M) :
    envWith3 parity s xs k a y (n+2)=y := by
  unfold envWith3
  split <;> try omega
  split <;> try omega
  split <;> try omega
  rfl

theorem varsValue3 {n : Nat} (xs : Fin n→M) (k a y : M) :
    (vars n).map (fun t=>s.termValue ES HE t (envWith3 parity s xs k a y))=List.ofFn xs := by
  unfold vars
  rw [List.map_ofFn]
  congr 1
  funext i
  change s.termValue ES HE (.var i.val) (envWith3 parity s xs k a y)=xs i
  rw [s.termValueVar,envWith3Arg]

theorem modelRecSucc {n : Nat} (b : PR n) (r : PR (n+2)) (xs : Fin n→M) (k : M) :
    modelEval parity s (.recN b r) (Aperture.PRA.push (s.successor ES HE k) xs)=
      modelEval parity s r (Aperture.PRA.push (modelEval parity s (.recN b r) (Aperture.PRA.push k xs)) (Aperture.PRA.push k xs)) := by
  let a := modelEval parity s (.recN b r) (Aperture.PRA.push k xs)
  let y := modelEval parity s r (Aperture.PRA.push a (Aperture.PRA.push k xs))
  let ρ := envWith3 parity s xs k a y
  let kt : NTerm := .var n
  let av : NTerm := .var (n+1)
  let yt : NTerm := .var (n+2)
  have d := recSuccClause (B:=emptyBank) (stableGraphParity parity) b r (vars n)
    (by simp [vars]) kt av yt
  have q := d.relabelParametric (B:=B) (truth:=thresholdTruth R base 1) eraseExternal
    (thresholdRelabel (R:=R) (base:=base))
  have q' : ParametricProof B (thresholdTruth R base 1)
      [graphAtom (.recN b r) (kt.succ::vars n) yt,
        (graphAtom (.recN b r) (kt::vars n) av).neg,(graphAtom r (av::kt::vars n) yt).neg] := by
    simpa only [List.map_cons,List.map_nil,Formula.mapSymbolsNeg,relabelGraphAtom] using q
  have hk : s.termValue ES HE kt ρ=k := by
    unfold kt;rw [s.termValueVar];exact envWith3K parity s xs _ _ _
  have ha : s.termValue ES HE av ρ=a := by
    unfold av;rw [s.termValueVar];exact envWith3A parity s xs _ _ _
  have hy : s.termValue ES HE yt ρ=y := by
    unfold yt;rw [s.termValueVar];exact envWith3Y parity s xs _ _ _
  have hxs : (vars n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn xs :=
    varsValue3 parity s xs k a y
  have h1 : (kt.succ::vars n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn (Aperture.PRA.push (s.successor ES HE k) xs) := by
    rw [List.map_cons,s.termValueSucc,hk,hxs,List.ofFn_succ];rfl
  have h2 : (kt::vars n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn (Aperture.PRA.push k xs) := by
    rw [List.map_cons,hk,hxs,List.ofFn_succ];rfl
  have h3 : (av::kt::vars n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn (Aperture.PRA.push a (Aperture.PRA.push k xs)) := by
    rw [List.map_cons,ha,h2]
    conv_rhs => rw [List.ofFn_succ]
    rfl
  obtain ⟨z,hz,h⟩:=s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation q') ρ
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with e|e|e
  · subst z
    have g := (evalGraphAtom parity s (.recN b r) _ _ ρ _ h1).mp h
    rw [hy] at g
    exact ((modelEvalGraph parity s _ _ _).mp g).symm
  · subst z
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    apply (evalGraphAtom parity s (.recN b r) _ _ ρ _ h2).mpr
    rw [ha]
    exact (modelEvalGraph parity s _ _ _).mpr rfl
  · subst z
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    apply (evalGraphAtom parity s r _ _ ρ _ h3).mpr
    rw [hy]
    exact (modelEvalGraph parity s _ _ _).mpr rfl

def varsFrom (n m : Nat) : List NTerm := List.ofFn (fun i : Fin m=>.var (n+i.val))

def envComp {n m : Nat} (xs : Fin n→M) (ys : Fin m→M) (z : M) (i : Nat) : M :=
  if h : i<n then xs ⟨i,h⟩ else if h' : i<n+m then ys ⟨i-n,by omega⟩ else z

theorem envCompArg {n m : Nat} (xs : Fin n→M) (ys : Fin m→M) (z : M) (i : Fin n) :
    envComp parity s xs ys z i.val=xs i := by simp [envComp,i.isLt]

theorem envCompVal {n m : Nat} (xs : Fin n→M) (ys : Fin m→M) (z : M) (i : Fin m) :
    envComp parity s xs ys z (n+i.val)=ys i := by
  unfold envComp
  split
  · omega
  · split
    · apply congrArg ys
      apply Fin.ext
      simp
    · have := i.isLt
      omega

theorem envCompOut {n m : Nat} (xs : Fin n→M) (ys : Fin m→M) (z : M) :
    envComp parity s xs ys z (n+m)=z := by
  unfold envComp
  split <;> try omega
  split <;> try omega
  rfl

theorem modelComp {n m : Nat} (f : PR m) (args : Fin m→PR n) (xs : Fin n→M) :
    modelEval parity s (.comp f args) xs=
      modelEval parity s f (fun i=>modelEval parity s (args i) xs) := by
  let ys := fun i : Fin m=>modelEval parity s (args i) xs
  let z := modelEval parity s f ys
  let ρ := envComp parity s xs ys z
  let vals := varsFrom n m
  let out : NTerm := .var (n+m)
  have hvals : vals.length=m := by simp [vals,varsFrom]
  have d := compositionClause (B:=emptyBank) (stableGraphParity parity) f args (vars n) vals
    (by simp [vars]) hvals out
  have q := d.relabelParametric (B:=B) (truth:=thresholdTruth R base 1) eraseExternal
    (thresholdRelabel (R:=R) (base:=base))
  have q' : ParametricProof B (thresholdTruth R base 1)
      (graphAtom (.comp f args) (vars n) out :: (graphAtom f vals out).neg ::
        List.ofFn (fun i : Fin m=>(graphAtom (args i) (vars n) vals[i.val]).neg)) := by
    simpa only [List.map_cons,List.map_ofFn,Function.comp_def,Formula.mapSymbolsNeg,relabelGraphAtom] using q
  have hxs : (vars n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn xs := by
    unfold vars
    rw [List.map_ofFn]
    congr 1
    funext i
    change s.termValue ES HE (.var i.val) ρ=xs i
    rw [s.termValueVar]
    exact envCompArg parity s xs ys z i
  have hy : vals.map (fun t=>s.termValue ES HE t ρ)=List.ofFn ys := by
    unfold vals varsFrom
    rw [List.map_ofFn]
    congr 1
    funext i
    change s.termValue ES HE (.var (n+i.val)) ρ=ys i
    rw [s.termValueVar]
    exact envCompVal parity s xs ys z i
  have hz : s.termValue ES HE out ρ=z := by
    unfold out
    rw [s.termValueVar]
    exact envCompOut parity s xs ys z
  obtain ⟨a,ha,h⟩:=s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation q') ρ
  simp only [List.mem_cons,List.mem_ofFn] at ha
  rcases ha with e|e|⟨i,e⟩
  · subst a
    have g := (evalGraphAtom parity s (.comp f args) _ _ ρ xs hxs).mp h
    rw [hz] at g
    exact ((modelEvalGraph parity s _ _ _).mp g).symm
  · subst a
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    apply (evalGraphAtom parity s f _ _ ρ ys hy).mpr
    rw [hz]
    exact (modelEvalGraph parity s _ _ _).mpr rfl
  · subst a
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    apply (evalGraphAtom parity s (args i) _ _ ρ xs hxs).mpr
    have e : vals[i.val]=.var (n+i.val) := by simp [vals,varsFrom]
    rw [e,s.termValueVar]
    have ev : ρ (n+i.val)=ys i := envCompVal parity s xs ys z i
    rw [ev]
    exact (modelEvalGraph parity s _ _ _).mpr rfl

#print axioms modelComp
#print axioms modelRecZero
#print axioms modelRecSucc
#print axioms modelZero
#print axioms modelProj
#print axioms modelSucc
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
