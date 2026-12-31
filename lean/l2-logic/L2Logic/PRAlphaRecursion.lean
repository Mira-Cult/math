import L2Logic.PRAlphaComposition

/-! Environment invariance of the exact Gödel-beta primitive recursion
constructor, including the different scopes of its initial, transition
and final graph witnesses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls PALogic.PRRepresentation

theorem alphaEnvEx (e : Nat→Term) (x n : Nat) (p : PALogic.Spec.PA.Form) :
    alphaEnv e (ofPA (.ex x p)) n=.ex0 n (alphaEnv (updateEnv e x (.var n)) (ofPA p) (n+1)) := rfl
theorem alphaEnvBAll (e : Nat→Term) (x n : Nat) (t : Term) (p : PALogic.Spec.PA.Form) :
    alphaEnv e (ofPA (.bAll x t p)) n=.all0 n (.imp
      (.lt (.var n) (renameTerm (updateEnv e x (.var n)) t))
      (alphaEnv (updateEnv e x (.var n)) (ofPA p) (n+1))) := by
  simp [PALogic.Spec.PA.Form.bAll,ofPA,alphaEnv,renameTerm,updateEnv]

def Protected (env original : Nat→Term) (lo : Nat) : Prop :=
  ∀ v<lo,env v=original v

theorem Protected.extend {e o : Nat→Term} {lo x : Nat} (h : Protected e o lo) (lx : lo≤x) (t : Term) :
    Protected (updateEnv e x t) o lo := by
  intro v hv
  have e' : v≠x:=by omega
  simp [updateEnv,e',h v hv]

theorem Protected.rename {e o : Nat→Term} {lo : Nat} (h : Protected e o lo) (t : Term)
    (ht : ∀ v∈t.vars,v<lo) : renameTerm e t=renameTerm o t :=
  renameTermCongr _ (fun v hv=>h v (ht v hv))

theorem alphaRec {m : Nat}
    {cb : (Fin m→Term)→Term→PALogic.Spec.PA.Form}
    {cs : (Fin (m+2)→Term)→Term→PALogic.Spec.PA.Form}
    (hb : GraphAlpha cb) (hs : GraphAlpha cs) :
    GraphAlpha (recSyntax cb cs) := by
  intro ts ts' out out' e e' n ha ho
  let l:=bound ts out
  let l':=bound ts' out'
  let B:=Term.var l
  let C:=Term.var (l+1)
  let I:=Term.var (l+2)
  let U:=Term.var (l+3)
  let V:=Term.var (l+4)
  let B':=Term.var l'
  let C':=Term.var (l'+1)
  let I':=Term.var (l'+2)
  let U':=Term.var (l'+3)
  let V':=Term.var (l'+4)
  let E:=updateEnv (updateEnv e l (.var n)) (l+1) (.var (n+1))
  let E':=updateEnv (updateEnv e' l' (.var n)) (l'+1) (.var (n+1))
  let EI:=updateEnv E (l+2) (.var (n+2))
  let EI':=updateEnv E' (l'+2) (.var (n+2))
  let EU:=updateEnv EI (l+3) (.var (n+3))
  let EU':=updateEnv EI' (l'+3) (.var (n+3))
  let EV:=updateEnv EU (l+4) (.var (n+4))
  let EV':=updateEnv EU' (l'+4) (.var (n+4))
  let E0:=updateEnv E (l+3) (.var (n+2))
  let E0':=updateEnv E' (l'+3) (.var (n+2))
  have pe : Protected E e l:=(Protected.extend ((fun _ _=>rfl) : Protected e e l) (Nat.le_refl _) _).extend (by omega) _
  have pe' : Protected E' e' l':=(Protected.extend ((fun _ _=>rfl) : Protected e' e' l') (Nat.le_refl _) _).extend (by omega) _
  have pi : Protected EI e l:=pe.extend (by omega) _
  have pi' : Protected EI' e' l':=pe'.extend (by omega) _
  have pu : Protected EU e l:=pi.extend (by omega) _
  have pu' : Protected EU' e' l':=pi'.extend (by omega) _
  have pv : Protected EV e l:=pu.extend (by omega) _
  have pv' : Protected EV' e' l':=pu'.extend (by omega) _
  have p0 : Protected E0 e l:=pe.extend (by omega) _
  have p0' : Protected E0' e' l':=pe'.extend (by omega) _
  have arg (F F' : Nat→Term) (p : Protected F e l) (p' : Protected F' e' l') (i : Fin (m+1)) :
      renameTerm F (ts i)=renameTerm F' (ts' i) := by
    rw [p.rename _ (boundArg ts out i),p'.rename _ (boundArg ts' out' i)]
    exact ha i
  have output : renameTerm EU out=renameTerm EU' out' := by
    rw [pu.rename _ (boundOut ts out),pu'.rename _ (boundOut ts' out')]
    exact ho
  let rest : Fin m→Term:=fun i=>ts i.succ
  let rest' : Fin m→Term:=fun i=>ts' i.succ
  let stepArgs : Fin (m+2)→Term:=Fin.cases U (Fin.cases I rest)
  let stepArgs' : Fin (m+2)→Term:=Fin.cases U' (Fin.cases I' rest')
  have beta0 : alphaEnv E0 (ofPA (betaForm B C .zero U)) (n+3)=
      alphaEnv E0' (ofPA (betaForm B' C' .zero U')) (n+3) := by
    apply betaAlphaAgreement
    · simp [B,C,U,B',C',U',E0,E0',E,E',renameTerm,updateEnv]
    · have h:=boundEleven ts out
      simp [B,C,U,Term.vars]; omega
    · have h:=boundEleven ts' out'
      simp [B',C',U',Term.vars]; omega
  have b0 := hb rest rest' U U' E0 E0' (n+3)
    (fun i=>arg E0 E0' p0 p0' i.succ)
    (by simp [U,U',E0,E0',renameTerm,updateEnv])
  have betaI : alphaEnv EV (ofPA (betaForm B C I U)) (n+5)=
      alphaEnv EV' (ofPA (betaForm B' C' I' U')) (n+5) := by
    apply betaAlphaAgreement
    · simp [B,C,I,U,B',C',I',U',EV,EV',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · have h:=boundEleven ts out
      simp [B,C,I,U,Term.vars]; omega
    · have h:=boundEleven ts' out'
      simp [B',C',I',U',Term.vars]; omega
  have betaNext : alphaEnv EV (ofPA (betaForm B C (.succ I) V)) (n+5)=
      alphaEnv EV' (ofPA (betaForm B' C' (.succ I') V')) (n+5) := by
    apply betaAlphaAgreement
    · simp [B,C,I,V,B',C',I',V',EV,EV',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · have h:=boundEleven ts out
      simp [B,C,I,V,Term.vars]; omega
    · have h:=boundEleven ts' out'
      simp [B',C',I',V',Term.vars]; omega
  have steps (i : Fin (m+2)) : renameTerm EV (stepArgs i)=renameTerm EV' (stepArgs' i) := by
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
    · simp [stepArgs,stepArgs',U,U',EV,EV',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · change renameTerm EV I=renameTerm EV' I'
      simp [I,I',EV,EV',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · exact arg EV EV' pv pv' k.succ
  have bst := hs stepArgs stepArgs' V V' EV EV' (n+5) steps
    (by simp [V,V',EV,EV',renameTerm,updateEnv])
  have betaLast : alphaEnv EU (ofPA (betaForm B C I U)) (n+4)=
      alphaEnv EU' (ofPA (betaForm B' C' I' U')) (n+4) := by
    apply betaAlphaAgreement
    · simp [B,C,I,U,B',C',I',U',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · have h:=boundEleven ts out
      simp [B,C,I,U,Term.vars]; omega
    · have h:=boundEleven ts' out'
      simp [B',C',I',U',Term.vars]; omega
  -- Compare the three blocks separately in their actual canonical
  -- environment.  The target recursion syntax remains unchanged.
  have startEq : alphaEnv E (ofPA (.ex (l+3) (.and (betaForm B C .zero U) (cb rest U)))) (n+2)=
      alphaEnv E' (ofPA (.ex (l'+3) (.and (betaForm B' C' .zero U') (cb rest' U')))) (n+2) := by
    rw [alphaEnvEx,alphaEnvEx]
    change L2.Form.ex0 (n+2) (alphaEnv E0 (ofPA (.and (betaForm B C .zero U) (cb rest U))) (n+3))=
      L2.Form.ex0 (n+2) (alphaEnv E0' (ofPA (.and (betaForm B' C' .zero U') (cb rest' U'))) (n+3))
    rw [alphaEnvAnd,alphaEnvAnd,beta0,b0]
  have moveEq : alphaEnv E (ofPA (.bAll (l+2) (ts 0)
      (.ex (l+3) (.ex (l+4) (.and (betaForm B C I U) (.and (betaForm B C (.succ I) V) (cs stepArgs V))))))) (n+2)=
      alphaEnv E' (ofPA (.bAll (l'+2) (ts' 0)
      (.ex (l'+3) (.ex (l'+4) (.and (betaForm B' C' I' U') (.and (betaForm B' C' (.succ I') V') (cs stepArgs' V'))))))) (n+2) := by
    rw [alphaEnvBAll,alphaEnvBAll]
    change L2.Form.all0 (n+2) (.imp (.lt (.var (n+2)) (renameTerm EI (ts 0)))
      (alphaEnv EI (ofPA (.ex (l+3) (.ex (l+4) (.and (betaForm B C I U) (.and (betaForm B C (.succ I) V) (cs stepArgs V)))))) (n+3))) =
      L2.Form.all0 (n+2) (.imp (.lt (.var (n+2)) (renameTerm EI' (ts' 0)))
      (alphaEnv EI' (ofPA (.ex (l'+3) (.ex (l'+4) (.and (betaForm B' C' I' U') (.and (betaForm B' C' (.succ I') V') (cs stepArgs' V')))))) (n+3)))
    rw [arg EI EI' pi pi' 0]
    rw [alphaEnvEx,alphaEnvEx]
    change L2.Form.all0 (n+2) (.imp (.lt (.var (n+2)) (renameTerm EI' (ts' 0)))
      (.ex0 (n+3) (alphaEnv EU (ofPA (.ex (l+4) (.and (betaForm B C I U) (.and (betaForm B C (.succ I) V) (cs stepArgs V))))) (n+4)))) =
      L2.Form.all0 (n+2) (.imp (.lt (.var (n+2)) (renameTerm EI' (ts' 0)))
      (.ex0 (n+3) (alphaEnv EU' (ofPA (.ex (l'+4) (.and (betaForm B' C' I' U') (.and (betaForm B' C' (.succ I') V') (cs stepArgs' V'))))) (n+4))))
    rw [alphaEnvEx,alphaEnvEx]
    change L2.Form.all0 (n+2) (.imp (.lt (.var (n+2)) (renameTerm EI' (ts' 0)))
      (.ex0 (n+3) (.ex0 (n+4) (alphaEnv EV (ofPA (.and (betaForm B C I U) (.and (betaForm B C (.succ I) V) (cs stepArgs V)))) (n+5))))) =
      L2.Form.all0 (n+2) (.imp (.lt (.var (n+2)) (renameTerm EI' (ts' 0)))
      (.ex0 (n+3) (.ex0 (n+4) (alphaEnv EV' (ofPA (.and (betaForm B' C' I' U') (.and (betaForm B' C' (.succ I') V') (cs stepArgs' V')))) (n+5)))))
    simp only [alphaEnvAnd]
    rw [betaI,betaNext,bst]
  have lastEq : alphaEnv E (ofPA (.ex (l+2) (.ex (l+3) (.and (.eq I (ts 0))
      (.and (betaForm B C I U) (.eq U out)))))) (n+2)=
      alphaEnv E' (ofPA (.ex (l'+2) (.ex (l'+3) (.and (.eq I' (ts' 0))
      (.and (betaForm B' C' I' U') (.eq U' out')))))) (n+2) := by
    rw [alphaEnvEx,alphaEnvEx]
    change L2.Form.ex0 (n+2) (alphaEnv EI (ofPA (.ex (l+3) (.and (.eq I (ts 0))
      (.and (betaForm B C I U) (.eq U out))))) (n+3)) =
      L2.Form.ex0 (n+2) (alphaEnv EI' (ofPA (.ex (l'+3) (.and (.eq I' (ts' 0))
      (.and (betaForm B' C' I' U') (.eq U' out'))))) (n+3))
    rw [alphaEnvEx,alphaEnvEx]
    change L2.Form.ex0 (n+2) (.ex0 (n+3) (alphaEnv EU (ofPA (.and (.eq I (ts 0))
      (.and (betaForm B C I U) (.eq U out)))) (n+4))) =
      L2.Form.ex0 (n+2) (.ex0 (n+3) (alphaEnv EU' (ofPA (.and (.eq I' (ts' 0))
      (.and (betaForm B' C' I' U') (.eq U' out')))) (n+4)))
    simp only [alphaEnvAnd,ofPA,alphaEnv]
    rw [betaLast,arg EU EU' pu pu' 0,output]
    simp [I,I',U,U',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
  -- Unfold only the outer source binder block.
  simp only [recSyntax]
  change alphaEnv e (ofPA (.ex l (.ex (l+1) (.and
    (.ex (l+3) (.and (betaForm B C .zero U) (cb rest U)))
    (.and (.bAll (l+2) (ts 0) (.ex (l+3) (.ex (l+4) (.and (betaForm B C I U)
      (.and (betaForm B C (.succ I) V) (cs stepArgs V))))))
      (.ex (l+2) (.ex (l+3) (.and (.eq I (ts 0)) (.and (betaForm B C I U) (.eq U out)))))))))) n =
    alphaEnv e' (ofPA (.ex l' (.ex (l'+1) (.and
    (.ex (l'+3) (.and (betaForm B' C' .zero U') (cb rest' U')))
    (.and (.bAll (l'+2) (ts' 0) (.ex (l'+3) (.ex (l'+4) (.and (betaForm B' C' I' U')
      (.and (betaForm B' C' (.succ I') V') (cs stepArgs' V'))))))
      (.ex (l'+2) (.ex (l'+3) (.and (.eq I' (ts' 0)) (.and (betaForm B' C' I' U') (.eq U' out')))))))))) n
  rw [alphaEnvEx,alphaEnvEx]
  rw [alphaEnvEx,alphaEnvEx]
  simp only [alphaEnvAnd]
  change _ = _
  -- The source recursor uses the same B,C witnesses throughout.
  rw [startEq,moveEq,lastEq]

#print axioms alphaRec
end L2Logic.ACA0.Context
