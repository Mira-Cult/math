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

/-- The only protected names needed for a fixed recursion frame are
its five actual witness slots, not an entire upper segment. -/
def BlockProtected (env original : Nat→Term) (lo : Nat) : Prop :=
  ∀ v, (v<lo ∨ lo+4<v) → env v=original v

theorem BlockProtected.extend {e o : Nat→Term} {lo x : Nat} (h : BlockProtected e o lo)
    (lx : lo≤x ∧ x≤lo+4) (t : Term) : BlockProtected (updateEnv e x t) o lo := by
  intro v hv
  have e' : v≠x:=by rcases hv with hh|hh <;> omega
  simp [updateEnv,e',h v hv]

theorem BlockProtected.rename {e o : Nat→Term} {lo : Nat} (h : BlockProtected e o lo)
    (t : Term) (ht : ∀ v∈t.vars,v<lo ∨ lo+4<v) :
    renameTerm e t=renameTerm o t := renameTermCongr _ (fun v hv=>h v (ht v hv))

/-- Original recursor skeleton with an explicit fresh variable
allocation. Setting the allocation to `bound ts out` is definitionally
the published `recSyntax`. -/
def recSyntaxAt {m : Nat} (lo : Nat)
    (cb : (Fin m→Term)→Term→PALogic.Spec.PA.Form)
    (cs : (Fin (m+2)→Term)→Term→PALogic.Spec.PA.Form)
    (ts : Fin (m+1)→Term) (out : Term) : PALogic.Spec.PA.Form :=
  let B := lo+0
  let C := lo+1
  let I := lo+2
  let U := lo+3
  let V := lo+4
  let rest : Fin m→Term := fun i=>ts i.succ
  let stepArgs : Fin (m+2)→Term := Fin.cases (.var U) (Fin.cases (.var I) rest)
  let pb := cb rest (.var U)
  let ps := cs stepArgs (.var V)
  let beta0 := betaForm (.var B) (.var C) .zero (.var U)
  let betaI := betaForm (.var B) (.var C) (.var I) (.var U)
  let betaNext := betaForm (.var B) (.var C) (.succ (.var I)) (.var V)
  let init := PALogic.Spec.PA.Form.ex U (.and beta0 pb)
  let move := PALogic.Spec.PA.Form.bAll I (ts 0) (.ex U (.ex V (.and betaI (.and betaNext ps))))
  let last := PALogic.Spec.PA.Form.ex I (.ex U (.and (.eq (.var I) (ts 0)) (.and betaI (.eq (.var U) out))))
  .ex B (.ex C (.and init (.and move last)))

theorem alphaRecFresh {m : Nat}
    {cb : (Fin m→Term)→Term→PALogic.Spec.PA.Form}
    {cs : (Fin (m+2)→Term)→Term→PALogic.Spec.PA.Form}
    (hb : GraphAlpha cb) (hs : GraphAlpha cs)
    (ts ts' : Fin (m+1)→Term) (out out' : Term) (e e' : Nat→Term) (n l l' : Nat)
    (h11 : 11<l) (h11' : 11<l')
    (hArg : ∀ i, ∀ x∈(ts i).vars,x<l ∨ l+4<x) (hArg' : ∀ i, ∀ x∈(ts' i).vars,x<l' ∨ l'+4<x)
    (hOut : ∀ x∈out.vars,x<l ∨ l+4<x) (hOut' : ∀ x∈out'.vars,x<l' ∨ l'+4<x)
    (ha : ∀ i,renameTerm e (ts i)=renameTerm e' (ts' i))
    (ho : renameTerm e out=renameTerm e' out') :
    alphaEnv e (ofPA (recSyntaxAt l cb cs ts out)) n=
      alphaEnv e' (ofPA (recSyntaxAt l' cb cs ts' out')) n := by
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
  have pe : BlockProtected E e l:=(BlockProtected.extend ((fun _ _=>rfl) : BlockProtected e e l) (by constructor <;> omega) _).extend (by constructor <;> omega) _
  have pe' : BlockProtected E' e' l':=(BlockProtected.extend ((fun _ _=>rfl) : BlockProtected e' e' l') (by constructor <;> omega) _).extend (by constructor <;> omega) _
  have pi : BlockProtected EI e l:=pe.extend (by constructor <;> omega) _
  have pi' : BlockProtected EI' e' l':=pe'.extend (by constructor <;> omega) _
  have pu : BlockProtected EU e l:=pi.extend (by constructor <;> omega) _
  have pu' : BlockProtected EU' e' l':=pi'.extend (by constructor <;> omega) _
  have pv : BlockProtected EV e l:=pu.extend (by constructor <;> omega) _
  have pv' : BlockProtected EV' e' l':=pu'.extend (by constructor <;> omega) _
  have p0 : BlockProtected E0 e l:=pe.extend (by constructor <;> omega) _
  have p0' : BlockProtected E0' e' l':=pe'.extend (by constructor <;> omega) _
  have arg (F F' : Nat→Term) (p : BlockProtected F e l) (p' : BlockProtected F' e' l') (i : Fin (m+1)) :
      renameTerm F (ts i)=renameTerm F' (ts' i) := by
    rw [p.rename _ (hArg i),p'.rename _ (hArg' i)]
    exact ha i
  have output : renameTerm EU out=renameTerm EU' out' := by
    rw [pu.rename _ hOut,pu'.rename _ hOut']
    exact ho
  let rest : Fin m→Term:=fun i=>ts i.succ
  let rest' : Fin m→Term:=fun i=>ts' i.succ
  let stepArgs : Fin (m+2)→Term:=Fin.cases U (Fin.cases I rest)
  let stepArgs' : Fin (m+2)→Term:=Fin.cases U' (Fin.cases I' rest')
  have beta0 : alphaEnv E0 (ofPA (betaForm B C .zero U)) (n+3)=
      alphaEnv E0' (ofPA (betaForm B' C' .zero U')) (n+3) := by
    apply betaAlphaAgreement
    · simp [B,C,U,B',C',U',E0,E0',E,E',renameTerm,updateEnv]
    · have h:=h11
      simp [B,C,U,Term.vars]; omega
    · have h:=h11'
      simp [B',C',U',Term.vars]; omega
  have b0 := hb rest rest' U U' E0 E0' (n+3)
    (fun i=>arg E0 E0' p0 p0' i.succ)
    (by simp [U,U',E0,E0',renameTerm,updateEnv])
  have betaI : alphaEnv EV (ofPA (betaForm B C I U)) (n+5)=
      alphaEnv EV' (ofPA (betaForm B' C' I' U')) (n+5) := by
    apply betaAlphaAgreement
    · simp [B,C,I,U,B',C',I',U',EV,EV',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · have h:=h11
      simp [B,C,I,U,Term.vars]; omega
    · have h:=h11'
      simp [B',C',I',U',Term.vars]; omega
  have betaNext : alphaEnv EV (ofPA (betaForm B C (.succ I) V)) (n+5)=
      alphaEnv EV' (ofPA (betaForm B' C' (.succ I') V')) (n+5) := by
    apply betaAlphaAgreement
    · simp [B,C,I,V,B',C',I',V',EV,EV',EU,EU',EI,EI',E,E',renameTerm,updateEnv]
    · have h:=h11
      simp [B,C,I,V,Term.vars]; omega
    · have h:=h11'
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
    · have h:=h11
      simp [B,C,I,U,Term.vars]; omega
    · have h:=h11'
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
  simp only [recSyntaxAt]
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

theorem alphaRecAt {m : Nat}
    {cb : (Fin m→Term)→Term→PALogic.Spec.PA.Form}
    {cs : (Fin (m+2)→Term)→Term→PALogic.Spec.PA.Form}
    (hb : GraphAlpha cb) (hs : GraphAlpha cs)
    (ts ts' : Fin (m+1)→Term) (out out' : Term) (e e' : Nat→Term) (n l l' : Nat)
    (h11 : 11<l) (h11' : 11<l')
    (hArg : ∀ i, ∀ x∈(ts i).vars,x<l) (hArg' : ∀ i, ∀ x∈(ts' i).vars,x<l')
    (hOut : ∀ x∈out.vars,x<l) (hOut' : ∀ x∈out'.vars,x<l')
    (ha : ∀ i,renameTerm e (ts i)=renameTerm e' (ts' i))
    (ho : renameTerm e out=renameTerm e' out') :
    alphaEnv e (ofPA (recSyntaxAt l cb cs ts out)) n=
      alphaEnv e' (ofPA (recSyntaxAt l' cb cs ts' out')) n :=
  alphaRecFresh hb hs ts ts' out out' e e' n l l' h11 h11'
    (fun i x hx=>.inl (hArg i x hx)) (fun i x hx=>.inl (hArg' i x hx))
    (fun x hx=>.inl (hOut x hx)) (fun x hx=>.inl (hOut' x hx)) ha ho

/-- The original compiler's exact recurrence constructor is a
special case of the independent fresh-allocation theorem. -/
theorem alphaRec {m : Nat}
    {cb : (Fin m→Term)→Term→PALogic.Spec.PA.Form}
    {cs : (Fin (m+2)→Term)→Term→PALogic.Spec.PA.Form}
    (hb : GraphAlpha cb) (hs : GraphAlpha cs) :
    GraphAlpha (recSyntax cb cs) := by
  intro ts ts' out out' e e' n ha ho
  exact alphaRecAt hb hs ts ts' out out' e e' n (bound ts out) (bound ts' out')
    (boundEleven ts out) (boundEleven ts' out') (boundArg ts out) (boundArg ts' out')
    (boundOut ts out) (boundOut ts' out') ha ho

#print axioms alphaRecAt
#print axioms alphaRec
end L2Logic.ACA0.Context
