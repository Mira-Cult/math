import L2Logic.Pi11Accessibility
import L2Logic.StrongInduction
import ParameterFreeReaders.ObjectIDCompiler

/-! Capture-avoiding translation of the literal de Bruijn object proof
language into the named-variable second-order Hilbert calculus. Source
number variables occupy even names; arithmetic-atom internal binders
may use odd names. The interpretation contract is syntactic. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2
abbrev NTerm := PALogic.Spec.PA.Term
open L2Logic.ACA0.Context
open LogicCommon.Hilbert
abbrev F := L2Logic.L2.Form
abbrev E := List NTerm

def EvenTerm (t : NTerm) : Prop := ∀ x∈t.vars, x%2=0
def good (e : E) : Prop := ∀ t∈e, EvenTerm t
def names (e : E) : List Nat := e.flatMap PALogic.Spec.PA.Term.vars

def atArg (a : Argument) (e : E) : NTerm :=
  match a with
  | .var i => e[i]?.getD .zero
  | .lit n => .num n

theorem atArgGood (e : E) (h : good e) (a : Argument) : EvenTerm (atArg a e) := by
  cases a with
  | lit n =>
    intro x hx
    induction n with
    | zero => simp [atArg,PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars] at hx
    | succ n ih => exact ih (by simpa [atArg,PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars] using hx)
  | var i =>
    change EvenTerm (e[i]?.getD .zero)
    cases q : e[i]? with
    | none => simp [EvenTerm,PALogic.Spec.PA.Term.vars]
    | some t =>
      simpa [q] using h t (List.mem_of_getElem? q)

private theorem atArgNames (e : E) (a : Argument) :
    ∀ x∈(atArg a e).vars,x∈names e := by
  cases a with
  | lit n =>
    intro x hx
    induction n with
    | zero => simp [atArg,PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars] at hx
    | succ n ih => exact ih (by simpa [atArg,PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars] using hx)
  | var i =>
    intro x hx
    unfold atArg at hx
    cases q : e[i]? with
    | none => simp [PALogic.Spec.PA.Term.vars,q] at hx
    | some t =>
      apply List.mem_flatMap.mpr
      exact ⟨t,List.mem_of_getElem? q,by simpa [q] using hx⟩

def boundNames : F → List Nat
  | .eq _ _ | .lt _ _ | .mem _ _ => []
  | .imp p q => boundNames p++boundNames q
  | .neg p => boundNames p
  | .all0 x p => x::boundNames p
  | .all1 _ p => boundNames p

/-- Atom implementations may have their own internal quantifiers. The
family must accept all even-named terms and commute with substitution
of even-named terms. These are concrete syntactic properties, not a
semantic truth/derivability assumption. -/
structure AtomFamily where
  atom : Nat → List NTerm → F
  oddBinders : ∀ i ts v, v%2=0 → v∉boundNames (atom i ts)
  scope : ∀ i ts, ∀ v∈(atom i ts).freeNumVars, v∈names ts
  safe : ∀ i ts x s, x%2=0 → EvenTerm s → good ts →
    SafeSubst0 x s (atom i ts)
  subst : ∀ i ts x s, x%2=0 → EvenTerm s → good ts →
    (atom i ts).subst0 x s = atom i (ts.map (fun t=>t.subst x s))

/-- All number-variable names, including binders. -/
def allNames : F→List Nat
  | .eq t u=>t.vars++u.vars
  | .lt t u=>t.vars++u.vars
  | .mem t _=>t.vars
  | .imp p q=>allNames p++allNames q
  | .neg p=>allNames p
  | .all0 x p=>x::allNames p
  | .all1 _ p=>allNames p

theorem freeInAll (p : F) : ∀ x∈p.freeNumVars,x∈allNames p := by
  induction p <;> simp_all [Form.freeNumVars,allNames,List.mem_append,List.mem_filter]
  all_goals grind

/-- A translation chooses fresh even names for the numerical binders.
All actual alternatives will be shown interderivable. -/
inductive Tr (A : AtomFamily) : E → Formula → F → Prop where
  | atom {e i xs} : Tr A e (.atom i xs) (A.atom i (xs.map (fun a=>atArg a e)))
  | bot {e} : Tr A e .bot (.neg (.eq .zero .zero))
  | imp {e p q P Q} : Tr A e p P → Tr A e q Q → Tr A e (.imp p q) (.imp P Q)
  | all {e p P x} : x%2=0 → x∉names e → Tr A (.var x::e) p P →
    Tr A e (.all p) (.all0 x P)

variable {A : AtomFamily}

theorem Tr.scope {e p P} (h : Tr A e p P) : ∀ x∈P.freeNumVars,x∈names e := by
  induction h with
  | atom =>
    intro v hv
    obtain ⟨t,ht,hv⟩:=List.mem_flatMap.mp (A.scope _ _ v hv)
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
    exact atArgNames _ a v hv
  | bot => simp [Form.freeNumVars,PALogic.Spec.PA.Term.vars]
  | imp _ _ ih jh =>
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact ih v hv
    · exact jh v hv
  | @all e p P x he hf h ih =>
    intro v hv
    have hv' : v∈P.freeNumVars ∧ v≠x := by
      simpa [Form.freeNumVars] using hv
    simpa [names,PALogic.Spec.PA.Term.vars,hv'.2] using ih v hv'.1

theorem freshEven (l : List Nat) : ∃ x,x%2=0 ∧ x∉l := by
  let x := 2*(l.foldl max 0+1)
  have hs (y : Nat) (h : y∈l) : y≤l.foldl max 0 := by
    have aux (l : List Nat) (a : Nat) : a≤l.foldl max a ∧ ∀ y∈l,y≤l.foldl max a := by
      induction l generalizing a with
      | nil => simp
      | cons z zs ih =>
        have h:=ih (max a z)
        constructor
        · exact Nat.le_trans (Nat.le_max_left _ _) h.1
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact Nat.le_trans (Nat.le_max_right _ _) h.1
          · exact h.2 y hy
    exact (aux l 0).2 y h
  refine ⟨x,by dsimp [x]; omega,?_⟩
  intro h
  have := hs x h
  dsimp [x] at this
  omega

theorem existsTr (A : AtomFamily) (e : E) (p : Formula) : ∃ P, Tr A e p P := by
  induction p generalizing e with
  | atom => exact ⟨_,.atom⟩
  | bot => exact ⟨_,.bot⟩
  | imp p q ih jh =>
    obtain ⟨P,hP⟩:=ih e
    obtain ⟨Q,hQ⟩:=jh e
    exact ⟨_,.imp hP hQ⟩
  | all p ih =>
    obtain ⟨x,he,hf⟩:=freshEven (names e)
    obtain ⟨P,hP⟩:=ih (.var x::e)
    exact ⟨_,.all he hf hP⟩

theorem namesCons (x : Nat) (e : E) : names (.var x::e)=x::names e := rfl

private theorem getConsZero (t : NTerm) (e : E) : atArg (.var 0) (t::e)=t := rfl
private theorem getConsSucc (t : NTerm) (e : E) (i : Nat) :
    atArg (.var (i+1)) (t::e)=atArg (.var i) e := rfl

/-- Environment relation for a source variable renaming. -/
def RenEnv (r : Nat→Nat) (e e' : E) : Prop :=
  ∀ i, atArg (.var (r i)) e'=atArg (.var i) e

theorem RenEnv.arg {r e e'} (h : RenEnv r e e') (a : Argument) :
    atArg (a.rename r) e'=atArg a e := by
  cases a with
  | var i => exact h i
  | lit n => rfl

theorem RenEnv.cons {r e e'} (h : RenEnv r e e') (t : NTerm) :
    RenEnv (liftRen r) (t::e) (t::e') := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

/-- Transport into a renamed source context, with the same literal
target formula. Any newly exposed number names must avoid its entire
syntax. This is only an eigenvariable hygiene condition. -/
theorem Tr.rename {e p P} (h : Tr A e p P) (r : Nat→Nat) (e' : E)
    (he : RenEnv r e e')
    (hf : ∀ x∈allNames P,x∈names e'→x∈names e) :
    Tr A e' (p.rename r) P := by
  induction h generalizing r e' with
  | @atom e i xs =>
    rw [Formula.rename]
    have eq : (List.map (fun a=>atArg a e') (List.map (Argument.rename r) xs)) =
        List.map (fun a=>atArg a e) xs := by
      simp only [List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro a ha; exact he.arg a
    rw [← eq]
    exact .atom
  | bot => exact .bot
  | imp hp hq ih jh =>
    exact .imp (ih r e' he (fun x hx=>hf x (List.mem_append_left _ hx)))
      (jh r e' he (fun x hx=>hf x (List.mem_append_right _ hx)))
  | @all e p P x even fresh h ih =>
    apply Tr.all even
    · intro hx
      exact fresh (hf x (by simp [allNames]) hx)
    · apply ih (liftRen r) (.var x::e') (he.cons _)
      intro v hv hn
      rw [namesCons] at hn ⊢
      rcases List.mem_cons.mp hn with he|hn
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (hf v (by simp [allNames,hv]) hn))

/-- Invert a source renaming when the old free name supply is contained
in the new one. -/
theorem Tr.renameBack {e e' : E} {p : Formula} {P : F} (r : Nat→Nat)
    (h : Tr A e' (p.rename r) P) (he : RenEnv r e e')
    (inc : ∀ x∈names e,x∈names e') : Tr A e p P := by
  induction p generalizing e e' r P with
  | atom i xs =>
    cases h
    have eq : (List.map (fun a=>atArg a e') (List.map (Argument.rename r) xs)) =
        List.map (fun a=>atArg a e) xs := by
      simp only [List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro a ha; exact he.arg a
    rw [eq]
    exact .atom
  | bot => cases h; exact .bot
  | imp p q ih jh =>
    cases h with
    | imp hp hq => exact .imp (ih r hp he inc) (jh r hq he inc)
  | all p ih =>
    cases h with
    | @all _ _ Q x even fresh body =>
      apply Tr.all even (fun hz=>fresh (inc _ hz))
      apply ih (liftRen r) body (he.cons _)
      intro v hv
      rw [namesCons] at hv ⊢
      rcases List.mem_cons.mp hv with he|hv
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (inc _ hv))

def envSub (e : E) (x : Nat) (s : NTerm) : E := e.map (fun t=>t.subst x s)

private theorem termVarsSub (t : NTerm) (x : Nat) (s : NTerm) :
    ∀ v∈(t.subst x s).vars,v∈t.vars ∨ v∈s.vars := by
  induction t with
  | var j =>
    intro v hv
    by_cases h : j=x
    · exact .inr (by simpa [PALogic.Spec.PA.Term.subst,h] using hv)
    · exact .inl (by simpa [PALogic.Spec.PA.Term.subst,h] using hv)
  | zero => simp [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.vars]
  | succ t ih => exact ih
  | add t u ih jh | mul t u ih jh =>
    intro v hv
    simp only [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.vars,List.mem_append] at hv ⊢
    rcases hv with h|h
    · exact (ih v h).elim (fun h=>.inl (.inl h)) Or.inr
    · exact (jh v h).elim (fun h=>.inl (.inr h)) Or.inr

private theorem envNamesSub (e : E) (x : Nat) (s : NTerm) :
    ∀ v∈names (envSub e x s),v∈names e ∨ v∈s.vars := by
  intro v hv
  obtain ⟨t,ht,hv⟩:=List.mem_flatMap.mp hv
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  exact (termVarsSub u x s v hv).elim
    (fun h=>.inl (List.mem_flatMap.mpr ⟨u,hu,h⟩)) Or.inr

private theorem numClosed (n : Nat) : (PALogic.Spec.PA.Term.num n).vars=[] := by
  induction n <;> simp_all [PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars]

private theorem atArgSub (a : Argument) (e : E) (x : Nat) (s : NTerm) :
    (atArg a e).subst x s = atArg a (envSub e x s) := by
  cases a with
  | lit n =>
    exact PALogic.PAControls.term_subst_of_not_mem _ _ _ (by simp [atArg,numClosed])
  | var i =>
    simp only [atArg,envSub,List.getElem?_map]
    cases h:e[i]? <;> rfl

/-- Substitution of an actual named numerical variable in a translation.
The replacement avoids any bound names not already free in the
environment. This condition suffices for both elimination and
alpha-renaming using a fresh variable. -/
theorem Tr.substNum {e p P} (h : Tr A e p P) (x : Nat) (s : NTerm)
    (ge : good e) (even : x%2=0) (gs : EvenTerm s) (hx : x∈names e)
    (fresh : ∀ v∈s.vars,v∈allNames P→v∈names e) :
    SafeSubst0 x s P ∧ Tr A (envSub e x s) p (P.subst0 x s) := by
  induction h with
  | @atom e i xs =>
    have gt : good (xs.map (fun a=>atArg a e)) := by
      intro t ht
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
      exact atArgGood e ge a
    refine ⟨A.safe _ _ _ _ even gs gt,?_⟩
    rw [A.subst _ _ _ _ even gs gt,List.map_map]
    simp only [Function.comp_def,atArgSub]
    exact .atom
  | bot => exact ⟨True.intro,.bot⟩
  | imp hp hq ih jh =>
    have a:=ih ge hx (fun v hv hp=>fresh v hv (List.mem_append_left _ hp))
    have b:=jh ge hx (fun v hv hp=>fresh v hv (List.mem_append_right _ hp))
    exact ⟨⟨a.1,b.1⟩,.imp a.2 b.2⟩
  | @all e p P y ey fy h ih =>
    have ne : y≠x := fun eq=>fy (eq.symm ▸ hx)
    have fs : y∉s.vars := fun hy=>fy (fresh y hy (by simp [allNames]))
    have ge' : good (.var y::e) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simpa [EvenTerm,PALogic.Spec.PA.Term.vars] using ey
      · exact ge t ht
    have h' := ih ge' (List.mem_cons_of_mem _ hx)
      (fun v hv hP=>List.mem_cons_of_mem _ (fresh v hv (List.mem_cons_of_mem _ hP)))
    refine ⟨.inr ⟨fs,h'.1⟩,?_⟩
    simp only [Form.subst0,ne,ite_false]
    apply Tr.all ey (fun hy=>(envNamesSub e x s y hy).elim fy fs)
    have eq : envSub (.var y::e) x s=.var y::envSub e x s := by
      simp [envSub,PALogic.Spec.PA.Term.subst,ne]
    rw [← eq]
    exact h'.2

/-- Closing substitution into a freshly named binder does not change
any other source environment entry. -/
theorem envSubHead (e : E) (x : Nat) (s : NTerm) (h : x∉names e) :
    envSub (.var x::e) x s=s::e := by
  simp only [envSub,List.map_cons,PALogic.Spec.PA.Term.subst,ite_true]
  congr 1
  have eq : List.map (fun t=>t.subst x s) e=List.map id e := by
    apply List.map_congr_left
    intro t ht
    exact PALogic.PAControls.term_subst_of_not_mem _ _ _ (fun hx=>h (List.mem_flatMap.mpr ⟨t,ht,hx⟩))
  simpa using eq

private theorem boundNamesSubst (p : F) (x : Nat) (s : NTerm) :
    boundNames (p.subst0 x s)=boundNames p := by
  induction p <;> simp_all [Form.subst0,boundNames]
  split <;> simp_all [boundNames]

theorem Tr.noBound {e p P} (h : Tr A e p P) (x : Nat) (he : x%2=0)
    (hx : x∈names e) : x∉boundNames P := by
  induction h with
  | atom => exact A.oddBinders _ _ x he
  | bot => simp [boundNames]
  | imp hp hq ih jh => simp [boundNames,ih hx,jh hx]
  | @all e p P y ey fy h ih =>
    simp only [boundNames,List.mem_cons,not_or]
    exact ⟨fun eq=>fy (eq ▸ hx),ih (List.mem_cons_of_mem _ hx)⟩

private theorem safeNoBound (p : F) (x y : Nat) (h : y∉boundNames p) :
    SafeSubst0 x (.var y) p := by
  induction p <;> simp_all [SafeSubst0,boundNames,PALogic.Spec.PA.Term.vars]
  omega

private theorem termInvert (t : NTerm) (x z : Nat) (hne : x≠z)
    (hz : z∉t.vars) : (t.subst x (.var z)).subst z (.var x)=t := by
  induction t <;> simp_all [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.vars]
  split <;> simp_all [PALogic.Spec.PA.Term.subst]
  omega

private theorem formInvert (p : F) (x z : Nat) (hne : x≠z)
    (hz : z∉allNames p) : (p.subst0 x (.var z)).subst0 z (.var x)=p := by
  induction p with
  | eq t u | lt t u =>
    simp only [allNames,List.mem_append,not_or] at hz
    simp [Form.subst0,termInvert t x z hne hz.1,termInvert u x z hne hz.2]
  | mem t X =>
    simp [Form.subst0,termInvert t x z hne hz]
  | imp p q ih jh =>
    simp only [allNames,List.mem_append,not_or] at hz
    simp [Form.subst0,ih hz.1,jh hz.2]
  | neg p ih => simp [Form.subst0,ih hz]
  | all0 y p ih =>
    simp only [allNames,List.mem_cons,not_or] at hz
    by_cases he : y=x
    · subst y
      have fresh : z∉p.freeNumVars := fun h=>hz.2 (freeInAll _ _ h)
      simp [Form.subst0,hne,substNumFresh p z (.var x) fresh]
    · simp [Form.subst0,he,Ne.symm hz.1,ih hz.2]
  | all1 X p ih => simp [Form.subst0,ih hz]

theorem goodConsVar {e : E} (h : good e) {x : Nat} (he : x%2=0) :
    good (.var x::e) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · simpa [EvenTerm,PALogic.Spec.PA.Term.vars] using he
  · exact h t ht

/-- Two admissible choices of named quantifier variables give literal
equivalent formulas of the object Hilbert calculus. -/
theorem Tr.implies {e : E} {p : Formula} {P Q : F}
    (ge : good e) (hP : Tr A e p P) (hQ : Tr A e p Q)
    (T : F→Prop) : L2Logic.ACA0.Derives T (.imp P Q) := by
  induction p generalizing e P Q with
  | atom i xs =>
    cases hP; cases hQ
    exact introImp (Γ:=[]) (hyp (by simp))
  | bot =>
    cases hP; cases hQ
    exact introImp (Γ:=[]) (hyp (by simp))
  | imp p q ih jh =>
    cases hP with
    | @imp _ _ _ P1 P2 hp1 hp2 =>
      cases hQ with
      | @imp _ _ _ Q1 Q2 hq1 hq2 =>
        let Γ := [Form.imp P1 P2,Q1]
        have p1 : D T Γ P1 := mp (lift (ih ge hq1 hp1)) (hyp (by simp [Γ]))
        have p2 : D T Γ P2 := mp (hyp (by simp [Γ])) p1
        have q2 : D T Γ Q2 := mp (lift (jh ge hp2 hq2)) p2
        exact introImp (Γ:=[]) (introImp (Γ:=[Form.imp P1 P2]) q2)
  | all p ih =>
    cases hP with
    | @all _ _ P x ex fx hp =>
      cases hQ with
      | @all _ _ Q y ey fy hq =>
        let Γ := [Form.all0 x P]
        obtain ⟨z,ez,fz⟩:=freshEven (x::y::names e++allNames P++allNames Q)
        have zneX : z≠x := by intro h; exact fz (by simp [h])
        have zneY : z≠y := by intro h; exact fz (by simp [h])
        have zfree : z∉names e := fun h=>fz (by simp [h])
        have zP : z∉allNames P := fun h=>fz (by simp [h])
        have zQ : z∉allNames Q := fun h=>fz (by simp [h])
        have gz : EvenTerm (.var z) := by simpa [EvenTerm,PALogic.Spec.PA.Term.vars] using ez
        obtain ⟨sp,tp⟩ := hp.substNum x (.var z) (goodConsVar ge ex) ex gz (by simp [namesCons])
          (by
            intro v hv ha
            have he : v=z := by simpa [PALogic.Spec.PA.Term.vars] using hv
            exact False.elim (zP (he ▸ ha)))
        obtain ⟨sq,tq⟩ := hq.substNum y (.var z) (goodConsVar ge ey) ey gz (by simp [namesCons])
          (by
            intro v hv ha
            have he : v=z := by simpa [PALogic.Spec.PA.Term.vars] using hv
            exact False.elim (zQ (he ▸ ha)))
        rw [envSubHead e x _ fx] at tp
        rw [envSubHead e y _ fy] at tq
        have pz : D T Γ (P.subst0 x (.var z)) := all0Elim (hyp (by simp [Γ])) _ sp
        have qz : D T Γ (Q.subst0 y (.var z)) := mp (lift (ih (goodConsVar ge ez) tp tq)) pz
        have qAll : D T Γ (.all0 z (Q.subst0 y (.var z))) := by
          apply gen0 qz
          intro f hf
          have ef : f=.all0 x P := by simpa [Γ] using hf
          subst f
          intro h
          exact zfree ((Tr.all ex fx hp).scope z h)
        have backSafe : SafeSubst0 z (.var y) (Q.subst0 y (.var z)) := by
          apply safeNoBound
          rw [boundNamesSubst]
          exact hq.noBound y ey (by simp [namesCons])
        have q0 : D T Γ Q := by
          simpa only [formInvert Q y z (Ne.symm zneY) zQ] using
            all0Elim qAll (.var y) backSafe
        have result : D T Γ (.all0 y Q) := by
          apply gen0 q0
          intro f hf
          have ef : f=.all0 x P := by simpa [Γ] using hf
          subst f
          intro h
          exact fy ((Tr.all ex fx hp).scope y h)
        exact introImp (Γ:=[]) result

def SubEnv (s : Nat→Argument) (e e' : E) : Prop :=
  ∀ i, atArg (s i) e'=atArg (.var i) e

theorem SubEnv.arg {s e e'} (h : SubEnv s e e') (a : Argument) :
    atArg (a.subst s) e'=atArg a e := by
  cases a with
  | var i => exact h i
  | lit n => rfl

theorem SubEnv.cons {s e e'} (h : SubEnv s e e') (t : NTerm) :
    SubEnv (liftArgSub s) (t::e) (t::e') := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    have hs : RenEnv Nat.succ e' (t::e') := fun _=>rfl
    exact (hs.arg (s i)).trans (h i)

theorem Tr.sourceSubst {e p P} (h : Tr A e p P) (s : Nat→Argument) (e' : E)
    (he : SubEnv s e e')
    (hf : ∀ x∈allNames P,x∈names e'→x∈names e) :
    Tr A e' (p.subst s) P := by
  induction h generalizing s e' with
  | @atom e i xs =>
    rw [Formula.subst]
    have eq : (List.map (fun a=>atArg a e') (List.map (Argument.subst s) xs)) =
        List.map (fun a=>atArg a e) xs := by
      simp only [List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro a ha; exact he.arg a
    rw [← eq]
    exact .atom
  | bot => exact .bot
  | imp hp hq ih jh =>
    exact .imp (ih s e' he (fun x hx=>hf x (List.mem_append_left _ hx)))
      (jh s e' he (fun x hx=>hf x (List.mem_append_right _ hx)))
  | @all e p P x even fresh h ih =>
    apply Tr.all even
    · intro hx
      exact fresh (hf x (by simp [allNames]) hx)
    · apply ih (liftArgSub s) (.var x::e') (he.cons _)
      intro v hv hn
      rw [namesCons] at hn ⊢
      rcases List.mem_cons.mp hn with he|hn
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (hf v (by simp [allNames,hv]) hn))

inductive TrCtx (A : AtomFamily) (e : E) : List Formula → List F → Prop where
  | nil : TrCtx A e [] []
  | cons {p P Γ Δ} : Tr A e p P → TrCtx A e Γ Δ → TrCtx A e (p::Γ) (P::Δ)

theorem TrCtx.find {e Γ Δ} (h : TrCtx A e Γ Δ) {p : Formula} (hp : p∈Γ) :
    ∃ P∈Δ,Tr A e p P := by
  induction h with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨P,hP,tP⟩:=ih hp
      exact ⟨P,List.mem_cons_of_mem _ hP,tP⟩

theorem TrCtx.findBack {e Γ Δ} (h : TrCtx A e Γ Δ) {P : F} (hp : P∈Δ) :
    ∃ p∈Γ,Tr A e p P := by
  induction h with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨p,hp,tp⟩:=ih hp
      exact ⟨p,List.mem_cons_of_mem _ hp,tp⟩

theorem existsCtx (A : AtomFamily) (e : E) (Γ : List Formula) : ∃ Δ,TrCtx A e Γ Δ := by
  induction Γ with
  | nil => exact ⟨[],.nil⟩
  | cons p Γ ih =>
    obtain ⟨P,hP⟩:=existsTr A e p
    obtain ⟨Δ,hΔ⟩:=ih
    exact ⟨_,.cons hP hΔ⟩

theorem TrCtx.shift {e Γ Δ} (h : TrCtx A e Γ Δ) (x : Nat)
    (fresh : x∉Δ.flatMap allNames) :
    TrCtx A (.var x::e) (Γ.map Formula.shift) Δ := by
  induction h with
  | nil => exact .nil
  | cons h t ih =>
    constructor
    · apply h.rename Nat.succ _ (fun _=>rfl)
      intro v hv hn
      rcases List.mem_cons.mp hn with he|hn
      · exact False.elim (fresh (List.mem_append_left _ (he ▸ hv)))
      · exact hn
    · exact ih (fun hx=>fresh (List.mem_append_right _ hx))

private theorem tailRen (e : E) : RenEnv Nat.succ e.tail e := by
  cases e with
  | nil => intro i; cases i <;> rfl
  | cons t e => intro i; rfl

private theorem tailNames (e : E) : ∀ v∈names e.tail,v∈names e := by
  cases e with
  | nil => simp [names]
  | cons t e =>
    intro v hv
    exact List.mem_append_right _ hv

theorem TrCtx.unshift {e Γ Δ} (h : TrCtx A e (Γ.map Formula.shift) Δ) :
    TrCtx A e.tail Γ Δ := by
  induction Γ generalizing Δ with
  | nil => cases h; exact .nil
  | cons p Γ ih =>
    cases h with
    | cons hp hs =>
      exact .cons (hp.renameBack Nat.succ (tailRen e) (tailNames e)) (ih hs)

private theorem tailGood {e : E} (h : good e) : good e.tail := by
  cases e with
  | nil => exact h
  | cons t e => exact fun s hs=>h s (List.mem_cons_of_mem _ hs)

private theorem instRenEnv (e : E) (v : Nat) :
    RenEnv (instRen v) (atArg (.var v) e::e) e := by
  intro i; cases i <;> rfl

private theorem numeralSubEnv (e : E) (n : Nat) :
    SubEnv (numeralSub n) (.num n::e) e := by
  intro i; cases i <;> rfl

/-- Translate every actual finite proof constructor, including the two
universal eliminations, the source variable-shift rule and arbitrary
context weakening. No arithmetic theorem is added by this translation. -/
theorem translate {Γ p} (d : Proof Γ p) {e Δ P}
    (ge : good e) (hΓ : TrCtx A e Γ Δ) (hp : Tr A e p P)
    (T : F→Prop) : D T Δ P := by
  induction d generalizing e Δ P with
  | hyp i hi =>
    obtain ⟨Q,hQ,tQ⟩:=hΓ.find (List.mem_of_getElem? hi)
    exact mp (lift (tQ.implies ge hp T)) (hyp hQ)
  | impI d ih =>
    cases hp with
    | imp hP hQ =>
      have a := ih ge (TrCtx.cons hP hΓ) hQ
      apply introImp
      exact weaken a (by intro f hf; simpa [List.mem_append,or_comm] using hf)
  | impE d f ih jh =>
    rename_i Γ p q
    obtain ⟨P0,hP0⟩:=existsTr A e p
    exact mp (ih ge hΓ (.imp hP0 hp)) (jh ge hΓ hP0)
  | allI d ih =>
    cases hp with
    | @all _ p P x ex fx hP =>
      obtain ⟨z,ez,fz⟩:=freshEven (names e++allNames P++Δ.flatMap allNames)
      have zfree : z∉names e := fun h=>fz (by simp [h])
      have zP : z∉allNames P := fun h=>fz (by simp [h])
      have zΔ : z∉Δ.flatMap allNames := fun h=>fz (by simp [h])
      have gz : EvenTerm (.var z) := by simpa [EvenTerm,PALogic.Spec.PA.Term.vars] using ez
      obtain ⟨sp,tp⟩:=hP.substNum x (.var z) (goodConsVar ge ex) ex gz (by simp [namesCons])
        (by
          intro v hv ha
          have he : v=z := by simpa [PALogic.Spec.PA.Term.vars] using hv
          exact False.elim (zP (he ▸ ha)))
      rw [envSubHead e x _ fx] at tp
      have pz := ih (goodConsVar ge ez) (hΓ.shift z zΔ) tp
      have a : D T Δ (.all0 z (P.subst0 x (.var z))) := by
        apply gen0 pz
        intro f hf hv
        exact zΔ (List.mem_flatMap.mpr ⟨f,hf,freeInAll f z hv⟩)
      exact mp (lift ((Tr.all ez zfree tp).implies ge (.all ex fx hP) T)) a
  | allE v d ih =>
    rename_i Γ p
    obtain ⟨Q,tQ⟩:=existsTr A e (.all p)
    cases tQ with
    | @all _ _ Q x ex fx hQ =>
      let s := atArg (.var v) e
      have gs : EvenTerm s := atArgGood e ge _
      obtain ⟨sQ,tS⟩:=hQ.substNum x s (goodConsVar ge ex) ex gs (by simp [namesCons])
        (fun w hw _=>List.mem_cons_of_mem _ (atArgNames e (.var v) w hw))
      rw [envSubHead e x _ fx] at tS
      have tr := tS.rename (instRen v) e (instRenEnv e v)
        (fun w _ hw=>List.mem_append_right _ hw)
      have a := all0Elim (ih ge hΓ (.all ex fx hQ)) s sQ
      exact mp (lift (tr.implies ge hp T)) a
  | allENum n d ih =>
    rename_i Γ p
    obtain ⟨Q,tQ⟩:=existsTr A e (.all p)
    cases tQ with
    | @all _ _ Q x ex fx hQ =>
      let s : NTerm := .num n
      have gs : EvenTerm s := by simp [EvenTerm,s,numClosed]
      obtain ⟨sQ,tS⟩:=hQ.substNum x s (goodConsVar ge ex) ex gs (by simp [namesCons])
        (by intro v hv; simp [s,numClosed] at hv)
      rw [envSubHead e x _ fx] at tS
      have tr := tS.sourceSubst (numeralSub n) e (numeralSubEnv e n)
        (fun w _ hw=>List.mem_append_right _ hw)
      have a := all0Elim (ih ge hΓ (.all ex fx hQ)) s sQ
      exact mp (lift (tr.implies ge hp T)) a
  | shiftVars d ih =>
    exact ih (tailGood ge) hΓ.unshift (hp.renameBack Nat.succ (tailRen e) (tailNames e))
  | weaken incl d ih =>
    rename_i Γ Γ' p
    obtain ⟨Δ0,hΔ0⟩:=existsCtx A e Γ
    have a := ih ge hΔ0 hp
    apply LogicCommon.Hilbert.Context.applyClose (L2Logic.ACA0.Context.hilbert T)
      (lift a)
    intro Q hQ
    obtain ⟨q,hq,tQ⟩:=hΔ0.findBack hQ
    obtain ⟨R,hR,tR⟩:=hΓ.find (incl q hq)
    exact mp (lift (tR.implies ge tQ T)) (hyp hR)

theorem allInFreeOrBound (p : F) (x : Nat) :
    x∈allNames p → x∈p.freeNumVars ∨ x∈boundNames p := by
  induction p <;> simp_all [allNames,boundNames,Form.freeNumVars,List.mem_append,List.mem_filter]
  all_goals grind

/-- Choose a representation avoiding an additional finite list of
even number names, all fresh in the argument environment. -/
theorem existsAvoid (A : AtomFamily) (e : E) (p : Formula) (avoid : List Nat)
    (he : ∀ x∈avoid,x%2=0 ∧ x∉names e) :
    ∃ P,Tr A e p P ∧ ∀ x∈avoid,x∉allNames P := by
  induction p generalizing e avoid with
  | atom i xs =>
    refine ⟨_,.atom,?_⟩
    intro x hx ha
    rcases allInFreeOrBound _ _ ha with hf|hb
    · exact (he x hx).2 ((Tr.atom (A:=A) (e:=e) (i:=i) (xs:=xs)).scope x hf)
    · exact A.oddBinders _ _ x (he x hx).1 hb
  | bot => exact ⟨_,.bot,by simp [allNames,PALogic.Spec.PA.Term.vars]⟩
  | imp p q ih jh =>
    obtain ⟨P,hP,hPfree⟩:=ih e avoid he
    obtain ⟨Q,hQ,hQfree⟩:=jh e avoid he
    exact ⟨_,.imp hP hQ,fun x hx=>by simp [allNames,hPfree x hx,hQfree x hx]⟩
  | all p ih =>
    obtain ⟨y,ey,hy⟩:=freshEven (avoid++names e)
    have he' : ∀ x∈avoid,x%2=0 ∧ x∉names (.var y::e) := by
      intro x hx
      refine ⟨(he x hx).1,?_⟩
      simp only [namesCons,List.mem_cons,not_or]
      exact ⟨fun eq=>hy (List.mem_append_left _ (eq ▸ hx)),(he x hx).2⟩
    obtain ⟨P,hP,hPf⟩:=ih (.var y::e) avoid he'
    refine ⟨_,.all ey (fun h=>hy (List.mem_append_right _ h)) hP,?_⟩
    intro x hx
    simp only [allNames,List.mem_cons,not_or]
    exact ⟨fun eq=>hy (List.mem_append_left _ (eq ▸ hx)),hPf x hx⟩

def freshName (l : List Nat) : Nat := 2*(l.foldl max 0+1)

theorem freshName_spec (l : List Nat) : (freshName l)%2=0 ∧ freshName l∉l := by
  have aux (l : List Nat) (a : Nat) : a≤l.foldl max a ∧ ∀ y∈l,y≤l.foldl max a := by
    induction l generalizing a with
    | nil => simp
    | cons z zs ih =>
      have h:=ih (max a z)
      constructor
      · exact Nat.le_trans (Nat.le_max_left _ _) h.1
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Nat.le_trans (Nat.le_max_right _ _) h.1
        · exact h.2 y hy
  refine ⟨by unfold freshName; omega,?_⟩
  intro h
  have := (aux l 0).2 _ h
  unfold freshName at this
  omega

/-- A concrete finite formula generator, not a choice of translation.
Binders are fresh even names above the specified finite avoid list. -/
def canonical (A : AtomFamily) (e : E) (avoid : List Nat) : Formula→F
  | .atom i xs => A.atom i (xs.map (fun a=>atArg a e))
  | .bot => .neg (.eq .zero .zero)
  | .imp p q => .imp (canonical A e avoid p) (canonical A e avoid q)
  | .all p =>
    let y:=freshName (avoid++names e)
    .all0 y (canonical A (.var y::e) avoid p)

theorem canonicalSpec (A : AtomFamily) (e : E) (avoid : List Nat) (p : Formula)
    (he : ∀ x∈avoid,x%2=0 ∧ x∉names e) :
    Tr A e p (canonical A e avoid p) ∧
      ∀ x∈avoid,x∉allNames (canonical A e avoid p) := by
  induction p generalizing e avoid with
  | atom i xs =>
    refine ⟨.atom,?_⟩
    intro x hx ha
    rcases allInFreeOrBound _ _ ha with hf|hb
    · exact (he x hx).2 ((Tr.atom (A:=A) (e:=e) (i:=i) (xs:=xs)).scope x hf)
    · exact A.oddBinders _ _ x (he x hx).1 hb
  | bot => exact ⟨.bot,by simp [canonical,allNames,PALogic.Spec.PA.Term.vars]⟩
  | imp p q ih jh =>
    have hp:=ih e avoid he
    have hq:=jh e avoid he
    exact ⟨.imp hp.1 hq.1,fun x hx=>by simp [canonical,allNames,hp.2 x hx,hq.2 x hx]⟩
  | all p ih =>
    let y:=freshName (avoid++names e)
    have ⟨ey,hy⟩:=freshName_spec (avoid++names e)
    have he' : ∀ x∈avoid,x%2=0 ∧ x∉names (.var y::e) := by
      intro x hx
      refine ⟨(he x hx).1,?_⟩
      simp only [namesCons,List.mem_cons,not_or]
      exact ⟨fun eq=>hy (List.mem_append_left _ (show y∈avoid from eq ▸ hx)),(he x hx).2⟩
    have hp:=ih (.var y::e) avoid he'
    refine ⟨.all ey (fun h=>hy (List.mem_append_right _ h)) hp.1,?_⟩
    intro x hx
    change x∉allNames (.all0 y (canonical A (.var y::e) avoid p))
    simp only [allNames,List.mem_cons,not_or]
    exact ⟨fun eq=>hy (List.mem_append_left _ (show y∈avoid from eq ▸ hx)),hp.2 x hx⟩

#print axioms canonicalSpec
#print axioms existsAvoid
#print axioms translate
#print axioms Tr.implies
#print axioms Tr.substNum
#print axioms Tr.rename
#print axioms Tr.renameBack
#print axioms existsTr
#print axioms Tr.scope
end ParameterFreeReaders.ObjectID.Named
