import PAStage
/-! From Hilbert proofs to bounded grounded sequents.
This is an existence result *before* cut elimination. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
variable {E : Edge} {c a b d : Nat} {w : List Nat} {Γ : Seq}
  {x y : G} {f : Nat → G}

theorem pad (p : Raw E c a 0 w Γ) (h : a ≤ d) : Raw E c d 0 w Γ :=
  p.raise (by omega)
theorem alt (u : G.pair false x y ∈ Γ)
    (h : Raw E c a 0 w (x::y::Γ)) : Raw E c (a+1) 0 w Γ :=
  .copy (.inl (Nat.lt_succ_self _)) (.either u h)
theorem meet (u : G.pair true x y ∈ Γ) (h : Raw E c a 0 w (x::Γ))
    (k : Raw E c a 0 w (y::Γ)) : Raw E c (a+1) 0 w Γ :=
  .copy (.inl (Nat.lt_succ_self _)) (.both u h k)
theorem someAt (u : G.quant false f ∈ Γ) (i : Nat)
    (h : Raw E c a 0 w (f i::Γ)) : Raw E c (a+1) 0 w Γ :=
  .copy (.inl (Nat.lt_succ_self _)) (.choose u i h)
theorem allAt (u : G.quant true f ∈ Γ)
    (h : ∀ i, Raw E c a 0 w (f i::Γ)) : Raw E c (a+1) 0 w Γ :=
  .every u (fun _ => 0) h
theorem cutAt (fit : Fits x c) (h : Raw E c a 0 w (x::Γ))
    (k : Raw E c a 0 w (x.rev::Γ)) : Raw E c (a+1) 0 w Γ :=
  .copy (.inl (Nat.lt_succ_self _)) (.cut fit h k)
theorem clash (fit : Fits x a) (u : x ∈ Γ) (v : x.rev ∈ Γ) (h : a < d) :
    Raw E c d 0 w Γ :=
  pad (identity fit u v) h

/-- Uniform over all edges and all assignments, including all actual prefixes. -/
def Unfold (p : Form) :=
  ∃ d, ∀ (E : Edge) (ρ : Env) (w : List Nat) (Γ : Seq),
    ground ρ p ∈ Γ → Raw E d d 0 w Γ

/-- Truth of a predicate-free subformula yields the corresponding
positive or negative derivation, with no reads. The use of classical
truth here does not concern the new predicate. -/
theorem arithmetic (p : PA.Form) (ρ : Env) (E : Edge) (w : List Nat) (Γ : Seq) (c : Nat) :
    (p.holds ρ → ground ρ (lift p) ∈ Γ → Raw E c (cost (lift p)) 0 w Γ) ∧
    (¬p.holds ρ → (ground ρ (lift p)).rev ∈ Γ → Raw E c (cost (lift p)) 0 w Γ) := by
  induction p generalizing ρ Γ with
  | eq t u | lt t u =>
    simp only [PA.Form.holds,lift,ground,G.rev]
    constructor <;> intro h u <;> exact .close u (by simp [known,h])
  | neg p ih =>
    simp only [PA.Form.holds,lift,ground,G.flip,cost]
    exact ⟨(ih ρ Γ).2, fun h => (ih ρ Γ).1 (Classical.byContradiction h)⟩
  | imp p q ih jh =>
    simp only [PA.Form.holds,lift,ground,G.rev,G.flip,cost,Bool.not_false]
    constructor
    · intro h u
      apply alt u
      by_cases hp : p.holds ρ
      · exact pad ((jh ρ _).1 (h hp) (by simp)) (Nat.le_max_right _ _)
      · exact pad ((ih ρ _).2 hp (by simp)) (Nat.le_max_left _ _)
    · intro h u
      have hp : p.holds ρ := Classical.byContradiction fun v => h fun t => (v t).elim
      have hq : ¬ q.holds ρ := fun t => h fun _ => t
      exact meet u (pad ((ih ρ _).1 hp List.mem_cons_self) (Nat.le_max_left _ _))
        (pad ((jh ρ _).2 hq List.mem_cons_self) (Nat.le_max_right _ _))
  | all x p ih =>
    simp only [PA.Form.holds,lift,ground,G.rev,cost,Bool.not_true]
    constructor
    · intro h u
      exact allAt u fun i => (ih _ _).1 (h i) List.mem_cons_self
    · intro h u
      obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      exact someAt u i ((ih _ _).2 hi List.mem_cons_self)

theorem arithmeticAx (a : PA.Form) (h : PA.SentenceTrue a) :
    Unfold (lift a) :=
  ⟨cost (lift a), fun E ρ w Γ => (arithmetic a ρ E w Γ _).1 (h ρ)⟩

end PALogic.Spec.PA.Unary

set_option autoImplicit false
namespace PALogic.Spec.PA.Unary

theorem Unfold.k1 (p q : Form) : Unfold (.imp p (.imp q p)) := by
  refine ⟨cost p + 3,?_⟩
  intro E ρ w Γ u
  simp only [ground] at u
  apply alt u
  apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
  exact identity (bound p ρ) (by simp) (by simp)

theorem Unfold.k2 (p q r : Form) :
    Unfold (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) := by
  refine ⟨cost p + cost q + cost r + 8,?_⟩
  intro E ρ w Γ u
  simp only [ground,G.rev,Bool.not_false,G.flip] at u
  apply alt u
  apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
  apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
  apply meet (x:=ground ρ p) (y:=G.pair true (ground ρ q) (ground ρ r).rev) (by simp)
  · exact clash (bound p ρ) (by simp) (by simp) (by omega)
  apply meet List.mem_cons_self
  · apply meet (x:=ground ρ p) (y:=(ground ρ q).rev) (by simp)
    · exact clash (bound p ρ) (by simp) (by simp) (by omega)
    · exact clash (bound q ρ) (by simp) (by simp) (by omega)
  · exact clash (bound r ρ) (by simp) (by simp) (by omega)

theorem Unfold.k3 (p q : Form) :
    Unfold (.imp (.imp (.neg q) (.neg p)) (.imp p q)) := by
  refine ⟨cost p + cost q + 4,?_⟩
  intro E ρ w Γ u
  simp only [ground,G.rev,Bool.not_false,G.flip] at u
  apply alt u
  apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
  apply meet (x:=(ground ρ q).rev) (y:=ground ρ p) (by simp)
  · exact clash (bound q ρ) (by simp) (by simp) (by omega)
  · exact clash (bound p ρ) (by simp) (by simp) (by omega)

theorem Unfold.dist (x : Nat) (p q : Form) :
    Unfold (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q))) := by
  refine ⟨cost p + cost q + 7,?_⟩
  intro E ρ w Γ u
  simp only [ground,G.rev,Bool.not_false,Bool.not_true,G.flip] at u
  apply alt u
  apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
  apply allAt (List.mem_cons_of_mem _ List.mem_cons_self)
  intro n
  apply someAt (f:=fun i => G.pair true (ground (ρ.update x i) p)
    (ground (ρ.update x i) q).rev) (by simp) n
  apply meet List.mem_cons_self
  · apply someAt (f:=fun i => (ground (ρ.update x i) p).rev) (by simp) n
    exact clash (bound p (ρ.update x n)) (by simp) (by simp) (by omega)
  · exact clash (bound q (ρ.update x n)) (by simp) (by simp) (by omega)

theorem Unfold.vacuous (x : Nat) (p : Form) (hx : x ∉ p.freeVars) :
    Unfold (.imp p (.all x p)) := by
  refine ⟨cost p+3,?_⟩
  intro E ρ w Γ u
  simp only [ground] at u
  apply alt u
  apply allAt (List.mem_cons_of_mem _ List.mem_cons_self)
  intro n
  have e : ground (ρ.update x n) p = ground ρ p := by
    apply agree
    intro i hi
    have v : i ≠ x := by intro h; subst i; contradiction
    simp [Env.update,v]
  rw [e]
  exact identity (bound p ρ) (by simp) (by simp)

theorem Unfold.elim (x : Nat) (t : Term) (p : Form) (h : SafeSubst x t p) :
    Unfold (.imp (.all x p) (p.subst x t)) := by
  refine ⟨cost p+3,?_⟩
  intro E ρ w Γ u
  simp only [ground,G.rev,Bool.not_true,opened p x t h] at u
  apply alt u
  apply someAt List.mem_cons_self (t.eval ρ)
  exact identity (bound p (ρ.update x (t.eval ρ))) (by simp) (by simp)

theorem Unfold.eqSubst (x : Nat) (t u : Term) (p : Form)
    (v : SafeSubst x t p) (s : SafeSubst x u p) :
    Unfold (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u))) := by
  refine ⟨cost p+3,?_⟩
  intro E ρ w Γ z
  simp only [ground,G.rev,Bool.not_true,opened p x t v,opened p x u s] at z
  apply alt z
  by_cases e : t.eval ρ = u.eval ρ
  · apply alt (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [e]
    exact identity (bound p (ρ.update x (u.eval ρ))) (by simp) (by simp)
  · exact Raw.close List.mem_cons_self (by simp [known,e])

end PALogic.Spec.PA.Unary

set_option autoImplicit false
namespace PALogic.Spec.PA.Unary

theorem Unfold.gen {p : Form} (x : Nat) (u : Unfold p) : Unfold (.all x p) := by
  obtain ⟨a,h⟩ := u
  refine ⟨a+1,?_⟩
  intro E ρ w Γ z
  simp only [ground] at z
  exact allAt z fun n =>
    (h E (ρ.update x n) w _ List.mem_cons_self).relax (Nat.le_succ _)

theorem Unfold.mp {p q : Form} (u : Unfold (.imp p q)) (v : Unfold p) : Unfold q := by
  obtain ⟨a,l⟩ := u
  obtain ⟨b,r⟩ := v
  refine ⟨a+b+cost p+cost q+4,?_⟩
  intro E ρ w Γ z
  apply cutAt ((bound (.imp p q) ρ).more (by simp only [cost]; omega))
  · exact pad ((l E ρ w _ List.mem_cons_self).relax (by omega)) (by omega)
  simp only [ground,G.rev,Bool.not_false,G.flip]
  apply meet List.mem_cons_self
  · exact pad ((r E ρ w _ List.mem_cons_self).relax (by omega)) (by omega)
  · exact clash (bound q ρ) (by simp [z]) (by simp) (by omega)

theorem Unfold.ind (x : Nat) (p : Form) : Unfold (inductionAx x p) := by
  refine ⟨cost p+3,?_⟩
  intro E ρ w Γ z
  exact ((inductionRank E w x p ρ z).relax (by omega)).raise (by omega)

/-- Uniform finite cut rank and a pre-elimination height below ω², for
every derivable formula in the full language, including induction on P. -/
theorem finite {q : Form} (h : Derives q) : Unfold q := by
  induction h with
  | mp _ _ i j => exact i.mp j
  | gen x _ i => exact i.gen x
  | k1 p q => exact .k1 p q
  | k2 p q r => exact .k2 p q r
  | k3 p q => exact .k3 p q
  | allDist x p q => exact .dist x p q
  | allVacuous x p h => exact .vacuous x p h
  | allElim x t p h => exact .elim x t p h
  | eqSubst x t u p v s => exact .eqSubst x t u p v s
  | ind x p => exact .ind x p
  | eqRefl t => exact arithmeticAx (.eq t t) (fun _ => rfl)
  | pa1 t => exact arithmeticAx (.neg (.eq (.succ t) .zero)) (fun _ => Nat.succ_ne_zero _)
  | pa2 t u => exact arithmeticAx (.imp (.eq (.succ t) (.succ u)) (.eq t u)) (fun _ => Nat.succ.inj)
  | pa3 t => exact arithmeticAx (.eq (.add t .zero) t) (fun _ => rfl)
  | pa4 t u => exact arithmeticAx (.eq (.add t (.succ u)) (.succ (.add t u))) (fun _ => rfl)
  | pa5 t => exact arithmeticAx (.eq (.mul t .zero) .zero) (fun _ => rfl)
  | pa6 t u => exact arithmeticAx (.eq (.mul t (.succ u)) (.add (.mul t u) t)) (fun _ => rfl)
  | ltZero t => exact arithmeticAx (.neg (.lt t .zero)) (fun _ => Nat.not_lt_zero _)
  | ltSucc t u =>
    exact arithmeticAx (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) (by
      intro ρ
      simp only [PA.Form.iff,PA.Form.and,PA.Form.or,PA.Form.holds,Term.eval]
      omega)

end PALogic.Spec.PA.Unary

/-! Eliminate the fresh predicate at the end sequent. If an arithmetic
formula contains a step (y,x), the next number after a putative x is
either such a predecessor or supplies an observed drop. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary

def goal := G.quant false fun i => .lit true (.drop i)
def progress (e : PA.Form) (ρ : Env) :=
  G.quant true (fun x => .pair false
    (.quant false (fun y => .pair true
      (ground ((ρ.update 1 x).update 0 y) (lift e)) (range y).rev))
    (range x))

theorem counter (e : PA.Form) (ρ : Env) :
    (ground ρ (TI e)).rev = .pair true (progress e ρ)
      (.quant false (fun x => (range x).rev)) := by
  simp only [TI,ground,G.rev,G.flip,Term.eval,atOwn,Bool.not_true,Bool.not_false,progress]

variable {E : Edge} {c : Nat} {w : List Nat} {Γ : Seq} {ρ : Env} {e : PA.Form}

def Directed (E : Edge) (e : PA.Form) (ρ : Env) :=
  ∀ x y, E y x = true → e.holds ((ρ.update 1 x).update 0 y)

theorem visited (v : G.quant false (fun x => (range x).rev) ∈ Γ) :
    Raw E c 1 0 w Γ := by
  apply Raw.copy (a:=0) (b:=2+1) (.inl (by decide))
  apply reach 1
  intro q z
  have h : 0 < q.length := by omega
  apply Raw.choose v q[0]
  apply Raw.choose (f:=fun i => .lit true (.cell i q[0])) List.mem_cons_self 0
  exact .close List.mem_cons_self ⟨_,List.getElem?_eq_getElem h,by simp⟩

theorem advance (h : Directed E e ρ) (p : progress e ρ ∈ Γ) (g : goal ∈ Γ) :
    Raw E c (cost (lift e)+4) 0 w Γ := by
  unfold progress at p
  apply allAt p
  intro x
  apply alt List.mem_cons_self
  apply allAt (f:=fun i => .lit false (.cell i x))
    (List.mem_cons_of_mem _ List.mem_cons_self)
  intro i
  apply Raw.copy (a:=cost (lift e)) (b:=3+(i+2)) (.inl (Nat.lt_succ_self _))
  apply reach (i+2)
  intro q len
  have left : i < q.length := by omega
  have right : i+1 < q.length := by omega
  by_cases hx : q[i] = x
  · by_cases r : E q[i+1] q[i] = true
    · have r' : E q[i+1] x = true := by rw [←hx]; exact r
      apply Raw.choose (List.mem_cons_of_mem _ List.mem_cons_self) q[i+1]
      apply Raw.both List.mem_cons_self
      · exact ((arithmetic e _ E q _ c).1 (h _ _ r') List.mem_cons_self).raise (by omega)
      apply Raw.choose (f:=fun j => .lit true (.cell j q[i+1])) List.mem_cons_self (i+1)
      exact .close List.mem_cons_self ⟨_,List.getElem?_eq_getElem right,by simp⟩
    · apply Raw.choose (f:=fun j => .lit true (.drop j)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ g)))) i
      exact .close List.mem_cons_self
        ⟨_,_,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,by simp [r]⟩
  · exact .close List.mem_cons_self ⟨_,List.getElem?_eq_getElem left,by simp [hx]⟩

theorem readOut (h : Derives (TI e)) (d : Directed E e ρ) :
    ∃ n, ∀ w, Raw E n n 0 w [goal] := by
  obtain ⟨m,b⟩ := finite h
  refine ⟨m+cost (TI e)+cost (lift e)+7,?_⟩
  intro w
  apply cutAt ((bound (TI e) ρ).more (by omega))
  · exact pad ((b E ρ w _ List.mem_cons_self).relax (by omega)) (by omega)
  rw [counter]
  apply meet List.mem_cons_self
  · exact pad (advance d List.mem_cons_self (by simp)) (by omega)
  · exact pad (visited List.mem_cons_self) (by omega)

end PALogic.Spec.PA.Unary
