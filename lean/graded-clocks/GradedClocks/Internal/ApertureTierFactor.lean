import GradedClocks.Internal.ApertureTierObserved

/-! Both directions of the finite-grade adapter on pure labels.
An argument of grade k+1 has a live formal of grade k. Positive maps
are pointwise; changing an argument never assumes functoriality. -/
namespace Aperture.Tier.Factor
open Aperture.Pure

inductive Cut where
  | blank
  | hit (j : Nat)
  | arr (a b : Cut)
  | all (b : Cut)

def Cut.map (j : Nat) (u v : Cut) := if j = 0 then Cut.arr u v else .all (.arr u v)

def mark (j : Nat) : Nat → Ty → Cut
  | _, .ground => .blank
  | c, .var i => if j = 0 ∧ c = i then .hit 0 else .blank
  | c, .arr u v => .arr (mark j c u) (mark j c v)
  | c, .all k u => .all (mark j (raised j c k) u)
  | c, .app k f u =>
    let x := mark j (localCut j c k) u
    let t := if j = k+1 ∧ c = f then Cut.hit (k+1) else .blank
    .all (.arr (Cut.map k x .blank) (.arr (Cut.map k .blank x) t))

def active (k : Nat) (a : Ty) :=
  Cut.arr (Cut.map k .blank (.hit k)) (.arr (Cut.map k (.hit k) .blank) (mark k 0 a))

inductive P where
  | var (i : Nat)
  | z
  | q (f : P)
  | lam (b : P)
  | app (f a : P)
  | skip (f : P)
  | gen (j : Nat) (f : P)
  | replay (f : P)
  | seal (f : P) (w : Cut)

def label : P → T
  | .var i => .var i
  | .z => .z
  | .q f => .q (label f)
  | .lam b => .lam (label b)
  | .app f a => .app (label f) (label a)
  | .skip f => Pure.shift (label f)
  | .gen _ f | .replay f | .seal f _ => label f

def ident : Nat → P
  | 0 => .lam (.var 0)
  | k+1 => .gen k (.lam (.var 0))

def comp : Nat → P → P → P
  | 0, g, f => .lam (.app (.skip g) (.app (.skip f) (.var 0)))
  | k+1, g, f => .gen k (.lam (.app (.replay (.skip g)) (.app (.replay (.skip f)) (.var 0))))

abbrev Maps := Bool → P

def arrMap (f g : P) := P.lam (.lam
  (.app (.skip (.skip g)) (.app (.var 1) (.app (.skip (.skip f)) (.var 0)))))

def allMap (j : Nat) (f : P) :=
  P.lam (.gen j (.app (.skip f) (.replay (.var 0))))

def lift3 (f : P) := P.skip (.skip (.skip f))

def neutral (j : Nat) (u v t : P) := P.lam (.gen j (.lam (.lam
  (.app (.replay (lift3 t))
    (.app (.app (.replay (.var 2)) (comp j (.var 1) (lift3 u))) (comp j (lift3 v) (.var 0)))))))

def point : Nat → P → P
  | 0, p => p
  | j+1, p => .gen j p

def atHead (j c k i : Nat) (d : Maps) : Maps :=
  if j = k ∧ c = i then d else fun _ => ident k

def move (j : Nat) (d : Maps) : Nat → Ty → Maps
  | _, .ground, _ => ident 0
  | c, .var i, b => atHead j c 0 i d b
  | c, .arr u v, b => arrMap (move j d c u (!b)) (move j d c v b)
  | c, .all k u, b => allMap k (move j d (raised j c k) u b)
  | c, .app k f u, b =>
    let x := move j d (localCut j c k) u
    neutral k (point k (x b)) (point k (x (!b))) (atHead j c (k+1) f d b)

structure Rel where
  holds : T → T → Prop
  left : ∀ {m n u}, Head m n → holds n u → holds m u
  right : ∀ {m n u}, Head m n → holds u n → holds u m

instance : CoeFun Rel (fun _ => T → T → Prop) := ⟨Rel.holds⟩

theorem headIff {m n t} (d : Head m n) : Sees m t ↔ Sees n t := by
  refine ⟨?_,Sees.beta d⟩
  intro h
  cases h with
  | stop | ask => cases d
  | beta e g => exact (e.det d) ▸ g

def rigid : Rel where
  holds m n := ∀ t, Sees m t ↔ Sees n t
  left h g t := (headIff h).trans (g t)
  right h g t := (g t).trans (headIff h).symm

def arr (A B : Rel) : Rel where
  holds f g := ∀ x y, A x y → B (.app f x) (.app g y)
  left h g x y e := B.left (.left h) (g x y e)
  right h g x y e := B.right (.left h) (g x y e)

def allR {α : Type} (f : α → Rel) : Rel where
  holds x y := ∀ a, f a x y
  left h g a := (f a).left h (g a)
  right h g a := (f a).right h (g a)

def Hom (A B : Rel) (d : T) := ∀ x y, A x y → B x (.app d y)

def Sends : (k : Nat) → Obj Rel k → Obj Rel k → T → Prop
  | 0, A, B, t => Hom A B t
  | k+1, A, B, t => ∀ y : Obj Rel k, Hom (A y) (B y) t

def family (j : Nat) (F : Obj Rel (j+1)) (D : Obj Rel j) : Rel where
  holds x y := ∀ Y l r, Sends j D Y l → Sends j Y D r → F Y x (.app (.app y l) r)
  left h g Y l r a b := (F Y).left h (g Y l r a b)
  right h g Y l r a b := (F Y).right (.left (.left h)) (g Y l r a b)

def alg : Alg Rel where
  base := rigid
  arrow := arr
  forallR _ := allR
  ap := family

def run (ρ : Pure.Env) (p : P) := sub ρ (label p)
theorem runSkip (ρ x p) : run (extend x ρ) (.skip p) = run ρ p := by
  unfold run
  rw [label,Pure.shift,subRen]
  rfl

theorem run3 (ρ x y w p) :
    run (extend w (extend y (extend x ρ))) (lift3 p) = run ρ p := by
  rw [lift3,runSkip,runSkip,runSkip]

theorem beta (ρ : Pure.Env) (p x) :
    Head (.app (run ρ (.lam p)) x) (run (extend x ρ) p) :=
  contract ρ (label p) x

variable {A B C D : Rel} {ρ : Pure.Env} {p q : P}
theorem identOK (ρ A) : Hom A A (run ρ (ident 0)) :=
  fun _ y h => A.right (beta ρ (.var 0) y) h

theorem compOK (g : Hom B C (run ρ q)) (f : Hom A B (run ρ p)) :
    Hom A C (run ρ (comp 0 q p)) := by
  intro x y h
  apply C.right (beta _ _ _)
  change C x (.app (run (extend y ρ) (.skip q)) (.app (run (extend y ρ) (.skip p)) y))
  rw [runSkip,runSkip]
  exact g _ _ (f _ _ h)

theorem arrOK (f : Hom B A (run ρ p)) (g : Hom C D (run ρ q)) :
    Hom (arr A C) (arr B D) (run ρ (arrMap p q)) := by
  intro x y h
  apply (arr B D).right (beta _ _ _)
  intro m n e
  apply D.right (beta _ _ _)
  let σ := extend n (extend y ρ)
  change D _ (.app (run σ (.skip (.skip q))) (.app y (.app (run σ (.skip (.skip p))) n)))
  simp only [σ,runSkip]
  exact g _ _ (h _ _ (f _ _ e))

theorem allOK {α : Type} {U V : α → Rel} (op : Nat)
    (f : ∀ i, Hom (U i) (V i) (run ρ p)) :
    Hom (allR U) (allR V) (run ρ (allMap op p)) := by
  intro x y h
  apply (allR V).right (beta _ _ _)
  intro i
  change V i x (.app (run (extend y ρ) (.skip p)) y)
  rw [runSkip]
  exact f i _ _ (h i)

theorem sid (ρ : Pure.Env) (j : Nat) (X : Obj Rel j) :
    Sends j X X (run ρ (ident j)) := by
  cases j with
  | zero => exact identOK ρ _
  | succ j => exact fun Y => identOK ρ (X Y)

theorem scomp {j : Nat} {U V W : Obj Rel j}
    (g : Sends j V W (run ρ q)) (f : Sends j U V (run ρ p)) :
    Sends j U W (run ρ (comp j q p)) := by
  cases j with
  | zero => exact compOK g f
  | succ k => exact fun Y => compOK (g Y) (f Y)

theorem neutralOK {j : Nat} {F G : Obj Rel (j+1)} {U V : Obj Rel j} {t : P}
    (f : Sends j U V (run ρ p)) (g : Sends j V U (run ρ q))
    (τ : Sends (j+1) F G (run ρ t)) :
    Hom (family j F U) (family j G V) (run ρ (neutral j p q t)) := by
  intro x y h
  apply (family j G V).right (beta _ _ _)
  intro Y l r hl hr
  apply (G Y).right (.left (beta _ _ _))
  apply (G Y).right (beta _ _ _)
  let σ := extend r (extend l (extend y ρ))
  change G Y x (.app (run σ (lift3 t)) (.app (.app y (run σ (comp j (.var 1) (lift3 p))))
    (run σ (comp j (lift3 q) (.var 0)))))
  rw [show run σ (lift3 t) = run ρ t by unfold σ; rw [run3]]
  apply τ Y
  apply h Y
  · apply scomp (V := V) hl
    unfold σ; rw [run3]; exact f
  · apply scomp (V := V) _ hr
    unfold σ; rw [run3]; exact g

def Both (ρ : Pure.Env) (j : Nat) (d : Maps) (A B : Obj Rel j) :=
  Sends j A B (run ρ (d false)) ∧ Sends j B A (run ρ (d true))

abbrev Both0 (ρ : Pure.Env) (d : Maps) (A B : Rel) :=
  Hom A B (run ρ (d false)) ∧ Hom B A (run ρ (d true))

def PairAt (ρ : Pure.Env) (j c : Nat) (d : Maps) (Γ Δ : Dict Rel) :=
  ∀ k i, Both ρ k (atHead j c k i d) (Γ k i) (Δ k i)

theorem pairFixed (ρ : Pure.Env) (j : Nat) (X : Obj Rel j) :
    Both ρ j (fun _ => ident j) X X := ⟨sid _ _ _,sid _ _ _⟩

variable {γ δ : Dict Rel} {j c : Nat} {d : Maps}

theorem PairAt.fresh (e : Both ρ j d X Y) :
    PairAt ρ j 0 d (push γ j X) (push γ j Y) := by
  intro k i
  by_cases a : j = k
  · subst k
    cases i with
    | zero => simpa [atHead] using e
    | succ i => simpa [atHead] using pairFixed ρ j (γ j i)
  · rw [pushN _ _ a,pushN _ _ a]
    simpa [atHead,a] using pairFixed ρ k (γ k i)

theorem PairAt.lifted (h : PairAt ρ j c d γ δ) (k : Nat) (x : Obj Rel k) :
    PairAt ρ j (raised j c k) d (push γ k x) (push δ k x) := by
  intro l i
  by_cases e : k = l
  · subst l
    cases i with
    | zero =>
      have e : ¬(j = k ∧ raised j c k = 0) := by rintro ⟨rfl,hz⟩; simp [raised] at hz
      simpa [atHead,e] using pairFixed ρ k x
    | succ i =>
      have e : (j = k ∧ raised j c k = i+1) ↔ (j = k ∧ c = i) := by
        unfold raised; split <;> omega
      simpa [atHead,e] using h k i
  · rw [pushN _ _ e,pushN _ _ e]
    have f : (j = l ∧ raised j c k = i) ↔ (j = l ∧ c = i) := by
      unfold raised; split <;> omega
    simpa [atHead,f] using h l i

theorem transport (h : PairAt ρ j c d γ δ) (u : Ty) :
    Both0 ρ (move j d c u) (sem alg u γ) (sem alg u δ) := by
  induction u generalizing c γ δ with
  | ground => exact ⟨identOK _ _,identOK _ _⟩
  | var i => exact h 0 i
  | arr u v i l =>
    exact ⟨arrOK (i h).2 (l h).1,arrOK (i h).1 (l h).2⟩
  | all k v i =>
    exact ⟨allOK k (fun x => (i (h.lifted k x)).1),
      allOK k (fun x => (i (h.lifted k x)).2)⟩
  | app k f u i =>
    have child : Both ρ k (fun b => point k (move j d (localCut j c k) u b))
        (arg (sem alg u) γ k) (arg (sem alg u) δ k) := by
      cases k with
      | zero => exact i h
      | succ k => exact ⟨fun x => (i (h.lifted k x)).1,fun x => (i (h.lifted k x)).2⟩
    have parent := h (k+1) f
    exact ⟨neutralOK child.1 child.2 parent.1,neutralOK child.2 child.1 parent.2⟩

def change (k : Nat) (d : Maps) : Maps :=
  fun b => if b then comp k (lift3 (d false)) (.var 0) else comp k (.var 1) (lift3 (d true))

def forward (k : Nat) (a : Ty) (d : Maps) (t : P) := P.lam
  (.app (.skip t)
    (.app (.app (.seal (.var 0) (active k a)) (.skip (d false))) (.skip (d true))))

def reverse (k : Nat) (a : Ty) (d : Maps) (s : P) := P.lam
  (.gen k (.lam (.lam
    (.app (move k (change k d) 0 a false) (.app (lift3 s) (.var 2))))))

def act (k : Nat) (a : Ty) (d z : Maps) : Maps :=
  fun b => if b then reverse k a d (z true) else forward k a d (z false)

theorem activeOK {k : Nat} {a : Ty} {D E : Obj Rel k} {z : Maps}
    (child : Both ρ k d D E)
    (lower : Both0 ρ z (sem alg a (push δ k E)) B) :
    Both0 ρ (act k a d z) (family k (arg (sem alg a) δ (k+1)) D) B := by
  constructor
  · intro x y h
    apply B.right (beta _ _ _)
    change B x (.app (run (extend y ρ) (.skip (z false)))
      (.app (.app y (run (extend y ρ) (.skip (d false)))) (run (extend y ρ) (.skip (d true)))))
    rw [runSkip,runSkip,runSkip]
    exact lower.1 x _ (h E _ _ child.1 child.2)
  · intro x y h
    apply (family k (arg (sem alg a) δ (k+1)) D).right (beta _ _ _)
    intro Y l r hl hr
    apply (sem alg a (push δ k Y)).right (.left (beta _ _ _))
    apply (sem alg a (push δ k Y)).right (beta _ _ _)
    let σ := extend r (extend l (extend y ρ))
    have pair : Both σ k (change k d) E Y := by
      constructor
      · apply scomp (V := D) hl
        unfold σ; rw [run3]; exact child.2
      · apply scomp (V := D) _ hr
        unfold σ; rw [run3]; exact child.1
    have tr := transport (PairAt.fresh (γ := δ) pair) a
    apply tr.1
    change sem alg a (push δ k E) x (.app (run σ (lift3 (z true))) y)
    unfold σ; rw [run3]; exact lower.2 _ _ h

def adapt (j : Nat) (down : Ty → Ty → Maps) (plug : Ty → Ty → Ty) :
    Nat → Ty → Ty → Maps
  | _, _, .ground, _ => ident 0
  | _, _, .var _, _ => ident 0
  | c, a, .arr u v, b =>
    arrMap (adapt j down plug c a u (!b)) (adapt j down plug c a v b)
  | c, a, .all k u, b =>
    allMap k (adapt j down plug (raised j c k) (operand j k a) u b)
  | c, a, .app k f u, b =>
    let child := adapt j down plug (localCut j c k) (argOperand j a k) u
    let d := fun b => point k (child b)
    if j = k+1 ∧ c = f then
      let v := splice j plug (localCut j c k) (argOperand j a k) u
      act k a d (down v a) b
    else neutral k (d b) (d (!b)) (ident (k+1))

def kappa : Nat → Ty → Ty → Maps
  | 0 => fun a u => adapt 0 (fun _ _ _ => ident 0) (fun p _ => p) 0 a u
  | j+1 => fun a u => adapt (j+1) (kappa j) (fun p v => inst j 0 v p) 0 a u

def Down (j : Nat) (down : Ty → Ty → Maps) (plug : Ty → Ty → Ty) :=
  ∀ k, j = k+1 → ∀ a v δ (ρ : Pure.Env),
    Both0 ρ (down v a) (sem alg a (push δ k (arg (sem alg v) δ k)))
      (sem alg (plug a v) δ)

theorem stay (ρ : Pure.Env) (U : Rel) : Both0 ρ (fun _ => ident 0) U U :=
  ⟨identOK _ _,identOK _ _⟩

theorem adaptOK {a : Ty} {down plug}
    (ih : Down j down plug)
    (h : Place γ δ j c (arg (sem alg a) δ j)) (u : Ty) (ρ : Pure.Env) :
    Both0 ρ (adapt j down plug c a u) (sem alg u γ) (sem alg (splice j plug c a u) δ) := by
  induction u generalizing c a γ δ with
  | ground => exact ⟨identOK _ _,identOK _ _⟩
  | var i =>
    have e : sem alg (splice j plug c a (.var i)) δ = sem alg (.var i) γ := by
      by_cases e : j = 0
      · subst j
        rw [splice,sem,h.main i,ite_eq_left rfl]
        split <;> rfl
      · rw [splice,sem,h.side 0 e,ite_eq_right e]; rfl
    rw [e]
    exact ⟨identOK _ _,identOK _ _⟩
  | arr u v i l =>
    exact ⟨arrOK (i h).2 (l h).1,arrOK (i h).1 (l h).2⟩
  | all k v i =>
    exact ⟨allOK k (fun x => (i (h.operand k x)).1),
      allOK k (fun x => (i (h.operand k x)).2)⟩
  | app k f u i =>
    let d := fun b => point k (adapt j down plug (localCut j c k) (argOperand j a k) u b)
    let v := splice j plug (localCut j c k) (argOperand j a k) u
    have child : Both ρ k d (arg (sem alg u) γ k) (arg (sem alg v) δ k) := by
      cases k with
      | zero => exact i h
      | succ k => exact ⟨fun x => (i (h.operand k x)).1, fun x => (i (h.operand k x)).2⟩
    have step : adapt j down plug c a (.app k f u) =
        if j = k+1 ∧ c = f then act k a d (down v a)
        else fun b => neutral k (d b) (d (!b)) (ident (k+1)) := by
      funext b
      rw [adapt]
      dsimp
      split <;> rfl
    rw [step,splice,sem]
    by_cases e : j = k+1
    · subst j
      rw [h.main f]
      by_cases ec : c = f
      · subst f
        simp only [and_self,ite_true]
        exact activeOK child (ih k rfl a v δ ρ)
      · simp only [ec,and_false,ite_true,ite_false,sem]
        have sid' := sid ρ (k+1) (δ (k+1) (lower c f))
        exact ⟨neutralOK child.1 child.2 sid',neutralOK child.2 child.1 sid'⟩
    · rw [h.side (k+1) e]
      simp only [e,false_and,ite_false,sem]
      have sid' := sid ρ (k+1) (δ (k+1) f)
      exact ⟨neutralOK child.1 child.2 sid',neutralOK child.2 child.1 sid'⟩

theorem hereditary (j : Nat) (a u : Ty) (δ : Dict Rel) (ρ : Pure.Env) :
    Both0 ρ (kappa j a u) (sem alg u (push δ j (arg (sem alg a) δ j)))
      (sem alg (inst j 0 a u) δ) := by
  induction j generalizing a u δ ρ with
  | zero =>
    rw [inst,kappa]
    exact adaptOK (fun k h => by contradiction) (place δ 0 _) u ρ
  | succ j ih =>
    rw [inst,kappa]
    exact adaptOK (fun k e => by
      have eq : j = k := Nat.succ.inj e
      subst k; exact fun p v Δ τ => ih v p Δ τ) (place δ (j+1) _) u ρ

def factor {Γ m a} : Deriv Γ m a → P
  | .var (i := i) _ => .var i
  | .lam d => .lam (factor d)
  | .app d e => .app (factor d) (factor e)
  | .z => .z
  | .q d => .q (factor d)
  | .gen (j := k) d => .gen k (factor d)
  | .spec (j := k) (a := u) x d =>
    .app (kappa k x u false) (.seal (factor d) (mark k 0 u))

theorem numeral (α : Dict Rel) (n : Nat) : sem alg N α (church n) (church n) := by
  intro Y f g hf x y hx
  change Rel at Y
  apply Y.left (.left .beta)
  apply Y.right (.left .beta)
  unfold plug
  simp only [sub,subPower]
  change Y (.app (.lam (power (Pure.shift f) (.var 0) n)) x)
    (.app (.lam (power (Pure.shift g) (.var 0) n)) y)
  apply Y.left .beta
  apply Y.right .beta
  unfold plug
  rw [subPower,subPower]
  change Y (power (plug (Pure.shift f) x) x n) (power (plug (Pure.shift g) y) y n)
  rw [dropShift,dropShift]
  induction n with
  | zero => exact hx
  | succ n ih => exact hf _ _ ih

theorem askIff {f g : T} (h : ∀ n, rigid (.app f (church n)) (.app g (church n))) :
    rigid (.q f) (.q g) := by
  intro t
  constructor
  · intro obs
    cases obs with
    | ask k => exact .ask (fun i => (h i _).mp (k i))
    | beta step => cases step
  · intro obs
    cases obs with
    | ask k => exact .ask (fun i => (h i _).mpr (k i))
    | beta step => cases step

def Related (α : Dict Rel) (Γ : List Ty) (ρ σ : Pure.Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → sem alg a α (ρ i) (σ i)

variable {α : Dict Rel} {Γ : List Ty} {σ : Pure.Env} {m : T} {a : Ty}

theorem Related.add {x y} (h : Related α Γ ρ σ) (e : sem alg a α x y) :
    Related α (a::Γ) (extend x ρ) (extend y σ) := by
  intro i b g
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj g
    subst b; exact e
  | succ i => exact h (i := i) g

theorem Related.weak (h : Related α Γ ρ σ) (k : Nat) (Y : Obj Rel k) :
    Related (push α k Y) (Γ.map (rename (bump k))) ρ σ := by
  intro i b g
  rw [List.getElem?_map] at g
  cases e : Γ[i]? with
  | none => simp [e] at g
  | some u =>
    rw [e] at g
    have eq : rename (bump k) u = b := Option.some.inj g
    rw [← eq,viaSem alg (Via.bumped α k Y)]
    exact h e

theorem fundamental (D : Deriv Γ m a) (h : Related α Γ ρ σ) :
    sem alg a α (sub ρ m) (run σ (factor D)) := by
  induction D generalizing α ρ σ with
  | var e => exact h e
  | @lam Γ b u v d ih =>
    intro x y e
    apply (sem alg v α).left (contract ρ b x)
    apply (sem alg v α).right (beta σ (factor d) y)
    exact ih (h.add e)
  | app _ _ i l => exact i h _ _ (l h)
  | z => exact fun _ => Iff.rfl
  | q _ ih => exact askIff (fun n => ih h _ _ (numeral α n))
  | @gen _ k _ _ _ ih => intro Y; exact ih (h.weak k Y)
  | @spec _ _ k u x _ ih => exact (hereditary k x u α σ).1 _ _ (ih h _)

def defaultRel : Dict Rel
  | 0 => fun _ => rigid
  | _+1 => fun _ _ => rigid

theorem exactTree (D : Deriv [] m .ground) (t : Tree Nat) :
    Sees m t ↔ Sees (label (factor D)) t := by
  have h := fundamental D (α := defaultRel)
    (ρ := T.var) (σ := T.var) (by intro i a e; simp at e)
  rw [run,subId,subId] at h
  exact h t

theorem observed (D : Deriv [] m .ground) :
    ∃ t, Sees m t ∧ Sees (label (factor D)) t ∧
      ∀ s, (Sees m s ↔ s = t) ∧ (Sees (label (factor D)) s ↔ s = t) := by
  obtain ⟨t,h,e⟩ := unique D
  exact ⟨t,h,(exactTree D t).mp h,fun s => ⟨e s,(exactTree D s).symm.trans (e s)⟩⟩

theorem control :
    ∀ s, Sees (label (factor Capture4.typing)) s ↔ s = Capture4.asked :=
  fun s => (exactTree Capture4.typing s).symm.trans (Capture4.control s)

end Aperture.Tier.Factor
