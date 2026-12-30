import NativeLazyReceiptDeterminism
namespace NativeLazyReceipt
set_option maxHeartbeats 1000000
theorem leaves_pos (t : NTerm) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | pair a b ha hb => simp [leaves]; omega

theorem section_leaves_ge (r t : NTerm) : leaves r ≤ leaves (sectionMap r t) := by
  induction t with
  | leaf => simp [sectionMap]
  | pair a b ha hb => simp [sectionMap, leaves]; omega

theorem section_ne_leaf {r t : NTerm} (hr : r ≠ .leaf) : sectionMap r t ≠ .leaf := by
  cases t <;> simp_all [sectionMap]

theorem section_pair_ne_r (r a b : NTerm) : .pair (sectionMap r a) (sectionMap r b) ≠ r := by
  intro e
  have ex := congrArg leaves e
  simp [leaves] at ex
  have h1 := section_leaves_ge r a
  have h2 := section_leaves_ge r b
  have hp := leaves_pos r
  omega

theorem project_section (r t : NTerm) : project r (sectionMap r t) = t := by
  induction t with
  | leaf => rw [sectionMap, project.eq_def]; simp
  | pair a b ha hb =>
    simp [sectionMap, project, section_pair_ne_r, ha, hb]

theorem project_pair_ne {r a b : NTerm} (h : .pair a b ≠ r) :
    project r (.pair a b) = .pair (project r a) (project r b) := by
  simp [project, h]

theorem project_old {D : List ChartDecl} {old : Nat} {r t : NTerm}
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old r false) (ht : Member D old t true) :
    project r t = t := by
  induction t with
  | leaf => simp [project]
  | pair a b ha hb =>
    have neq : .pair a b ≠ r := by
      intro e
      rw [e] at ht
      have d := Member.det inactive ht
      contradiction
    rw [project_pair_ne neq, ha (down a b ht).1, hb (down a b ht).2]

theorem Member.section_iff {D : List ChartDecl} {old new : Nat} {r t : NTerm}
    (decl : D[new]? = some (.elem old r)) (b : Bool) :
    Member D new (sectionMap r t) b ↔ Member D old t b := by
  constructor
  · intro h
    cases h with
    | base e => simp [decl] at e
    | elem e h =>
      have q := Option.some.inj (decl.symm.trans e)
      injection q
      subst_vars
      simpa [project_section] using h
    | union e _ _ => simp [decl] at e
  · intro h
    apply Member.elem decl
    simpa [project_section] using h


theorem FLocal.output_member {D c a b t z} (h : FLocal D c a b t z)
    (ht : Member D c t true) : Member D c z true := by
  induction h with
  | inactive _ => exact ht
  | leaf h => exact h
  | node ha hx hy hz ix iy iz => exact iz ha

theorem FLocal.output_ne_leaf {D c a b t z} (h : FLocal D c a b t z)
    (ht : t ≠ .leaf) : z ≠ .leaf := by
  induction h with
  | inactive _ => exact ht
  | leaf _ => intro e; cases e
  | node ha hx hy hz ix iy iz => exact iz (by intro e; cases e)

theorem FLocal.active_output_ne_leaf {D c a b t z}
    (h : FLocal D c a b t z) (hact : Member D c (.pair a b) true) :
    z ≠ .leaf := by
  cases h with
  | inactive h => cases Member.det h hact
  | leaf h => intro e; cases e
  | node ha hx hy hz => exact FLocal.output_ne_leaf hz (by intro e; cases e)

theorem Member.pure_pair {D : List ChartDecl} {old new : Nat} {r a b : NTerm}
    {active : Bool} (decl : D[new]? = some (.elem old r))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old r false)
    (ha : Member D old a true) (hb : Member D old b true)
    (hne : .pair a b ≠ r) (h : Member D old (.pair a b) active) :
    Member D new (.pair a b) active := by
  apply Member.elem decl
  rw [project_pair_ne hne, project_old down inactive ha, project_old down inactive hb]
  exact h

theorem FLocal.pure_lift {D : List ChartDecl} {old new : Nat} {reserve a b t z : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (h : FLocal D old a b t z)
    (ha : Member D old a true) (hb : Member D old b true) (ht : Member D old t true)
    (hne : NTerm.pair a b ≠ NTerm.pair reserve .leaf) : FLocal D new a b t z := by
  induction h with
  | inactive h => exact .inactive (Member.pure_pair decl down inactive ha hb hne h)
  | leaf h => exact .leaf (Member.pure_pair decl down inactive ha hb hne h)
  | @node a b x y u v z h hx hy hz ix iy iz =>
    have hxy := down x y ht
    have hu := FLocal.output_member hx hxy.1
    have hv := FLocal.output_member hy hxy.2
    have h_v := FLocal.active_output_ne_leaf hy h
    have hne' : NTerm.pair u v ≠ NTerm.pair reserve .leaf := by
      intro e
      injection e with e1 e2
      exact h_v e2
    exact .node (Member.pure_pair decl down inactive ha hb hne h)
      (ix ha hb hxy.1 hne) (iy ha hb hxy.2 hne)
      (iz hu hv h hne')

theorem FLocal.active_pure_lift {D : List ChartDecl} {old new : Nat} {reserve a b t z : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (h : FLocal D old a b t z)
    (hact : Member D old (.pair a b) true) (ht : Member D old t true) :
    FLocal D new a b t z := by
  have hne : NTerm.pair a b ≠ NTerm.pair reserve .leaf := by
    intro e
    rw [e] at hact
    cases Member.det inactive hact
  exact FLocal.pure_lift decl down inactive h (down a b hact).1 (down a b hact).2 ht hne


theorem Member.elem_inv {D : List ChartDecl} {old new : Nat} {r t : NTerm}
    {b : Bool} (decl : D[new]? = some (.elem old r)) (h : Member D new t b) :
    Member D old (project r t) b := by
  cases h with
  | base e => simp [decl] at e
  | elem e h =>
    have q := Option.some.inj (decl.symm.trans e)
    injection q
    subst_vars
    exact h
  | union e _ _ => simp [decl] at e

theorem Member.pure {D : List ChartDecl} {old new : Nat} {r t : NTerm}
    (decl : D[new]? = some (.elem old r))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old r false) (ht : Member D old t true) :
    Member D new t true := by
  apply Member.elem decl
  rw [project_old down inactive ht]
  exact ht

theorem Member.down_lift {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (a b : NTerm) (h : Member D new (.pair a b) true) :
    Member D new a true ∧ Member D new b true := by
  by_cases e : NTerm.pair a b = NTerm.pair reserve .leaf
  · injection e with e1 e2
    subst_vars
    exact ⟨Member.pure decl down inactive hr, Member.pure decl down inactive hl⟩
  · have h' := Member.elem_inv decl h
    rw [project_pair_ne e] at h'
    exact ⟨Member.elem decl (down _ _ h').1, Member.elem decl (down _ _ h').2⟩

theorem FLocal.inactive_eq {D c a b t z} (h : FLocal D c a b t z)
    (hact : Member D c (.pair a b) false) : z = t :=
  FLocal.det h (.inactive hact)

def ReflectInactive (D : List ChartDecl) (c : Nat) : Prop :=
  ∀ {a b x y u v : NTerm},
    Member D c a true → Member D c b true →
    Member D c x true → Member D c y true →
    FLocal D c a b x u → FLocal D c a b y v →
    Member D c (.pair x y) false → Member D c (.pair u v) false

theorem FLocal.root_project {D : List ChartDecl} {old new : Nat} {reserve a b : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (h : Member D new (.pair a b) true) :
    FLocal D old (project (.pair reserve .leaf) a) (project (.pair reserve .leaf) b)
      .leaf (project (.pair reserve .leaf) (.pair a b)) := by
  by_cases e : NTerm.pair a b = NTerm.pair reserve .leaf
  · injection e with e1 e2
    subst_vars
    rw [project_old down inactive hr, project_old down inactive hl, project.eq_def]
    simp
    exact .inactive inactive
  · have hp := Member.elem_inv decl h
    rw [project_pair_ne e] at hp ⊢
    exact .leaf hp


/-- The relational form of the old ternary left self-distributive law.
    A total old chart with the usual law has this property by uniqueness. -/
def LDClosure (D : List ChartDecl) (c : Nat) : Prop :=
  ∀ {a b x y t u v w p z : NTerm},
    Member D c a true → Member D c b true →
    Member D c x true → Member D c y true → Member D c t true →
    FLocal D c a b x u → FLocal D c a b y v →
    FLocal D c x y t w → FLocal D c a b t p →
    FLocal D c u v p z → FLocal D c a b w z

theorem FLocal.project_lift {D : List ChartDecl} {old new : Nat}
    {reserve a b t z : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old)
    (h : FLocal D new a b t z)
    (ha : Member D new a true) (hb : Member D new b true) (ht : Member D new t true) :
    FLocal D old (project (.pair reserve .leaf) a) (project (.pair reserve .leaf) b)
      (project (.pair reserve .leaf) t) (project (.pair reserve .leaf) z) := by
  induction h with
  | @inactive a b t h =>
    have hp := Member.elem_inv decl h
    have e : NTerm.pair a b ≠ NTerm.pair reserve .leaf := by
      intro e
      rw [e, project.eq_def] at hp
      simp at hp
      cases Member.det hp hl
    rw [project_pair_ne e] at hp
    exact .inactive hp
  | @leaf a b h =>
    rw [project_old down inactive hl]
    exact FLocal.root_project decl down inactive hr hl h
  | @node a b x y u v z h hx hy hz ix iy iz =>
    have hxy := Member.down_lift decl down inactive hr hl x y ht
    have hu := FLocal.output_member hx hxy.1
    have hv := FLocal.output_member hy hxy.2
    exact ld (Member.elem_inv decl ha) (Member.elem_inv decl hb)
      (Member.elem_inv decl hxy.1) (Member.elem_inv decl hxy.2) hl
      (ix ha hb hxy.1) (iy ha hb hxy.2)
      (FLocal.root_project decl down inactive hr hl ht)
      (FLocal.root_project decl down inactive hr hl h)
      (iz hu hv h)


abbrev Actor := NTerm × NTerm
def actorRoot (q : Actor) : NTerm := .pair q.1 q.2
def actorProject (r : NTerm) (q : Actor) : Actor := (project r q.1, project r q.2)

/-- All-right actor game on actual finite F derivations and admitted replies.
    An inactive source has no successors. -/
def ActorStep (D : List ChartDecl) (c : Nat) (p q : Actor) : Prop :=
  Member D c (actorRoot q) true ∧
    ∃ x y : NTerm, Member D c x true ∧ Member D c y true ∧
      FLocal D c q.1 q.2 x p.1 ∧ FLocal D c q.1 q.2 y p.2

theorem ActorStep.target_regular {D : List ChartDecl} {c : Nat} {p q : Actor}
    (reserve : NTerm) (h : ActorStep D c p q) :
    actorRoot p ≠ NTerm.pair reserve .leaf := by
  obtain ⟨hact, x, y, hx, hy, fx, fy⟩ := h
  have hne := FLocal.active_output_ne_leaf fy hact
  intro e
  unfold actorRoot at e
  injection e with _ eb
  exact hne eb

theorem ActorStep.project_regular {D : List ChartDecl} {old new : Nat}
    {reserve : NTerm} {p q : Actor}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old)
    (reg : actorRoot q ≠ NTerm.pair reserve .leaf)
    (h : ActorStep D new p q) :
    ActorStep D old (actorProject (.pair reserve .leaf) p) (actorProject (.pair reserve .leaf) q) := by
  obtain ⟨hact, x, y, hx, hy, fx, fy⟩ := h
  have hab := Member.down_lift decl down inactive hr hl q.1 q.2 hact
  have hroot := Member.elem_inv decl hact
  unfold actorRoot at reg hroot
  rw [project_pair_ne reg] at hroot
  refine ⟨hroot, project (.pair reserve .leaf) x, project (.pair reserve .leaf) y,
    Member.elem_inv decl hx, Member.elem_inv decl hy, ?_, ?_⟩
  · exact FLocal.project_lift decl down inactive hr hl ld fx hab.1 hab.2 hx
  · exact FLocal.project_lift decl down inactive hr hl ld fy hab.1 hab.2 hy

theorem ActorStep.wf_lift {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old) (wf : WellFounded (ActorStep D old)) :
    WellFounded (ActorStep D new) := by
  have regular : ∀ (o : Actor), Acc (ActorStep D old) o →
      ∀ (q : Actor), actorProject (.pair reserve .leaf) q = o →
      actorRoot q ≠ NTerm.pair reserve .leaf → Acc (ActorStep D new) q := by
    intro o ho
    induction ho with
    | intro o h ih =>
      intro q he hreg
      apply Acc.intro
      intro p hp
      have oldstep := ActorStep.project_regular decl down inactive hr hl ld hreg hp
      rw [he] at oldstep
      exact ih _ oldstep p rfl (ActorStep.target_regular reserve hp)
  apply WellFounded.intro
  intro q
  apply Acc.intro
  intro p hp
  exact regular _ (wf.apply _) p rfl (ActorStep.target_regular reserve hp)


theorem Member.total_lift {D : List ChartDecl} {old new : Nat} {r : NTerm}
    (decl : D[new]? = some (.elem old r))
    (total : ∀ t, ∃ b, Member D old t b) : ∀ t, ∃ b, Member D new t b := by
  intro t
  obtain ⟨b,h⟩ := total (project r t)
  exact ⟨b, Member.elem decl h⟩

/-- Finite receipt totality follows from total membership and well-founded
    all-right game, with inner structural recursion on the input tree. -/
theorem FLocal.total_of_wf {D : List ChartDecl} {c : Nat}
    (memberTotal : ∀ t, ∃ b, Member D c t b)
    (down : ∀ a b, Member D c (.pair a b) true → Member D c a true ∧ Member D c b true)
    (wf : WellFounded (ActorStep D c)) :
    ∀ (q : Actor) (t : NTerm), Member D c q.1 true → Member D c q.2 true →
      Member D c t true → ∃ z, FLocal D c q.1 q.2 t z ∧ Member D c z true := by
  intro q
  induction q using wf.induction with
  | h q ih =>
    intro t ha hb ht
    obtain ⟨active, hact⟩ := memberTotal (actorRoot q)
    cases active with
    | false => exact ⟨t,.inactive hact,ht⟩
    | true =>
      induction t with
      | leaf => exact ⟨actorRoot q,.leaf hact,hact⟩
      | pair x y ix iy =>
        obtain ⟨hx,hy⟩ := down x y ht
        obtain ⟨u,fx,hu⟩ := ix hx
        obtain ⟨v,fy,hv⟩ := iy hy
        have edge : ActorStep D c (u,v) q := ⟨hact,x,y,hx,hy,fx,fy⟩
        obtain ⟨z,fz,hz⟩ := ih (u,v) edge (actorRoot q) hu hv hact
        exact ⟨z,.node hact fx fy fz,hz⟩

theorem FLocal.total_lift {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old) (wf : WellFounded (ActorStep D old))
    (memberTotal : ∀ t, ∃ b, Member D old t b) :
    ∀ (q : Actor) (t : NTerm), Member D new q.1 true → Member D new q.2 true →
      Member D new t true → ∃ z, FLocal D new q.1 q.2 t z ∧ Member D new z true :=
  FLocal.total_of_wf (Member.total_lift decl memberTotal)
    (Member.down_lift decl down inactive hr hl) (ActorStep.wf_lift decl down inactive hr hl ld wf)


theorem FLocal.active_on_special {D : List ChartDecl} {old new : Nat}
    {reserve a b : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old) (reflInactive : ReflectInactive D old)
    (wf : WellFounded (ActorStep D old))
    (memberTotal : ∀ t, ∃ b, Member D old t b)
    (hact : Member D new (.pair a b) true) :
    FLocal D new a b (.pair reserve .leaf) (.pair a b) := by
  let r := NTerm.pair reserve .leaf
  have hab := Member.down_lift decl down inactive hr hl a b hact
  have hreserve := Member.pure decl down inactive hr
  have hleaf := Member.pure decl down inactive hl
  obtain ⟨u,hu,hum⟩ := FLocal.total_lift decl down inactive hr hl ld wf memberTotal
    (a,b) reserve hab.1 hab.2 hreserve
  have hy : FLocal D new a b .leaf (.pair a b) := .leaf hact
  have oldx := FLocal.project_lift decl down inactive hr hl ld hu hab.1 hab.2 hreserve
  have oldy := FLocal.project_lift decl down inactive hr hl ld hy hab.1 hab.2 hleaf
  rw [project_old down inactive hr] at oldx
  rw [project_old down inactive hl] at oldy
  have oldinactive := reflInactive (Member.elem_inv decl hab.1) (Member.elem_inv decl hab.2)
    hr hl oldx oldy inactive
  have hne : NTerm.pair u (NTerm.pair a b) ≠ r := by
    intro e
    injection e with _ eb
    cases eb
  have hnew : Member D new (.pair u (.pair a b)) false := by
    apply Member.elem decl
    change Member D old (project r (.pair u (.pair a b))) false
    rw [project_pair_ne hne]
    exact oldinactive
  exact .node hact hu hy (.inactive hnew)

theorem FLocal.section_lift {D : List ChartDecl} {old new : Nat}
    {reserve a b t z : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old) (reflInactive : ReflectInactive D old)
    (wf : WellFounded (ActorStep D old)) (memberTotal : ∀ t, ∃ b, Member D old t b)
    (h : FLocal D old a b t z) :
    FLocal D new (sectionMap (.pair reserve .leaf) a) (sectionMap (.pair reserve .leaf) b)
      (sectionMap (.pair reserve .leaf) t) (sectionMap (.pair reserve .leaf) z) := by
  induction h with
  | @inactive a b t h =>
    have hm := (Member.section_iff decl false).mpr h
    exact .inactive hm
  | @leaf a b h =>
    have hm := (Member.section_iff decl true).mpr h
    exact FLocal.active_on_special decl down inactive hr hl ld reflInactive wf memberTotal
      hm
  | @node a b x y u v z h hx hy hz ix iy iz =>
    have hm := (Member.section_iff decl true).mpr h
    exact .node hm ix iy iz


theorem Member.special_active {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (hl : Member D old .leaf true) :
    Member D new (.pair reserve .leaf) true := by
  apply Member.elem decl
  rw [project.eq_def]
  simpa using hl

theorem FLocal.special_SH {D : List ChartDecl} {old new : Nat} {reserve t : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old) (reflInactive : ReflectInactive D old)
    (wf : WellFounded (ActorStep D old)) (memberTotal : ∀ t, ∃ b, Member D old t b)
    (ht : Member D new t true) :
    FLocal D new reserve .leaf t
      (sectionMap (.pair reserve .leaf) (project (.pair reserve .leaf) t)) := by
  let r := NTerm.pair reserve .leaf
  have hact := Member.special_active decl hl
  induction t with
  | leaf =>
    rw [project_old down inactive hl, sectionMap]
    exact .leaf hact
  | pair x y ix iy =>
    have hxy := Member.down_lift decl down inactive hr hl x y ht
    have hx := ix hxy.1
    have hy := iy hxy.2
    by_cases e : NTerm.pair x y = r
    · have hp : project r (NTerm.pair x y) = .leaf := by
        rw [e, project.eq_def]; simp
      change FLocal D new reserve .leaf (.pair x y) (sectionMap r (project r (.pair x y)))
      rw [hp, sectionMap]
      have hmem : Member D old (.pair (project r x) (project r y)) false := by
        unfold r at e
        injection e with e1 e2
        subst_vars
        rw [project_old down inactive hr, project_old down inactive hl]
        exact inactive
      have hmem' := (Member.section_iff decl false).mpr hmem
      exact .node hact hx hy (.inactive hmem')
    · change FLocal D new reserve .leaf (.pair x y) (sectionMap r (project r (.pair x y)))
      rw [project_pair_ne e, sectionMap]
      have hmem := Member.elem_inv decl ht
      change Member D old (project r (.pair x y)) true at hmem
      rw [project_pair_ne e] at hmem
      have hmem' := (Member.section_iff decl true).mpr hmem
      exact .node hact hx hy
        (FLocal.active_on_special decl down inactive hr hl ld reflInactive wf memberTotal hmem')


theorem Member.inactive_root_project {D : List ChartDecl} {old new : Nat}
    {reserve x y : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (hl : Member D old .leaf true) (h : Member D new (.pair x y) false) :
    Member D old (.pair (project (.pair reserve .leaf) x) (project (.pair reserve .leaf) y)) false := by
  have hp := Member.elem_inv decl h
  have e : NTerm.pair x y ≠ NTerm.pair reserve .leaf := by
    intro e
    rw [e, project.eq_def] at hp
    simp at hp
    cases Member.det hp hl
  rw [project_pair_ne e] at hp
  exact hp

theorem ReflectInactive.lift {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (down : ∀ a b, Member D old (.pair a b) true → Member D old a true ∧ Member D old b true)
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) (hl : Member D old .leaf true)
    (ld : LDClosure D old) (reflInactive : ReflectInactive D old)
    (memberTotal : ∀ t, ∃ b, Member D old t b) : ReflectInactive D new := by
  intro a b x y u v ha hb hx hy fx fy hxy
  obtain ⟨act,hact⟩ := Member.total_lift decl memberTotal (.pair a b)
  cases act with
  | false =>
    have eu := FLocal.inactive_eq fx hact
    have ev := FLocal.inactive_eq fy hact
    subst_vars
    exact hxy
  | true =>
    have oldx := FLocal.project_lift decl down inactive hr hl ld fx ha hb hx
    have oldy := FLocal.project_lift decl down inactive hr hl ld fy ha hb hy
    have oldi := Member.inactive_root_project decl hl hxy
    have hmem := reflInactive (Member.elem_inv decl ha) (Member.elem_inv decl hb)
      (Member.elem_inv decl hx) (Member.elem_inv decl hy) oldx oldy oldi
    have hne : NTerm.pair u v ≠ NTerm.pair reserve .leaf := by
      intro e
      injection e with _ ev
      exact FLocal.active_output_ne_leaf fy hact ev
    apply Member.elem decl
    rw [project_pair_ne hne]
    exact hmem


/-- A total actual operation on admitted terms extracted from the finite
    relation after WF has been proved; proof-only classical choice. -/
abbrev Carrier (D : List ChartDecl) (c : Nat) := {t : NTerm // Member D c t true}
abbrev VActor (D : List ChartDecl) (c : Nat) := Carrier D c × Carrier D c

def rawActor {D c} (q : VActor D c) : Actor := (q.1.val,q.2.val)
def VStep (D : List ChartDecl) (c : Nat) (p q : VActor D c) : Prop :=
  ActorStep D c (rawActor p) (rawActor q)

structure TotalChart (D : List ChartDecl) (c : Nat) : Prop where
  memberTotal : ∀ t, ∃ b, Member D c t b
  down : ∀ a b, Member D c (.pair a b) true → Member D c a true ∧ Member D c b true
  wf : WellFounded (ActorStep D c)
  leaf : Member D c .leaf true

noncomputable def TotalChart.eval {D c} (G : TotalChart D c)
    (q : VActor D c) (t : Carrier D c) : Carrier D c :=
  let h := FLocal.total_of_wf G.memberTotal G.down G.wf (rawActor q) t.val
    q.1.property q.2.property t.property
  ⟨Classical.choose h, (Classical.choose_spec h).2⟩

theorem TotalChart.eval_receipt {D c} (G : TotalChart D c)
    (q : VActor D c) (t : Carrier D c) :
    FLocal D c q.1.val q.2.val t.val (G.eval q t).val := by
  unfold TotalChart.eval
  exact (Classical.choose_spec (FLocal.total_of_wf G.memberTotal G.down G.wf
    (rawActor q) t.val q.1.property q.2.property t.property)).1

theorem TotalChart.eval_unique {D c} (G : TotalChart D c)
    (q : VActor D c) (t u : Carrier D c)
    (h : FLocal D c q.1.val q.2.val t.val u.val) : G.eval q t = u :=
  Subtype.ext (FLocal.det (G.eval_receipt q t) h)

def TotalChart.root {D c} (_G : TotalChart D c) (q : VActor D c)
    (h : Member D c (actorRoot (rawActor q)) true) : Carrier D c :=
  ⟨actorRoot (rawActor q),h⟩

theorem TotalChart.eval_inactive {D c} (G : TotalChart D c)
    (q : VActor D c) (t : Carrier D c) (h : Member D c (actorRoot (rawActor q)) false) :
    G.eval q t = t :=
  G.eval_unique q t t (.inactive h)

theorem TotalChart.eval_leaf {D c} (G : TotalChart D c)
    (q : VActor D c) (h : Member D c (actorRoot (rawActor q)) true) :
    G.eval q ⟨.leaf,G.leaf⟩ = G.root q h :=
  G.eval_unique q _ _ (.leaf h)

theorem TotalChart.eval_node {D c} (G : TotalChart D c)
    (q : VActor D c) (h : Member D c (actorRoot (rawActor q)) true)
    (x y : Carrier D c) (hxy : Member D c (.pair x.val y.val) true) :
    G.eval q ⟨.pair x.val y.val,hxy⟩ =
      G.eval (G.eval q x, G.eval q y) (G.root q h) := by
  apply G.eval_unique
  exact .node h (G.eval_receipt q x) (G.eval_receipt q y)
    (G.eval_receipt (G.eval q x,G.eval q y) (G.root q h))

theorem TotalChart.eval_step {D c} (G : TotalChart D c)
    (q : VActor D c) (h : Member D c (actorRoot (rawActor q)) true)
    (x y : Carrier D c) : VStep D c (G.eval q x,G.eval q y) q :=
  ⟨h,x.val,y.val,x.property,y.property,G.eval_receipt q x,G.eval_receipt q y⟩

theorem TotalChart.vwf {D c} (G : TotalChart D c) : WellFounded (VStep D c) :=
  InvImage.wf rawActor G.wf


theorem TotalChart.eval_ld {D c} (G : TotalChart D c)
    (reflect : ReflectInactive D c) :
    ∀ (q s : VActor D c) (t : Carrier D c),
      G.eval q (G.eval s t) =
        G.eval (G.eval q s.1,G.eval q s.2) (G.eval q t) := by
  intro q
  induction q using G.vwf.induction with
  | h q ihq =>
    intro s
    induction s using G.vwf.induction with
    | h s ihs =>
      intro t
      obtain ⟨aq,hq⟩ := G.memberTotal (actorRoot (rawActor q))
      cases aq with
      | false =>
        simp only [G.eval_inactive q _ hq]
      | true =>
        obtain ⟨as,hs⟩ := G.memberTotal (actorRoot (rawActor s))
        cases as with
        | false =>
          have hnew : Member D c (actorRoot (rawActor (G.eval q s.1,G.eval q s.2))) false :=
            reflect q.1.property q.2.property s.1.property s.2.property
              (G.eval_receipt q s.1) (G.eval_receipt q s.2) hs
          rw [G.eval_inactive s t hs, G.eval_inactive _ _ hnew]
        | true =>
          induction t using (InvImage.wf (fun t : Carrier D c => leaves t.val) Nat.lt_wfRel.wf).induction with
          | h t iht =>
            cases e : t.val with
            | leaf =>
              have et : t = ⟨NTerm.leaf,G.leaf⟩ := Subtype.ext e
              rw [et, G.eval_leaf s hs, G.eval_leaf q hq]
              exact G.eval_node q hq s.1 s.2 hs
            | pair a b =>
              have hxy : Member D c (.pair a b) true := e ▸ t.property
              let x : Carrier D c := ⟨a,(G.down a b hxy).1⟩
              let y : Carrier D c := ⟨b,(G.down a b hxy).2⟩
              have et : t = ⟨NTerm.pair x.val y.val,hxy⟩ := Subtype.ext e
              have xlt : InvImage (fun m n : Nat => m < n) (fun t : Carrier D c => leaves t.val) x t := by
                change leaves a < leaves t.val
                rw [e]
                simp [leaves]
                have hp := leaves_pos b
                omega
              have ylt : InvImage (fun m n : Nat => m < n) (fun t : Carrier D c => leaves t.val) y t := by
                change leaves b < leaves t.val
                rw [e]
                simp [leaves]
                have hp := leaves_pos a
                omega
              have ex := iht x xlt
              have ey := iht y ylt
              rw [et, G.eval_node s hs x y hxy, G.eval_node q hq x y hxy]
              rw [ihs (G.eval s x,G.eval s y) (G.eval_step s hs x y) (G.root s hs)]
              rw [ihq (G.eval q s.1,G.eval q s.2) (G.eval_step q hq s.1 s.2)
                (G.eval q x,G.eval q y) (G.root q hq)]
              change G.eval (G.eval q (G.eval s x),G.eval q (G.eval s y)) (G.eval q (G.root s hs)) =
                G.eval (G.eval (G.eval q s.1,G.eval q s.2) (G.eval q x),
                  G.eval (G.eval q s.1,G.eval q s.2) (G.eval q y))
                  (G.eval (G.eval q s.1,G.eval q s.2) (G.root q hq))
              rw [ex,ey]
              exact congrArg _ (G.eval_node q hq s.1 s.2 hs)


theorem TotalChart.ldClosure {D c} (G : TotalChart D c)
    (reflect : ReflectInactive D c) : LDClosure D c := by
  intro a b x y t u v w p z ha hb hx hy ht fx fy fw fp fz
  let A : VActor D c := (⟨a,ha⟩,⟨b,hb⟩)
  let B : VActor D c := (⟨x,hx⟩,⟨y,hy⟩)
  let T : Carrier D c := ⟨t,ht⟩
  let U : Carrier D c := ⟨u,FLocal.output_member fx hx⟩
  let V : Carrier D c := ⟨v,FLocal.output_member fy hy⟩
  let W : Carrier D c := ⟨w,FLocal.output_member fw ht⟩
  let P : Carrier D c := ⟨p,FLocal.output_member fp ht⟩
  let Z : Carrier D c := ⟨z,FLocal.output_member fz P.property⟩
  have eu := G.eval_unique A B.1 U fx
  have ev := G.eval_unique A B.2 V fy
  have ew := G.eval_unique B T W fw
  have ep := G.eval_unique A T P fp
  have ez := G.eval_unique (U,V) P Z fz
  have law := G.eval_ld reflect A B T
  rw [ew,eu,ev,ep,ez] at law
  have recv := G.eval_receipt A W
  rw [law] at recv
  exact recv

structure GoodChart (D : List ChartDecl) (c : Nat) : Prop extends TotalChart D c where
  reflect : ReflectInactive D c

theorem GoodChart.lift {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (G : GoodChart D old)
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true) :
    GoodChart D new := by
  let ld : LDClosure D old := G.toTotalChart.ldClosure G.reflect
  exact {
    memberTotal := Member.total_lift decl G.memberTotal
    down := Member.down_lift decl G.down inactive hr G.leaf
    wf := ActorStep.wf_lift decl G.down inactive hr G.leaf ld G.wf
    leaf := Member.pure decl G.down inactive G.leaf
    reflect := ReflectInactive.lift decl G.down inactive hr G.leaf ld G.reflect G.memberTotal
  }

theorem GoodChart.base {D : List ChartDecl} {c : Nat}
    (decl : D[c]? = some .base) : GoodChart D c := by
  have inactivePair : ∀ a b : NTerm, Member D c (.pair a b) false := by
    intro a b
    exact Member.base decl
  have noActivePair : ∀ a b : NTerm, ¬ Member D c (.pair a b) true := by
    intro a b h
    cases Member.det (inactivePair a b) h
  exact {
    memberTotal := fun t => ⟨decide (t = .leaf), Member.base decl⟩
    down := fun a b h => False.elim (noActivePair a b h)
    wf := ⟨fun q => Acc.intro q (fun p h => False.elim (noActivePair q.1 q.2 h.1))⟩
    leaf := Member.base decl
    reflect := fun {_ _ _ _ _ _} _ _ _ _ _ _ _ => inactivePair _ _
  }


namespace SafeLiftCanary

def t1 : NTerm := .pair .leaf .leaf
def t2 : NTerm := .pair t1 .leaf
def D : List ChartDecl := [.base,.elem 0 t1,.elem 1 t2]

theorem good0 : GoodChart D 0 := GoodChart.base rfl

theorem good1 : GoodChart D 1 :=
  GoodChart.lift good0 rfl (Member.base rfl) (Member.base rfl)

theorem t1_member : Member D 1 t1 true := Member.special_active rfl good0.leaf

theorem t2_old_inactive : Member D 1 t2 false := by
  apply Member.elem (old := 0) (r := t1) rfl
  have h : project t1 t2 = t1 := by simp [t1,t2,project]
  rw [h]
  exact Member.base rfl

theorem good2 : GoodChart D 2 :=
  GoodChart.lift good1 rfl t2_old_inactive t1_member

theorem actual_special : FLocal D 2 t1 .leaf t1 (sectionMap t2 t1) := by
  have hp := Member.pure (D := D) (new := 2) rfl good1.down t2_old_inactive t1_member
  have hs := FLocal.special_SH rfl good1.down t2_old_inactive t1_member good1.leaf
    (good1.toTotalChart.ldClosure good1.reflect) good1.reflect good1.wf good1.memberTotal hp
  change FLocal D 2 t1 .leaf t1 (sectionMap t2 (project t2 t1)) at hs
  rw [project_old good1.down t2_old_inactive t1_member] at hs
  exact hs

end SafeLiftCanary
end NativeLazyReceipt

#print axioms NativeLazyReceipt.project_section
#print axioms NativeLazyReceipt.FLocal.active_pure_lift
#print axioms NativeLazyReceipt.FLocal.project_lift
#print axioms NativeLazyReceipt.ActorStep.wf_lift
#print axioms NativeLazyReceipt.FLocal.total_lift
#print axioms NativeLazyReceipt.FLocal.section_lift
#print axioms NativeLazyReceipt.FLocal.special_SH
#print axioms NativeLazyReceipt.TotalChart.eval_ld
#print axioms NativeLazyReceipt.GoodChart.lift
#print axioms NativeLazyReceipt.SafeLiftCanary.good2
#print axioms NativeLazyReceipt.SafeLiftCanary.actual_special

