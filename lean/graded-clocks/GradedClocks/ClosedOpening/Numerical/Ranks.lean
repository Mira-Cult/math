import GradedClocks.ClosedOpening.Numerical.Comparison
import GradedClocks.ClosedOpening

/-!
# Bounding both physical ranks by the position of the empty word

Search terms · full histories | all prompts | extension-first rank |
canonical wire | all legal choices | union of the two constituents

A prefix is a digit word. At each prefix we check membership in the
original union, so shared prefixes occur once and no constituent switch
creates a path. An omitted move uses digit zero as in Graded.branch.
The unrestricted digit parameter of a physical Wire step indexes copies of
the same child. Only the canonical digit enters the decorated history. The extension argument
appears at the end of the all-play upper proof in closed-openings.tex
(label thm:portupper).
-/

set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.KB Aperture.Descent Aperture.Tree
noncomputable section

variable {n d : Nat} {w : Word}

/-- A strict edge between concrete numerical histories. -/
def Extension (n d : Nat) (v w : Word) : Prop :=
  ∃ a, v = w ++ [a] ∧ accepts n d v

theorem extensionWF (n d : Nat) : WellFounded (Extension n d) := by
  apply Subrelation.wf _ (InvImage.wf pack (K n d).wf)
  rintro _ _ ⟨a,rfl,h⟩
  exact K_extension h

/-- On a live constituent the physical prompt flags agree, by the
two shadow equalities below. On terminals the flag is immaterial. -/
def atPrompt (d : Nat) (w : Word) : Bool :=
  match Arrow.play (clock 0 d) start w with
  | some (.run _ (op :: _)) => Graded.prompt op
  | _ => false

theorem decoratedPrompt {x : Cell} {k : List Frame} {op : Frame}
    (p : play n d start w = some (.run x (op :: k))) :
    atPrompt d w = boardPrompt op := by
  obtain ⟨u,e,h|h⟩ := shadow p
  · subst u
    change Arrow.play (clock 0 d) start w = _ at e
    rw [atPrompt,e]
    rfl
  · contradiction

theorem arrowPrompt {x : Arrow.V} {k : List Arrow.I} {op : Arrow.I}
    (p : Arrow.play (Arrow.board d) start w = some (.run x (op :: k))) :
    atPrompt d w = Graded.prompt op := by
  obtain ⟨u,e,h|h⟩ := Arrow.shadow _ _ _ _ p
  · subst u
    rw [atPrompt,e]
  · contradiction

/-- Natural branching with the exact set of admitted successors.
At a nonempty set a missing index aliases an existing successor, as
in Descent.position. An empty set gives a leaf, with no extra move. -/
private def layer (n d : Nat) (full : Bool) (w : Word)
    (rec : (v : Word) → Extension n d v w → Tree Nat) : Tree Nat := by
  classical
  exact if h : ∃ a, accepts n d (w ++ [a]) then
    let f := fun a => if e : accepts n d (w ++ [a]) then rec _ ⟨a,rfl,e⟩
      else rec _ ⟨h.choose,rfl,h.choose_spec⟩
    if full || atPrompt d w then .node f else f 0
  else .leaf

/-- The two all-choice measurements on the union. -/
def histories (n d : Nat) (full : Bool) : Word → Tree Nat :=
  (extensionWF n d).fix (layer n d full)

private theorem histories_eq (n d : Nat) (full : Bool) (w : Word) :
    histories n d full w = layer n d full w (fun v _ => histories n d full v) := by
  unfold histories
  rw [WellFounded.fix_eq]

private theorem nodeBound {f : Nat → Tree Nat} {u : Tree Nat}
    (e : ∀ i, Earlier (f i) u) : Tree.node f ≼ u := by
  cases u with
  | leaf => exact False.elim (e 0 True.intro)
  | node _ => exact fun i => predecessor.mp (e i)

/-- The exact successor-inside-supremum equation. Only true accepted
extensions figure in the rank. In particular an illegal Wire digit
contributes no child, even a leaf. -/
theorem retained_iff {full : Bool} (keep : (full || atPrompt d w) = true) (u : Tree Nat) :
    histories n d full w ≼ u ↔
      ∀ a, accepts n d (w ++ [a]) → Earlier (histories n d full (w ++ [a])) u := by
  classical
  rw [histories_eq,layer]
  split
  next h =>
    let f := fun i => if accepts n d (w ++ [i]) then histories n d full (w ++ [i])
      else histories n d full (w ++ [h.choose])
    change Tree.node f ≼ u ↔ _
    constructor
    · intro le a ha rev
      have e : f a = histories n d full (w ++ [a]) := ite_eq_left ha
      rw [← e] at rev
      exact Tree.strict f a (Tree.trans le rev)
    · intro early
      apply nodeBound
      intro i
      unfold f
      split
      · exact early _ ‹_›
      · exact early _ h.choose_spec
  next h =>
    exact ⟨fun _ a p => False.elim (h ⟨a,p⟩), fun _ => True.intro⟩

theorem terminal_eq (full : Bool) (h : ¬ ∃ a, accepts n d (w ++ [a])) :
    histories n d full w = .leaf := by
  classical
  rw [histories_eq, layer, dite_eq_right h]

private theorem arrowSnoc {s : Arrow.S} {x : Arrow.V} {k : List Arrow.I} {op : Arrow.I}
    (p : Arrow.play (Arrow.board d) s w = some (.run x (op :: k))) (a : Nat) :
    Arrow.play (Arrow.board d) s (w ++ [a]) = some (step (Arrow.board d) x k a op) := by
  induction w generalizing s with
  | nil => cases p; rfl
  | cons i w ih =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try contradiction
    exact ih (s := step (Arrow.board d) x k i op) p

private theorem forcedNext (n d a : Nat) (x : Cell) (k : List Frame) (op : Frame) :
    next n d (forced a op) (.run x (op :: k)) = some (step (board n d) x k a op) := by
  cases op <;> try rfl
  simp [next,forced,legalDigit,step,board]

private theorem decoratedSnoc {s : Position} {x : Cell} {k : List Frame} {op : Frame}
    (p : play n d s w = some (.run x (op :: k))) (a : Nat) :
    play n d s (w ++ [forced a op]) = some (step (board n d) x k a op) := by
  induction w generalizing s with
  | nil =>
    cases p
    simp [play,forcedNext]
  | cons i w ih =>
    cases e : next n d i s with
    | none => simp [play,e] at p
    | some t =>
      simp only [List.cons_append,play,e,Option.bind_some] at p ⊢
      exact ih p

private theorem lastArrow {s t : Arrow.S} {a : Nat}
    (p : Arrow.play (Arrow.board d) s (w ++ [a]) = some t) :
    ∃ x k op, Arrow.play (Arrow.board d) s w = some (.run x (op :: k)) ∧
      step (Arrow.board d) x k a op = t := by
  induction w generalizing s with
  | nil =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try contradiction
    exact ⟨x,k,op,rfl,Option.some.inj p⟩
  | cons i w ih =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try contradiction
    exact ih (s := step (Arrow.board d) x k i op) p

private theorem lastDecorated {t : Position} {a : Nat}
    (p : play n d start (w ++ [a]) = some t) :
    ∃ x k op, play n d start w = some (.run x (op :: k)) ∧
      step (board n d) x k a op = t := by
  obtain ⟨s,pw,pa⟩ := preplay p
  have e : next n d a s = some t := by
    cases h : next n d a s <;> simp [play,h] at pa <;> simp [pa]
  obtain ⟨x,k,op,rfl,h⟩ := actualStep e
  exact ⟨x,k,op,pw,h⟩

private theorem zeroLegal {a : Nat} (h : accepts n d (w ++ [a]))
    (hidden : atPrompt d w = false) : accepts n d (w ++ [0]) := by
  simp only [accepts,legal,Bool.or_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at h ⊢
  rcases h with ⟨s,ps⟩|⟨hn,s,ps⟩
  · obtain ⟨x,k,op,pw,_⟩ := lastArrow ps
    exact .inl ⟨_,arrowSnoc pw 0⟩
  · obtain ⟨x,k,op,pw,_⟩ := lastDecorated ps
    rw [decoratedPrompt pw] at hidden
    have eq : forced 0 op = 0 := by cases op <;> first | rfl | contradiction
    exact .inr ⟨hn,_,by simpa only [eq] using decoratedSnoc pw 0⟩

/-- When counting only prompts, a live hidden step retains the same
rank as the successor reached with digit zero. -/
theorem omitted_eq (hidden : atPrompt d w = false)
    (live : ∃ a, accepts n d (w ++ [a])) :
    histories n d false w = histories n d false (w ++ [0]) := by
  classical
  have z := zeroLegal live.choose_spec hidden
  rw [histories_eq,layer,dite_eq_left live]
  simp [hidden,z]

/-- A rank certificate for either counting convention. Every accepted
edge must decrease at a retained instruction. For an omitted instruction
a weak inequality suffices. -/
theorem rankFromLabels (n d : Nat) (full : Bool) (label : Word → Tree Nat)
    (edge : ∀ w a, accepts n d (w ++ [a]) →
      if full || atPrompt d w then Earlier (label (w ++ [a])) (label w)
      else label (w ++ [a]) ≼ label w) (w : Word) :
    histories n d full w ≼ label w := by
  induction w using (extensionWF n d).induction with
  | h w ih =>
    by_cases keep : (full || atPrompt d w) = true
    · apply (retained_iff keep _).mpr
      intro a ha rev
      have drop := edge w a ha
      rw [ite_eq_left keep] at drop
      exact drop (Tree.trans rev (ih _ ⟨a,rfl,ha⟩))
    by_cases live : ∃ a, accepts n d (w ++ [a])
    · have ha : atPrompt d w = false := by simp_all
      have f : full = false := by simp_all
      have z := zeroLegal live.choose_spec ha
      have drop := edge w 0 z
      rw [ite_eq_right keep] at drop
      subst full
      rw [omitted_eq ha live]
      exact Tree.trans (ih _ ⟨0,rfl,z⟩) drop
    · rw [terminal_eq full live]
      trivial

theorem promptBelowFull (n d : Nat) (w : Word) :
    histories n d false w ≼ histories n d true w := by
  apply rankFromLabels n d false (histories n d true)
  intro v a hv
  have drop := (retained_iff (n:=n) (d:=d) (w:=v) (full:=true) rfl _).mp (Tree.refl _) a hv
  split
  · exact drop
  · exact drop.le

/-- Every physical step, including a hidden one, decreases in K. -/
theorem historyPosition (n d : Nat) (full : Bool) (w : Word) :
    histories n d full w ≼ position (K n d) (pack w) := by
  apply rankFromLabels n d full (fun v => position (K n d) (pack v))
  intro v a hv
  have drop := (reflects _ _ _).mp (K_extension hv)
  split
  · exact drop
  · exact drop.le

theorem historiesStrict (n d : Nat) (full : Bool) :
    Earlier (histories n d full []) (descent (K n d)) := by
  intro rev
  exact lowerSegment _ (rootCovers _) (x := pack []) True.intro
    (Tree.trans rev (historyPosition n d full []))

/-- Map all physical indices to accepted digits. An omitted move always
maps the default digit to itself. -/
private theorem includeLayer (full : Bool) (children : Nat → Tree Nat)
    (digit : Nat → Nat) (legal : ∀ a, accepts n d (w ++ [digit a]))
    (fixed : atPrompt d w = false → digit 0 = 0)
    (ih : ∀ a, children a ≼ histories n d full (w ++ [digit a])) :
    (if full || atPrompt d w then Tree.node children else children 0) ≼ histories n d full w := by
  split
  · rename_i keep
    have each := (retained_iff (n := n) keep _).mp (Tree.refl _)
    apply nodeBound
    exact fun a rev => each _ (legal a) (Tree.trans rev (ih a))
  · rename_i hide
    have ha : atPrompt d w = false := by simp_all
    have f : full = false := by simp_all
    subst full
    rw [omitted_eq ha ⟨_,legal 0⟩]
    simpa only [fixed ha] using ih 0

/-- No level condition is needed on the arrow-only constituent. -/
theorem arrowBelow (n : Nat) (full : Bool) {s : Arrow.S}
    (p : Arrow.play (Arrow.board d) start w = some s)
    (acc : Acc (Edge (Arrow.board d)) s) :
    branch (fun op => full || Graded.prompt op) s acc ≼ histories n d full w := by
  induction acc generalizing w with
  | intro s nexts ih =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try trivial
    rw [unfoldBranch]
    let F := fun a => branch (fun op => full || Graded.prompt op)
      (step (Arrow.board d) x k a op) ((Acc.intro _ nexts).inv (.move x k op a))
    change (if full || Graded.prompt op then Tree.node F else F 0) ≼ _
    rw [← arrowPrompt p]
    apply includeLayer full F id _ (fun _ => rfl)
    · exact fun a => ih _ (.move x k op a) (arrowSnoc p a)
    · exact fun a => arrowPart _ _ _ (Option.isSome_iff_exists.mpr ⟨_,arrowSnoc p a⟩)

/-- Every branch of the physical machine lifts to the legal-digit tree.
All Wire copies use the canonical digit. A rejected Build really is a
child, with no successors. -/
theorem decoratedBelow (hn : 0 < n) (full : Bool) {s : Position}
    (p : play n d start w = some s) (acc : Acc (Edge (board n d)) s) :
    branch (fun op => full || boardPrompt op) s acc ≼ histories n d full w := by
  induction acc generalizing w with
  | intro s nexts ih =>
    obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> try trivial
    rw [unfoldBranch]
    let F := fun a => branch (fun op => full || boardPrompt op)
      (step (board n d) x k a op) ((Acc.intro _ nexts).inv (.move x k op a))
    change (if full || boardPrompt op then Tree.node F else F 0) ≼ _
    rw [← decoratedPrompt p]
    refine includeLayer full F (fun a => forced a op) ?_ ?_ ?_
    · intro a
      simp [accepts,hn,legal,decoratedSnoc p a]
    · rw [decoratedPrompt p]
      cases op <;> first | intro; rfl | intro; contradiction
    · exact fun a => ih _ (.move x k op a) (decoratedSnoc p a)

theorem arrowStops (d : Nat) : Stops (Arrow.board d) start := by
  rw [Arrow.boardEqArrowFloor]
  exact ArrowFloor.stopsFrom (clockStops 0 d)

theorem arrowPosition (n d : Nat) (full : Bool) :
    branch (fun op => full || Graded.prompt op) start (accessible (arrowStops d)) ≼
      position (K n d) (pack []) :=
  Tree.trans (arrowBelow n full (w := []) rfl _) (historyPosition n d full [])

theorem boardPosition (hn : 0 < n) (d : Nat) (full : Bool) :
    branch (fun op => full || boardPrompt op) start (accessible (boardStops n d)) ≼
      position (K n d) (pack []) :=
  Tree.trans (decoratedBelow hn full (w := []) rfl _) (historyPosition n d full [])

theorem boardStrict (hn : 0 < n) (d : Nat) (full : Bool) :
    Earlier (branch (fun op => full || boardPrompt op) start (accessible (boardStops n d)))
      (descent (K n d)) :=
  fun rev => historiesStrict n d full
    (Tree.trans rev (decoratedBelow hn full (w := []) rfl _))

theorem queryStrict (hn : 0 < n) {t : Tree Nat} (h : BoardShows n d start t) :
    Earlier t (descent (K n d)) :=
  fun rev => boardStrict hn d false
    (Tree.trans rev (h.rankLower (accessible (boardStops n d)) false))

/-! The reverse comparison uses the finiteness of the union. Each
admitted child belongs to one or two actual plays. Two strict bounds
below a target have a common strict bound below the target. -/

private def runBound {P W : Type} (R : Rules P W) (keep : Op P W → Bool)
    (s : Option (State P W)) (B : Tree Nat → Prop) : Prop :=
  ∀ t, s = some t → ∃ acc : Acc (Edge R) t, B (branch keep t acc)

private def both (n d : Nat) (full : Bool) (w : Word) (B : Tree Nat → Prop) : Prop :=
  runBound (Arrow.board d) (fun op => full || Graded.prompt op)
      (Arrow.play (Arrow.board d) start w) B ∧
  runBound (board n d) (fun op => full || boardPrompt op)
      (if 0 < n then play n d start w else none) B

private theorem oneBound {P W : Type} {R : Rules P W} {keep : Op P W → Bool}
    {s : Option (State P W)} {u : Tree Nat}
    (h : runBound R keep s (fun t => Earlier t u)) (z : Earlier .leaf u) :
    ∃ v, Earlier v u ∧ runBound R keep s (· ≼ v) := by
  cases s with
  | none => exact ⟨_,z,fun _ e => by contradiction⟩
  | some x =>
    obtain ⟨acc,ha⟩ := h x rfl
    refine ⟨_,ha,?_⟩
    rintro _ e
    cases e
    exact ⟨acc,Tree.refl _⟩

private theorem common {full : Bool} {u : Tree Nat} (p : accepts n d w)
    (h : both n d full w (fun t => Earlier t u)) :
    ∃ v, Earlier v u ∧ both n d full w (· ≼ v) := by
  have z : Earlier .leaf u := by
    intro rev
    simp only [accepts,legal,Bool.or_eq_true,Bool.and_eq_true,Option.isSome_iff_exists,
      decide_eq_true_eq] at p
    rcases p with ⟨s,e⟩|⟨hn,s,e⟩
    · obtain ⟨_,bad⟩ := h.1 s e
      exact bad (Tree.trans rev True.intro)
    · obtain ⟨_,bad⟩ := h.2 s (by rw [ite_eq_left hn,e])
      exact bad (Tree.trans rev True.intro)
  obtain ⟨u₁,h₁,a⟩ := oneBound h.1 z
  obtain ⟨u₂,h₂,b⟩ := oneBound h.2 z
  rcases Tree.total u₁ u₂ with e|e
  · refine ⟨_,h₂,?_,b⟩
    intro s p
    obtain ⟨acc,r⟩ := a s p
    exact ⟨acc,Tree.trans r e⟩
  · refine ⟨_,h₁,a,?_⟩
    intro s p
    obtain ⟨acc,r⟩ := b s p
    exact ⟨acc,Tree.trans r e⟩

private theorem childBound {P W : Type} {R : Rules P W} {keep : Op P W → Bool}
    {x k op} {acc : Acc (Edge R) (.run x (op::k))} {a : Nat} {u : Tree Nat}
    (h : branch keep _ acc ≼ u) (ha : keep op = false → a = 0) :
    ∃ ht : Acc (Edge R) (step R x k a op),
      let v := branch keep _ ht
      if keep op then Earlier v u else v ≼ u := by
  rw [unfoldBranch] at h
  refine ⟨acc.inv (.move x k op a),?_⟩
  split at h
  · rename_i e
    simp only [e,ite_true]
    intro rev
    exact Tree.strict _ a (Tree.trans h rev)
  · rename_i e
    have z := ha (by simp_all)
    subst a
    simpa [e] using h

private theorem bothChild {a : Nat} {full : Bool} {u : Tree Nat}
    (h : both n d full w (· ≼ u)) (ha : (full || atPrompt d w) = false → a = 0) :
    both n d full (w ++ [a]) (fun t => if full || atPrompt d w then Earlier t u else t ≼ u) := by
  constructor
  · intro s p
    obtain ⟨x,k,op,pw,rfl⟩ := lastArrow p
    obtain ⟨acc,b⟩ := h.1 _ pw
    rw [arrowPrompt pw] at ha ⊢
    exact childBound b ha
  · intro s p
    split at p
    · rename_i hn
      obtain ⟨x,k,op,pw,rfl⟩ := lastDecorated p
      obtain ⟨acc,b⟩ := h.2 _ (by rw [ite_eq_left hn,pw])
      rw [decoratedPrompt pw] at ha ⊢
      exact childBound b ha
    · contradiction

private theorem historiesBound {full : Bool} {u : Tree Nat}
    (h : both n d full w (· ≼ u)) : histories n d full w ≼ u := by
  induction w using (extensionWF n d).induction generalizing u with
  | h w ih =>
    by_cases keep : (full || atPrompt d w) = true
    · apply (retained_iff keep u).mpr
      intro a ha
      have c := bothChild (a := a) h (by simp [keep])
      simp only [keep,ite_true] at c
      obtain ⟨v,lt,b⟩ := common ha c
      exact fun rev => lt (Tree.trans rev (ih _ ⟨a,rfl,ha⟩ b))
    by_cases live : ∃ a, accepts n d (w ++ [a])
    · have ha : atPrompt d w = false := by simp_all
      have c := bothChild (a := 0) h (fun _ => rfl)
      simp only [keep] at c
      have f : full = false := by simp_all
      subst full
      rw [omitted_eq ha live]
      exact ih _ ⟨0,rfl,zeroLegal live.choose_spec ha⟩ c
    · rw [terminal_eq full live]
      trivial

/-- The common-history rank is precisely the least common bound of
the constituent ranks. This holds for both physical and prompt counting.
At level zero just the arrow rank remains. -/
theorem allChoices_iff (n d : Nat) (full : Bool) (u : Tree Nat) :
    histories n d full [] ≼ u ↔
      branch (fun op => full || Graded.prompt op) start (accessible (arrowStops d)) ≼ u ∧
      (0 < n → branch (fun op => full || boardPrompt op) start
        (accessible (boardStops n d)) ≼ u) := by
  constructor
  · intro h
    exact ⟨Tree.trans (arrowBelow n full (w:=[]) rfl _) h,
      fun hn => Tree.trans (decoratedBelow hn full (w:=[]) rfl _) h⟩
  · rintro ⟨a,b⟩
    apply historiesBound
    constructor
    · intro s p
      cases p
      exact ⟨_,a⟩
    · intro s p
      split at p
      · rename_i hn
        cases p
        exact ⟨_,b hn⟩
      · contradiction

/-- Every launch numeral gives a genuine strict drop at either setting. -/
theorem launchDrop (n d a : Nat) (full : Bool) :
    Earlier (histories n d full [a]) (histories n d full []) := by
  have keep : (full || atPrompt d []) = true := by cases full <;> rfl
  exact (retained_iff (n:=n) keep _).mp (Tree.refl _) a rfl

theorem bottomSame (d : Nat) (full : Bool) :
    Same (histories 0 d full [])
      (branch (fun op => full || Graded.prompt op) start (accessible (arrowStops d))) :=
  ⟨(allChoices_iff 0 d full _).mpr ⟨Tree.refl _,fun h => by contradiction⟩,
    arrowBelow 0 full (w:=[]) rfl _⟩

/-! ## Sharpness and concrete controls

Suppressed Observe, forced Wire, and the exact segment of the numerical
order for each of the two all-choice ranks. A join adds a spurious move. -/
namespace Controls

theorem suppressedObserve (n d : Nat) :
    histories n d false [0,0] = .leaf ∧
    Earlier (histories n d false [0,0]) (histories n d true [0,0]) := by
  have stop (a : Nat) : accepts n d ([0,0,0] ++ [a]) = false := by
    have bad := pastEnd_rejected n d a
    rw [pastEnd,unpack_pack] at bad
    exact bad
  have terminal (f : Bool) : histories n d f [0,0,0] = .leaf :=
    terminal_eq _ (by rintro ⟨a,h⟩; rw [stop] at h; contradiction)
  have live : accepts n d ([0,0] ++ [0]) = true := rfl
  have zero : histories n d false [0,0] = .leaf :=
    (omitted_eq rfl ⟨0,live⟩).trans (terminal false)
  have drop : Earlier (histories n d true [0,0,0]) (histories n d true [0,0]) :=
    (retained_iff (n:=n) (d:=d) (w:=[0,0]) (full:=true) rfl _).mp (Tree.refl _) 0 live
  rw [terminal] at drop
  exact ⟨zero, by rw [zero]; exact drop⟩

def toWire : Word := [4,2,4568,1,0,0,0,0,1,0,0]

set_option maxRecDepth 8192 in
theorem forcedWire :
    accepts 1 6 (toWire ++ [1]) ∧
    accepts 1 6 (toWire ++ [0]) = false ∧
    accepts 0 6 (toWire ++ [1]) = false ∧
    atPrompt 6 toWire = true := ⟨rfl,rfl,rfl,rfl⟩

theorem wireDrop (f : Bool) :
    Earlier (histories 1 6 f (toWire ++ [1])) (histories 1 6 f toWire) := by
  have e : (f || atPrompt 6 toWire) = true := by rw [forcedWire.2.2.2]; simp
  exact (retained_iff e _).mp (Tree.refl _) 1 forcedWire.1

theorem bundled (n d : Nat) (f : Bool) (h : 0 < n) :
    let a := branch (fun op => f || Graded.prompt op) start (accessible (arrowStops d))
    let b := branch (fun op => f || boardPrompt op) start (accessible (boardStops n d))
    (Same (histories n d f []) a ∨ Same (histories n d f []) b) ∧
    ¬ Same (histories n d f []) (join a b) := by
  intro a b
  have hs := (allChoices_iff n d f _).mp (Tree.refl _)
  rcases total a b with l|r
  · have eq := (allChoices_iff n d f b).mpr ⟨l,fun _ => Tree.refl _⟩
    exact ⟨.inr ⟨eq,hs.2 h⟩,fun p => Tree.strict (fun i : Nat => if i=0 then a else b) 1
      (Tree.trans p.2 eq)⟩
  · have eq := (allChoices_iff n d f a).mpr ⟨Tree.refl _,fun _ => r⟩
    exact ⟨.inl ⟨eq,hs.1⟩,fun p => (joinLeft a b).2 (Tree.trans p.2 eq)⟩

theorem exactPosition (n d : Nat) (f : Bool) :
    ∃ i, Same (histories n d f []) (position (K n d) i) ∧
      ∀ j, Same (histories n d f []) (position (K n d) j) → j = i := by
  obtain ⟨i, hi⟩ := (initial (K n d) _).mp (historiesStrict n d f)
  refine ⟨i,hi,?_⟩
  intro j hj
  rcases (K n d).total j i with e|lt|gt
  · exact e
  · exact False.elim ((reflects _ _ _).mp lt (Tree.trans hi.2 hj.1))
  · exact False.elim ((reflects _ _ _).mp gt (Tree.trans hj.2 hi.1))

end Controls

end
end Aperture.Graded.Port.Numerical
