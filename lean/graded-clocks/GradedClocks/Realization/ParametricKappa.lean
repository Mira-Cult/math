import GradedClocks.Realization.ParametricMove

/-! At an active family head, open the actual operand and use the
lower-grade adapter. The reverse direction opens at a fresh pivot,
then transports through the old body with a pair of composed maps.
No generated adapter code is passed to a recursive request. -/
namespace Aperture.Graded.ParametricLive
open Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize (ModeRuntime modeErase Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot
  stable allWrap)
open Aperture.Graded.ParametricRealize.Mode (Builds variableOK lamOK feedOK genOK replayOK openOK)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {ι : Type} {g d i R j k c z : Nat} {b : ModeRuntime ι g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand ι g} {G H L : Store ι g} {S T U : View ι g k}
open Aperture.Pure (extend)
open Aperture.Tier.Factor (P run beta)
variable {f x y : P} {Γ Δ : List (Demand ι g)} {ρ : Pure.Env}
  {l : List (Box ι (Stencil g))} {r : Nat → Nat} {o : Nat}
open Aperture.Tier.Factor (ident point comp neutral lift3 atHead move)
variable {σ : Pool ι g} {p q : DuoP} {F K : View ι g (k+1)}
open Aperture.Tier.Factor (active act forward reverse change)
open Aperture.Tier.Scan (Req)
open Aperture.Tier (splice)

@[simp] theorem arg0 (b : ModeRuntime ι g d) (a : Ty) (G : Store ι g) :
    arg b.toRuntime 0 a G 0 () = interp b.toRuntime a G := by simp [arg,pack]

@[simp] theorem argS (b : ModeRuntime ι g d) (a : Ty) (G : Store ι g)
    (k : Nat) (Y : ObjAt ι g k) :
    arg b.toRuntime (k+1) a G 0 Y = interp b.toRuntime a (plus G k Y) := by simp [arg,pack]

theorem forwardOK (s : Valid R G) (h : Natural S R) (q : Natural T R)
    (x : Ready B R) (le : ht a+R+6 ≤ d) (child : Pair b σ p S T)
    (lower : Code b (σ 0) f (Arr b.toRuntime (interp b.toRuntime a (bind G k T)) B)) :
    Code b (σ 0) (forward k a p f)
      (Arr b.toRuntime (shield b.toRuntime k (arg b.toRuntime (k+1) a G) S) B) := by
  let H := ht a+R
  have r : R ≤ H := Nat.le_add_left _ _
  have w := natural (b:=b.toRuntime) (k+1) a s
  have t := h.grow r
  have l := mapReady (b:=b.toRuntime) h.good q.good
  have m := mapReady (b:=b.toRuntime) q.good h.good
  have e := interpReady (b:=b.toRuntime) a (s.bind q)
  apply clam (shieldReady t.good w.good) x (by omega)
  apply capp e x (by omega) (lower.skip _)
  apply capp m e (by omega) _ (child.2.now.skip _)
  apply capp l (m.arr e) (by omega) _ (child.1.now.skip _)
  have cast := castActive (b:=b.toRuntime) s q h a
  rw [← argS] at cast
  exact cseal (fun Y => shellReady (t.later 1).good (w.good 0 Y) Y) (by omega)
    (cvar (i:=0) rfl) (save q) cast (by omega)

theorem reverseOK (flow : Flow d σ) (s : Valid R G) (h : Natural S R) (q : Natural T R)
    (le : ht a+R+6 ≤ d) (lv : ht v+R+6 ≤ d)
    (child : Pair b σ p S T)
    (lower : Code b (σ 1) f (Arr b.toRuntime (interp b.toRuntime v (rise G 1))
      (interp b.toRuntime a (bind (rise G 1) k (later T 1))))) :
    Code b (σ 0) (reverse k a p f)
      (Arr b.toRuntime (interp b.toRuntime v G) (shield b.toRuntime k (arg b.toRuntime (k+1) a G) S)) := by
  let H := ht a+R
  have r : R ≤ H := Nat.le_add_left _ _
  have w := natural (b:=b.toRuntime) (k+1) a s
  have t := h.grow r
  apply clam (interpReady v s) (shieldReady t.good w.good) (by omega)
  apply cgen (fun Y => shellReady (t.later 1).good (w.good 0 Y) Y) (by omega)
  intro Y
  let E := fun z => interp b.toRuntime v (rise G (1+z))
  have em : Maps (.shift 1) false d (interp b.toRuntime v G) (E 0) :=
    (interpDuo v (s.shift 1) (by omega)).1
  refine ⟨E 0 :: σ 1,Moves.cons (flow 0) em,?_⟩
  have y0 := (atNatural k 0 Y).grow (Nat.zero_le R)
  have ok := h.later 1
  have ht := q.later 1
  apply clam (mapReady ok.good y0.good) ((mapReady y0.good ok.good).arr (w.good 0 Y)) (by omega)
  apply clam (mapReady y0.good ok.good) (w.good 0 Y) (by omega)
  let τ := triple (after σ 1) E b (later S 1) (pivot k Y)
  have tauFlow : Flow d τ := by
    apply tripleFlow (flow.after 1) E _ ok y0 (by omega)
    intro z; unfold E
    rw [show 1+(z+1) = (1+z)+1 from rfl,← riseAdd G (1+z) 1]
    exact (interpDuo v ((s.rise _).shift 1) (s:=d) (by omega)).1
  have s1 : Sends b τ (.var 1) (later S 1) (pivot k Y) := fun _ => cvar rfl
  have s0 : Sends b τ (.var 0) (pivot k Y) (later S 1) := fun _ => cvar rfl
  have e : Pair b τ (change k p) (later T 1) (pivot k Y) :=
    ⟨scomp ht ok y0 (by omega) tauFlow s1 (tripleLift (child.2.after 1)),
    scomp y0 ok ht (by omega) tauFlow (tripleLift (child.1.after 1)) s0⟩
  have fresh := PairAt.fresh tauFlow (s.rise 1) (by omega) e
  have tr := (transport tauFlow ((s.rise 1).bind ht) ((s.rise 1).bind y0) fresh a le).1
  simp only [τ,triple,stack,lane,later0,after,pivot] at tr
  rw [argS b a G k Y]
  apply capp (interpReady a ((s.rise 1).bind ht)) (interpReady a (s.plus k Y)) (by omega) tr
  exact capp (interpReady v (s.rise 1)) (interpReady a ((s.rise 1).bind ht))
    (by omega) (skip3 lower) (cvar rfl)

open Aperture.Tier.Factor (kappa)

/-- Only the normalized, strictly lower-grade request is passed down. -/
def Down (b : ModeRuntime ι g d) (R j : Nat) :=
  ∀ k, j = k+1 → ∀ a v G (σ : Pool ι g), Req R k 0 v a → Valid 0 G → Flow d σ →
    Now b (σ 0) (kappa k v a) (interp b.toRuntime a (bind G k (arg b.toRuntime k v G))) (interp b.toRuntime (inst k 0 v a) G)

theorem activeOK (low : Down b R (k+1)) (s : Valid 0 G) (flow : Flow d σ)
    (req : Req R k 0 v a) (h : Natural S (2*R)) (le : 3*R+6 ≤ d)
    (child : Pair b σ p S (arg b.toRuntime k v G)) :
    Now b (σ 0) (act k a p (kappa k v a))
      (shield b.toRuntime k (arg b.toRuntime (k+1) a G) S) (interp b.toRuntime (inst k 0 v a) G) := by
  obtain ⟨x,y,j⟩ := req.bounds
  have e := s.grow (Nat.zero_le (2*R))
  have q := (natural (b:=b.toRuntime) k v s).grow (j:=2*R) (by omega)
  have l := (low k rfl a v G σ req s flow).1
  have r := (low k rfl a v (rise G 1) (after σ 1) req (s.rise 1) (flow.after 1)).2
  unfold arg at r
  rw [packShift] at r
  exact ⟨forwardOK e h q ((interpReady _ s).grow (by omega)) (by omega) child l,
    reverseOK flow e h q (by omega) (by omega) child r⟩

def plug : Nat → Ty → Ty → Ty
  | 0 => fun p _ => p
  | j+1 => fun p v => inst j 0 v p

def below : Nat → Ty → Ty → DuoP
  | 0 => fun _ _ _ => ident 0
  | j+1 => kappa j

def recur (j : Nat) := Tier.Factor.adapt j (below j) (plug j)

theorem instEq (j : Nat) : inst j = splice j (plug j) := by cases j <;> rfl
theorem kapEq (j : Nat) : kappa j = recur j 0 := by cases j <;> rfl

theorem instVar {i : Nat} :
    inst j c a (.var i) = if j = 0 then
      if c = i then a else .var (lower c i) else .var i := by rw [instEq,splice]

theorem instArr :
    inst j c a (.arr u v) = .arr (inst j c a u) (inst j c a v) := by
  rw [instEq,splice]

theorem instAll :
    inst j c a (.all k u) = .all k (inst j (raised j c k) (operand j k a) u) := by
  rw [instEq,splice]

theorem instApp {i : Nat} : inst j c a (.app k i u) =
    let v := inst j (localCut j c k) (argOperand j a k) u
    if j = k+1 then
      if c = i then plug j a v else .app k (lower c i) v
    else .app k i v := by rw [instEq,splice]

theorem recurApp {i : Nat} : recur j c a (.app k i u) =
    let p := fun t => point k (recur j (localCut j c k) (argOperand j a k) u t)
    let v := inst j (localCut j c k) (argOperand j a k) u
    if j = k+1 ∧ c = i then act k a p (below j v a)
    else fun t => neutral k (p t) (p (!t)) (ident (k+1)) := by
  funext t
  unfold recur
  rw [Tier.Factor.adapt,instEq]
  dsimp
  split <;> rfl

theorem Placed.shift (h : Placed G H j c (arg b.toRuntime j a H)) (z : Nat) :
    Placed (rise G z) (rise H z) j c (arg b.toRuntime j a (rise H z)) := by
  unfold arg; rw [packShift]; exact h.later z

theorem adaptOK (low : Down b R j) (le : 3*R+6 ≤ d) (flow : Flow d σ)
    (l : Valid R G) (r : Valid 0 H) (place : Placed G H j c (arg b.toRuntime j a H))
    (req : Req R j c a u) :
    Now b (σ 0) (recur j c a u) (interp b.toRuntime u G) (interp b.toRuntime (inst j c a u) H) := by
  induction u generalizing σ c a G H with
  | ground =>
    rw [instEq,splice,interp,interp,place.root]
    have x := readyAtom (A:=Payload b.toRuntime) ParametricRealize.payloadClosed 0 H.root
    exact ⟨cid x (by omega),cid x (by omega)⟩
  | var i =>
    have eq : interp b.toRuntime (.var i) G = interp b.toRuntime (inst j c a (.var i)) H := by
      by_cases e : j = 0
      · subst j
        rw [instVar,interp,place.main i,ite_eq_left rfl]
        split
        · exact arg0 b a H
        · rfl
      · rw [instVar,interp,place.side _ e,ite_eq_right e]; rfl
    rw [← eq]
    have x := interpReady (b:=b.toRuntime) (.var i) l
    exact ⟨cid x (by rw [ht]; omega),cid x (by rw [ht]; omega)⟩
  | arr u v f g =>
    obtain ⟨p,q⟩ := req.arr
    have u0 := p.bounds
    have v0 := q.bounds
    rw [instArr]
    exact nowArr (i:=2*R)
      ((interpReady _ l).grow (by omega)) ((interpReady _ r).grow (by omega))
      ((interpReady _ l).grow (by omega)) ((interpReady _ r).grow (by omega))
      (by omega) (f flow l r place p) (g flow l r place q)
  | all k u ih =>
    have size := req.all.bounds
    rw [instAll]
    exact nowAll (i:=2*R) l (r.grow (Nat.zero_le R)) (by omega) (by omega) (by omega) flow
      fun Y => ih (flow.after 1) (l.plus k Y) (r.plus k Y) (place.operand k Y) req.all
  | app k f u ih =>
    let p := fun t => point k (recur j (localCut j c k) (argOperand j a k) u t)
    let v := inst j (localCut j c k) (argOperand j a k) u
    obtain ⟨_,lu,lv⟩ := req.app.bounds
    have ls := (natural (b:=b.toRuntime) k u l).grow (j:=2*R) (by omega)
    have lt := (natural (b:=b.toRuntime) k v r).grow (j:=2*R) (by unfold v; omega)
    have child : Pair b σ p (arg b.toRuntime k u G) (arg b.toRuntime k v H) := by
      apply pairedPoint flow ls lt (by omega)
      intro z Y
      cases k with
      | zero =>
        exact ih (flow.after z) (l.rise z) (r.rise z) (place.shift z) req.app
      | succ k =>
        exact ih ((flow.after z).after 1) ((l.rise z).plus k Y) ((r.rise z).plus k Y)
          ((place.shift z).operand k Y) req.app
    have fixed := fun i => (r.atV (k+1) i).grow (Nat.zero_le (2*R))
    have stay := fun i => sid (b:=b) flow (fixed i) (by omega)
    rw [recurApp,instApp,interp]
    by_cases e : j = k+1
    · subst j
      rw [place.main f]
      by_cases ec : c = f
      · subst f
        simp only [and_self,ite_true]
        exact activeOK low r flow req.active ls le child
      · simp only [ec,and_false,ite_true,ite_false,interp]
        exact ⟨cneutral ls lt (fixed _) (fixed _) (by omega) flow child.1 child.2 (stay _),
          cneutral lt ls (fixed _) (fixed _) (by omega) flow child.2 child.1 (stay _)⟩
    · rw [place.side _ e]
      simp only [e,false_and,ite_false,interp]
      exact ⟨cneutral ls lt (fixed _) (fixed _) (by omega) flow child.1 child.2 (stay _),
        cneutral lt ls (fixed _) (fixed _) (by omega) flow child.2 child.1 (stay _)⟩

theorem hereditary (le : 3*R+6 ≤ d) (flow : Flow d σ)
    (h : Valid 0 G) (req : Req R j 0 a u) :
    Now b (σ 0) (kappa j a u) (interp b.toRuntime u (bind G j (arg b.toRuntime j a G)))
      (interp b.toRuntime (inst j 0 a u) G) := by
  induction j generalizing G σ a u with
  | zero =>
    rw [kapEq]
    have x := req.bounds.1
    exact adaptOK (fun k e => by contradiction) le flow
      ((h.grow (Nat.zero_le _)).bind ((natural _ _ h).grow (by omega))) h (placed _ _ _) req
  | succ j ih =>
    rw [kapEq]
    have x := req.bounds.1
    exact adaptOK (fun k e p v G σ t h s => by
      have eq := Nat.succ.inj e
      subst k; exact ih s h t) le flow
      ((h.grow (Nat.zero_le _)).bind ((natural _ _ h).grow (by omega))) h (placed _ _ _) req

end Aperture.Graded.ParametricLive
