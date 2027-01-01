import GradedClocks.Realization.ParametricCode

/-! Reindex an open body by supplying explicit maps between two roles.
The case of a neutral positive application composes the operand maps
on both sides before calling the map at its family head. -/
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

theorem shieldStep (a : Natural S i) (f : Natural F i) (le : i+5 ≤ d) (z : Nat) :
    Maps (.shift 1) false d (shield b.toRuntime k (later F z) (later S z))
      (shield b.toRuntime k (later F (z+1)) (later S (z+1))) := by
  rw [← laterAdd,← laterAdd]
  exact (shieldDuo (b:=b.toRuntime) ((a.later z).step 1) ((f.later z).step 1) le).1

theorem shellReplay (a : Natural S i) (p : Natural F i) (le : i+5 ≤ d) (Y : ObjAt ι g k)
    (h : Code b Γ f (shield b.toRuntime k (later F 1) (later S 1))) :
    Code b Γ (.replay f) (shell b.toRuntime k (later S 1) Y (F 0 Y)) := by
  apply creplay (fun X => shellReady ((a.later 1).later 1).good ((p.later 1).good 0 X) X) le h Y
  have link : Rel (gap 1) i (later S 1) (later (later S 1) 1) := by
    rw [laterAdd]; exact Rel.ext a.related (extHide 1)
  exact (shellDuo (b:=b.toRuntime) link ((p.step 1).pair Y) Y (s:=d) (by omega)).2

theorem cneutral {t : P}
    (a : Natural S i) (c : Natural T i) (p : Natural F i) (q : Natural K i)
    (le : i+6 ≤ d) (h : Flow d σ) (l : Sends b σ x S T)
    (r : Sends b σ y T S) (u : Sends b σ t F K) :
    Code b (σ 0) (neutral k x y t)
      (Arr b.toRuntime (shield b.toRuntime k F S) (shield b.toRuntime k K T)) := by
  apply clam (shieldReady a.good p.good) (shieldReady c.good q.good) (by omega)
  apply cgen (fun Y => shellReady (c.later 1).good (q.good 0 Y) Y) (by omega)
  intro Y
  let E := fun z => shield b.toRuntime k (later F (1+z)) (later S (1+z))
  have em : Maps (.shift 1) false d (shield b.toRuntime k F S) (E 0) := by
    simpa only [later0] using shieldStep (b:=b) a p (by omega) 0
  refine ⟨E 0 :: σ 1,Moves.cons (h 0) em,?_⟩
  have y0 := (atNatural k 0 Y).grow (Nat.zero_le i)
  have ok := (a.later 1)
  have ht := c.later 1
  apply clam (mapReady ht.good y0.good) ((mapReady y0.good ht.good).arr (q.good 0 Y)) (by omega)
  apply clam (mapReady y0.good ht.good) (q.good 0 Y) (by omega)
  let τ := triple (after σ 1) E b (later T 1) (pivot k Y)
  have flow : Flow d τ :=
    tripleFlow (h.after 1) E (fun z => shieldStep a p (by omega) (1+z)) ht y0 (by omega)
  have s : Sends b τ (.var 1) (later T 1) (pivot k Y) := fun _ => cvar rfl
  have e : Sends b τ (.var 0) (pivot k Y) (later T 1) := fun _ => cvar rfl
  have fwd := scomp ok ht y0 (by omega) flow s (tripleLift (l.after 1))
  have bwd := scomp y0 ht ok (by omega) flow (tripleLift (r.after 1)) e
  have zf := p.good 0 Y
  have zq := q.good 0 Y
  have x1 := mapReady (b:=b.toRuntime) ok.good y0.good
  have x2 := mapReady (b:=b.toRuntime) y0.good ok.good
  apply capp zf zq (by omega) (replayMap p q (by omega) (skip3 (u 1)) Y)
  have left := fwd.now
  have right := bwd.now
  simp only [τ,triple,stack,lane,later0,after,pivot] at left right
  apply capp x2 zf (by omega) _ right
  exact capp x1 (x2.arr zf) (by omega)
    (shellReplay a p (by omega) Y (cvar (i:=2) rfl)) left

theorem nowArr {p q : DuoP} (a : Ready A i) (c : Ready B i)
    (e : Ready C i) (w : Ready D i) (le : i+2 ≤ d)
    (l : Now b Γ p A B) (r : Now b Γ q C D) :
    Now b Γ (fun t => Tier.Factor.arrMap (p (!t)) (q t)) (Arr b.toRuntime A C) (Arr b.toRuntime B D) :=
  ⟨carr a e c w (by omega) l.2 r.1,carr c w a e (by omega) l.1 r.2⟩

theorem nowAll (a : Valid R G) (e : Valid R H) (x : ht u + R ≤ i) (y : ht v + R ≤ i)
    (le : i+2 ≤ d) (h : Flow d σ)
    (r : ∀ Y, Now b (σ 1) p (interp b.toRuntime u (plus G k Y)) (interp b.toRuntime v (plus H k Y))) :
    Now b (σ 0) (fun t => Tier.Factor.allMap k (p t)) (interp b.toRuntime (.all k u) G)
      (interp b.toRuntime (.all k v) H) := by
  have q := fun Y => (interpReady (b:=b.toRuntime) u (a.plus k Y)).grow x
  have l := fun Y => (interpReady (b:=b.toRuntime) v (e.plus k Y)).grow y
  have q' := fun Y => (interpReady (b:=b.toRuntime) u ((a.rise 1).plus k Y)).grow x
  have l' := fun Y => (interpReady (b:=b.toRuntime) v ((e.rise 1).plus k Y)).grow y
  exact ⟨callMap q l q' le (h 0)
    (fun Y => Duo.grow (interpDuo u ((a.shift 1).plus k Y)) x) (fun Y => (r Y).1),
    callMap l q l' le (h 0)
    (fun Y => Duo.grow (interpDuo v ((e.shift 1).plus k Y)) y) (fun Y => (r Y).2)⟩

def PairAt (b : ModeRuntime ι g d) (σ : Pool ι g) (j c : Nat) (p : DuoP) (G H : Store ι g) :=
  G.root = H.root ∧ ∀ k i, Pair b σ (atHead j c k i p) (G.atV k i) (H.atV k i)

theorem PairAt.rise (r : PairAt b σ j c p G H) (z : Nat) :
    PairAt b (after σ z) j c p (ParametricLive.rise G z) (ParametricLive.rise H z) :=
  ⟨congrArg (·+z) r.1,fun k i => (r.2 k i).after z⟩

theorem PairAt.fresh (s : Flow d σ) (h : Valid R G) (le : R+2 ≤ d) (e : Pair b σ p S T) :
    PairAt b σ k 0 p (bind G k S) (bind G k T) := by
  refine ⟨rfl,?_⟩
  intro l i
  by_cases a : k = l
  · subst l
    cases i with
    | zero => simpa [atHead] using e
    | succ i => simpa [atHead] using same (b:=b) s (h.atV k i) le
  · rw [bindN _ _ a,bindN _ _ a]
    simpa [atHead,a] using same (b:=b) s (h.atV l i) le

theorem PairAt.plus (r : PairAt b σ j c p G H) (s : Flow d σ) (le : 2 ≤ d)
    (k : Nat) (Y : ObjAt ι g k) :
    PairAt b (after σ 1) j (raised j c k) p (ParametricLive.plus G k Y) (ParametricLive.plus H k Y) := by
  refine ⟨congrArg (·+1) r.1,?_⟩
  intro l i; unfold ParametricLive.plus
  have w := r.rise 1
  by_cases e : k = l
  · subst l
    cases i with
    | zero =>
      have e : ¬(j = k ∧ raised j c k = 0) := by rintro ⟨rfl,hz⟩; simp [raised] at hz
      simpa [atHead,e] using same (b:=b) (s.after 1) (atNatural k 0 Y) le
    | succ i =>
      have e : (j = k ∧ raised j c k = i+1) ↔ (j = k ∧ c = i) := by
        unfold raised; split <;> omega
      simpa [atHead,e] using w.2 k i
  · rw [bindN _ _ e,bindN _ _ e]
    have f : (j = l ∧ raised j c k = i) ↔ (j = l ∧ c = i) := by
      unfold raised; split <;> omega
    simpa [atHead,f] using w.2 l i

theorem transport (s : Flow d σ) (a : Valid R G) (e : Valid R H)
    (h : PairAt b σ j c p G H) (u : Ty) (le : ht u+R+6 ≤ d) :
    Now b (σ 0) (move j p c u) (interp b.toRuntime u G) (interp b.toRuntime u H) := by
  induction u generalizing σ c G H with
  | ground =>
    rw [interp,interp,h.1]
    have l := readyAtom (A:=Payload b.toRuntime) ParametricRealize.payloadClosed 0 H.root
    exact ⟨cid l (by omega),cid l (by omega)⟩
  | var i => exact (h.2 0 i).zero
  | arr u v f g =>
    rw [ht] at le
    let M := max (ht u) (ht v)+R
    have lu : ht u+R ≤ M := by unfold M; omega
    have lv : ht v+R ≤ M := by unfold M; omega
    exact nowArr ((interpReady u a).grow lu) ((interpReady u e).grow lu)
      ((interpReady v a).grow lv) ((interpReady v e).grow lv) (by omega)
      (f s a e h (by omega)) (g s a e h (by omega))
  | all k u ih =>
    rw [ht] at le
    exact nowAll a e (Nat.le_refl _) (Nat.le_refl _) (by omega) s fun Y =>
      ih (s.after 1) (a.plus k Y) (e.plus k Y) (h.plus s (by omega) k Y) (by omega)
  | app k f u ih =>
    rw [ht] at le
    have ls := natural (b:=b.toRuntime) k u a
    have lt := natural (b:=b.toRuntime) k u e
    have child : Pair b σ (fun t => point k (move j p (localCut j c k) u t))
        (arg b.toRuntime k u G) (arg b.toRuntime k u H) := by
      apply pairedPoint s ls lt (by omega)
      intro z Y
      cases k with
      | zero => exact ih (s.after z) (a.rise z) (e.rise z) (h.rise z) (by omega)
      | succ k =>
        exact ih ((s.after z).after 1) ((a.rise z).plus k Y) ((e.rise z).plus k Y)
          ((h.rise z).plus (s.after z) (by omega) k Y) (by omega)
    have parent := h.2 (k+1) f
    have lf := (a.atV (k+1) f).grow (Nat.le_add_left R (ht u))
    have lk := (e.atV (k+1) f).grow (Nat.le_add_left R (ht u))
    exact ⟨cneutral ls lt lf lk (by omega) s child.1 child.2 parent.1,
      cneutral lt ls lk lf (by omega) s child.2 child.1 parent.2⟩

end Aperture.Graded.ParametricLive
