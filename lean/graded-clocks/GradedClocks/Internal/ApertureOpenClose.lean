import GradedClocks.Internal.ApertureOpenFold
import GradedClocks.Internal.AperturePositiveSpine

/-! The exact arithmetic boundary. The scanner and clock are applied
only after emitting a closed term for the input's literal WO sequent. -/
namespace Aperture.Bridge.OpenLK
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt andT Both J PRel)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {M : Ctx → Language} {m : Language} {c : Ctx} {n : Nat} {a : Fm}

-- A family of local rules can be supplied once, rather than attaching
-- a certificate to each individual proof. No field quantifies over a
-- checked input to produce an arbitrary open program.
structure Pieces (M : Ctx → Language) (c : Ctx) where
  head : ∀ b, (∃ a L K, Occurs c (a::L) (b::K)) → Head (M c) b
  allL : ∀ s b w, UniversalL (M c) c s b w
  exR : ∀ s b w, ExistsR (M c) c s b w
  allR : ∀ s b side, UniversalR M c s b side
  exL : ∀ s b side, ExistsL M c s b side
  comp : ∀ s b, Needs M c (.comp s b)
  ext : ∀ s, Needs M c (.ext s)
  ind : ∀ b, Needs M c (.ind b)
  eqRefl : ∀ s t, Needs M c (.eqRefl s t)
  eqSubst : ∀ s t u b, Needs M c (.eqSubst s t u b)
  pa : ∀ ax, Needs M c (.pa ax)

abbrev Kit (M : Ctx → Language) (n : Nat) := ∀ c : Ctx, c.length = n → Pieces M c

def supply (f : Kit M n) (c : Ctx) (hc : c.length = n) : (p : Pf) → Needs M c p
  | .id _ | .botL => ()
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p => supply f c hc p
  | .cut _ p q | .impL p q | .andR p q | .orL p q =>
    (supply f c hc p,supply f c hc q)
  | .impR p => (supply f c hc p, fun b h => (f c hc).head b (by
      obtain ⟨a,L,K,h⟩ := h; exact ⟨a,L,K,p,h⟩))
  | .allL s b w p => (supply f c hc p,(f c hc).allL s b w)
  | .exR s b w p => (supply f c hc p,(f c hc).exR s b w)
  | .allR s b t p => (supply f (c.push s) ((c.push_length s).trans hc) p,(f c hc).allR s b t)
  | .exL s b t p => (supply f (c.push s) ((c.push_length s).trans hc) p,(f c hc).exL s b t)
  | .comp s b => (f c hc).comp s b
  | .ext s => (f c hc).ext s
  | .ind b => (f c hc).ind b
  | .eqRefl s t => (f c hc).eqRefl s t
  | .eqSubst s t u b => (f c hc).eqSubst s t u b
  | .pa ax => (f c hc).pa ax

def launch (d : Proof m [] [a]) :=
  d.term (m.dual a +: Frame.start m) .nil (.add 0 rfl .nil)

def launchTyped (d : Proof m [] [a]) :
    Check m.home (.lam (launch d)) (jt (m.ty a)) :=
  .lam (d.typed (m.dual a +: Frame.start m) .nil (.add 0 rfl .nil))

theorem launchSound (d : Proof m [] [a]) (w g R ρ) (ok : Ready m w g R (Frame.start m) ρ) :
    J g R (m.sem w g R a) (.clos (launch d) ρ) := by
  intro k hk
  obtain ⟨z,hz,valid⟩ := d.sound (m.dual a +: Frame.start m) .nil (.add 0 rfl .nil)
    g R w (extend k ρ) (pushReady ok _ _) trivial ⟨hk,trivial⟩
  exact ⟨z,.beta hz,valid⟩

-- Agreement is required only on the actual closed target; leaving the
-- other cases at Positive.sem's default False would not be adequate.
abbrev rootPred (p : PR 2) (g R) :=
  Positive.sem g R (fun _ => 0) (fun _ _ _ => False) (Analysis.sentence p)
structure Matches (m : Language) (p : PR 2) : Prop where
  empty : m.home = []
  type : m.ty (Analysis.sentence p) = Positive.ty (Analysis.sentence p)
  sound : ∀ g R ρ, ∃ w, Ready m w g R (Frame.start m) ρ ∧ m.sem w g R (Analysis.sentence p) = rootPred p g R

abbrev stabilizer := Bridge.Stable.every
  (Bridge.Stable.step (Bridge.Stable.step Bridge.Stable.bottom))

def close {p : PR 2} (h : Matches m p) (d : Proof m [] [Analysis.sentence p]) :
    Analysis.Witness p where
  term := .bind (.lam (launch d)) (.bind stabilizer (.call 0 1))
  typed := by
    have t := launchTyped d
    rw [h.empty,h.type] at t
    exact .bind t (.bind (Bridge.Stable.Spine.targetTyped p _)
      (.call (a := jt (Positive.ty (Analysis.sentence p))) rfl rfl))
  sound := by
    intro g R ρ
    obtain ⟨w,ok,e⟩ := h.sound g R ρ
    have s := launchSound d w g R ρ ok
    rw [e] at s
    obtain ⟨u,hu,us⟩ := Bridge.Stable.Spine.targetSound p g R (fun _ => 0)
      (fun _ _ _ => False) (extend (.clos (launch d) ρ) ρ)
    obtain ⟨z,hz,valid⟩ := us _ s
    exact ⟨z,.bind .lam (.bind hu (.call hz)),valid⟩

def realizeInput (i : Input Formula.formula) (h : Matches (M Ctx.z3) i.code)
    (r : Needs M Ctx.z3 i.proof) : Analysis.Witness i.code :=
  close h (fold M Ctx.z3 i.proof r i.checked)

theorem size (i : Input Formula.formula) (h : Matches (M Ctx.z3) i.code)
    (r : Needs M Ctx.z3 i.proof) :
    Arith.nodes (Analysis.extracted i.code (realizeInput i h r)).term =
      Arith.nodes (launch (fold M Ctx.z3 i.proof r i.checked)) +
      Positive.cost i.code + 2*Arith.budget i.code + 283 := by
  rw [Analysis.size]
  change Arith.nodes (.bind (.lam _) (.bind stabilizer (.call 0 1))) + _ + _ + _ = _
  rw [Arith.nodes,Arith.nodes,Arith.nodes,show Arith.nodes (.call 0 1) = 1 from rfl,
    stabilizer,Bridge.Stable.Spine.targetCost]
  omega

def realization (f : Kit M 3) (h : ∀ p, Matches (M Ctx.z3) p) : Analysis.Realization :=
  fun i => realizeInput i (h _) (supply f Ctx.z3 rfl i.proof)

def stages (back : Backend) (f : Kit M 3) (h : ∀ p, Matches (M Ctx.z3) p) :
    Stages Formula.formula := Analysis.stages back (realization f h)

end Aperture.Bridge.OpenLK
