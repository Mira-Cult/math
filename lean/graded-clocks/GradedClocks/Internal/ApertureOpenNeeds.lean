import GradedClocks.Internal.ApertureOpenPair

/-! Explicit, proof-local missing data for folding the stock checker.
No mapping Pf → term is assumed. Only the actual non-propositional
introductions, eliminations and final atomic stabilizers are requested. -/
namespace Aperture.Bridge.OpenLK
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt andT Both J PRel)
open Z3Source
local infixr:67 " +: " => Frame.push

open Aperture.Bridge.Stable (arrowSound stepTyped bottomTyped bottomSound)

variable {m : Language} {a b : Fm}

-- Follow only the result of implications. Negative encodings close
-- using their local answer; they need no assumption on their inputs.
def Head (m : Language) : Fm → Type
  | .bot | .neg _ | .and .. | .or .. => Unit
  | .imp _ b => Head m b
  | a => Stable m a

def stabilize (m : Language) : (a : Fm) → Head m a → Stable m a
  | .bot, _ =>
    ⟨fun _ => Bridge.Stable.bottom,fun _ => bottomTyped _,fun _ g R _ ρ _ => bottomSound g R ρ⟩
  | .neg a, _ =>
    ⟨fun _ => Bridge.Stable.step Bridge.Stable.bottom,
      fun _ => stepTyped (a := m.ty a) (bottomTyped _),
      fun _ g R _ _ _ => arrowSound (fun _ _ _ _ => bottomSound g R _)⟩
  | .and a b, _ =>
    ⟨fun _ => Bridge.Stable.step Bridge.Stable.bottom,
      fun _ => stepTyped (a := fn (m.ty a) (m.dual b)) (bottomTyped _),
      fun _ g R _ _ _ => arrowSound (fun _ _ _ _ => bottomSound g R _)⟩
  | .or a b, _ =>
    ⟨fun _ => Bridge.Stable.step (Bridge.Stable.step Bridge.Stable.bottom),
      fun _ => stepTyped (a := m.dual a) (stepTyped (a := m.dual b) (bottomTyped _)),
      fun _ g R _ _ _ => arrowSound (fun _ _ _ _ => arrowSound (fun _ _ _ _ => bottomSound g R _))⟩
  | .imp a b, data =>
    let s := stabilize m b data
    ⟨fun Δ => Bridge.Stable.step (s.term (m.ty a +: jt (m.ty (.imp a b)) +: Δ)),
      fun Δ => stepTyped (a := m.ty a) (b := m.ty b)
        (s.typed (m.ty a +: jt (m.ty (.imp a b)) +: Δ)),
      fun Δ g R w _ ok => arrowSound (fun _ _ _ _ =>
        s.sound (m.ty a +: jt (m.ty (.imp a b)) +: Δ) g R w _
          (pushReady (pushReady ok _ _) _ _))⟩
  | .eq .., x | .mem .., x | .all .., x | .ex .., x => x

-- Only a proposition tells a side condition it is in scope.
def Occurs (c : Ctx) (L K : List Fm) : Prop := ∃ p, infer c p = some ⟨L,K⟩

abbrev Site (c : Ctx) (s : SortTy) (body : Fm) (w : Tm) :=
  (c.allows s && body.wf (c.push s) && w.has c s) = true
abbrev Eigen (c : Ctx) (s : SortTy) (body : Fm) (side : Seq) :=
  (c.allows s && body.wf (c.push s) && side.wf c) = true

def UniversalL (m : Language) (c : Ctx) (s : SortTy) (body : Fm) (w : Tm) :=
  Site c s body w → ∀ L K, Occurs c (body.subst s 0 w :: L) K →
    Proof m (body.subst s 0 w :: L) K → Proof m (.all s body :: L) K

def ExistsR (m : Language) (c : Ctx) (s : SortTy) (body : Fm) (w : Tm) :=
  Site c s body w → ∀ L K, Occurs c L (body.subst s 0 w :: K) →
    Proof m L (body.subst s 0 w :: K) → Proof m L (.ex s body :: K)

def UniversalR (M : Ctx → Language) (c : Ctx) (s : SortTy) (body : Fm) (side : Seq) :=
  Eigen c s body side →
    Proof (M (c.push s)) (side.lift s 0).ant (body :: (side.lift s 0).suc) →
    Proof (M c) side.ant (.all s body :: side.suc)

def ExistsL (M : Ctx → Language) (c : Ctx) (s : SortTy) (body : Fm) (side : Seq) :=
  Eigen c s body side →
    Proof (M (c.push s)) (body :: (side.lift s 0).ant) (side.lift s 0).suc →
    Proof (M c) (.ex s body :: side.ant) side.suc

-- This family is determined by the *given* raw proof, before any
-- stream, interpretation or observation. A leaf has no recursive input.
def Needs (M : Ctx → Language) (c : Ctx) : Pf → Type
  | .id _ | .botL => Unit
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p => Needs M c p
  | .cut _ p q | .impL p q | .andR p q | .orL p q => Needs M c p × Needs M c q
  | .impR p => Needs M c p × (∀ b, (∃ a L K, infer c p = some ⟨a::L,b::K⟩) → Head (M c) b)
  | .allL s body w p => Needs M c p × UniversalL (M c) c s body w
  | .exR s body w p => Needs M c p × ExistsR (M c) c s body w
  | .allR s body side p => Needs M (c.push s) p × UniversalR M c s body side
  | .exL s body side p => Needs M (c.push s) p × ExistsL M c s body side
  | .comp s a => (c.allows (.set s) && a.wf (c.push s)) = true →
      Proof (M c) [] [compFormula s a]
  | .ext s => c.allows (.set s) = true → Proof (M c) [] [extFormula s]
  | .ind a => (c.allows .nat && a.wf (c.push .nat)) = true → Proof (M c) [] [indFormula a]
  | .eqRefl s t => (c.allows s && t.has c s) = true → Proof (M c) [] [.eq s t t]
  | .eqSubst s t u a => (c.allows s && t.has c s && u.has c s && a.wf (c.push s)) = true →
      Proof (M c) [.eq s t u,a.subst s 0 t] [a.subst s 0 u]
  | .pa ax => c.allows .nat = true → Proof (M c) [] [ax.formula]

end Aperture.Bridge.OpenLK
