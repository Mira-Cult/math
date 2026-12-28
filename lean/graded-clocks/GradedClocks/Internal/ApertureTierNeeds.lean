import GradedClocks.Internal.ApertureTierFrame

/-! Dependent local actions needed on a given proof before execution.
The implication-right action also needs a stabilizer for its result. -/
namespace Aperture.Tier.Source
open Z3Source

-- Only a proposition tells a side condition it is in scope.
def Occurs (c : Ctx) (L K : List Fm) : Prop := ∃ p, infer c p = some ⟨L,K⟩

abbrev Site (c : Ctx) (s : SortTy) (body : Fm) (w : Tm) :=
  (c.allows s && body.wf (c.push s) && w.has c s) = true
abbrev Eigen (c : Ctx) (s : SortTy) (body : Fm) (side : Seq) :=
  (c.allows s && body.wf (c.push s) && side.wf c) = true

def UniversalL (c : Ctx) (s : SortTy) (body : Fm) (w : Tm) :=
  Site c s body w → ∀ L K, Occurs c (body.subst s 0 w :: L) K →
    Proof c (body.subst s 0 w :: L) K → Proof c (.all s body :: L) K

def ExistsR (c : Ctx) (s : SortTy) (body : Fm) (w : Tm) :=
  Site c s body w → ∀ L K, Occurs c L (body.subst s 0 w :: K) →
    Proof c L (body.subst s 0 w :: K) → Proof c L (.ex s body :: K)

def UniversalR (c : Ctx) (s : SortTy) (body : Fm) (side : Seq) :=
  Eigen c s body side →
    Proof (c.push s) (side.lift s 0).ant (body :: (side.lift s 0).suc) →
    Proof c side.ant (.all s body :: side.suc)

def ExistsL (c : Ctx) (s : SortTy) (body : Fm) (side : Seq) :=
  Eigen c s body side →
    Proof (c.push s) (body :: (side.lift s 0).ant) (side.lift s 0).suc →
    Proof c (.ex s body :: side.ant) side.suc

-- This family is determined by the *given* raw proof, before any
-- stream, interpretation or observation. A leaf has no recursive input.
def Needs (c : Ctx) : Pf → Type
  | .id _ | .botL => Unit
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p => Needs c p
  | .cut _ p q | .impL p q | .andR p q | .orL p q => Needs c p × Needs c q
  | .impR p => Needs c p × (∀ b, (∃ a L K, infer c p = some ⟨a::L,b::K⟩) → Stable c b)
  | .allL s body w p => Needs c p × UniversalL c s body w
  | .exR s body w p => Needs c p × ExistsR c s body w
  | .allR s body side p => Needs (c.push s) p × UniversalR c s body side
  | .exL s body side p => Needs (c.push s) p × ExistsL c s body side
  | .comp s a => (c.allows (.set s) && a.wf (c.push s)) = true →
      Proof c [] [compFormula s a]
  | .ext s => c.allows (.set s) = true → Proof c [] [extFormula s]
  | .ind a => (c.allows .nat && a.wf (c.push .nat)) = true → Proof c [] [indFormula a]
  | .eqRefl s t => (c.allows s && t.has c s) = true → Proof c [] [.eq s t t]
  | .eqSubst s t u a => (c.allows s && t.has c s && u.has c s && a.wf (c.push s)) = true →
      Proof c [.eq s t u,a.subst s 0 t] [a.subst s 0 u]
  | .pa ax => c.allows .nat = true → Proof c [] [ax.formula]

end Aperture.Tier.Source
