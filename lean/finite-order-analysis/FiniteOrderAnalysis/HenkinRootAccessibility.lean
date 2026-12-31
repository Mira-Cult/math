import FiniteOrderAnalysis.HenkinReachability
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRootAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinReachability
noncomputable section
variable {B : Base}

/-- The strict graph relation inside the actual rooted reachable cone.
Reachability and bad subsets quantify only over sets available in the
same Henkin model, so this is a source-visible second-order predicate. -/
def coneStep (R : Q B→Q B→Prop) (c y x : Q B) : Prop :=
  Reach B R c x ∧ Reach B R c y ∧ R x y

def Good (R : Q B→Q B→Prop) (c : Q B) : Prop := NoBad B (coneStep R c)

theorem coneStepVisible {R : Q B→Q B→Prop} (hR : BinaryVisible B R) :
    TernaryVisible B (coneStep R) := by
  intro Y a c y x hr tc ty tx
  exact Form.conj (reachSeen hR hr tc tx) (Form.conj (reachSeen hR hr tc ty) (hR hr tx ty))

theorem goodVisible {R : Q B→Q B→Prop} (hR : BinaryVisible B R) :
    UnaryVisible B (Good R) := by
  intro Y a c hr tc
  exact (badVisible (coneStepVisible hR) hr tc).neg

theorem goodReach {R : Q B→Q B→Prop} {c d : Q B}
    (h : Good R c) (hc : Reach B R c d) : Good R d :=
  NoBad.mono h (fun _ _ ⟨hx,hy,he⟩=>⟨trans hc hx,trans hc hy,he⟩)

theorem goodChild {R : Q B→Q B→Prop} {c d : Q B}
    (h : Good R c) (hc : R c d) : Good R d :=
  goodReach h (edge hc)

/-- Internal accessibility is closed under every actual immediate
successor. Proof by restricting a bad set to one child's reachable
cone using literal source comprehension; no external path or choice
of an infinite sequence is used. -/
theorem goodOfChildren {R : Q B→Q B→Prop} (hR : BinaryVisible B R)
    (c : Q B) (children : ∀ d,R c d→Good R d) : Good R c := by
  rintro ⟨A,⟨x,hx⟩,step⟩
  obtain ⟨y,hy,hcx,hcy,hxy⟩:=step x hx
  obtain ⟨z,hcz,hzy⟩ : ∃ z,R c z∧Reach B R z y := by
    rcases casesReach hR hcx with he|⟨z,hcz,hzx⟩
    · subst x
      exact ⟨y,hxy,refl _⟩
    · exact ⟨z,hcz,trans hzx (edge hxy)⟩
  let P (v : Q B):=Mem B A v∧Reach B R z v
  have hp : UnaryVisible B P := by
    intro Y a v hr tv
    exact Form.conj (memVisible A hr tv) (reachSeen hR hr (Term.fixed hr z) tv)
  obtain ⟨D,hD⟩:=(unaryPredicate hp).comprehension B.enough
  have cv (v : Q B) : Mem B D v↔P v := by simpa only [Mem,lit_raw] using hD (raw v)
  apply children z hcz
  refine ⟨D,⟨y,(cv _).mpr ⟨hy,hzy⟩⟩,?_⟩
  intro v hv
  obtain ⟨hvA,hzv⟩:=(cv _).mp hv
  obtain ⟨u,hu,_,_,hvu⟩:=step v hvA
  have hzu:=trans hzv (edge hvu)
  exact ⟨u,(cv _).mpr ⟨hu,hzu⟩,hzv,hzu,hvu⟩

theorem goodTerminal {R : Q B→Q B→Prop} (hR : BinaryVisible B R)
    (c : Q B) (no : ∀ d,¬R c d) : Good R c :=
  goodOfChildren hR c (fun d h=>False.elim (no d h))

#print axioms goodVisible
#print axioms goodOfChildren
end
end FiniteOrderAnalysis.HenkinRootAccessibility
