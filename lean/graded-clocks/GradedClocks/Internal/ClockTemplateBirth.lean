import GradedClocks.Internal.ClockTemplateSteps
set_option autoImplicit false
namespace Aperture.Graded.RoleContext

/-- Finite non-observing prefix reaching the literal raw-dot birth.
The final payload is the actual argument at the raw dot call. -/
inductive BirthTrace : State Nat Nat → V → Prop
 | here (x : V) (k : List I) : BirthTrace (.run x (.call .dot::k)) x
 | next {x f : V} {k : List I} {o : I} (a : Nat) (hn : o≠.observe)
    (h : BirthTrace (Early.step (clock 0 4) x k a o) f) :
    BirthTrace (.run x (o::k)) f

theorem BirthTrace.noReject {s : State Nat Nat} {f : V} (h : BirthTrace s f)
 (hr : BlocksByGuards s) : False := by
 induction h with
 | here => exact hr.noDot
 | next a hn h ih => exact ih (hr.earlyNext a)

theorem BoxMatch.dotRight {f : V} (h : BoxMatch Eq .dot f) : f=.dot := by
 cases h with
 | marker h1 h2 => exact False.elim (h1.1.elim id id)
 | dot => rfl

theorem notObservePair {o q : I} {k l : List I} (hs : StackMatch Eq (o::k) (q::l))
 (hn : o≠.observe) : q≠.observe := by
 cases hs <;> first | exact hn | intro h; cases h

theorem BirthTrace.transport {s t : State Nat Nat} {f : V} (h : BirthTrace s f)
 (hm : StateMatch Eq s t) : ∃ g, BirthTrace t g ∧ BoxMatch Eq f g := by
 induction h generalizing t with
 | here x k =>
   cases hm with
   | run hx hs =>
     cases hs with
     | call hf hk =>
       obtain rfl:=hf.dotRight
       exact ⟨_,.here _ _,hx⟩
 | @next x f k o a hn h ih =>
   cases hm with
   | run hx hs =>
     -- Extract the matching head and tail literally.
     cases hs with
     | launch hk =>
       rcases literalTemplateStepMatch hx (.launch hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | build hu hk =>
       rcases literalTemplateStepMatch hx (.build hu hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | second hu hk =>
       rcases literalTemplateStepMatch hx (.second hu hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | transport hk =>
       rcases literalTemplateStepMatch hx (.transport hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | call hf hk =>
       rcases literalTemplateStepMatch hx (.call hf hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | «unseal» hk =>
       rcases literalTemplateStepMatch hx (.unseal hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | opening hk =>
       rcases literalTemplateStepMatch hx (.opening hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | wire hk =>
       rcases literalTemplateStepMatch hx (.wire hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | loop hr hf hk =>
       rcases literalTemplateStepMatch hx (.loop hr hf hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)
     | observe hk => exact False.elim (hn rfl)
     | ask hf hk =>
       rcases literalTemplateStepMatch hx (.ask hf hk) a hn with hp|hr
       · obtain ⟨g,hg,hfg⟩:=ih hp
         exact ⟨g,.next a (by intro e; cases e) hg,hfg⟩
       · exact False.elim (BirthTrace.noReject (.next a hn h) hr.1)

#print axioms BirthTrace.noReject
#print axioms BirthTrace.transport
end Aperture.Graded.RoleContext
