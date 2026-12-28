import GuardedSequent.Certificate.Checking
/-! Executable finite ground-equation certificates. The checker validates
all equations actually used at arithmetic leaves. -/
namespace RichGentzen
open Signed

inductive Line where
  | hyp (x y : E)
  | refl (x : E)
  | sym (d : Line)
  | trans (d e : Line)
  | succ (d : Line)
  | add (d e : Line)
  | mul (d e : Line)
  | inj (x y : E) (d : Line)
  | addZ (x : E)
  | addS (x y : E)
  | mulZ (x : E)
  | mulS (x y : E)
  deriving Repr

namespace Line

def ends : Line → E × E
  | .hyp x y | .inj x y _ => (x,y)
  | .refl x => (x,x)
  | .sym d => (d.ends.2,d.ends.1)
  | .trans d e => (d.ends.1,e.ends.2)
  | .succ d => (.succ d.ends.1,.succ d.ends.2)
  | .add d e => (.add d.ends.1 e.ends.1,.add d.ends.2 e.ends.2)
  | .mul d e => (.mul d.ends.1 e.ends.1,.mul d.ends.2 e.ends.2)
  | .addZ x => (.add x .zero,x)
  | .addS x y => (.add x (.succ y),.succ (.add x y))
  | .mulZ x => (.mul x .zero,.zero)
  | .mulS x y => (.mul x (.succ y),.add (.mul x y) x)

def check (k : Nat) (C : Br) : Line → Bool
  | .hyp x y => decide (pos (.eq x y) ∈ C)
  | .refl x | .addZ x | .mulZ x => decide (x.kind k [] = some (.obj 0))
  | .sym d | .succ d => d.check k C
  | .trans d e => d.check k C && e.check k C && decide (d.ends.2 = e.ends.1)
  | .add d e | .mul d e => d.check k C && e.check k C
  | .inj x y d => d.check k C && decide (d.ends = (.succ x,.succ y))
  | .addS x y | .mulS x y =>
    decide (x.kind k [] = some (.obj 0)) && decide (y.kind k [] = some (.obj 0))

variable {k : Nat} {C : Br}

theorem sound {d : Line} (h : check k C d = true) : NumEq k C d.ends.1 d.ends.2 := by
  induction d with
  | hyp x y => exact .hyp (of_decide_eq_true h)
  | refl x => exact .refl (OK.ofCheck (of_decide_eq_true h))
  | sym _ ih => exact .sym (ih h)
  | trans d e ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have p := ih h.1.1
    rw [h.2] at p
    exact .trans p (jh h.1.2)
  | succ _ ih => exact .succ (ih h)
  | add _ _ ih jh =>
    simp only [check,Bool.and_eq_true] at h
    exact .add (ih h.1) (jh h.2)
  | mul _ _ ih jh =>
    simp only [check,Bool.and_eq_true] at h
    exact .mul (ih h.1) (jh h.2)
  | inj x y d ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have p := ih h.1; rw [h.2] at p
    exact .inj p
  | addZ _ => exact .addZ (OK.ofCheck (of_decide_eq_true h))
  | mulZ _ => exact .mulZ (OK.ofCheck (of_decide_eq_true h))
  | addS _ _ =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,kind_iff] at h
    exact .addS h.1 h.2
  | mulS _ _ =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,kind_iff] at h
    exact .mulS h.1 h.2

theorem complete {x y : E} (p : NumEq k C x y) : ∃ d : Line, check k C d = true ∧ d.ends = (x,y) := by
  induction p with
  | hyp h => exact ⟨.hyp _ _, decide_eq_true h, rfl⟩
  | refl h => exact ⟨.refl _, decide_eq_true h.check, rfl⟩
  | sym _ ih =>
    obtain ⟨d,q,l⟩ := ih
    exact ⟨.sym d,q,by simp [ends,l]⟩
  | trans _ _ ih jh =>
    obtain ⟨d,q,l⟩ := ih; obtain ⟨e,r,m⟩ := jh
    exact ⟨.trans d e,by simp [check,q,r,l,m],by simp [ends,l,m]⟩
  | succ _ ih =>
    obtain ⟨d,q,l⟩ := ih
    exact ⟨.succ d,q,by simp [ends,l]⟩
  | add _ _ ih jh =>
    obtain ⟨d,q,l⟩ := ih; obtain ⟨e,r,m⟩ := jh
    exact ⟨.add d e,by simp [check,q,r],by simp [ends,l,m]⟩
  | mul _ _ ih jh =>
    obtain ⟨d,q,l⟩ := ih; obtain ⟨e,r,m⟩ := jh
    exact ⟨.mul d e,by simp [check,q,r],by simp [ends,l,m]⟩
  | @inj x y _ ih =>
    obtain ⟨d,q,l⟩ := ih
    exact ⟨.inj x y d,by simp [check,q,l],rfl⟩
  | addZ h => exact ⟨.addZ _,decide_eq_true h.check,rfl⟩
  | mulZ h => exact ⟨.mulZ _,decide_eq_true h.check,rfl⟩
  | @addS x y h g => exact ⟨.addS x y,by simp [check,h.check,g.check],rfl⟩
  | @mulS x y h g => exact ⟨.mulS x y,by simp [check,h.check,g.check],rfl⟩

end Line
end RichGentzen
