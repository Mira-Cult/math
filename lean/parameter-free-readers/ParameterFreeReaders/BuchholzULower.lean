import ParameterFreeReaders.BuchholzRelativeSupport
import ParameterFreeReaders.BuchholzUCollapse
set_option autoImplicit false
universe u
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz

abbrev CutArg (n : Nat) := {a : Term // Buchholz.Legal (D 0 a) ∧ Bounded n a}
def cutLT {n : Nat} (a b : CutArg n) : Prop := LT a.val b.val

theorem cutWF (n : Nat) : WellFounded (@cutLT n) := by
  let f : CutArg n→CountableTerm := fun a=>⟨D 0 a.val,a.property.1,.index (by decide)⟩
  exact Subrelation.wf (fun h=> LT.arg h) (InvImage.wf f countableWF)

private theorem atom_in_cut (n : Nat) (a : CutArg n) :
    ∀ x∈Support (erase a.val), Buchholz.Legal (D 0 x) ∧ Bounded n x := by
  intro x h
  have hx := F_legal 0 a.val a.property.1.1 (erase_support_F _ _ h)
  exact ⟨⟨hx.1,trivial,hx.2,trivial⟩,erase_support_bounded _ _ a.property.2 _ h⟩

def sourceWord {n : Nat} (a : CutArg n) : Word (CutArg n) :=
  attach (fun x=>Buchholz.Legal (D 0 x) ∧ Bounded n x) (erase a.val) (atom_in_cut n a)

theorem sourceWord_value {n : Nat} (a : CutArg n) :
    map Subtype.val (sourceWord a)=erase a.val :=
  map_attach _ _ _

theorem sourceWordLegal {n : Nat} (a : CutArg n) : Legal n cutLT (sourceWord a) := by
  apply map_legal_reflect (f:=Subtype.val) (s:=LT) (r:=cutLT) (fun _ _ h=>Subtype.ext h) (fun _ _ h=>h)
  rw [sourceWord_value]
  exact erase_legal _ _ a.property.1.1 a.property.2

theorem sourceWordBefore {n : Nat} {a b : CutArg n} (h : cutLT a b) :
    Before cutLT (sourceWord a) (sourceWord b) := by
  apply map_before_reflect Subtype.val (fun _ _ h=>Subtype.ext h) (s:=LT) (fun _ _ h=>h)
  rw [sourceWord_value,sourceWord_value]
  exact erase_before h

theorem sourceSupportPred {n : Nat} {a x : CutArg n} (h : x∈Support (sourceWord a)) :
    cutLT x a := by
  have hx := List.mem_map_of_mem (f:=Subtype.val) h
  rw [←map_support,sourceWord_value] at hx
  exact a.property.1.2.2.1 _ (erase_support _ _ hx)

variable {X : Type u} {r : X→X→Prop}
noncomputable section
attribute [local instance] Classical.propDecidable

def emptyLabel (n : Nat) (hn : 0<n) : Label r :=
  ⟨n,hn,none,fun a h=>by cases h⟩

def wordLabel (n : Nat) (hn : 0<n) (w : Word X) (h : Legal n r w) : Label r :=
  ⟨n,hn,some w,fun a ha=>by cases ha; exact h⟩

def proposed {n : Nat} (hn : 0<n) (C : Collapse r) (a : CutArg n)
    (rec : ∀ b, cutLT b a→X) : Word X :=
  map (fun b=>if h : cutLT b a then rec b h else C.theta (emptyLabel n hn)) (sourceWord a)

def lowerValue {n : Nat} (hn : 0<n) (C : Collapse r) : CutArg n→X :=
  (cutWF n).fix fun a rec =>
    let w := proposed hn C a rec
    if h : Legal n r w then C.theta (wordLabel n hn w h) else C.theta (emptyLabel n hn)

theorem lowerValue_eq {n : Nat} (hn : 0<n) (C : Collapse r) (a : CutArg n)
    (h : Legal n r (map (lowerValue hn C) (sourceWord a))) :
    lowerValue hn C a = C.theta (wordLabel n hn (map (lowerValue hn C) (sourceWord a)) h) := by
  conv => lhs; unfold lowerValue; rw [WellFounded.fix_eq]
  have e : proposed hn C a (fun b _=>lowerValue hn C b) =
      map (lowerValue hn C) (sourceWord a) := by
    unfold proposed
    apply map_congr_support
    intro x hx
    rw [dite_eq_left (sourceSupportPred hx)]
  change (if hg : Legal n r (proposed hn C a (fun b _=>lowerValue hn C b)) then
      C.theta (wordLabel n hn _ hg) else C.theta (emptyLabel n hn)) = _
  simp only [e,dite_eq_left h]

/-- The lower embedding exists in every collapse target, not just
the particular ordinary padding model. The two inductions use only
the finite word's actual earlier index-zero support. -/
theorem lowerValue_strict {n : Nat} (hn : 0<n) (C : Collapse r) :
    ∀ a b : CutArg n, cutLT a b → r (lowerValue hn C a) (lowerValue hn C b) := by
  have step : ∀ b : CutArg n, ∀ a : CutArg n, cutLT a b →
      r (lowerValue hn C a) (lowerValue hn C b) := by
    intro b
    induction b using (cutWF n).induction with
    | h b ih =>
      have legalLocal (t : CutArg n) (ht : t=b ∨ cutLT t b) :
          Legal n r (map (lowerValue hn C) (sourceWord t)) := by
        apply map_legal_local _ (sourceWordLegal t)
        intro x hx y hy hxy
        have hyb : cutLT y b := by
          rcases ht with rfl|h
          · exact sourceSupportPred hy
          · exact trans (sourceSupportPred hy) h
        exact ih y hyb x hxy
      have legalB := legalLocal b (Or.inl rfl)
      have eqB := lowerValue_eq hn C b legalB
      intro a
      induction a using (cutWF n).induction with
      | h a ja =>
        intro hab
        have legalA := legalLocal a (Or.inr hab)
        have eqA := lowerValue_eq hn C a legalA
        let l := wordLabel n hn (map (lowerValue hn C) (sourceWord a)) legalA
        let m := wordLabel n hn (map (lowerValue hn C) (sourceWord b)) legalB
        have labelLT : l.before m := by
          right
          refine ⟨rfl,_,_,rfl,rfl,?_⟩
          apply map_before_local _ (sourceWordBefore hab)
          intro x hx y hy hxy
          exact ih y (sourceSupportPred hy) x hxy
        have supportLT : ∀ x∈l.support, r x (C.theta m) := by
          intro x hx
          change x∈Support (map (lowerValue hn C) (sourceWord a)) at hx
          rw [map_support] at hx
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
          have ta := sourceSupportPred ht
          change r (lowerValue hn C t) (C.theta (wordLabel n hn _ legalB))
          rw [←eqB]
          exact ja t ta (trans ta hab)
        rw [eqA,eqB]
        exact C.compare_lt l m labelLT supportLT
  intro a b h
  exact step b a h

#print axioms lowerValue_eq
#print axioms lowerValue_strict
end
end ParameterFreeReaders.Buchholz.Relative
