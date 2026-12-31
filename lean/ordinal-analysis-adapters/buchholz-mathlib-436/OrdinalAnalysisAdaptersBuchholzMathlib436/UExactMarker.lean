import OrdinalAnalysisAdaptersBuchholzMathlib436.URemainder
import ParameterFreeReaders.BuchholzRelativeOrder
import OrdinalAnalysisAdaptersBuchholzMathlib436.OrdinaryLeastCollapse
set_option autoImplicit false
universe u
namespace ClassicalBuchholz.URemainder
open Ordinal Set ParameterFreeReaders.Buchholz.Relative
open OrdinalAnalysis.OrdinaryLeastCollapse ClassicalBuchholz.UBoundary
noncomputable section
variable {o : Ord} {Tail : Type u} {s : Tail→List (Set.Iio o)} {less : Tail→Tail→Prop}
abbrev ELabel (o : Ord) (Tail : Type u) := Extended (fun x y : Set.Iio o=>x.val<y.val) Tail

def leastInput (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (wf : WellFounded (Extended.before less : ELabel o Tail→ELabel o Tail→Prop)) :
    Input (ELabel o Tail) o :=
  ⟨Extended.before less,wf,Extended.support s,C.theta,C.support_lt,C.compare_lt⟩
def leastExtended (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (wf : WellFounded (Extended.before less : ELabel o Tail→ELabel o Tail→Prop)) :
    ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less :=
  ⟨(leastInput C wf).leastTheta,(leastInput C wf).leastSupport,(leastInput C wf).leastCompare⟩

def upPoint {β : Ord} (hβ : β<o) (x : Set.Iio β) : Set.Iio o :=
  ⟨x.val,(show x.val<β from x.property).trans hβ⟩
def upLabel {β : Ord} (hβ : β<o) (l : Label (fun x y : Set.Iio β=>x.val<y.val)) :
    Label (fun x y : Set.Iio o=>x.val<y.val) :=
  mapLabel (upPoint hβ) (fun _ _ h=>h) l

theorem upLabelSupport {β : Ord} (hβ : β<o) (l : Label (fun x y : Set.Iio β=>x.val<y.val)) :
    (upLabel hβ l).support=l.support.map (upPoint hβ) := mapLabel_support _ _ _
theorem upLabelPreimage {β : Ord} (hβ : β<o) (l : Label (fun x y : Set.Iio o=>x.val<y.val))
    (hs : ∀ x∈l.support,x.val<β) :
    ∃ m : Label (fun x y : Set.Iio β=>x.val<y.val), upLabel hβ m=l := by
  rcases l with ⟨n,hn,data,legal⟩
  cases data with
  | none=>
    exact ⟨⟨n,hn,none,by intro a h;cases h⟩,rfl⟩
  | some w=>
    have hw : ∀ x∈Support w, ∃ y : Set.Iio β, upPoint hβ y=x := by
      intro x hx
      have hxβ:=hs x hx
      exact ⟨⟨x.val,hxβ⟩,Subtype.ext rfl⟩
    obtain ⟨v,hv⟩ := (map_range (upPoint hβ) w).mpr hw
    have hlegal : Legal n (fun x y : Set.Iio β=>x.val<y.val) v := by
      apply map_legal_reflect (f:=upPoint hβ) (s:=fun x y : Set.Iio o=>x.val<y.val)
        (r:=fun x y : Set.Iio β=>x.val<y.val) (fun _ _ e=>Subtype.ext (congrArg (fun x : Set.Iio o=>x.val) e)) (fun _ _ h=>h)
      rw [hv]
      exact legal w rfl
    refine ⟨⟨n,hn,some v,fun a e=>by cases e;exact hlegal⟩,?_⟩
    simp [upLabel,mapLabel,hv]

theorem upLabelTag {β : Ord} (hβ : β<o) (l : Label (fun x y : Set.Iio β=>x.val<y.val)) :
    (upLabel hβ l).tag=l.tag := mapLabel_tag _ _ _

theorem upLabelReflect {β : Ord} (hβ : β<o) {l m : Label (fun x y : Set.Iio β=>x.val<y.val)}
    (h : (upLabel hβ l).before (upLabel hβ m)) : l.before m := by
  rcases h with h|⟨hn,a,b,ha,hb,h⟩
  · exact .inl (by rwa [upLabelTag,upLabelTag] at h)
  · have eqn:l.n=m.n:=hn
    cases hl : l.data with
    | none=>simp [upLabel,mapLabel,hl] at ha
    | some v=>
      cases hm : m.data with
      | none=>simp [upLabel,mapLabel,hm] at hb
      | some w=>
        have ea : map (upPoint hβ) v=a:=by simpa [upLabel,mapLabel,hl] using ha
        have eb : map (upPoint hβ) w=b:=by simpa [upLabel,mapLabel,hm] using hb
        subst a;subst b
        right
        refine ⟨eqn,v,w,hl,hm,?_⟩
        exact map_before_reflect (upPoint hβ) (fun _ _ e=>Subtype.ext (congrArg (fun x : Set.Iio o=>x.val) e))
          (fun _ _ h=>h) _ _ h

theorem exactLeastMarker
    (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (wf : WellFounded (Extended.before less : ELabel o Tail→ELabel o Tail→Prop)) :
    marker (leastExtended C wf)=unionBenchmark := by
  let β := unionBenchmark
  have hβ : β<o := (marker_lower C).trans_lt (C.theta .separator).property
  obtain ⟨H⟩:=hasCollapse_union
  let A := leastExtended C wf
  have prebound : ∀ a : ELabel o Tail, ∀ l : Label (fun x y : Set.Iio β=>x.val<y.val),
      a=.prefix (upLabel hβ l)→(A.theta a).val<=(H.theta l).val := by
    intro a
    induction a using wf.induction with
    | h a ih=>
      intro l eq
      apply (leastInput C wf).leastBound a (upPoint hβ (H.theta l))
      · intro x hx
        change x∈a.support s at hx
        rw [eq] at hx
        change x∈(upLabel hβ l).support at hx
        rw [upLabelSupport] at hx
        obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        exact H.support_lt l y hy
      · intro b hba hs
        rw [eq] at hba
        cases b with
        | separator=>exact False.elim hba
        | tail t=>exact False.elim hba
        | «prefix» m=>
          have hm : ∀ x∈m.support,x.val<β := fun x hx=>(hs x hx).trans (H.theta l).property
          obtain ⟨v,hv⟩:=upLabelPreimage hβ m hm
          have hvl : v.before l := upLabelReflect hβ (by rw [hv];exact hba)
          have hsl : ∀ x∈v.support,x.val<(H.theta l).val := by
            intro x hx
            apply hs (upPoint hβ x)
            change upPoint hβ x∈m.support
            rw [←hv,upLabelSupport]
            exact List.mem_map_of_mem hx
          have hh : (Extended.prefix m : ELabel o Tail).before less a := by
            rw [eq]
            exact hba
          exact (ih _ hh v (congrArg Extended.prefix hv.symm)).trans_lt (H.compare_lt v l hvl hsl)
  apply le_antisymm _ (marker_lower A)
  apply (leastInput C wf).leastBound .separator (⟨β,hβ⟩ : Set.Iio o)
  · intro x hx;cases hx
  · intro b hb hs
    cases b with
    | separator=>exact False.elim hb
    | tail t=>exact False.elim hb
    | «prefix» l=>
      obtain ⟨m,hm⟩:=upLabelPreimage hβ l hs
      exact (prebound (.prefix l) m (congrArg Extended.prefix hm.symm)).trans_lt (H.theta m).property

def semanticBoundary
    (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (wf : WellFounded (Extended.before less : ELabel o Tail→ELabel o Tail→Prop))
    (tr : ∀ a b c : ELabel o Tail,a.before less b→b.before less c→a.before less c) :
    CollapseBoundary.Collapse (ELabel o Tail) (Set.Iio o) :=
  (leastInput C wf).boundary tr

theorem generatedU
    (C : ExtendedCollapse (fun x y : Set.Iio o=>x.val<y.val) s less)
    (wf : WellFounded (Extended.before less : ELabel o Tail→ELabel o Tail→Prop))
    (tr : ∀ a b c : ELabel o Tail,a.before less b→b.before less c→a.before less c)
    (x : Set.Iio o) :
    (semanticBoundary C wf tr).Generated .separator x ↔ x.val<unionBenchmark := by
  have h:=(semanticBoundary C wf tr).generatedIff .separator rfl x
  change _ ↔ x.val<marker (leastExtended C wf) at h
  rwa [exactLeastMarker C wf] at h
#print axioms exactLeastMarker
#print axioms generatedU
end
end ClassicalBuchholz.URemainder
