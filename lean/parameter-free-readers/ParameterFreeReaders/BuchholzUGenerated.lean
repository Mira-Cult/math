import ParameterFreeReaders.BuchholzUFinite
import ParameterFreeReaders.BuchholzRelativeSupport

/-! Finite constructor closure of a finite BH operator. This is a
genuine generated suborder, not the whole ordinary upper-bound cut. -/
set_option autoImplicit false
universe u v
namespace ParameterFreeReaders.Buchholz.Relative
variable {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop} {N : Nat}

inductive Generated (C : FiniteCollapse r N) : X → Prop where
  | node (l : FiniteLabel r N) (children : ∀ x∈l.val.support, Generated C x) :
      Generated C (C.theta l)

abbrev GeneratedCarrier (C : FiniteCollapse r N) := {x : X // Generated C x}
def generatedLT (C : FiniteCollapse r N) (a b : GeneratedCarrier C) : Prop := r a.val b.val

theorem generatedWF (C : FiniteCollapse r N) (wf : WellFounded r) :
    WellFounded (generatedLT C) := InvImage.wf Subtype.val wf

/-- Relabeling requiring monotonicity only on points actually present
in the finite support, not on all external values. -/
def mapLabelLocal (f : X→Y) (l : Label r)
    (h : ∀ a∈l.support,∀ b∈l.support,r a b→s (f a) (f b)) : Label s where
  n:=l.n
  positive:=l.positive
  data:=l.data.map (map f)
  valid w hw := by
    cases e:l.data with
    | none=>rw [e] at hw; cases hw
    | some u=>
      rw [e] at hw
      have eq : map f u=w:=by simpa using hw
      rw [←eq]
      apply map_legal_local u (l.valid u e)
      simpa [Label.support,e] using h

theorem localLabelTag (f : X→Y) (l : Label r) (h) :
    (mapLabelLocal (s:=s) f l h).tag=l.tag := by
  cases e:l.data <;> simp [mapLabelLocal,Label.tag,e]

theorem localLabelSupport (f : X→Y) (l : Label r) (h) :
    (mapLabelLocal (s:=s) f l h).support=l.support.map f := by
  cases e:l.data <;> simp [mapLabelLocal,Label.support,e,map_support]

theorem localLabelBefore (f : X→Y) {l m : Label r} (hl hm) (h : l.before m)
    (cross : ∀ a∈l.support,∀ b∈m.support,r a b→s (f a) (f b)) :
    (mapLabelLocal (s:=s) f l hl).before (mapLabelLocal (s:=s) f m hm) := by
  rcases h with h|⟨he,a,b,ha,hb,h⟩
  · exact Or.inl (by rwa [localLabelTag,localLabelTag])
  · refine Or.inr ⟨he,map f a,map f b,by simp [mapLabelLocal,ha],by simp [mapLabelLocal,hb],?_⟩
    apply map_before_local f h
    simpa [Label.support,ha,hb] using cross

def attachGenerated (C : FiniteCollapse r N) (l : Label r)
    (h : ∀ x∈l.support, Generated C x) : Label (generatedLT C) := by
  obtain ⟨n,hp,data,hv⟩ := l
  cases data with
  | none => exact ⟨n,hp,none,fun _ e=>by cases e⟩
  | some w =>
    have hs : ∀ x∈Support w, Generated C x := h
    let W := attach (Generated C) w hs
    refine ⟨n,hp,some W,?_⟩
    intro v eq
    have ev:W=v:=Option.some.inj eq
    subst v
    apply map_legal_reflect (f:=Subtype.val) (s:=r) (r:=generatedLT C) (fun _ _ he=>Subtype.ext he) (fun _ _ h=>h)
    rw [map_attach]
    exact hv w rfl

theorem attachGeneratedMap (C : FiniteCollapse r N) (l : Label r) (h) :
    mapLabel (r:=generatedLT C) (s:=r) Subtype.val (fun _ _ h=>h) (attachGenerated C l h)=l := by
  obtain ⟨n,hp,data,hv⟩:=l
  cases data with
  | none=>rfl
  | some w=>
    unfold attachGenerated mapLabel
    simp only [Option.map_some]
    have e : map Subtype.val (attach (Generated C) w h)=w:=map_attach _ _ _
    congr 1
    exact congrArg some e

def forgetGenerated (C : FiniteCollapse r N) (l : FiniteLabel (generatedLT C) N) : FiniteLabel r N :=
  ⟨mapLabel (r:=generatedLT C) (s:=r) Subtype.val (fun _ _ h=>h) l.val,l.property⟩

theorem forgetGeneratedSupport (C : FiniteCollapse r N) (l : FiniteLabel (generatedLT C) N) :
    (forgetGenerated C l).val.support = l.val.support.map Subtype.val := mapLabel_support (r:=generatedLT C) (s:=r) Subtype.val (fun _ _ h=>h) l.val

def generatedCollapse (C : FiniteCollapse r N) : FiniteCollapse (generatedLT C) N where
  theta l := ⟨C.theta (forgetGenerated C l),.node _ (by
      intro x hx
      rw [forgetGeneratedSupport] at hx
      obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
      exact y.property)⟩
  support_lt l x hx := by
    change r x.val (C.theta (forgetGenerated C l))
    apply C.support_lt
    rw [forgetGeneratedSupport]
    exact List.mem_map_of_mem hx
  compare_lt l m h hs := by
    change r (C.theta (forgetGenerated C l)) (C.theta (forgetGenerated C m))
    apply C.compare_lt _ _ (mapLabel_before Subtype.val (fun _ _ h=>h) h)
    intro x hx
    rw [forgetGeneratedSupport] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact hs y hy

private theorem chosenExists (C : FiniteCollapse r N) (a : GeneratedCarrier C) :
    ∃ l : FiniteLabel (generatedLT C) N, (generatedCollapse C).theta l=a := by
  obtain ⟨x,hx⟩:=a
  cases hx with
  | node l children =>
    let L : FiniteLabel (generatedLT C) N:=⟨attachGenerated C l.val children,by
      have he:=congrArg Label.n (attachGeneratedMap C l.val children)
      change (attachGenerated C l.val children).n=l.val.n at he
      rw [he]; exact l.property⟩
    refine ⟨L,Subtype.ext ?_⟩
    change C.theta (forgetGenerated C L)=C.theta l
    congr 1
    apply Subtype.ext
    exact attachGeneratedMap C l.val children

noncomputable def chosenLabel (C : FiniteCollapse r N) (a : GeneratedCarrier C) :
    FiniteLabel (generatedLT C) N := Classical.choose (chosenExists C a)

theorem chosenLabel_eq (C : FiniteCollapse r N) (a : GeneratedCarrier C) :
    (generatedCollapse C).theta (chosenLabel C a)=a := Classical.choose_spec (chosenExists C a)

theorem chosenSupport (C : FiniteCollapse r N) (a : GeneratedCarrier C) :
    ∀ x∈(chosenLabel C a).val.support, generatedLT C x a := by
  intro x hx
  rw [←chosenLabel_eq C a]
  exact (generatedCollapse C).support_lt _ _ hx

#print axioms generatedCollapse
#print axioms chosenLabel_eq
end ParameterFreeReaders.Buchholz.Relative
