import ParameterFreeReaders.BuchholzUGenerated

/-! Every finite generated BH suborder embeds in every other collapse
of the same operator. Both recursions run on the actual generated
carrier order and the finite support relation. -/
set_option autoImplicit false
universe u v
namespace ParameterFreeReaders.Buchholz.Relative
variable {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop} {N : Nat}

theorem labelTotal (hr : ∀ x y, x=y ∨ r x y ∨ r y x)
    (l m : Label r) : l=m ∨ l.before m ∨ m.before l := by
  obtain ⟨n,hp,data,v⟩:=l
  obtain ⟨k,hq,next,w⟩:=m
  cases data <;> cases next
  all_goals
    simp only [Label.before,Label.tag]
    by_cases nk:n<k
    · exact Or.inr (Or.inl (Or.inl (by omega)))
    by_cases kn:k<n
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    have e:n=k:=by omega
    subst k
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (Or.inl (by omega)))
  · rename_i a b
    rcases before_total hr a b with h|h|h
    · subst b; exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr ⟨rfl,a,b,rfl,rfl,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,b,a,rfl,rfl,h⟩))

theorem finiteLabelTotal (hr : ∀ x y, x=y ∨ r x y ∨ r y x)
    (l m : FiniteLabel r N) : l=m ∨ l.val.before m.val ∨ m.val.before l.val := by
  rcases labelTotal hr l.val m.val with h|h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem localLabelCongr (l : Label r) (f g : X→Y) (hf hg)
    (he : ∀ x∈l.support,f x=g x) :
    mapLabelLocal (s:=s) f l hf=mapLabelLocal (s:=s) g l hg := by
  unfold mapLabelLocal
  congr 1
  cases h:l.data with
  | none=>rfl
  | some w=>
    rw [Option.map_some,Option.map_some]
    congr 1
    exact map_congr_support _ (by simpa [Label.support,h] using he)

noncomputable section
attribute [local instance] Classical.propDecidable

def defaultTarget (hn : 0<N) (C' : FiniteCollapse s N) : Y :=
  C'.theta ⟨⟨1,by decide,none,fun _ e=>by cases e⟩,by change 1≤N; exact hn⟩

variable (C : FiniteCollapse r N) (wf : WellFounded r) (hn : 0<N) (C' : FiniteCollapse s N)

private def partialEval (a : GeneratedCarrier C)
    (rec : ∀ b,generatedLT C b a→Y) : GeneratedCarrier C→Y :=
  fun b=>if h:generatedLT C b a then rec b h else defaultTarget hn C'

private def stepEval (a : GeneratedCarrier C)
    (rec : ∀ b,generatedLT C b a→Y) : Y :=
  let l:=chosenLabel C a
  let f:=partialEval C hn C' a rec
  if h : ∀ x∈l.val.support,∀ y∈l.val.support,generatedLT C x y→s (f x) (f y) then
    C'.theta ⟨mapLabelLocal f l.val h,l.property⟩
  else defaultTarget hn C'

def evalGenerated : GeneratedCarrier C→Y :=
  (generatedWF C wf).fix (stepEval C hn C')

theorem evalGenerated_eq (a : GeneratedCarrier C)
    (h : ∀ x∈(chosenLabel C a).val.support,∀ y∈(chosenLabel C a).val.support,
      generatedLT C x y→s (evalGenerated C wf hn C' x) (evalGenerated C wf hn C' y)) :
    evalGenerated C wf hn C' a =
      C'.theta ⟨mapLabelLocal (evalGenerated C wf hn C') (chosenLabel C a).val h,(chosenLabel C a).property⟩ := by
  conv => lhs; unfold evalGenerated; rw [WellFounded.fix_eq]
  unfold stepEval
  let l:=chosenLabel C a
  let f:=partialEval C hn C' a (fun b _=>evalGenerated C wf hn C' b)
  have he : ∀ x∈l.val.support,f x=evalGenerated C wf hn C' x := by
    intro x hx
    unfold f partialEval
    rw [dite_eq_left (chosenSupport _ _ _ hx)]
  have h' : ∀ x∈l.val.support,∀ y∈l.val.support,generatedLT C x y→s (f x) (f y) := by
    intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact h x hx y hy hxy
  change (if h : ∀ x∈l.val.support,∀ y∈l.val.support,generatedLT C x y→s (f x) (f y) then C'.theta ⟨mapLabelLocal f l.val h,l.property⟩ else defaultTarget hn C') = _
  rw [dite_eq_left h']
  congr 1
  apply Subtype.ext
  exact localLabelCongr l.val f (evalGenerated C wf hn C') h' h he

theorem evalGenerated_strict
    (irr : ∀ x,¬r x x) (trans : ∀ {a b c},r a b→r b c→r a c)
    (total : ∀ x y,x=y ∨ r x y ∨ r y x)
    (trS : ∀ {a b c},s a b→s b c→s a c) :
    ∀ a b,generatedLT C a b→s (evalGenerated C wf hn C' a) (evalGenerated C wf hn C' b) := by
  let ev:=evalGenerated C wf hn C'
  have t (x y : GeneratedCarrier C) : x=y ∨ generatedLT C x y ∨ generatedLT C y x := by
    rcases total x.val y.val with h|h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have irr' (x : GeneratedCarrier C) : ¬ generatedLT C x x:=irr x.val
  have trans' {a b c : GeneratedCarrier C} : generatedLT C a b→generatedLT C b c→generatedLT C a c:=trans
  have aux : ∀ b : GeneratedCarrier C,∀ a : GeneratedCarrier C,generatedLT C a b→s (ev a) (ev b) := by
    intro b
    induction b using (generatedWF C wf).induction with
    | h b ih =>
      have hl (x : GeneratedCarrier C) (hx : x=b ∨ generatedLT C x b) :
          ∀ u∈(chosenLabel C x).val.support,∀ v∈(chosenLabel C x).val.support,generatedLT C u v→s (ev u) (ev v) := by
        intro u hu v hv huv
        apply ih v
        · rcases hx with rfl|hx
          · exact chosenSupport _ _ _ hv
          · exact trans' (chosenSupport _ _ _ hv) hx
        · exact huv
      have hb:=hl b (Or.inl rfl)
      intro a
      induction a using (generatedWF C wf).induction with
      | h a ja =>
        intro hab
        have ha:=hl a (Or.inr hab)
        let l:=chosenLabel C a
        let m:=chosenLabel C b
        let l':FiniteLabel s N:=⟨mapLabelLocal ev l.val ha,l.property⟩
        let m':FiniteLabel s N:=⟨mapLabelLocal ev m.val hb,m.property⟩
        have ea:ev a=C'.theta l':=evalGenerated_eq C wf hn C' a ha
        have eb:ev b=C'.theta m':=evalGenerated_eq C wf hn C' b hb
        by_cases hsup : ∃ y∈m.val.support, a=y ∨ generatedLT C a y
        · obtain ⟨y,hy,ee⟩:=hsup
          have hy' : ev y ∈ m'.val.support := by
            change ev y ∈ (mapLabelLocal ev m.val hb).support
            rw [localLabelSupport]
            exact List.mem_map_of_mem hy
          have htb:=C'.support_lt m' (ev y) hy'
          rw [eb]
          rcases ee with rfl|hay
          · exact htb
          · exact trS (ih y (chosenSupport _ _ _ hy) _ hay) htb
        · have hml : ∀ y∈m.val.support,generatedLT C y a := by
            intro y hy
            rcases t a y with ee|ee|ee
            · exact False.elim (hsup ⟨y,hy,Or.inl ee⟩)
            · exact False.elim (hsup ⟨y,hy,Or.inr ee⟩)
            · exact ee
          have hlabel : l.val.before m.val := by
            rcases finiteLabelTotal t l m with ee|ee|ee
            · have eq := congrArg (generatedCollapse C).theta ee
              change (generatedCollapse C).theta (chosenLabel C a)=(generatedCollapse C).theta (chosenLabel C b) at eq
              rw [chosenLabel_eq,chosenLabel_eq] at eq
              exact False.elim (irr' b (eq ▸ hab))
            · exact ee
            · have rev := (generatedCollapse C).compare_lt m l ee (by
                intro x hx
                change generatedLT C x ((generatedCollapse C).theta (chosenLabel C a))
                rw [chosenLabel_eq]
                exact hml x hx)
              change generatedLT C ((generatedCollapse C).theta (chosenLabel C b)) ((generatedCollapse C).theta (chosenLabel C a)) at rev
              rw [chosenLabel_eq,chosenLabel_eq] at rev
              exact False.elim (irr' b (trans' rev hab))
          have hlabel' : l'.val.before m'.val := by
            apply localLabelBefore ev ha hb hlabel
            intro u hu v hv huv
            exact ih v (chosenSupport _ _ _ hv) _ huv
          rw [ea,eb]
          apply C'.compare_lt _ _ hlabel'
          intro x hx
          change x∈(mapLabelLocal ev l.val ha).support at hx
          rw [localLabelSupport] at hx
          obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
          rw [←eb]
          exact ja u (chosenSupport _ _ _ hu) (trans' (chosenSupport _ _ _ hu) hab)
  intro a b hab
  exact aux b a hab

#print axioms evalGenerated_strict
end
end ParameterFreeReaders.Buchholz.Relative
