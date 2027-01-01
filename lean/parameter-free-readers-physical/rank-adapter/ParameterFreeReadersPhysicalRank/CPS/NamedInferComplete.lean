import ParameterFreeReadersPhysicalRank.CPS.NamedPoolAlignment
import ParameterFreeReadersPhysicalRank.DirectTyping
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Tier
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- Completeness of the existing ordinary inferFast checker on
the actual admitted named CPS syntax. The active mask is respected by
pool alignment; erased dead variables are never selected. -/
theorem inferFastComplete (t : IR) :
    ∀ m n base ctx ns (Γ : List Aperture.Tier.Ty), t.checkedCore false m n base ctx →
      t.noShadow ns → PoolAligned n ns Γ ctx →
      ∃ w : Inferred Γ, inferFast ns Γ t=some w ∧ w.1=t.form.view := by
  induction t with
  | var i a =>
    intro m n base ctx ns Γ h hs rel
    obtain ⟨j,hj⟩:=h.2
    obtain ⟨hn,hΓ⟩:=rel.lookup hj
    refine ⟨⟨a.view,.var j,.var hΓ⟩,?_,rfl⟩
    simp [inferFast,hn,hΓ]
  | lam i a t ih =>
    intro m n base ctx ns Γ h hs rel
    obtain ⟨hm,ha,ht⟩:=h.2
    obtain ⟨w,hw,he⟩:=ih m n base (.val i a::ctx) (i::ns) (a.view::Γ) ht hs.2 (rel.lam hs.1 ha.1)
    obtain ⟨b,u,d⟩:=w
    change b=t.form.view at he
    refine ⟨⟨.arr a.view b,.lam u,.lam d⟩,?_,?_⟩
    · simp [inferFast,hw]
    · simp [IR.form,Form.view,he]
  | app f x ihf ihx =>
    intro m n base ctx ns Γ h hs rel
    obtain ⟨hm,hf,hx,he⟩:=h.2
    obtain ⟨u,hu,hU⟩:=ihf _ _ _ _ _ _ hf hs.1 rel
    obtain ⟨v,hv,hV⟩:=ihx _ _ _ _ _ _ hx hs.2 rel
    obtain ⟨a,fu,du⟩:=u
    obtain ⟨b,xv,dv⟩:=v
    change a=f.form.view at hU
    rw [he,Form.view] at hU
    subst a
    change b=x.form.view at hV
    subst b
    refine ⟨⟨(f.app x).form.view,.app fu xv,.app du dv⟩,?_,rfl⟩
    simp [inferFast,hu,hv]
  | gen stored t ih =>
    intro m n base ctx ns Γ h hs rel
    obtain ⟨_,ht⟩:=h.2
    cases stored with
    | false=>
      obtain ⟨w,hw,he⟩:=ih _ _ _ _ _ _ ht hs rel.raise
      obtain ⟨a,u,d⟩:=w
      change a=t.form.view at he
      exact ⟨⟨.all 0 a,u,.gen d⟩,by simp [inferFast,hw],by simp [IR.form,Form.view,he]⟩
    | true=>
      obtain ⟨w,hw,he⟩:=ih _ _ _ _ _ _ ht hs rel.freeze
      obtain ⟨a,u,d⟩:=w
      change a=t.form.view at he
      exact ⟨⟨.all 0 a,u,.gen d⟩,by simp [inferFast,hw],by simp [IR.form,Form.view,he]⟩
  | spec t a ih =>
    intro m n base ctx ns Γ h hs rel
    obtain ⟨hm,ha,ht,⟨b,hb⟩,hmask⟩:=h.2
    obtain ⟨w,hw,he⟩:=ih _ _ _ _ _ _ ht hs rel
    obtain ⟨u,v,d⟩:=w
    have hfits := (checkedGoal ht).1
    have hform : t.form.view=.all 0 b.view ∧ b.fits 1 := by
      cases e:t.form <;> simp [Form.body,e] at hb
      all_goals subst b; exact ⟨rfl,by first | simpa [Form.fits,e] using hfits | exact ((Bool.and_eq_true _ _).mp (by simpa [Form.fits,e] using hfits)).1⟩
    obtain ⟨hv,hbf⟩:=hform
    change u=t.form.view at he
    rw [hv] at he
    subst u
    refine ⟨⟨inst 0 0 a.view b.view,v,.spec a.view d⟩,?_,?_⟩
    · simp [inferFast,hw]
    · have hfi:=(Form.filled hbf ha.1).2.2
      simpa [IR.form,hb] using hfi.symm
  | port t ih =>
    intro m n base ctx ns Γ h hs rel
    obtain ⟨hc,hb,he,ht,hp⟩:=h.2
    obtain ⟨w,hw,hF⟩:=ih _ _ _ _ _ _ ht hs rel
    obtain ⟨a,u,d⟩:=w
    change a=t.form.view at hF
    rw [he] at hF
    change a=.arr Aperture.Tier.N .ground at hF
    subst a
    exact ⟨⟨.ground,.q u,.q d⟩,by simp [inferFast,hw],rfl⟩
  | endMark =>
    intro m n base ctx ns Γ h hs rel
    exact ⟨⟨.ground,.z,.z⟩,rfl,rfl⟩
  | draw =>
    intro m n base ctx ns Γ h hs rel
    exact False.elim (Bool.noConfusion h.2.1)
  | num | recur | prim =>
    intro m n base ctx ns Γ h hs rel; exact False.elim h.2

theorem typedIRComplete (t : IR) {m : Nat} (h : t.checkedCore false m 0 false [.port])
    (hs : t.noShadow []) (hf : t.form=.out) :
    ∃ w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground,
      ParameterFreeReaders.VeblenWitness.DirectIR.typedIR t=some w := by
  obtain ⟨w,hw,he⟩:=inferFastComplete t _ _ _ _ _ _ h hs PoolAligned.root
  obtain ⟨a,u,d⟩:=w
  change a=t.form.view at he
  rw [hf] at he
  change a=.ground at he
  subst a
  exact ⟨⟨u,d⟩,by simp [ParameterFreeReaders.VeblenWitness.DirectIR.typedIR,hw]⟩

#print axioms inferFastComplete
#print axioms typedIRComplete
end ParameterFreeReaders.PhysicalPlacement
