import FiniteOrderCollapsing.Lazy.LazyAlignment
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.StructuralMajorant
open LazyMajorant (foldOne)

/-- A successful finite evaluation is independent of any enlarged fuel. -/
theorem fuelStep (fuel : Nat) :
    (∀ e env r, evaluate fuel e env=some r → evaluate (fuel+1) e env=some r) ∧
    (∀ f x r, applyValue fuel f x=some r → applyValue (fuel+1) f x=some r) ∧
    (∀ h n v, member fuel h n=some v → member (fuel+1) h n=some v) := by
  induction fuel with
  | zero => simp [evaluate,applyValue,member]
  | succ n ih =>
    obtain ⟨he,ha,hm⟩:=ih
    refine ⟨?_,?_,?_⟩
    · intro e env r h
      cases e with
      | var i | lam b | draw => exact h
      | app f x =>
        change ((evaluate n f env).bind fun rf => (evaluate n x env).bind fun rx =>
          (applyValue n rf.2 rx.2).bind fun ra => some (.sum [ra.1,.one,rx.1,.one,rf.1,.one],ra.2))=some r at h
        change ((evaluate (n+1) f env).bind fun rf => (evaluate (n+1) x env).bind fun rx =>
          (applyValue (n+1) rf.2 rx.2).bind fun ra => some (.sum [ra.1,.one,rx.1,.one,rf.1,.one],ra.2))=some r
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨rf,hf,rx,hx,ra,hh,hp⟩:=h
        exact ⟨rf,he _ _ _ hf,rx,he _ _ _ hx,ra,ha _ _ _ hh,hp⟩
    · intro f x r h
      cases f with
      | num i | join fam => exact h
      | clos b env =>
        change ((evaluate n b (x::env)).bind fun p=>some (.sum [p.1,.one],p.2))=some r at h
        change ((evaluate (n+1) b (x::env)).bind fun p=>some (.sum [p.1,.one],p.2))=some r
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨p,hp,hq⟩:=h
        exact ⟨p,he _ _ _ hp,hq⟩
      | iter k f =>
        change (((List.range k).foldlM (foldOne n f) ([],x)).bind fun p=>some (.sum (.one::p.1++[.one]),p.2))=some r at h
        change (((List.range k).foldlM (foldOne (n+1) f) ([],x)).bind fun p=>some (.sum (.one::p.1++[.one]),p.2))=some r
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨p,hp,hq⟩:=h
        refine ⟨p,?_,hq⟩
        generalize hl : List.range k = L at hp ⊢
        generalize hi : (([],x) : List Cost × Value)=init at hp ⊢
        clear hl hi
        induction L generalizing init with
        | nil => exact hp
        | cons j js ih =>
          change (foldOne n f init j).bind (fun z=>(js.foldlM (foldOne n f) z))=some p at hp
          change (foldOne (n+1) f init j).bind (fun z=>(js.foldlM (foldOne (n+1) f) z))=some p
          simp only [Option.bind_eq_some_iff] at hp ⊢
          obtain ⟨v,hv,hh⟩:=hp
          change (applyValue n f init.2).bind (fun q=>some (q.1::.one::init.1,q.2))=some v at hv
          simp only [Option.bind_eq_some_iff] at hv
          obtain ⟨w,hw,heq⟩:=hv
          refine ⟨v,?_,ih _ hh⟩
          change (applyValue (n+1) f init.2).bind (fun q=>some (q.1::.one::init.1,q.2))=some v
          exact Option.bind_eq_some_iff.mpr ⟨w,ha _ _ _ hw,heq⟩
    · intro fam k v h
      cases fam with
      | allNumerals => exact h
      | applyResults f x =>
        change ((member n f k).bind fun fv => (applyValue n fv x).bind fun p=>some p.2)=some v at h
        change ((member (n+1) f k).bind fun fv => (applyValue (n+1) fv x).bind fun p=>some p.2)=some v
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨fv,hf,p,hp,heq⟩:=h
        exact ⟨fv,hm _ _ _ hf,p,ha _ _ _ hp,heq⟩

theorem fuelMono {n m : Nat} (h : n≤m) :
    (∀ e env r,evaluate n e env=some r → evaluate m e env=some r) ∧
    (∀ f x r,applyValue n f x=some r → applyValue m f x=some r) ∧
    (∀ fam k v,member n fam k=some v → member m fam k=some v) := by
  induction m with
  | zero =>
    have e : n=0:=by omega
    subst n
    exact ⟨fun _ _ _ h=>h,fun _ _ _ h=>h,fun _ _ _ h=>h⟩
  | succ m ih =>
    by_cases e:n=m+1
    · subst n; exact ⟨fun _ _ _ h=>h,fun _ _ _ h=>h,fun _ _ _ h=>h⟩
    · have hh:n≤m:=by omega
      exact ⟨fun _ _ _ h=>(fuelStep m).1 _ _ _ ((ih hh).1 _ _ _ h),
        fun _ _ _ h=>(fuelStep m).2.1 _ _ _ ((ih hh).2.1 _ _ _ h),
        fun _ _ _ h=>(fuelStep m).2.2 _ _ _ ((ih hh).2.2 _ _ _ h)⟩

#print axioms fuelMono
end FiniteTrace.StructuralMajorant
