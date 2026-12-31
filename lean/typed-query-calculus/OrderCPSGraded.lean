import OrderCPSCompiler
import OrderGradedTyping
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeLongAsk OrderPotential OrderFormation OrderGradedTyping

theorem vConversion {g : Nat} {Δ : List Kind} {k : Kind} {a b R : Ty}
    (h : Conversion g Δ k a b) (hR : Graded g Δ R .star) :
    Conversion g Δ k (V R a) (V R b) := by
  induction h with
  | refl ha=>exact .refl (vGraded ha hR)
  | edge h ha hb=>exact .edge (vStep h R) (vGraded ha hR) (vGraded hb hR)
  | symm _ ih=>exact .symm ih
  | trans _ _ ih ig=>exact .trans ih ig

theorem cConversion {g : Nat} {Δ : List Kind} {a b R : Ty}
    (h : Conversion g Δ .star a b) (hR : Graded g Δ R .star) :
    Conversion g Δ .star (C R a) (C R b) := by
  induction h with
  | refl ha=>exact .refl (cGraded hR ha)
  | edge h ha hb=>exact .edge (cStep h) (cGraded hR ha) (cGraded hR hb)
  | symm _ ih=>exact .symm ih
  | trans _ _ ih ig=>exact .trans ih ig

theorem Conversion.rawEq {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : Conversion g Δ k a b) : TyEq a b := by
  induction h with
  | refl=>exact .refl _
  | edge h _ _=>exact .edge h
  | symm _ ih=>exact .symm ih
  | trans _ _ ih ig=>exact .trans ih ig

theorem returnG {g : Nat} {Δ : List Kind} {Γ : List Ty} {R A : Ty} {v : Term}
    (hR : Graded g Δ R .star) (hA : Graded g Δ A .star)
    (hv : GTyped g Δ Γ v A) : GTyped g Δ Γ (returnValue R A v) (C R A) :=
  .lam (.arr hA hR) (.app (.var rfl (.arr hA hR)) (hv.ren (·+1) (fun _ _ h=>h)))

theorem applyCompG {g : Nat} {Δ : List Kind} {Γ : List Ty} {R A B : Ty} {f x : Term}
    (hR : Graded g Δ R .star) (hA : Graded g Δ A .star) (hB : Graded g Δ B .star)
    (hf : GTyped g Δ Γ f (C R (.arr A (C R B)))) (hx : GTyped g Δ Γ x (C R A)) :
    GTyped g Δ Γ (applyComp R A B f x) (C R B) :=
  .lam (.arr hB hR) (.app (hf.ren (·+1) (fun _ _ h=>h))
    (.lam (.arr hA (cGraded hR hB)) (.app (hx.ren (·+2) (fun _ _ h=>h))
      (.lam hA (.app (.app (.var rfl (.arr hA (cGraded hR hB))) (.var rfl hA)) (.var rfl (.arr hB hR)))))))

theorem typeApplyCompG {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty} {k : Kind} {b a : Ty} {f : Term}
    (hc : ContextOK g Δ) (hk : AllowedKind g k)
    (hR : Graded g Δ R .star) (hb : Graded g (k::Δ) b .star) (ha : Graded g Δ a k)
    (hf : GTyped g Δ Γ f (C R (V R (.all k b)))) :
    GTyped g Δ Γ (typeApplyComp R k b a f) (C R (V R (b.plug a))) := by
  have kb := gradedPlug hc hb ha
  apply GTyped.lam (.arr (vGraded kb hR) hR)
  apply GTyped.app (hf.ren (·+1) (fun _ _ h=>h))
  apply GTyped.lam (vGraded (.all hk hb) hR)
  have hs := GTyped.spec (GTyped.var (g:=g) (Δ:=Δ) (Γ:=V R (.all k b)::kont R (V R (b.plug a))::Γ) (i:=0) rfl
    (vGraded (.all hk hb) hR)) (vGraded ha hR)
  change GTyped _ _ _ (.spec (.var 0) (V R a)) ((C (R.ren (·+1)) (V (R.ren (·+1)) b)).plug (V R a)) at hs
  have eq : (C (R.ren (·+1)) (V (R.ren (·+1)) b)).plug (V R a) = C R (V R (b.plug a)) := by
    unfold C
    simp only [Ty.plug,Ty.sub]
    change Ty.arr (.arr ((V (R.ren (·+1)) b).plug (V R a)) ((R.ren (·+1)).plug (V R a))) ((R.ren (·+1)).plug (V R a)) = _
    rw [Ty.plug_lift,←vPlug]
    rfl
  rw [eq] at hs
  exact .app hs (.var rfl (.arr (vGraded kb hR) hR))

theorem numeralValueG {g : Nat} {Δ : List Kind} {Γ : List Ty} {R : Ty} {n : Term}
    (hR : Graded g Δ R .star) (hn : GTyped g Δ Γ n CN) :
    GTyped g Δ Γ (numeralValue R n) (V R CN) := by
  let R' := R.ren (·+1)
  let X := Ty.var 0
  let F := Ty.arr X (C R' X)
  let G := Ty.arr F (C R' F)
  have rK : Graded g (.star::Δ) R' .star := hR.weak _
  have xK : Graded g (.star::Δ) X .star := .var rfl (allowedStar _)
  have fK : Graded g (.star::Δ) F .star := .arr xK (cGraded rK xK)
  have gK : Graded g (.star::Δ) G .star := .arr fK (cGraded rK fK)
  let Γ' := Γ.map (fun a=>a.ren (·+1))
  let ctx := X::kont R' F::F::kont R' G::Γ'
  have hn' : GTyped g (.star::Δ) Γ' (n.tyRen (·+1)) CN :=
    hn.tyRen (·+1) (fun _ _ h=>h)
  have hn'' : GTyped g (.star::Δ) ctx ((n.tyRen (·+1)).ren (·+4)) CN :=
    hn'.ren (·+4) (fun _ _ h=>h)
  have specN : GTyped g (.star::Δ) ctx (.spec ((n.tyRen (·+1)).ren (·+4)) (C R' X))
      (.arr (.arr (C R' X) (C R' X)) (.arr (C R' X) (C R' X))) :=
    .spec hn'' (cGraded rK xK)
  have stepT : GTyped g (.star::Δ) ctx
      (.lam (C R' X) (.lam (kont R' X)
        (.app (.var 1) (.lam X (.app (.app (.var 5) (.var 0)) (.var 1))))))
      (.arr (C R' X) (C R' X)) :=
    .lam (cGraded rK xK) (.lam (.arr xK rK)
      (.app (.var rfl (cGraded rK xK)) (.lam xK
        (.app (.app (.var rfl fK) (.var rfl xK)) (.var rfl (.arr xK rK))))))
  have baseT : GTyped g (.star::Δ) ctx (.lam (kont R' X) (.app (.var 0) (.var 1))) (C R' X) :=
    .lam (.arr xK rK) (.app (.var rfl (.arr xK rK)) (.var rfl xK))
  have iterT := GTyped.app (GTyped.app specN stepT) baseT
  exact .gen (allowedStar _) (.lam (.arr gK rK) (.app (.var rfl (.arr gK rK)) (.lam fK
    (.lam (.arr fK rK) (.app (.var rfl (.arr fK rK)) (.lam xK iterT))))))

theorem askCompG {g : Nat} {Δ : List Kind} {Γ : List Ty} {R A : Ty} {f one plus sum : Term}
    (hR : Graded g Δ R .star) (hA : Graded g Δ A .star)
    (hf : GTyped g Δ Γ f (C R (.arr (V R CN) (C R A))))
    (hone : GTyped g Δ Γ one R)
    (hplus : GTyped g Δ Γ plus (.arr R (.arr R R)))
    (hsum : GTyped g Δ Γ sum (.arr (.arr CN R) R)) :
    GTyped g Δ Γ (askComp R A f one plus sum) (C R A) := by
  have nK := cnGraded g Δ
  have vK := vGraded nK hR
  exact .lam (.arr hA hR) (.app (hf.ren (·+1) (fun _ _ h=>h))
    (.lam (.arr vK (cGraded hR hA))
      (.app (.app (hplus.ren (·+2) (fun _ _ h=>h))
        (.app (hsum.ren (·+2) (fun _ _ h=>h))
          (.lam nK (.app (.app (.var rfl (.arr vK (cGraded hR hA)))
            (numeralValueG hR (.var rfl nK))) (.var rfl (.arr hA hR))))))
        (hone.ren (·+2) (fun _ _ h=>h)))))

/-- The already published CPS compiler retains the original finite
grade of its source. In particular the conversion witness preserves
both graded endpoints. -/
theorem compilesG {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty} {t : Term} {A R : Ty}
    {one plus sum : Term} (h : GTyped g Δ Γ t A) (hc : ContextOK g Δ)
    (hR : Graded g Δ R .star) (hΓ : ContextTranslates R Γ Γ')
    (ho : GTyped g Δ Γ' one R) (hp : GTyped g Δ Γ' plus (.arr R (.arr R R)))
    (hs : GTyped g Δ Γ' sum (.arr (.arr CN R) R))
    (po : Pure one) (pp : Pure plus) (ps : Pure sum) :
    ∃ p, Compiles R one plus sum A t p ∧ GTyped g Δ Γ' p (C R (V R A)) ∧ Pure p := by
  induction h generalizing R Γ' one plus sum with
  | var h ha=>exact ⟨_,.var _ _,returnG hR (vGraded ha hR) (.var (hΓ _ _ h) (vGraded ha hR)),returnPure (.var _)⟩
  | lam ha hb ih =>
    have hk:=hb.result hc
    obtain ⟨p,cp,tp,qp⟩ := ih hc hR (hΓ.cons _)
      (ho.ren (·+1) (fun _ _ h=>h)) (hp.ren (·+1) (fun _ _ h=>h)) (hs.ren (·+1) (fun _ _ h=>h))
      (pureRen po _) (pureRen pp _) (pureRen ps _)
    exact ⟨_,.lam cp,returnG hR (vGraded (.arr ha hk) hR) (.lam (vGraded ha hR) tp),returnPure (.lam qp)⟩
  | app hf ha iff ia =>
    have ka:=ha.result hc
    have kf:=hf.result hc
    cases kf with
    | arr _ kb =>
      obtain ⟨f,cf,tf,pf⟩ := iff hc hR hΓ ho hp hs po pp ps
      obtain ⟨a,ca,ta,pa⟩ := ia hc hR hΓ ho hp hs po pp ps
      exact ⟨_,.app cf ca,applyCompG hR (vGraded ka hR) (vGraded kb hR) tf ta,applyCompPure pf pa⟩
  | @gen Δ Γ k b t hk hb ih =>
    have hR' := hR.weak k
    have hbK := hb.result (hc.cons hk)
    have ho' := ho.tyRen (·+1) (Γk:=k::Δ) (fun _ _ h=>h)
    have hp' := hp.tyRen (·+1) (Γk:=k::Δ) (fun _ _ h=>h)
    have hs' := hs.tyRen (·+1) (Γk:=k::Δ) (fun _ _ h=>h)
    obtain ⟨p,cp,tp,qp⟩ := ih (hc.cons hk) hR' hΓ.weak ho' hp' hs'
      (pureTyRen po _) (pureTyRen pp _) (pureTyRen ps _)
    exact ⟨_,.gen cp,returnG hR (vGraded (.all hk hbK) hR) (.gen hk tp),returnPure (.gen qp)⟩
  | spec hf ha ih =>
    have kf:=hf.result hc
    cases kf with
    | all hk hb =>
      obtain ⟨p,cp,tp,qp⟩ := ih hc hR hΓ ho hp hs po pp ps
      exact ⟨_,.spec cp,typeApplyCompG hc hk hR hb ha tp,typeApplyCompPure qp⟩
  | ask hf ih =>
    have kf:=hf.result hc
    cases kf with
    | arr _ ha =>
      obtain ⟨p,cp,tp,qp⟩ := ih hc hR hΓ ho hp hs po pp ps
      exact ⟨_,.ask cp,askCompG hR (vGraded ha hR) tp ho hp hs,askCompPure qp po pp ps⟩
  | conv hm he ih =>
    obtain ⟨p,cp,tp,qp⟩ := ih hc hR hΓ ho hp hs po pp ps
    exact ⟨p,.conv cp (Conversion.rawEq he),.conv tp (cConversion (vConversion he hR) hR),qp⟩

theorem closedCompilesG {g : Nat} {t : Term} (h : GTyped g [] [] t CN) :
    ∃ p,Compiles answerType (.var 1) (.var 2) (.var 5) CN t p ∧
      GTyped g [.star] orderCtx (finish p) answerType ∧ Pure (finish p) := by
  have h' : GTyped g [.star] [] t CN := by
    have q:=h.tyRen id (Γk:=[.star]) (fun _ _ h=>by simp at h)
    simpa [tyRenId,Ty.ren_id] using q
  have hR : Graded g [.star] answerType .star := .var rfl (allowedStar _)
  have hctx : ContextOK g [.star] := (fun _ _ h=>by
    rename_i i k
    cases i with
    | zero=>simp at h;subst k;exact allowedStar _
    | succ i=>simp at h)
  obtain ⟨p,cp,tp,qp⟩ := compilesG h' hctx hR (Γ':=orderCtx) (fun _ _ h=>by simp at h)
    (GTyped.var (i:=1) rfl hR) (GTyped.var (i:=2) rfl (.arr hR (.arr hR hR)))
    (GTyped.var (i:=5) rfl (.arr (.arr (cnGraded _ _) hR) hR))
    (.var _) (.var _) (.var _)
  exact ⟨p,cp,.app tp (.lam (vGraded (cnGraded _ _) hR) (.var rfl hR)),.app qp (.lam (.var _))⟩

#print axioms closedCompilesG
#print axioms compilesG
end NativeLongAsk.OrderCPS