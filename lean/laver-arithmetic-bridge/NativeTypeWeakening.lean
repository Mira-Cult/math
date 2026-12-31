import NativeTypedBuilders

namespace NativeQuery.NativeTypeWeakening
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Ty CN upRen levelKind TyStep)
open NativeLongAsk.Ty
open NativeQuery.AddressedTypeTranslation NativeQuery.NativeTypedBuilders

def KindRen (ctx dst : Nat → Nat) (r : Nat → Nat) := ∀ i, dst (r i) = ctx i

theorem liftKindRen {ctx dst : Nat → Nat} {r : Nat → Nat}
    (h : KindRen ctx dst r) (j : Nat) :
    KindRen (setExtend j ctx) (setExtend j dst) (upRen r) := by
  intro i; cases i with
  | zero => rfl
  | succ i => exact h i

theorem kindRename {g : Nat} {ctx : Nat → Nat} {a : Ty} {j : Nat}
    (h : RawLongTy g ctx a j) (dst r) (hr : KindRen ctx dst r) :
    RawLongTy g dst (a.ren r) j := by
  induction h generalizing dst r with
  | var e hk => exact .var ((hr _).trans e) hk
  | arr a b ia ib => exact .arr (ia _ _ hr) (ib _ _ hr)
  | all hk b ih => exact .all hk (ih _ _ (liftKindRen hr _))
  | lam hk b ih => exact .lam hk (ih _ _ (liftKindRen hr _))
  | app hk f a ihf iha => exact .app hk (ihf _ _ hr) (iha _ _ hr)

theorem stepRename {a b : Ty} (h : TyStep a b) (r : Nat → Nat) :
    TyStep (a.ren r) (b.ren r) := by
  induction h generalizing r with
  | beta k b a =>
    rw [ren_plug]
    exact .beta _ _ _
  | arrL e ih => exact .arrL (ih _)
  | arrR e ih => exact .arrR (ih _)
  | all e ih => exact .all (ih _)
  | lam e ih => exact .lam (ih _)
  | appL e ih => exact .appL (ih _)
  | appR e ih => exact .appR (ih _)

theorem fwdRename {a b : Ty} (h : RawTyFwd a b) (r : Nat → Nat) :
    RawTyFwd (a.ren r) (b.ren r) := by
  induction h with
  | refl => exact .refl _
  | step e h ih => exact .step (stepRename e r) ih

theorem typeRename {k : Nat} {ctx : Nat → Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd k ctx Γ t a) (dst : Nat → Nat) (r : Nat → Nat)
    (hr : KindRen ctx dst r) :
    RawTypedFwd k dst (Γ.map (fun a => a.ren r)) (t.tyRen r) (a.ren r) := by
  induction h generalizing dst r with
  | var e => exact .var (by rw [List.getElem?_map,e]; rfl)
  | lam hA ht ih => exact .lam (kindRename hA _ _ hr) (ih _ _ hr)
  | app f x ihf ihx => exact .app (ihf _ _ hr) (ihx _ _ hr)
  | gen hk ht ih =>
    rename_i ctx Γ j a t
    have e := ih (setExtend j dst) (upRen r) (liftKindRen hr j)
    have eq : (Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (upRen r)) =
        (Γ.map (fun a => a.ren r)).map (fun a => a.ren (·+1)) := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro a _
      simp only [Function.comp_apply,ren_comp]
      rfl
    rw [eq] at e
    exact .gen hk e
  | spec f x ih =>
    rw [ren_plug]
    exact .spec (ih _ _ hr) (kindRename x _ _ hr)
  | ask f ih => exact .ask (ih _ _ hr)
  | conv t e ih => exact .conv (ih _ _ hr) (fwdRename e _)

def weakenType {g : Nat} {κ : List Nat} {Γ : List Ty} {a : Ty}
    (x : Tm g κ Γ a) (j : Nat) :
    Tm g (j::κ) (Γ.map (fun a => a.ren (·+1))) (a.ren (·+1)) where
  term := x.term.tyRen (·+1)
  typed := typeRename x.typed _ _ (by intro i; rfl)

#print axioms kindRename
#print axioms typeRename
#print axioms weakenType
end NativeQuery.NativeTypeWeakening
