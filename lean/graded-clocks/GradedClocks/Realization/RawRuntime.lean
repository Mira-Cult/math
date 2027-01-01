import GradedClocks.Realization.ModeRuntime

namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
set_option autoImplicit false

def rawModeRuntime {g d : Nat} (b : Body g d) : ModeRuntime (Body g d) g d where
  root := fun _=>b
  select := fun p l _=>Raw.select p l
  fitsMode := fun p m _=>p.p=m.raw
  varSel := by
    rintro ⟨n,p,sz,w⟩ i l h hi
    change p=Prog.var i at h
    subst p
    simp [Raw.select,Nat.min_eq_left (by omega : i≤l-1)]
  lamSel := by
    rintro ⟨n,p,sz,w⟩ a l h
    change p=Prog.bind a.raw at h
    subst p
    exact ⟨_,rfl,rfl⟩
  genSel := by
    rintro ⟨n,p,sz,w⟩ a l h
    change p=Prog.bind a.raw at h
    subst p
    exact ⟨_,rfl,rfl⟩
  feedSel := by
    rintro ⟨n,p,sz,w⟩ a b l h
    change p=Prog.feed a.raw b.raw at h
    subst p
    exact ⟨_,_,rfl,rfl,rfl⟩
  sealSel := by
    rintro ⟨n,p,sz,hwidth⟩ a w l h
    change p=Prog.seal a.raw w at h
    subst p
    exact ⟨_,(Nat.max_le.mp hwidth).2,rfl,rfl⟩
  replaySel := by
    rintro ⟨n,p,sz,w⟩ a l h
    change p=Prog.replay a.raw at h
    subst p
    exact ⟨_,rfl,rfl⟩

theorem rawRuntimeRules {g d : Nat} (b : Body g d) :
    (rawModeRuntime b).toRuntime.rules=Raw.rules b := rfl

#print axioms rawModeRuntime
end Aperture.Graded.ParametricRealize
