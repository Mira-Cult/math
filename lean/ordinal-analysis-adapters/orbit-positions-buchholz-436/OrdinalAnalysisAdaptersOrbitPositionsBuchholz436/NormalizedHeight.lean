import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.NormalizedIndex
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal
noncomputable section
variable {I : Index}
def swapTagEquiv : TagCarrier (swapIndex I) ≃ TagCarrier I where
  toFun a:=⟨swapCode a.val,a.property⟩
  invFun a:=⟨swapCode a.val,by change I.valid (swapCode (swapCode a.val))=true; rw [swap_code_involutive]; exact a.property⟩
  left_inv a:=Subtype.ext (swap_code_involutive a.val)
  right_inv a:=Subtype.ext (swap_code_involutive a.val)

theorem swapTagRel (a b : TagCarrier (swapIndex I)) :
    tagLT a b ↔ tagLT (swapTagEquiv a) (swapTagEquiv b) := Iff.rfl

theorem swapWO [IsWellOrder (TagCarrier I) (@tagLT I)] (e : Encoding I) :
    IsWellOrder (TagCarrier (swapIndex I)) tagLT :=
  tagOrder (swapEncoding e)
    (Subrelation.wf (fun h=>(swapTagRel _ _).mp h) (InvImage.wf swapTagEquiv (IsWellOrder.wf (r:=@tagLT I))))

def swapProper (G : GreatestTag I) :
    {a : TagCarrier (swapIndex I) // tagLT a ⟨(swapIndex I).top,(swapGreatest G).valid⟩} ≃
    {a : TagCarrier I // tagLT a ⟨I.top,G.valid⟩} where
  toFun a := ⟨swapTagEquiv a.val,by
    have h:=a.property
    change I.before (swapCode a.val.val) (swapCode (swapCode I.top))=true at h
    rw [swap_code_involutive] at h
    exact h⟩
  invFun a := ⟨swapTagEquiv.symm a.val,by
    change I.before (swapCode (swapCode a.val.val)) (swapCode (swapCode I.top))=true
    rw [swap_code_involutive,swap_code_involutive]
    exact a.property⟩
  left_inv a := Subtype.ext (swapTagEquiv.symm_apply_apply a.val)
  right_inv a := Subtype.ext (swapTagEquiv.apply_symm_apply a.val)

theorem swapHeightExact [IsWellOrder (TagCarrier I) (@tagLT I)] (e : Encoding I) (G : GreatestTag I) :
    @tagHeight (swapIndex I) (swapWO e) (swapGreatest G)=tagHeight G := by
  let : IsWellOrder (TagCarrier (swapIndex I)) tagLT := swapWO e
  change Ordinal.type (Subrel (@tagLT (swapIndex I)) (fun a=>tagLT a ⟨(swapIndex I).top,(swapGreatest G).valid⟩))=
    Ordinal.type (Subrel (@tagLT I) (fun a=>tagLT a ⟨I.top,G.valid⟩))
  apply (RelIso.ordinalType_congr _)
  exact { toEquiv := swapProper G, map_rel_iff' := Iff.rfl }

#print axioms swapHeightExact
end
end NativeLongAsk.OrderSemantic.OrbitPosition
