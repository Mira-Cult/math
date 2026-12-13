import Z2ArchiveShape
import NearTMLibLink

namespace Z2ExactPackedGrowth
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2CanonicalCut Z2PhysicalSelection
open NearWarmLink NearPackedCut NearPackedReassembly NearTrailingXR NearXRCommitted Z2LexicalBM4Shadow

def Graph (H : Nat) (A : Matrix) (q : Config) : Prop :=
  ∃ (t : Int → Nat) (a : Nat → Int),
    q=C 19 (a A.length) t ∧ Canonical t a A.length ∧
    Z2ArchiveShape.Fixed H A ∧ Encodes A (body t a)

theorem validRooted {H : Nat} {A : Matrix} (f : Z2ArchiveShape.Fixed H A) :
    ∃ v : YesMetaZFC.BMS.ValidArray, v.raw=A := by
  have rect : YesMetaZFC.BMS.rectangular A=true :=
    YesMetaZFC.BMS.rectangular_iff_exists_uniformHeight.mpr ⟨H,f.2⟩
  have trim : YesMetaZFC.BMS.trimZeroRows A=A := by
    rw [← LegacySeed.Raw.trimEq]
    apply NearParent.trim_of_ones A H f.1.2
    obtain ⟨tail,e⟩ := f.1.1
    rw [e]
    simp
  exact ⟨⟨⟨A,rect⟩,trim⟩,rfl⟩

theorem takeFixed {H : Nat} {A : Matrix} (f : Z2ArchiveShape.Fixed H A)
    {k : Nat} (lo : 2 ≤ k) : Z2ArchiveShape.Fixed H (A.take k) :=
  ⟨takeRooted f.1 lo,fun x hx => f.2 x (List.mem_of_mem_take hx)⟩

theorem fixedExpand {H : Nat} {A : Matrix} (h : 2 < A.length)
    (f : Z2ArchiveShape.Fixed H A) : Z2ArchiveShape.Fixed H (expand A 1) := by
  obtain ⟨v,hraw⟩ := validRooted f
  have all := YesMetaZFC.BMS.ValidArray.uniformHeight_expand (index:=1)
    (height:=H) (array:=v) (by rw [hraw]; exact f.2)
  have roots := NearFenceResidual.keepRoots h f.1.1
  have e : (v.expand 1).raw=expand A 1 := by
    rw [YesMetaZFC.BMS.ValidArray.raw_expand,hraw,← LegacySeed.Raw.expandEq]
  rw [e] at all
  have ones : List.replicate H 1∈expand A 1 := by
    obtain ⟨tail,eq⟩ := roots
    rw [eq]; simp
  have same := all _ ones
  simp at same
  have u : ∀ col∈expand A 1, col.length=H := by
    intro col mem
    exact (all col mem).trans same.symm
  exact ⟨⟨roots,fun col mem => Nat.le_of_eq (u col mem)⟩,u⟩

theorem contextAt {v : YesMetaZFC.BMS.ValidArray} {i : Nat}
    (len : v.raw.length=i+1) (live : topAt v.raw i≠none) :
    ∃ ctx : YesMetaZFC.BMS.ExpansionContext v, ctx.lastIndex=i := by
  cases e : YesMetaZFC.BMS.maximalParentRow v.raw with
  | none =>
    have root : i < v.raw.length := by omega
    have col := List.getElem?_eq_getElem root
    simp only [YesMetaZFC.BMS.maximalParentRow,len,col,Option.map_some,Option.getD_some] at e
    exfalso
    apply live
    simp [topAt,col,LegacySeed.Raw.search,LegacySeed.Raw.parentEq,e]
  | some row =>
    obtain ⟨ctx⟩ := YesMetaZFC.BMS.exists_expansionContext_of_maximalParentRow_eq_some
      (array:=v) e
    exact ⟨ctx,by have := ctx.array_length; omega⟩

/-- The one pending exact physical adapter. Its inputs already include the
    verified donor schedule and live final lane returned by the kernel.
    It binds the committed physical bytes to exact word shapes and partitions
    the committed tape into actual canonical columns. -/
def WordPlanProduction : Prop :=
  ∀ {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (_g : NonWarmCut t a w i d)
    {v : YesMetaZFC.BMS.ValidArray} (ctx : YesMetaZFC.BMS.ExpansionContext v)
    (_len : ctx.lastIndex=i) (_rep : Encodes v.raw (body t a)),
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    ∃ (E' : Int) (out : Int → Nat) (steps : Nat) (aa : Nat → Int) (pre : List Nat),
      0 < steps ∧
      Leg raw (C 23 (p+1) (Z2Prelude93DonorAdmission.donorTape t a i d))
        steps (C 19 E' out) [] ∧
      aa (expand v.raw 1).length=E' ∧ Canonical out aa (expand v.raw 1).length ∧
      WordPlan ctx (body t a) (body out aa) pre

theorem grow (P : WordPlanProduction) {H k : Nat} {A B : Matrix} {q : Config}
    (pos : 0 < H) (G : Graph H A q) (pops : DropRun A k B)
    (above : 2 < B.length) (pivot : topAt B (B.length-1)≠none) :
    ∃ n q', 0 < n ∧ Leg raw q n q' [] ∧ Graph H (expand B 1) q' := by
  obtain ⟨t,a,rfl,canon,root,rep⟩ := G
  obtain ⟨i,d,site,l,u,r,tail⟩ := physicalLastLive canon root.1 pos rep
  obtain ⟨_,cutEq⟩ := matchCut root.1 site pops (Or.inr pivot)
  have takeLen : (A.take (i+1)).length=i+1 := (packedCut root.1 site).2.1
  have e : B.length=i+1 := by rwa [cutEq]
  have high : 2 ≤ i := by omega
  let g : NonWarmCut t a A.length i d := ⟨canon,high,site.existsCol,l,u,r,tail⟩
  have fixed : Z2ArchiveShape.Fixed H B := by rw [cutEq]; exact takeFixed root (by omega)
  have repB : Encodes B (body t a) := by rw [cutEq]; exact takeEncoding rep _
  obtain ⟨v,ve⟩ := validRooted fixed
  have live : topAt v.raw i≠none := by rw [ve,← show B.length-1=i by omega]; exact pivot
  obtain ⟨ctx,len⟩ := contextAt (v:=v) (by rw [ve,e]) live
  have code : Encodes v.raw (body t a) := by rw [ve]; exact repB
  obtain ⟨E',out,steps,aa,pre,charged,donor,head,canonical,plan⟩ := P g ctx len code
  have run := Z2Prelude93DonorAdmission.composeDonor g donor
  have enc := committedEncoding ctx code plan
  rw [ve] at head canonical enc
  refine ⟨_,_,by omega,run,?_,?_,?_,?_,?_,?_⟩
  · exact out
  · exact aa
  · rw [head]
  · exact canonical
  · exact fixedExpand above fixed
  · exact enc

#print axioms grow
end Z2ExactPackedGrowth
