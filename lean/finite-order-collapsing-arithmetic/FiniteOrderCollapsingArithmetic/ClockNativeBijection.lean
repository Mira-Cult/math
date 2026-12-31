import FiniteOrderCollapsingArithmetic.ClockNativeRawImage

namespace FiniteTrace.ClockNative.Parity
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding Raw FiniteTrace.PRCourse
open StagedBH

theorem pair_injective (a b c d : Nat) (h : pairN a b = pairN c d) : a=c ∧ b=d := by
  exact ⟨by rw [←fstPair a b,h,fstPair],by rw [←sndPair a b,h,sndPair]⟩

theorem pack_injective (u v : List Nat) (h : packN u = packN v) : u=v := by
  rw [pack_nat,pack_nat] at h
  exact (Aperture.KB.unpack_pack u).symm.trans ((congrArg Aperture.KB.unpack h).trans (Aperture.KB.unpack_pack v))

theorem rawLabel_injective (t u : Trace) (h : rawLabel t=rawLabel u) : t=u := by
  cases t with
  | history g d w =>
    cases u with
    | history k e v =>
      rw [rawLabel,rawLabel] at h
      obtain ⟨_,hp⟩ := pair_injective _ _ _ _ (Nat.succ.inj h)
      obtain ⟨hgd,hw⟩ := pair_injective _ _ _ _ hp
      obtain ⟨rfl,rfl⟩ := pair_injective _ _ _ _ hgd
      have hh := pack_injective _ _ hw
      have e : w=v := by
        apply List.ext_getElem
        · have hlen := congrArg List.length hh
          simpa using hlen
        · intro i hi hj
          have eq := List.getElem_of_eq hh (i:=i) (by simpa using hi)
          simp only [List.getElem_map] at eq
          exact pack_injective _ _ eq
      subst v
      rfl
    | endpoint k e =>
      rw [rawLabel,rawLabel] at h
      have e := (pair_injective _ _ _ _ (Nat.succ.inj h)).1
      exact False.elim (Nat.noConfusion e)
  | endpoint g d =>
    cases u with
    | history k e w =>
      rw [rawLabel,rawLabel] at h
      have e := (pair_injective _ _ _ _ (Nat.succ.inj h)).1
      exact False.elim (Nat.noConfusion e)
    | endpoint k e =>
      rw [rawLabel,rawLabel] at h
      obtain ⟨_,hp⟩ := pair_injective _ _ _ _ (Nat.succ.inj h)
      obtain ⟨rfl,rfl⟩ := pair_injective _ _ _ _ hp
      rfl

theorem encode_injective (a b : Term Trace) (az : zeroStage a) (bz : zeroStage b)
    (h : encode a=encode b) : a=b := by
  induction hs : a.size+b.size using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    cases a with
    | omega s i =>
      have hz : s=0 := by simpa [zeroStage] using az
      subst s
      cases b with
      | omega s j =>
        have hz : s=0 := by simpa [zeroStage] using bz
        subst s
        rw [encode,encode] at h
        have e := (pair_injective _ _ _ _ (Nat.succ.inj h)).2
        subst j
        rfl
      | psi s t xs =>
        rw [encode,encode] at h
        exact False.elim (Nat.noConfusion (pair_injective _ _ _ _ (Nat.succ.inj h)).1)
    | psi s t xs =>
      obtain ⟨rfl,hx⟩ : s=0 ∧ ∀ x∈xs,zeroStage x := by simpa [zeroStage] using az
      cases b with
      | omega s i =>
        rw [encode,encode] at h
        exact False.elim (Nat.noConfusion (pair_injective _ _ _ _ (Nat.succ.inj h)).1)
      | psi s u ys =>
        obtain ⟨rfl,hy⟩ : s=0 ∧ ∀ y∈ys,zeroStage y := by simpa [zeroStage] using bz
        rw [encode,encode] at h
        obtain ⟨_,hp⟩ := pair_injective _ _ _ _ (Nat.succ.inj h)
        obtain ⟨ht,hw⟩ := pair_injective _ _ _ _ hp
        have ht' := rawLabel_injective t u ht
        subst u
        have hh := pack_injective _ _ hw
        have eq : xs=ys := by
          apply List.ext_getElem
          · have hlen := congrArg List.length hh
            simpa using hlen
          · intro i hi hj
            have e := List.getElem_of_eq hh (i:=i) (by simpa using hi)
            simp only [List.getElem_map] at e
            have h₁ : xs[i].size < (Term.psi 0 t xs).size :=
              Term.supportSmaller _ _ (List.getElem_mem hi)
            have h₂ : ys[i].size < (Term.psi 0 t ys).size :=
              Term.supportSmaller _ _ (List.getElem_mem hj)
            exact ih _ (by omega) _ _ (hx _ (List.getElem_mem hi)) (hy _ (List.getElem_mem hj)) e rfl
        subst ys
        rfl

#print axioms encode_injective
end FiniteTrace.ClockNative.Parity
