import FiniteOrderCollapsingArithmetic.ClockNativeLegalityParity

namespace FiniteTrace.ClockNative.Parity
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding Raw FiniteTrace.PRCourse
open StagedBH

theorem pack_unpack_nat (n : Nat) : packN (Aperture.KB.unpack n) = n := by
  rw [pack_nat,Aperture.KB.pack_unpack]

theorem pair_inverse_nat (n : Nat) : pairN (F n) (G n) = n := by
  exact Aperture.PRA.Specialize.decode n

section Generic
variable {M : Type} [Ops M] [Model M]

theorem legalStep_zero (tab : M) : at2 legalStep Z tab=Z := by
  unfold at2 legalStep
  simp only [pra_eval,push,Fin.cases_zero,condZ]

theorem legalStep_badTag (a b tab : M) (ha : a≠Z) (hb : a≠O) :
    at2 legalStep (consN a b) tab=Z := by
  unfold at2 legalStep consN Raw.tag f1
  simp only [Exec.eqvE,pra_eval,push,Fin.cases_zero,predS,fstPair,condS,lit]
  rw [condNZ ha,Exec.eqvMiss _ _ (show a≠S Z from hb)]

theorem legalStep_collapse (l s tab : M) :
    at2 legalStep (collapseM l s) tab =
      cond l Z
        (cond (badSupportM s (pairN (collapseM l s) tab))
          (cond (F (P l))
            (cond (badWordM (G (G (P l))) (Rows.width s))
              (cond (missingM (G (G (P l))) (Rows.width s))
                (cond (at1 Aperture.Graded.Wide.literalValid (at1 decodeSeat (collapseM l s))) Z O) Z) Z)
            (eqv (F (P l)) O (cond s O Z) Z)) Z) := by
  unfold at2 legalStep Raw.tag payload f1 f2 labelPR supportPR
  simp only [badSupport_eval,badWord_eval,missing_eval,width_eval,Exec.eqvE,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,predS,
    fstPair,sndPair,O,lit,condS,Exec.eqvHit]

end Generic

theorem legal_nonzero (n : Nat) (h : at1 legalCode n=1) : n≠0 := by
  intro e
  subst n
  rw [legal_at,courseEqM] at h
  have hz := legalStep_zero (tableM legalStep (Z:Nat))
  exact Nat.noConfusion (hz.symm.trans h)

theorem root_badTag (a b : Nat) (ha : a≠0) (hb : a≠1) :
    at1 legalCode (consN a b)=0 := by
  rw [legal_at,courseEqM]
  exact legalStep_badTag _ _ _ ha hb

theorem collapse_badLabel (s : Nat) :
    at1 legalCode (collapseM (Z:Nat) s)=0 := by
  rw [legal_at,courseEqM,legalStep_collapse,condZ]
  rfl

theorem legal_collapse_shape (l s : Nat)
    (h : at1 legalCode (collapseM l s)=1) :
    l≠0 ∧
    badSupportM s (pairN (collapseM l s) (tableM legalStep (collapseM l s)))=0 ∧
    (F (P l)=0 ∨ F (P l)=1) := by
  have hn : l≠0 := by
    intro e
    subst l
    exact Nat.noConfusion ((collapse_badLabel s).symm.trans h)
  refine ⟨hn,?_⟩
  rw [legal_at,courseEqM,legalStep_collapse,condNZ hn] at h
  by_cases hs : badSupportM s (pairN (collapseM l s) (tableM legalStep (collapseM l s)))=0
  · rw [show badSupportM s (pairN (collapseM l s) (tableM legalStep (collapseM l s)))=Z from hs,condZ] at h
    refine ⟨hs,?_⟩
    by_cases ht : F (P l)=0
    · exact Or.inl ht
    · rw [condNZ ht] at h
      by_cases hu : F (P l)=1
      · exact Or.inr hu
      · rw [Exec.eqvMiss _ _ (show F (P l)≠(O:Nat) from hu)] at h
        exact False.elim (Nat.noConfusion h)
  · rw [condNZ hs] at h
    exact False.elim (Nat.noConfusion h)

theorem raw_child_legal (l s i : Nat)
    (h : at1 legalCode (collapseM l s)=1) (hi : i<Rows.width s) :
    at1 legalCode (Rows.slot i s)=1 := by
  have hs := (legal_collapse_shape l s h).2.1
  unfold badSupportM at hs
  have e := (scan_zero_iff _ _ _).mp hs i hi
  rw [badSupportEntry_eval,lookup_correct_for _ _ _ (support_child_lt l s i ((lt_nat i _).mpr hi)),←legal_at,eqv_nat] at e
  by_cases hgood : at1 legalCode (Rows.slot i s)=1
  · exact hgood
  · have hbad : at1 legalCode (Rows.slot i s) ≠ (O:Nat) := hgood
    rw [ite_eq_right hbad] at e
    exact False.elim (Nat.noConfusion e)

theorem rawLabel_image (l : Nat) (hn : l≠0) (ht : F (P l)=0 ∨ F (P l)=1) :
    ∃ t : Trace, rawLabel t=l := by
  have hsplit : l=consN (F (P l)) (G (P l)) := by
    rw [consN,pair_inverse_nat]
    exact (pos hn).symm
  rcases ht with hz|ho
  · let p := G (P l)
    let g := F (F p)
    let d := G (F p)
    let w := (Aperture.KB.unpack (G p)).map Aperture.KB.unpack
    refine ⟨.history g d w,?_⟩
    simp only [rawLabel,g,d,w,List.map_map,Function.comp_def,pack_unpack_nat,pair_inverse_nat]
    rw [List.map_id',pack_unpack_nat,pair_inverse_nat]
    exact (show l=consN Z p from by rw [hsplit,hz]; rfl).symm
  · let p := G (P l)
    refine ⟨.endpoint (F p) (G p),?_⟩
    change S (pairN O (pairN (F p) (G p))) = l
    rw [pair_inverse_nat]
    exact (show l=consN O p from by rw [hsplit,ho]; rfl).symm

theorem raw_legal_image (n : Nat) (h : at1 legalCode n=1) :
    ∃ a : Term Trace, zeroStage a ∧ encode a=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Specialize.split n with hz|⟨k,p,hn⟩
    · exact False.elim ((legal_nonzero n h) hz)
    · subst n
      by_cases hk : k=0
      · subst k
        exact ⟨.omega 0 p,by simp [zeroStage],by rw [encode]; rfl⟩
      · by_cases hk' : k=1
        · subst k
          let l := F p
          let s := G p
          have hp : consN 1 p = collapseM l s := by
            change S (pairN O p) = S (pairN O (pairN (F p) (G p)))
            rw [pair_inverse_nat]
          rw [hp] at h ⊢
          obtain ⟨hl,_,ht⟩ := legal_collapse_shape l s h
          obtain ⟨t,ht'⟩ := rawLabel_image l hl ht
          let ns := Aperture.KB.unpack s
          have hs : packN ns=s := pack_unpack_nat s
          have child (x : Nat) (hx : x∈ns) : ∃ a : Term Trace, zeroStage a ∧ encode a=x := by
            obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
            have hi' : i<Rows.width s := by rw [←hs,pack_width]; exact hi
            have hx' : Rows.slot i s=ns[i] := by rw [←hs,pack_slot _ _ hi]
            have hc := raw_child_legal l s i h hi'
            have hsm := support_child_lt l s i ((lt_nat i _).mpr hi')
            rw [hx'] at hc hsm
            apply ih _ ((lt_nat _ _).mp (hp ▸ hsm)) hc
          have liftList : ∀ ys : List Nat, (∀ y∈ys, ∃ a : Term Trace,zeroStage a ∧ encode a=y) →
              ∃ xs : List (Term Trace), (∀ x∈xs,zeroStage x) ∧ xs.map encode=ys := by
            intro ys
            induction ys with
            | nil => intro _; exact ⟨[],by simp⟩
            | cons y ys ih' =>
              intro ey
              obtain ⟨x,hx,he⟩ := ey y (by simp)
              obtain ⟨xs,hs',hs''⟩ := ih' (fun z hz => ey z (List.mem_cons_of_mem y hz))
              refine ⟨x::xs,?_⟩
              constructor
              · intro z hz
                rcases List.mem_cons.mp hz with rfl|hz
                · exact hx
                · exact hs' z hz
              · simp [he,hs'']
          obtain ⟨xs,hxs,hmap⟩ := liftList ns child
          refine ⟨.psi 0 t xs,by rw [zeroStage]; exact ⟨rfl,hxs⟩,?_⟩
          rw [encode,ht',hmap,hs]
        · exact False.elim (Nat.noConfusion ((root_badTag k p hk hk').symm.trans h))


theorem rawLegal_iff (n : Nat) :
    at1 legalCode n=1 ↔ ∃ g, ∃ a : Term Trace, a.stage=0 ∧ legal spec g a=true ∧ encode a=n := by
  constructor
  · intro h
    obtain ⟨a,az,he⟩ := raw_legal_image n h
    have ha : at1 legalCode (encode a)=1 := he.symm ▸ h
    obtain ⟨g,hg⟩ := (legal_full_parity a az).mp ha
    exact ⟨g,a,zeroStage_root a az,hg,he⟩
  · rintro ⟨g,a,hs,hg,rfl⟩
    exact legal_forward g a hg hs

theorem strict_raw_parity (x y : Nat) (hx : at1 legalCode x=1) (hy : at1 legalCode y=1) :
    at2 strictCode x y = if at2 compareCode x y=1 then 1 else 0 := by
  unfold at2 strictCode
  simp only [Exec.eqvE,oneE,twoE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ]
  rw [show at1 legalCode x=O from hx,show at1 legalCode y=O from hy]
  simp only [pra_eval,lit,O,Exec.eqvHit,eqv_nat]
  rfl

theorem rawOrder_iff (x y : Nat)
    (hx : at1 legalCode x=1) (hy : at1 legalCode y=1) :
    ∃ g, ∃ a b : Term Trace, legal spec g a=true ∧ legal spec g b=true ∧
      a.stage=0 ∧ b.stage=0 ∧ encode a=x ∧ encode b=y ∧
      at2 compareCode x y=ordCode (compare spec a b) ∧
      (at2 strictCode x y=1 ↔ compare spec a b=.lt) := by
  obtain ⟨g,a,az,ha,he⟩ := (rawLegal_iff x).mp hx
  obtain ⟨h,b,bz,hb,hf⟩ := (rawLegal_iff y).mp hy
  have ha' := legal_parity (max g h) a (legal_zeroStage g a ha az) (bounded_mono _ _ _ (Nat.le_max_left _ _) (legal_bound g a ha))
  have hb' := legal_parity (max g h) b (legal_zeroStage h b hb bz) (bounded_mono _ _ _ (Nat.le_max_right _ _) (legal_bound h b hb))
  have hax : legal spec (max g h) a=true := ha'.mp (he.symm ▸ hx)
  have hby : legal spec (max g h) b=true := hb'.mp (hf.symm ▸ hy)
  have hc := compare_parity a b (legal_zeroStage g a ha az) (legal_zeroStage h b hb bz)
  rw [he,hf] at hc
  refine ⟨max g h,a,b,hax,hby,az,bz,he,hf,hc,?_⟩
  rw [strict_raw_parity x y hx hy,hc]
  cases compare spec a b <;> decide

#print axioms raw_legal_image
#print axioms rawLegal_iff
#print axioms rawOrder_iff
end FiniteTrace.ClockNative.Parity
