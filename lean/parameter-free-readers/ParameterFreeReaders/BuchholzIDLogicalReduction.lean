import ParameterFreeReaders.BuchholzIDLogicalInvert

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

theorem Formula.neg_ne (C : Formula) : C.neg≠C := by
  cases C with
  | arith s a b | row s a b => cases b <;> simp [Formula.neg]
  | _ => simp [Formula.neg]

theorem Formula.orientCutValid (C : Formula) :
    C.orientCut.complexCut ∨ C.orientCut.arithmeticLiteral := by
  cases C with
  | row i t b => cases b <;> simp [Formula.orientCut,Formula.swapCut,Formula.complexCut,Formula.arithmeticLiteral,Formula.neg]
  | _ => simp [Formula.orientCut,Formula.swapCut,Formula.complexCut,Formula.arithmeticLiteral,Formula.neg]

theorem Formula.orientCutFree (C : Formula) : C.orientCut.free=C.free := by
  unfold Formula.orientCut
  split <;> simp [Formula.free_neg]

theorem Formula.complexNotArithmetic {C : Formula} (hc : C.complexCut) :
    C.neg.isArithmetic=false := by
  cases C <;> simp_all [Formula.complexCut,Formula.neg,Formula.isArithmetic]

theorem Formula.complexRankZero {C : Formula} (hc : C.complexCut) (hr : C.rank=0) :
    ∃ i t,C=.row i t true := by
  cases C with
  | row i t pos => cases pos <;> simp_all [Formula.complexCut]
  | _ => simp_all [Formula.complexCut,Formula.rank]

theorem LogicalChild.reduce {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ Ξ : Sequent} {q x : Proof} (h : LogicalChild B truth (Γ++Ξ) q)
    (C : Formula) (hC : C.complexCut ∨ C.arithmeticLiteral) (hc : C.free=[])
    (hx : LogicalValid B truth x) (hxc : x.closed) :
    LogicalChild B truth ((x.sequent B).remove [C]++Γ.remove [C.neg]++Ξ) (.R C x q) := by
  refine ⟨⟨hC,hx,h.1⟩,?_,?_⟩
  · have hq := h.2.1
    change x.free=[] at hxc
    change q.free=[] at hq
    simp [Proof.closed,Proof.free,hc,hxc,hq]
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp)))
    · rcases List.mem_append.mp (Sequent.remove_append_sub h.2.2 p hp) with hp|hp
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hp)))
      · exact List.mem_append.mpr (Or.inr hp)

theorem LogicalChild.reduceRep {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} {q x : Proof} (h : LogicalChild B truth Γ q)
    (C : Formula) (hC : C.complexCut ∨ C.arithmeticLiteral) (hc : C.free=[])
    (hx : LogicalValid B truth x) (hxc : x.closed) :
    LogicalChild B truth ((x.sequent B).remove [C]++Γ.remove [C.neg]) (.R C x q) := by
  have h' : LogicalChild B truth (Γ++[]) q := by simpa using h
  simpa using h'.reduce C hC hc hx hxc

theorem Exposure.RchooseNone {r : OrdinaryRule} {p : Nat → Option Proof}
    (C : Formula) (hc : C.complexCut) (hco : (Exposure.ordinary r p).complete)
    (h : ((Exposure.ordinary r p).Rchoose C).bind p=none) : C.neg∉r.principal := by
  intro hm
  cases r with
  | disj A D right =>
    have he := List.mem_singleton.mp hm
    obtain ⟨q,hq⟩ := hco 0 rfl
    simp [Exposure.Rchoose,he,hq] at h
  | ex A t =>
    have he := List.mem_singleton.mp hm
    obtain ⟨q,hq⟩ := hco 0 rfl
    simp [Exposure.Rchoose,he,hq] at h
  | conj A D =>
    have he := List.mem_singleton.mp hm
    cases C <;> simp_all [Formula.neg,Formula.complexCut]
  | all A =>
    have he := List.mem_singleton.mp hm
    cases C <;> simp_all [Formula.neg,Formula.complexCut]
  | closure i t =>
    have he := List.mem_singleton.mp hm
    cases C with
    | row j u b => cases b <;> simp_all [Formula.neg,Formula.complexCut]
    | _ => simp_all [Formula.neg,Formula.complexCut]
  | cut D => cases hm

theorem Exposure.RchooseMinor (B : Bank) {r : OrdinaryRule} {p : Nat → Option Proof}
    (C : Formula) {q : Proof} (hr : r.logical B)
    (h : ((Exposure.ordinary r p).Rchoose C).bind p=some q) :
    p 0=some q ∧
      r.minor B 0=[(C.conjunct ((Exposure.ordinary r p).Rinvert C)).neg] ∧
      C.isConjunctive ∧
      (match C with | .conj .. => ((Exposure.ordinary r p).Rinvert C)<2 | _ => True) := by
  cases r with
  | disj A D right =>
    by_cases he : C.neg=.disj A D
    · have hC : C=.conj A.neg D.neg := by rw [←C.neg_neg,he]; rfl
      subst C
      have hp : p 0=some q := by
        simpa [Exposure.Rchoose,Formula.neg,Formula.neg_neg] using h
      refine ⟨hp,?_,trivial,?_⟩
      · cases right <;> simp [Exposure.Rinvert,OrdinaryRule.Rchoose,OrdinaryRule.minor,Formula.neg,
          Formula.neg_neg,Formula.conjunct]
      · cases right <;> simp [Exposure.Rinvert,OrdinaryRule.Rchoose,Formula.neg,Formula.neg_neg]
    · simp [Exposure.Rchoose,he] at h
  | ex A t =>
    by_cases he : C.neg=.ex A
    · have hC : C=.all A.neg := by rw [←C.neg_neg,he]; rfl
      subst C
      have ht : t=.num (t.eval (fun _=>0)) := by cases t <;> simp_all [OrdinaryRule.logical,NTerm.free,NTerm.eval]
      refine ⟨by simpa [Exposure.Rchoose,Formula.neg,Formula.neg_neg] using h,?_,trivial,trivial⟩
      simp only [Exposure.Rinvert,OrdinaryRule.Rchoose,Formula.neg,Formula.neg_neg,↓reduceIte,
        Option.getD_some,Formula.conjunct,OrdinaryRule.minor]
      change [A.at t]=[((A.neg).at (.num (t.eval (fun _=>0)))).neg]
      have he' : ((A.neg).at (.num (t.eval (fun _=>0)))).neg=A.at (.num (t.eval (fun _=>0))) := by
        simp [Formula.at,Formula.neg_subst,Formula.neg_neg]
      rw [he']
      exact congrArg (fun x=>[A.at x]) ht
    · simp [Exposure.Rchoose,he] at h
  | _ => cases h

theorem Exposure.good_reduce (B : Bank) (truth : Nat → List Nat → Bool) (Γ : Sequent)
    (e : Exposure) (C : Formula) (x : Proof) (hc : C.complexCut)
    (hclosed : C.free=[]) (hx : LogicalValid B truth x) (hxc : x.closed)
    (hg : e.good B truth Γ) (hco : e.complete) :
    (e.reduce C x).good B truth ((x.sequent B).remove [C]++Γ.remove [C.neg]) := by
  cases e with
  | ax Δ =>
    cases hp : (Exposure.ax Δ).principalAx C
    · simp only [reduce,hp,good]
      refine ⟨?_,?_⟩
      · rcases hg.1 with ⟨A,ha,hn,hr⟩|ht
        · have hA : A≠C.neg := by
            intro he; subst A
            rw [Formula.rank_neg] at hr
            obtain ⟨i,t,rfl⟩ := C.complexRankZero hc hr
            have hc1 : Formula.row i t false∈Δ := ha
            have hc2 : Formula.row i t true∈Δ := hn
            have he' : (Exposure.ax Δ).principalAx (.row i t true)=true := by
              change (Δ.contains (.row i t false) && Δ.contains (.row i t true))=true
              simp [hc1,hc2]
            rw [he'] at hp
            cases hp
          have hN : A.neg≠C.neg := by
            intro he
            have hA' : A=C := by rw [←A.neg_neg,he,Formula.neg_neg]
            subst A
            obtain ⟨i,t,rfl⟩ := C.complexRankZero hc hr
            have hc1 : Formula.row i t false∈Δ := hn
            have hc2 : Formula.row i t true∈Δ := ha
            have he' : (Exposure.ax Δ).principalAx (.row i t true)=true := by
              change (Δ.contains (.row i t false) && Δ.contains (.row i t true))=true
              simp [hc1,hc2]
            rw [he'] at hp
            cases hp
          exact Or.inl ⟨A,Sequent.mem_remove.mpr ⟨ha,by simpa using hA⟩,
            Sequent.mem_remove.mpr ⟨hn,by simpa using hN⟩,hr⟩
        · apply Or.inr
          intro env
          obtain ⟨s,args,b,hm,ht⟩ := ht env
          have hne : Formula.arith s args b≠C.neg := by
            intro he; have h := C.complexNotArithmetic hc; rw [←he] at h; cases h
          exact ⟨s,args,b,Sequent.mem_remove.mpr ⟨hm,by simpa using hne⟩,ht⟩
      · exact Sequent.sub_trans (Sequent.remove_sub_remove hg.2) (Sequent.sub_right _ _)
    · simp only [reduce,hp,good]
      refine ⟨hx,hxc,?_⟩
      have hC : C∈Δ := by
        cases C with
        | row i t b => cases b <;> simp_all [Exposure.principalAx,Formula.neg]
        | _ => cases hp
      intro a ha
      by_cases he : a=C
      · subst a
        exact List.mem_append.mpr (Or.inr (Sequent.mem_remove.mpr ⟨hg.2 _ hC,by
          exact fun h => C.neg_ne (List.mem_singleton.mp h).symm⟩))
      · exact List.mem_append.mpr (Or.inl (Sequent.mem_remove.mpr ⟨ha,by simpa using he⟩))
  | rep q => exact hg.reduceRep C (Or.inl hc) hclosed hx hxc
  | high i a s E p =>
    exact ⟨hg.1,hg.2.1.reduce C (Or.inl hc) hclosed hx hxc,
      fun q hq=>(hg.2.2 q hq).reduce C (Or.inl hc) hclosed hx hxc⟩
  | ordinary r p =>
    cases hr : ((Exposure.ordinary r p).Rchoose C).bind p with
    | none =>
      have hne := Exposure.RchooseNone C hc hco hr
      simp only [reduce,hr,mapTerms,good]
      refine ⟨hg.1,?_,?_⟩
      · intro a ha
        exact List.mem_append.mpr (Or.inr (Sequent.mem_remove.mpr ⟨hg.2.1 a ha,by
          intro hm; have he := List.mem_singleton.mp hm; subst a; contradiction⟩))
      · intro n q hq
        cases hs : p n with
        | none => simp [hs] at hq
        | some s =>
          have he : Proof.R C x s=q := by simpa [hs] using hq
          subst q
          exact (hg.2.2 n s hs).reduce C (Or.inl hc) hclosed hx hxc
    | some q =>
      obtain ⟨hq,hm,hconj,hslot⟩ := Exposure.RchooseMinor B C hg.1 hr
      let k := ((Exposure.ordinary r p).Rinvert C)
      let A := C.conjunct k
      let Δ := (x.sequent B).remove [C]++Γ.remove [C.neg]
      have hh : LogicalChild B truth (Δ++[A]) (.J C k x) := by
        have hx' : LogicalChild B truth (x.sequent B) x := ⟨hx,hxc,Sequent.sub_refl _⟩
        apply (hx'.invertRep C k hconj (by cases C <;> exact hslot) hclosed).weaken
        intro p hp
        rcases List.mem_cons.mp hp with h|h
        · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
      have hh' : LogicalChild B truth (Δ++[A.neg]) (.R C x q) := by
        have hq' := hg.2.2 0 q hq
        rw [hm] at hq'
        exact hq'.reduce C (Or.inl hc) hclosed hx hxc
      have hA : A.free=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v hv
        have he := C.freeConjunct k hv
        rw [hclosed] at he
        cases he
      change (Exposure.reduce C x (.ordinary r p)).good B truth Δ
      simp only [reduce,hr,good]
      refine ⟨⟨A.orientCutValid,by rw [Formula.orientCutFree,hA]⟩,by exact fun a ha=>False.elim (by cases ha),?_⟩
      intro n s hs
      change orientedChildren A.swapCut (.J C k x) (.R C x q) n=some s at hs
      cases hswap : A.swapCut
      · rw [hswap] at hs
        have he : A.orientCut=A := by simp [Formula.orientCut,hswap]
        change LogicalChild B truth (Δ++(OrdinaryRule.cut A.orientCut).minor B n) s
        rw [he]
        cases n with
        | zero =>
          have eq := Option.some.inj hs; subst s; exact hh
        | succ n =>
          cases n with
          | zero => have eq := Option.some.inj hs; subst s; exact hh'
          | succ n => cases hs
      · rw [hswap] at hs
        have he : A.orientCut=A.neg := by simp [Formula.orientCut,hswap]
        change LogicalChild B truth (Δ++(OrdinaryRule.cut A.orientCut).minor B n) s
        rw [he]
        cases n with
        | zero => have eq := Option.some.inj hs; subst s; exact hh'
        | succ n =>
          cases n with
          | zero =>
            have eq := Option.some.inj hs; subst s
            simpa [OrdinaryRule.minor,Formula.neg_neg] using hh
          | succ n => cases hs

#print axioms Exposure.good_reduce

end ParameterFreeReaders.Buchholz.ID
