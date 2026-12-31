import ParameterFreeReaders.BuchholzIDLogicalSlots

namespace ParameterFreeReaders.Buchholz.ID

theorem Formula.conjunctiveRank {C : Formula} (h : C.isConjunctive) : 0<C.rank := by
  cases C <;> simp_all [Formula.isConjunctive,Formula.rank]

theorem Formula.conjunctiveNotArith {C : Formula} (h : C.isConjunctive)
    (s : Nat) (args : List NTerm) (b : Bool) : Formula.arith s args b≠C := by
  intro he; subst C; cases h

theorem Sequent.remove_sub_remove {Γ Δ Ξ : Sequent} (h : Γ.Sub Δ) :
    (Γ.remove Ξ).Sub (Δ.remove Ξ) := by
  intro p hp
  obtain ⟨hm,hn⟩ := mem_remove.mp hp
  exact mem_remove.mpr ⟨h p hm,hn⟩

theorem Sequent.remove_append_sub {Γ Δ Ξ : Sequent} {C : Formula} (h : Γ.Sub (Δ++Ξ)) :
    (Γ.remove [C]).Sub (Δ.remove [C]++Ξ) := by
  intro p hp
  obtain ⟨hm,hn⟩ := mem_remove.mp hp
  rcases List.mem_append.mp (h p hm) with hp|hp
  · exact List.mem_append.mpr (Or.inl (mem_remove.mpr ⟨hp,hn⟩))
  · exact List.mem_append.mpr (Or.inr hp)

theorem LogicalChild.invert {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ Ξ : Sequent} {q : Proof} (h : LogicalChild B truth (Γ++Ξ) q)
    (C : Formula) (n : Nat) (hc : C.isConjunctive)
    (hn : match C with | .conj .. => n<2 | _ => True)
    (hclosed : C.free=[]) :
    LogicalChild B truth ((C.conjunct n :: Γ.remove [C])++Ξ) (.J C n q) := by
  refine ⟨⟨hc,by cases C <;> exact hn,h.1⟩,?_,?_⟩
  · have hq := h.2.1; change q.free=[] at hq
    simp [Proof.closed,Proof.free,hclosed,hq]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
    · rcases List.mem_append.mp (Sequent.remove_append_sub h.2.2 p hp) with hp|hp
      · exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr hp)))
      · exact List.mem_append.mpr (Or.inr hp)

theorem LogicalChild.invertRep {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} {q : Proof} (h : LogicalChild B truth Γ q)
    (C : Formula) (n : Nat) (hc : C.isConjunctive)
    (hn : match C with | .conj .. => n<2 | _ => True)
    (hclosed : C.free=[]) :
    LogicalChild B truth (C.conjunct n :: Γ.remove [C]) (.J C n q) := by
  have h' : LogicalChild B truth (Γ++[]) q := by simpa using h
  simpa using h'.invert C n hc hn hclosed

theorem OrdinaryRule.JchooseNone {r : OrdinaryRule} {p : Nat → Option Proof}
    (C : Formula) (n : Nat) (hc : C.isConjunctive)
    (hn : match C with | .conj .. => n<2 | _ => True)
    (hco : (Exposure.ordinary r p).complete)
    (h : (r.Jchoose C n).bind p=none) : C∉r.principal := by
  intro hm
  cases r with
  | conj A D =>
    have he := List.mem_singleton.mp hm; subst C
    obtain ⟨q,hq⟩ := hco n hn
    simp [OrdinaryRule.Jchoose,hq] at h
  | all A =>
    have he := List.mem_singleton.mp hm; subst C
    obtain ⟨q,hq⟩ := hco n trivial
    simp [OrdinaryRule.Jchoose,hq] at h
  | disj A D r =>
    have he := List.mem_singleton.mp hm; subst C; cases hc
  | ex A t =>
    have he := List.mem_singleton.mp hm; subst C; cases hc
  | closure i t =>
    have he := List.mem_singleton.mp hm; subst C; cases hc
  | cut D => cases hm

-- The minor of a selected inversion is independent of the bank.
theorem OrdinaryRule.JchooseMinor (B : Bank) {r : OrdinaryRule} {p : Nat → Option Proof}
    (C : Formula) (n : Nat) {q : Proof}
    (h : (r.Jchoose C n).bind p=some q) :
    p n=some q ∧ r.minor B n=[C.conjunct n] := by
  cases r with
  | conj A D =>
    by_cases he : C=.conj A D
    · subst C
      refine ⟨by simpa [OrdinaryRule.Jchoose] using h,?_⟩
      by_cases hn : n=0 <;> simp [OrdinaryRule.minor,Formula.conjunct,hn]
    · simp [OrdinaryRule.Jchoose,he] at h
  | all A =>
    by_cases he : C=.all A
    · subst C
      exact ⟨by simpa [OrdinaryRule.Jchoose] using h,rfl⟩
    · simp [OrdinaryRule.Jchoose,he] at h
  | _ => cases h

theorem Exposure.good_invert (B : Bank) (truth : Nat → List Nat → Bool) (Γ : Sequent)
    (e : Exposure) (C : Formula) (n : Nat) (hc : C.isConjunctive)
    (hn : match C with | .conj .. => n<2 | _ => True)
    (hclosed : C.free=[]) (hg : e.good B truth Γ) (hco : e.complete) :
    (e.invert C n).good B truth (C.conjunct n :: Γ.remove [C]) := by
  cases e with
  | ax Δ =>
    refine ⟨?_,?_⟩
    · rcases hg.1 with ⟨A,ha,hneg,hr⟩|ht
      · have hA : A≠C := by intro he; subst A; have h := Formula.conjunctiveRank hc; omega
        have hN : A.neg≠C := by
          intro he
          have h := Formula.conjunctiveRank hc
          rw [←he,Formula.rank_neg,hr] at h
          omega
        exact Or.inl ⟨A,Sequent.mem_remove.mpr ⟨ha,by simpa using hA⟩,
          Sequent.mem_remove.mpr ⟨hneg,by simpa using hN⟩,hr⟩
      · apply Or.inr
        intro env
        obtain ⟨s,args,b,hm,ht⟩ := ht env
        exact ⟨s,args,b,Sequent.mem_remove.mpr ⟨hm,by simpa using Formula.conjunctiveNotArith hc s args b⟩,ht⟩
    · intro p hp
      exact List.mem_cons.mpr (Or.inr (Sequent.remove_sub_remove hg.2 p hp))
  | rep q => exact hg.invertRep C n hc hn hclosed
  | high i a s E p =>
    exact ⟨hg.1,hg.2.1.invert C n hc hn hclosed,fun q hq=>(hg.2.2 q hq).invert C n hc hn hclosed⟩
  | ordinary r p =>
    cases hr : (r.Jchoose C n).bind p with
    | none =>
      have hne := OrdinaryRule.JchooseNone C n hc hn hco hr
      simp only [invert,hr,mapTerms,good]
      refine ⟨hg.1,?_,?_⟩
      · intro a ha
        exact List.mem_cons.mpr (Or.inr (Sequent.mem_remove.mpr ⟨hg.2.1 a ha,by
          intro he; have h' := List.mem_singleton.mp he
          subst a; contradiction⟩))
      · intro k q hq
        cases hpk : p k with
        | none => simp [hpk] at hq
        | some s =>
          have he : Proof.J C n s=q := by simpa [hpk] using hq
          subst q
          exact (hg.2.2 k s hpk).invert C n hc hn hclosed
    | some q =>
      obtain ⟨hqp,hm⟩ := OrdinaryRule.JchooseMinor B C n hr
      simp only [invert,hr,good]
      have hs := (hg.2.2 n q hqp).invert C n hc hn hclosed
      rw [hm] at hs
      apply hs.weaken
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact ha
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha))

#print axioms Exposure.good_invert

end ParameterFreeReaders.Buchholz.ID
