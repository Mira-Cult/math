import ParameterFreeReaders.BuchholzIDLogicalRuleReplace

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

theorem LogicalChild.conjoin {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} {x y : Proof} {A D : Formula}
    (hx : LogicalChild B truth (Γ++[A]) x)
    (hy : LogicalChild B truth (Γ++[D]) y)
    (ha : A.free=[]) (hd : D.free=[]) :
    LogicalChild B truth (Γ++[.conj A D]) (.conj A D x y) := by
  refine ⟨⟨hx.1,hy.1⟩,?_,?_⟩
  · have hx' := hx.2.1; have hy' := hy.2.1
    change x.free=[] at hx'
    change y.free=[] at hy'
    simp [Proof.closed,Proof.free,ha,hd,hx',hy']
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
    · rcases List.mem_append.mp hp with hp|hp
      · obtain ⟨hm,hn⟩ := Sequent.mem_remove.mp hp
        rcases List.mem_append.mp (hx.2.2 p hm) with hp|hp
        · exact List.mem_append.mpr (Or.inl hp)
        · exact False.elim (hn hp)
      · obtain ⟨hm,hn⟩ := Sequent.mem_remove.mp hp
        rcases List.mem_append.mp (hy.2.2 p hm) with hp|hp
        · exact List.mem_append.mpr (Or.inl hp)
        · exact False.elim (hn hp)

theorem ReplaceContext.axLower (c : ReplaceContext) (Γ : Sequent) {p : Formula}
    (hp : p∈Γ) (hl : p.lower c.i) :
    p∈Γ.selectedReplace c.selected c.i c.F := by
  by_cases hs : p∈c.selected
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hs,(p.replaceLower c.F c.i hl)⟩))
  · exact List.mem_append.mpr (Or.inl (Sequent.mem_remove.mpr ⟨hp,hs⟩))

theorem Exposure.good_substitute (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (Γ : Sequent) (e : Exposure) (c : ReplaceContext)
    (hc : c.logical) (hp : Γ.positive c.i)
    (hg : e.good B truth Γ) (hshape : e.children (RawIndex c.i))
    (hready : HeadReady e.head) (hcomplete : e.complete)
    (hd : e.degree=0) :
    (e.substitute B c).good B truth (c.result B Γ) := by
  cases e with
  | ax Δ =>
    refine ⟨?_,?_⟩
    · rcases hg.1 with ⟨A,ha,hn,hr⟩|ht
      · have hA := Formula.lower_of_pos_neg A c.i (hp _ (hg.2 _ ha)) (hp _ (hg.2 _ hn))
        exact Or.inl ⟨A,c.axLower Δ ha hA,c.axLower Δ hn ((Formula.lower_neg _ _).mpr hA),hr⟩
      · apply Or.inr
        intro env
        obtain ⟨s,args,b,hm,ht⟩ := ht env
        exact ⟨s,args,b,c.axLower Δ hm trivial,ht⟩
    · intro p hm
      exact List.mem_cons.mpr (Or.inr (
        by
          rcases List.mem_append.mp hm with hm|hm
          · exact List.mem_append.mpr (Or.inl (Sequent.remove_sub_remove hg.2 p hm))
          · exact List.mem_append.mpr (Or.inr hm)))
  | rep q =>
    change LogicalChild B truth Γ q at hg
    change LogicalChild B truth (c.result B Γ) (c.wrap q)
    have h' : LogicalChild B truth (Γ++[]) q := by simpa using hg
    simpa using c.wrapRetained hc h' hshape
  | high j a s E p =>
    exact ⟨hg.1,c.wrapRetained hc hg.2.1 hshape.1,
      fun q hq=>c.wrapRetained hc (hg.2.2 q hq) (hshape.2 q ((hready q).mpr hq.raw))⟩
  | ordinary r p =>
    have hrdeg : r.complex=false := by
      cases h : r.complex
      · rfl
      · simp [Exposure.degree,Exposure.complex,h] at hd
    have hpos := Sequent.positive_sub hp hg.2.1
    have hminor (n : Nat) := OrdinaryRule.minorPositive B r c.i n hpos hg.1 hrdeg
    have hclosed (n : Nat) := OrdinaryRule.minorClosed B hB r hg.1 n
    cases hr : r.principalClosure c
    · simp only [substitute,hr,good]
      refine ⟨r.replaceLogical B c hg.1 hc,r.replacePrincipal B c Γ hg.2.1 hpos hr,?_⟩
      intro n q hq
      cases hpn : p n with
      | none => simp [hpn] at hq
      | some s =>
        have he : (r.childContext B c n).wrap s=q := by simpa [hpn] using hq
        subst q
        cases hs : r.selected c
        · simpa [OrdinaryRule.childContext,OrdinaryRule.replace,hs] using
            c.wrapRetained hc (hg.2.2 n s hpn) (hshape n s hpn)
        · rw [r.replaceMinor B c hc hpos hr hs]
          simpa [OrdinaryRule.childContext,hs] using
            c.wrapExtended hc (hg.2.2 n s hpn) (hshape n s hpn) (hminor n) (hclosed n)
    · cases r with
      | closure j t =>
        obtain ⟨s,hs⟩ := hcomplete 0 rfl
        have hsel : j=c.i ∧ Formula.row j t true∈c.selected := by
          simpa [OrdinaryRule.principalClosure] using hr
        obtain ⟨rfl,hsel⟩ := hsel
        let Δ := c.result B Γ
        let A := ((B.operator c.i).replace c.i c.F.shiftParams).at t
        let V := c.F.at t
        have hV : V.free=[] := c.F.closedAt t hc.1 hg.1.2
        have hAtom : V∈Δ := by
          have he := c.memResultSelected B Γ hsel
          simpa [Formula.replace,V] using he
        have hsel' : (OrdinaryRule.closure c.i t).selected c=true :=
          (OrdinaryRule.selectedSingleton _ _ rfl).mpr hsel
        have hleft := c.wrapExtended hc (hg.2.2 0 s hs) (hshape 0 s hs) (hminor 0) (hclosed 0)
        have hleft' : LogicalChild B truth (Δ++[A]) (((OrdinaryRule.closure c.i t).childContext B c 0).wrap s) := by
          simpa [OrdinaryRule.childContext,hsel',Δ,A,OrdinaryRule.minor,Formula.replaceAt _ _ _ _ hc.1] using hleft
        have hright : LogicalChild B truth (Δ++[V.neg]) (Proof.identity V) := by
          refine ⟨Proof.identityLogical B truth V,Proof.identityClosed V hV,?_⟩
          intro a ha
          have h := Proof.identitySequent B V a ha
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
          rcases h with rfl|rfl
          · exact List.mem_append.mpr (Or.inl hAtom)
          · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
        have hA : A.free=[] := by
          dsimp [A]
          apply Formula.closedAt _ t _ hg.1.2
          apply Formula.replaceUnary _ _ _ _ hc.1
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro v hv
          have h := B.operatorUnary hB c.i (v+1) (mem_bindFree.mp hv)
          omega
        have hbody : bindFree ((B.operator c.i).replace c.i c.F.shiftParams).free=[] := by
          apply Formula.replaceUnary _ _ _ _ hc.1
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro v hv
          have h := B.operatorUnary hB c.i (v+1) (mem_bindFree.mp hv)
          omega
        have hchild := hleft'.conjoin hright hA (by rw [Formula.free_neg,hV])
        simp only [substitute,hr,↓reduceIte,hs,Bank.closureFailure,good]
        refine ⟨⟨?_,hg.1.2⟩,?_,?_⟩
        · simp only [Formula.free,Formula.free_neg]
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro v hv
          rcases List.mem_append.mp (mem_bindFree.mp hv) with h|h
          · have he := mem_bindFree.mpr h; rw [hbody] at he; cases he
          · have he := mem_bindFree.mpr h; rw [hc.1] at he; cases he
        · intro a ha
          have he := List.mem_singleton.mp ha; subst a
          exact List.mem_cons.mpr (Or.inl rfl)
        · intro n q hq
          cases n with
          | zero =>
            have he := Option.some.inj hq; subst q
            simpa [Exposure.closureConj,Exposure.identityFormula,OrdinaryRule.minor,Formula.at,
              Formula.subst,Formula.neg_subst,A,V] using hchild
          | succ n => cases hq
      | _ => cases hr

#print axioms Exposure.good_substitute

end ParameterFreeReaders.Buchholz.ID
