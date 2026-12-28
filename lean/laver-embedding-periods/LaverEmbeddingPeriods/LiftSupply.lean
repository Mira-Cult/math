import LaverEmbeddingPeriods.SmallWitness

/-! Turn a reflected low witness into a full member of the family.
The candidate K acts on the full image F(A) before restriction to D. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D N M B cap : V} {L o : Index → V} {F G : V → V} {i : Index}

/-- Initial cut-and-escape interface. The two conditions concern only
the left realization. -/
def EscapingCuts (m : Rel V) (d : V → V → V) (D N cap : V) (L : Index → V) :=
  ∀ M F c, Real m d D N L M F → Segment m cap (read m D F) c →
    read m D F ≠ read m D id → ∀ z, m z D → ∃ i,
      m z (L i) ∧ Elementary m (L i) D id ∧ SetImage.Sub m D (F (L i))

theorem Real.from_small (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (tr : Transitive m N) (r : Real m d D N L M F)
    (cut : Elementary m (L i) D id) (esc : SetImage.Sub m D (F (L i)))
    (readout : Records m d (L i) B G)
    (source : Small m d D (L i) B) :
    ∃ g small K P, Excerpt m d D (L i) F G g small K ∧
      Acts m D L (F (L i)) P K ∧ Real m d D N L P K ∧ m P M := by
  obtain ⟨C,g,small,cD,gD,tc,hinc,gr,hmap,rec⟩ := source
  have aD := W.layer i
  obtain ⟨K,imgr,immap⟩ :=
    r.ele.lift_small W.ext W.dbl W.trans r.tr aD cD gD gr hmap
  have iA := r.ele.lift_whole W.ext W.dbl W.trans r.tr aD cut
  have iB := r.ele.lift_inside W.ext W.dbl W.trans r.tr aD cD hinc
  have mid := Elementary.middle esc r.incl iA
  have cM := r.ele.1 _ cD
  have bc := r.below tr
  have tc' := r.ele.transitive W.trans r.tr cD tc
  have ta' := r.ele.transitive W.trans r.tr aD (W.transL i)
  have fresh : Real m d D N L (F C) K := by
    refine ⟨tc',mid.restrict iB,mid.restrict immap,Or.inr (bc _ cM),fun j => ?_⟩
    exact ⟨F g,bc _ (r.ele.1 _ gD),fun x xj => imgr _ (esc x (W.inside xj))⟩
  have below := (W.act rank tc' fresh.incl fresh.ele).1.2.2.2.2
  refine ⟨g,small,K,F C,⟨gD,gr,imgr,?_,esc⟩,⟨esc,ta',tc',immap,below⟩,fresh,cM⟩
  exact fun x y xa ya => (rec x y xa ya).symm.trans (readout x y xa ya)

theorem real_supply (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (tr : Transitive m N) (e : Elementary m D N id)
    (q : Form) (qD : Quoter m d D q) (qN : Quoter m d N q)
    (cuts : EscapingCuts m d D N cap L) :
    Supply m d D cap L (Real m d D N L) := by
  intro M Q F G c t r s seg _ ne z zD
  obtain ⟨i,zi,cut,esc⟩ := cuts M F c r seg ne z zD
  obtain ⟨B,bD,coded⟩ := W.code i (read m D G)
  have readout : Records m d (L i) B G := by
    intro x y xa ya
    rw [coded x y xa ya]
    exact ⟨fun h => h.2.2,fun h => ⟨W.inside xa,W.inside ya,h⟩⟩
  have bounds := (W.act rank s.tr s.incl s.ele).1.2.2.2.2 i
  have n := s.witness W.toLayers cut bounds readout
  have source := W.toLayers.reflect tr e q qD qN bD n
  obtain ⟨g,small,K,P,h⟩ := r.from_small W rank tr cut esc readout source
  exact ⟨i,g,small,K,P,zi,h⟩

#print axioms Real.from_small
#print axioms real_supply

end LaverCopy.Traces
