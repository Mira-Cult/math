import OrdinalAnalysisExamples.OrdinalRankCoverage
import OrdinalAnalysisExamples.Readers

/-! Exact ordinary rank of the actual first-failed-comparison reader.
The extra bottom accounts for the failed read; the infinite underlying
order absorbs that initial one in the root ordinal. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Reader
open Ordinal
open Mark

abbrev Rel (D : Test) := fun a b => D a b = true
variable (D : Test) [wo : IsWellOrder Nat (Rel D)]

theorem typeInfinite : ω ≤ type (Rel D) := by
  by_contra! lt
  obtain ⟨n,hn⟩ := lt_omega0.mp lt
  have card := card_type (Rel D)
  rw [hn] at card
  simp at card
  exact (Cardinal.natCast_lt_aleph0 (n:=n)).ne card

noncomputable def markOrdinal : Mark → Ordinal.{0}
  | .bottom => 0
  | .value a => 1 + typein (Rel D) a
  | .top => type (Rel D)

theorem markDrops {x y : Mark} (h : Below D x y) :
    markOrdinal D x < markOrdinal D y := by
  cases x <;> cases y <;> try contradiction
  · exact lt_of_lt_of_le (by simp : (0 : Ordinal.{0}) < 1) le_self_add
  · exact omega0_pos.trans_le (typeInfinite D)
  · exact (add_lt_add_iff_left (1 : Ordinal.{0})).mpr ((typein_lt_typein (Rel D)).mpr h)
  · rename_i n
    have lt := (add_lt_add_iff_left (1 : Ordinal.{0})).mpr (typein_lt_type (Rel D) n)
    rw [one_add_of_omega0_le (typeInfinite D)] at lt
    exact lt

def historyChild (D : Test) (y x : History) : Prop :=
  ∃ a, y = a::x ∧ valid D .top y

theorem historyDrops {x y : History} (h : historyChild D y x) :
    markOrdinal D (run D .top y) < markOrdinal D (run D .top x) := by
  obtain ⟨a,rfl,ok⟩ := h
  exact markDrops D (drop _ _ ok.2)

theorem historyWF : WellFounded (historyChild D) :=
  Subrelation.wf (fun h => historyDrops D h) (InvImage.wf _ Ordinal.lt_wf)

theorem irrFromWF : Irreflexive D := by
  intro n
  cases e : D n n
  · rfl
  · exact False.elim ((wo.wf.irrefl).irrefl n e)

theorem localHistory (p : History) (ok : valid D .top p)
    (d : Ordinal.{0}) (small : d < markOrdinal D (run D .top p)) :
    ∃ q, historyChild D q p ∧ valid D .top q ∧ d ≤ markOrdinal D (run D .top q) := by
  cases er : run D .top p with
  | bottom => simp [er,markOrdinal] at small
  | top =>
    have lt : d < type (Rel D) := by simpa [er,markOrdinal] using small
    let a := enum (Rel D) ⟨d,lt⟩
    refine ⟨a::p,⟨a,rfl,ok,by simp [er]⟩,⟨ok,by simp [er]⟩,?_⟩
    change d ≤ markOrdinal D (update D (run D .top p) a)
    rw [er]
    simp [update,markOrdinal,a]
  | value b =>
    by_cases d0 : d = 0
    · subst d
      refine ⟨b::p,⟨b,rfl,ok,by simp [er]⟩,⟨ok,by simp [er]⟩,zero_le⟩
    · have onele : 1 ≤ d := by simpa using (Order.add_one_le_iff.mpr (pos_iff_ne_zero.mpr d0) : (0 : Ordinal.{0})+1 ≤ d)
      have eq : 1+(d-1) = d := Ordinal.add_sub_cancel_of_le onele
      have lt : d-1 < typein (Rel D) b := by
        have sm : 1+(d-1) < 1+typein (Rel D) b := by simpa [eq,markOrdinal,er] using small
        exact (add_lt_add_iff_left _).mp sm
      let a := enum (Rel D) ⟨d-1,lt.trans (typein_lt_type (Rel D) b)⟩
      have ea : typein (Rel D) a = d-1 := typein_enum _ _
      have less : D a b = true := (typein_lt_typein (Rel D)).mp (ea ▸ lt)
      refine ⟨a::p,⟨a,rfl,ok,by simp [er]⟩,⟨ok,by simp [er]⟩,?_⟩
      change d ≤ markOrdinal D (update D (run D .top p) a)
      rw [er]
      simp [update,less,markOrdinal,ea,eq]

def legalChild (D : Test) (y x : {p : History // valid D .top p}) : Prop :=
  historyChild D y.val x.val

theorem legalWF : WellFounded (legalChild D) :=
  InvImage.wf Subtype.val (historyWF D)

theorem exactReaderRank :
    let := legalWF D
    ∀ p : {p : History // valid D .top p},
      WellFounded.rank (legalChild D) p = markOrdinal D (run D .top p.val) := by
  let := legalWF D
  apply OrdinalProperties.OrdinalRank.rankExact
  · exact fun h => historyDrops D h
  · intro p d small
    obtain ⟨q,edge,valid,lower⟩ := localHistory D p.val p.property d small
    exact ⟨⟨q,valid⟩,edge,lower⟩

theorem readerRootRank :
    let := legalWF D
    WellFounded.rank (legalChild D) ⟨[],trivial⟩ = type (Rel D) :=
  exactReaderRank D ⟨[],trivial⟩

#print axioms readerRootRank
end OrdinalProperties.Reader
