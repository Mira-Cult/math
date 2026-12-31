import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralPadModel
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Seed
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open ClassicalBuchholz.GeneralObject.Padding
open ClassicalBuchholz.GeneralObject.Compare
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
local notation "predM" => Aperture.PRA.P
local notation "fst" => Aperture.PRA.Packed.F
local notation "snd" => Aperture.PRA.Packed.G

/-- All evaluations occur in the actual arbitrary Henkin number domain. -/
theorem ltIfM {n : Nat} (a b u v : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (Aperture.Code.ltIf a b u v) xs =
      if Aperture.PRA.eval a xs < Aperture.PRA.eval b xs then
        Aperture.PRA.eval u xs else Aperture.PRA.eval v xs := by
  by_cases h : Aperture.PRA.eval a xs < Aperture.PRA.eval b xs
  · rw [ite_eq_left h]
    apply Aperture.PRA.Packed.ltIfYes
    change Aperture.PRA.at2 Aperture.Code.minus (Aperture.PRA.eval b xs) (Aperture.PRA.S (Aperture.PRA.eval a xs))=Aperture.PRA.Z
    rw [zeroExact,succExact]
    exact sub_is_zero.mpr h
  · rw [ite_eq_right h]
    apply Aperture.PRA.Packed.ltIfNo
    change Aperture.PRA.at2 Aperture.Code.minus (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs)=Aperture.PRA.Z
    rw [zeroExact]
    change Aperture.PRA.eval b xs - Aperture.PRA.eval a xs=0
    rw [sub_is_zero]
    rcases Numerics.trichotomy (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) with l|e|r
    · exact False.elim (h l)
    · rw [e]; exact Numerics.le_refl _
    · exact Numerics.lt_le r

theorem seedV (a : Q B) : Valid GeneralNumeric.omegaValid a ↔
    a=0 ∨ (snd (predM a)<S (S 0) ∧
      (fst (predM a)=0 ∨ snd (predM a)≠0)) := by
  change Aperture.PRA.at1 GeneralNumeric.omegaValid a=S 0 ↔ _
  unfold Aperture.PRA.at1 GeneralNumeric.omegaValid
  simp only [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  by_cases h : a=0
  · rw [←zeroExact B] at h
    rw [h,Aperture.PRA.condZ,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
    simp
  · have h' : a≠Aperture.PRA.Z := by rwa [zeroExact]
    rw [Aperture.PRA.condNZ h',ltIfM]
    simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Packed.gE,Aperture.PRA.predE,
      Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact,h,false_or]
    by_cases he : snd (predM a)<S (S 0)
    · rw [ite_eq_left he,Aperture.PRA.chooseE]
      simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.predE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]
      by_cases hF : fst (predM a)=0
      · rw [←zeroExact B] at hF
        rw [hF,Aperture.PRA.condZ,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
        simp [he,show fst (predM a)=0 from zeroExact B ▸ hF]
      · have hF' : fst (predM a)≠Aperture.PRA.Z := by rwa [zeroExact]
        rw [Aperture.PRA.condNZ hF',Aperture.PRA.chooseE]
        simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.gE,Aperture.PRA.predE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]
        by_cases hg : snd (predM a)=0
        · rw [←zeroExact B] at hg
          rw [hg,Aperture.PRA.condZ,Aperture.PRA.Equations.zero,zeroExact]
          simp [he,hF,show snd (predM a)=0 from zeroExact B ▸ hg,Ne.symm (S_ne_zero (0:Q B))]
        · have hg' : snd (predM a)≠Aperture.PRA.Z := by rwa [zeroExact]
          rw [Aperture.PRA.condNZ hg',Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
          simp [he,hF,hg]
    · rw [ite_eq_right he]
      simp [he,Ne.symm (S_ne_zero (0:Q B))]

def lexBefore (i x j y : Q B) : Prop := i<j ∨ (i=j ∧ x<y)

theorem seedCmp (a b : Q B) :
    below GeneralNumeric.omegaRawCmp a b ↔
      a≠0 ∧ (b=0 ∨ lexBefore (fst (predM a)) (snd (predM a)) (fst (predM b)) (snd (predM b))) := by
  change Aperture.PRA.at2 GeneralNumeric.omegaRawCmp a b=S 0 ↔ _
  unfold Aperture.PRA.at2 GeneralNumeric.omegaRawCmp
  simp only [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  by_cases ha : a=0
  · rw [←zeroExact B] at ha
    rw [ha,Aperture.PRA.condZ,Aperture.PRA.Equations.zero,zeroExact]
    simp [Ne.symm (S_ne_zero (0:Q B))]
  · have ha' : a≠Aperture.PRA.Z := by rwa [zeroExact]
    rw [Aperture.PRA.condNZ ha']
    by_cases hb : b=0
    · rw [←zeroExact B] at hb
      rw [hb,Aperture.PRA.condZ,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
      simp [ha]
    · have hb' : b≠Aperture.PRA.Z := by rwa [zeroExact]
      rw [Aperture.PRA.condNZ hb',ltIfM]
      simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Packed.gE,Aperture.PRA.predE,
        Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact,
        Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,ha,hb,not_false_eq_true,false_or,true_and]
      by_cases h : fst (predM a)<fst (predM b)
      · simp [h,ha,lexBefore]
      · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
        simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.predE,Aperture.PRA.Equations.proj,
          Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
        by_cases he : fst (predM a)=fst (predM b)
        · rw [ite_eq_left he,ltIfM]
          simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.gE,Aperture.PRA.predE,Aperture.PRA.Equations.proj,
            Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact,Aperture.PRA.push,Fin.cases_zero,
            show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
          by_cases hh : snd (predM a)<snd (predM b) <;> simp [hh,h,he,ha,lexBefore,Numerics.irreflexive,Ne.symm (S_ne_zero (0:Q B))]
        · rw [ite_eq_right he,Aperture.PRA.Equations.zero,zeroExact]
          simp [h,he,lexBefore,Ne.symm (S_ne_zero (0:Q B))]

def seedRank (a : Q B) : Q B := fst (predM a)+snd (predM a)

theorem seedNonzeroCases (a : Q B) (ha : a≠0) (hv : Valid GeneralNumeric.omegaValid a) :
    (fst (predM a)=0 ∧ snd (predM a)=0) ∨ snd (predM a)=S 0 := by
  have h := ((seedV a).mp hv).resolve_left ha
  rcases Numerics.split (snd (predM a)) with e|⟨k,e⟩
  · exact Or.inl ⟨h.2.resolve_right (by exact not_not.mpr e),e⟩
  · have hk' : k<S 0 := Numerics.s_cancel (e ▸ h.1)
    have kk : k=0 := by
      have e' := Numerics.le_of_lt_s hk'
      exact Numerics.le_antisymm e' (Numerics.zero_le _)
    exact Or.inr (e.trans (congrArg Numerics.S kk))

theorem seedRankExact (a b : Q B) (ha : a≠0) (hb : b≠0)
    (va : Valid GeneralNumeric.omegaValid a) (vb : Valid GeneralNumeric.omegaValid b) :
    lexBefore (fst (predM a)) (snd (predM a)) (fst (predM b)) (snd (predM b)) ↔
      seedRank a<seedRank b := by
  unfold lexBefore seedRank
  rcases seedNonzeroCases a ha va with ⟨ha1,ha2⟩|ha2 <;>
    rcases seedNonzeroCases b hb vb with ⟨hb1,hb2⟩|hb2
  · simp [ha1,ha2,hb1,hb2,Numerics.irreflexive]
  · rw [ha1,ha2,hb2,Numerics.add_zero,Numerics.add_s,Numerics.add_zero]
    constructor
    · intro _
      exact Numerics.lt_s (Numerics.zero_le _)
    · intro _
      rcases Numerics.trichotomy 0 (fst (predM b)) with l|e|r
      · exact Or.inl l
      · exact Or.inr ⟨e,Numerics.lt_s (Numerics.le_refl _)⟩
      · exact False.elim (Numerics.no_lt_zero _ r)
  · rw [hb1,hb2,ha2,Numerics.add_zero,Numerics.add_s,Numerics.add_zero]
    simp [Numerics.no_lt_zero]
  · rw [ha2,hb2,Numerics.add_s,Numerics.add_zero,Numerics.add_s,Numerics.add_zero]
    constructor
    · rintro (l|⟨_,l⟩)
      · exact Numerics.s_mono l
      · exact False.elim (Numerics.irreflexive _ l)
    · intro l
      exact Or.inl (Numerics.s_cancel l)

theorem seedRankInj (a b : Q B) (ha : a≠0) (hb : b≠0)
    (va : Valid GeneralNumeric.omegaValid a) (vb : Valid GeneralNumeric.omegaValid b)
    (he : seedRank a=seedRank b) : a=b := by
  have e : fst (predM a)=fst (predM b) ∧ snd (predM a)=snd (predM b) := by
    unfold seedRank at he
    rcases seedNonzeroCases a ha va with ⟨ha1,ha2⟩|ha2 <;>
      rcases seedNonzeroCases b hb vb with ⟨hb1,hb2⟩|hb2
    · exact ⟨ha1.trans hb1.symm,ha2.trans hb2.symm⟩
    · rw [ha1,ha2,hb2,Numerics.add_zero,Numerics.add_s,Numerics.add_zero] at he
      exact False.elim (S_ne_zero _ he.symm)
    · rw [hb1,hb2,ha2,Numerics.add_zero,Numerics.add_s,Numerics.add_zero] at he
      exact False.elim (S_ne_zero _ he)
    · rw [ha2,hb2,Numerics.add_s,Numerics.add_zero,Numerics.add_s,Numerics.add_zero] at he
      exact ⟨S_inj.mp he,ha2.trans hb2.symm⟩
  have hpred : predM a=predM b := by
    rw [←Aperture.PRA.Packed.decodePair (predM a),←Aperture.PRA.Packed.decodePair (predM b),e.1,e.2]
  have ha' : a≠Aperture.PRA.Z := by rwa [zeroExact]
  have hb' : b≠Aperture.PRA.Z := by rwa [zeroExact]
  rw [←Aperture.PRA.pos ha',←Aperture.PRA.pos hb',hpred]

theorem seedWF : NoBad B (Restrict (Valid GeneralNumeric.omegaValid)
    (below GeneralNumeric.omegaRawCmp)) := by
  rintro ⟨A,⟨a,ha⟩,step⟩
  obtain ⟨b,hb,hv,_,hba⟩ := step a ha
  let keep (x : Q B) := x≠0 ∧ Valid GeneralNumeric.omegaValid x
  have kv : UnaryVisible B keep := fun hr t=>Form.conj (same t (Term.fixed hr 0)).neg
    (validSeen GeneralNumeric.omegaValid hr t)
  have rv : VisibleMap B seedRank := fun hr t=>
    Term.add (Term.one Aperture.Code.first (Term.one Aperture.Code.pred t))
      (Term.one Aperture.Code.second (Term.one Aperture.Code.pred t))
  obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=keep) kv rv)).comprehension B.enough
  have cv (x : Q B) : Mem B C x ↔ mapImage B A keep seedRank x := by
    simpa only [Mem,lit_raw] using hC (raw x)
  apply natNoBad B
  refine ⟨C,⟨seedRank b,(cv _).mpr ⟨b,hb,⟨(seedCmp _ _).mp hba |>.1,hv⟩,rfl⟩⟩,?_⟩
  intro x hx
  obtain ⟨p,hp,hkp,rfl⟩ := (cv x).mp hx
  obtain ⟨q,hq,hqV,_,hqp⟩ := step p hp
  have hh := (seedCmp q p).mp hqp
  have hl := hh.2.resolve_left hkp.1
  exact ⟨seedRank q,(cv _).mpr ⟨q,hq,⟨hh.1,hqV⟩,rfl⟩,
    (seedRankExact q p hh.1 hkp.1 hqV hkp.2).mp hl⟩

theorem seedOrdered : Ordered GeneralNumeric.omegaRawCmp GeneralNumeric.omegaValid B where
  irrefl a va h := by
    have h' := (seedCmp a a).mp h
    exact Numerics.irreflexive _ ((seedRankExact a a h'.1 h'.1 va va).mp (h'.2.resolve_left h'.1))
  trans a b c va vb vc h g := by
    have h' := (seedCmp a b).mp h
    have g' := (seedCmp b c).mp g
    refine (seedCmp a c).mpr ⟨h'.1,?_⟩
    by_cases hc : c=0
    · exact Or.inl hc
    · right
      apply (seedRankExact a c h'.1 hc va vc).mpr
      exact Numerics.lt_trans ((seedRankExact a b h'.1 g'.1 va vb).mp (h'.2.resolve_left g'.1))
        ((seedRankExact b c g'.1 hc vb vc).mp (g'.2.resolve_left hc))
  total a b va vb := by
    by_cases ha : a=0
    · by_cases hb : b=0
      · exact Or.inr (Or.inl (ha.trans hb.symm))
      · exact Or.inr (Or.inr ((seedCmp b a).mpr ⟨hb,Or.inl ha⟩))
    · by_cases hb : b=0
      · exact Or.inl ((seedCmp a b).mpr ⟨ha,Or.inl hb⟩)
      · rcases Numerics.trichotomy (seedRank a) (seedRank b) with l|eq|r
        · exact Or.inl ((seedCmp a b).mpr ⟨ha,Or.inr ((seedRankExact a b ha hb va vb).mpr l)⟩)
        · exact Or.inr (Or.inl (seedRankInj a b ha hb va vb eq))
        · exact Or.inr (Or.inr ((seedCmp b a).mpr ⟨hb,Or.inr ((seedRankExact b a hb ha vb va).mpr r)⟩))
  topValid := (seedV 0).mpr (Or.inl rfl)
  top a _ ha := (seedCmp a 0).mpr ⟨ha,Or.inl rfl⟩
  wf := seedWF

#print axioms seedV
#print axioms seedCmp
#print axioms seedOrdered
end
end ClassicalBuchholz.GeneralObject.Seed
