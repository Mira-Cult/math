import OrdinalAnalysisAdaptersPAMathlib436.Notation

/-! Fundamental sequences of the original PAAnalysis syntax, not a substitute
sequence chosen from an abstract well-order. -/
set_option autoImplicit false
namespace BeeperPA.Ordinal.RawE0
open _root_.Ordinal _root_.Order
open scoped _root_.Ordinal

theorem pred_value (a b : RawE0) (h : E0.predSuccRaw a=some b) :
    a.value=b.value+1 := by
  cases a with
  | zero => cases h
  | cons e r =>
    cases r with
    | zero =>
      cases e with
      | zero =>
        have hb : b=.zero := (Option.some.inj h).symm
        subst b
        simp [value]
      | cons f s => cases h
    | cons f s =>
      simp only [E0.predSuccRaw] at h
      cases hr : E0.predSuccRaw (.cons f s) with
      | none => simp [hr] at h
      | some c =>
        simp only [hr,Option.some.injEq] at h
        subst b
        change ω ^ e.value + value (.cons f s) = (ω ^ e.value + c.value)+1
        rw [pred_value _ _ hr,add_assoc]

theorem pred_none (a : RawE0) :
    E0.predSuccRaw a=none ↔ E0.isSuccRaw a=false := by
  cases a with
  | zero => simp [E0.predSuccRaw,E0.isSuccRaw]
  | cons e r =>
    cases r with
    | zero => cases e <;> simp [E0.predSuccRaw,E0.isSuccRaw]
    | cons f s =>
      simp only [E0.predSuccRaw,E0.isSuccRaw]
      cases h : E0.predSuccRaw (.cons f s) with
      | none => simpa [h] using pred_none (.cons f s)
      | some c => simpa [h] using pred_none (.cons f s)

theorem repeat_value (e : RawE0) (k : Nat) :
    (E0.repeatOmega e k).value=ω ^ e.value * (k : Ordinal.{0}) := by
  induction k with
  | zero => simp [E0.repeatOmega,value]
  | succ k ih =>
    change ω ^ e.value + (E0.repeatOmega e k).value=_
    rw [ih,show k+1=1+k by omega,Nat.cast_add,Nat.cast_one]
    simp [mul_add]

theorem fund_value_increasing (a : RawE0) (ha : a.isCNF=true)
    (hn : a≠.zero) (hl : E0.predSuccRaw a=none) (m n : Nat) (hmn : m<n) :
    (E0.rawFund m a).value < (E0.rawFund n a).value := by
  cases a with
  | zero => contradiction
  | cons e r =>
    have h := E0.isCNF_tail ha
    cases r with
    | zero =>
      cases e with
      | zero => cases hl
      | cons f s =>
        simp only [E0.rawFund]
        cases hp : E0.predSuccRaw (.cons f s) with
        | none =>
          simp only [value,add_zero]
          exact (opow_lt_opow_iff_right one_lt_omega0).2
            (fund_value_increasing _ h.1 (fun h => RawE0.noConfusion h) hp m n hmn)
        | some c =>
          rw [repeat_value,repeat_value]
          exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
            (Nat.cast_lt.2 (Nat.succ_lt_succ hmn))
    | cons f s =>
      have hl' : E0.predSuccRaw (.cons f s)=none := by
        simp only [E0.predSuccRaw] at hl
        cases hp : E0.predSuccRaw (.cons f s) <;> simp_all
      change ω ^ e.value + (E0.rawFund m (.cons f s)).value <
        ω ^ e.value + (E0.rawFund n (.cons f s)).value
      exact (isNormal_add_right _).strictMono
        (fund_value_increasing _ h.2 (fun h => RawE0.noConfusion h) hl' m n hmn)

theorem fund_value_cofinal (a : RawE0) (ha : a.isCNF=true)
    (hn : a≠.zero) (hl : E0.predSuccRaw a=none)
    (b : Ordinal.{0}) (hb : b<a.value) :
    ∃ n : Nat, b < (E0.rawFund n a).value := by
  cases a with
  | zero => contradiction
  | cons e r =>
    have h := E0.isCNF_tail ha
    cases r with
    | zero =>
      cases e with
      | zero => cases hl
      | cons f s =>
        change b < ω ^ value (.cons f s) + 0 at hb
        rw [add_zero] at hb
        simp only [E0.rawFund]
        cases hp : E0.predSuccRaw (.cons f s) with
        | none =>
          have hf := value_pos f s
          have hlog : log ω b < value (.cons f s) :=
            lt_log_of_lt_opow hf.ne' hb
          obtain ⟨n,hn⟩ := fund_value_cofinal _ h.1 (fun h => RawE0.noConfusion h) hp _ hlog
          exact ⟨n,by simpa only [value,add_zero] using lt_opow_of_log_lt one_lt_omega0 hn⟩
        | some c =>
          rw [pred_value _ _ hp] at hb
          obtain ⟨n,hn⟩ := (lt_omega0_opow_succ (b:=c.value)).1 hb
          refine ⟨n,?_⟩
          rw [repeat_value]
          exact hn.trans_le (mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ n)) _)
    | cons f s =>
      have hl' : E0.predSuccRaw (.cons f s)=none := by
        simp only [E0.predSuccRaw] at hl
        cases hp : E0.predSuccRaw (.cons f s) <;> simp_all
      change b < ω ^ e.value + value (.cons f s) at hb
      have hsub : b-ω ^ e.value < value (.cons f s) :=
        sub_lt_of_lt_add hb (value_pos f s)
      obtain ⟨n,hn⟩ := fund_value_cofinal _ h.2 (fun h => RawE0.noConfusion h) hl' _ hsub
      exact ⟨n,(le_add_sub _ _).trans_lt ((isNormal_add_right _).strictMono hn)⟩

theorem limit_exact (a : E0) : E0.isLimit a=true ↔ IsSuccLimit a.val.value := by
  rw [isSuccLimit_iff,isSuccPrelimit_iff_succ_lt]
  constructor
  · intro h
    have hn : a.val≠.zero := by
      intro hz
      simp [E0.isLimit,hz] at h
    have hl : E0.predSuccRaw a.val=none := by
      apply (pred_none _).2
      simpa [E0.isLimit,hn] using h
    refine ⟨?_,?_⟩
    · cases hv : a.val with
      | zero => contradiction
      | cons e r => exact (value_pos e r).ne'
    · intro b hb
      obtain ⟨n,hn'⟩ := fund_value_cofinal _ a.property hn hl b hb
      have hf := E0.rawFund_props n a.val a.property hn
      exact (Order.succ_le_of_lt hn').trans_lt
        ((compare_cnf _ _ hf.1 a.property).1 hf.2)
  · rintro ⟨h0,hs⟩
    have hn : a.val≠.zero := by
      intro hz
      exact h0 (by rw [hz]; rfl)
    have hl : E0.predSuccRaw a.val=none := by
      cases hp : E0.predSuccRaw a.val with
      | none => rfl
      | some c =>
        have he := pred_value _ _ hp
        have hh : c.value < a.val.value := he ▸ lt_add_one _
        have hc := hs c.value hh
        rw [he] at hc
        exact False.elim ((lt_irrefl _) hc)
    have hs' := (pred_none _).1 hl
    simp [E0.isLimit,hn,hs']

end BeeperPA.Ordinal.RawE0

namespace OrdinalAnalysisAdaptersPAMathlib436
open OrdinalAnalysis OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding

theorem fund_raw (a : E0) (h : a.val ≠ .zero) (n : Nat) :
    (E0.fund a n).val=E0.rawFund n a.val := by
  unfold E0.fund
  split
  · rename_i hz
    exact False.elim (h (congrArg Subtype.val hz))
  · rfl

def fundamental : Capability.Notation.FundamentalSequence e0Order
    (fun a : E0 => E0.isLimit a=true) where
  sequence := E0.fund
  below a n h := by
    have hn : a≠(0 : E0) := by
      intro e
      subst a
      contradiction
    exact E0.fund_lt hn n
  increasing a m n h hmn := by
    have hn : a.val≠.zero := by
      intro hz
      simp [E0.isLimit,hz] at h
    have hl : E0.predSuccRaw a.val=none := by
      apply (RawE0.pred_none _).2
      simpa [E0.isLimit,E0.isSuccRaw,hn] using h
    apply (RawE0.compare_cnf _ _ (E0.fund a m).property (E0.fund a n).property).2
    rw [fund_raw a hn, fund_raw a hn]
    exact RawE0.fund_value_increasing _ a.property hn hl m n hmn
  cofinal a b h hlt := by
    have hn : a.val≠.zero := by
      intro hz
      simp [E0.isLimit,hz] at h
    have hl : E0.predSuccRaw a.val=none := by
      apply (RawE0.pred_none _).2
      simpa [E0.isLimit,E0.isSuccRaw,hn] using h
    obtain ⟨n,hb⟩ := RawE0.fund_value_cofinal _ a.property hn hl b.val.value
      ((RawE0.compare_cnf _ _ b.property a.property).1 hlt)
    refine ⟨n,Or.inr ?_⟩
    apply (RawE0.compare_cnf _ _ b.property (E0.fund a n).property).2
    rw [fund_raw a hn]
    exact hb

/-- Restriction to a literal initial segment needs no new symbolic sequence. -/
def cutFund (bound : RawE0) (a : (cutOrder bound).Carrier) (n : Nat) :
    (cutOrder bound).Carrier := by
  let x : E0 := ⟨a.val,a.property.1⟩
  let y := E0.fund x n
  refine ⟨y.val,y.property,?_⟩
  by_cases h : x=0
  · have ha : a.val=.zero := congrArg Subtype.val h
    have hy : y = (0 : E0) := by simp [y,h]
    have hz : y.val=.zero := congrArg Subtype.val hy
    rw [hz,←ha]
    exact a.property.2
  · exact RawE0.ltb_trans _ _ _ (E0.fund_lt h n) a.property.2

def cutFundamental (bound : RawE0) : Capability.Notation.FundamentalSequence (cutOrder bound)
    (fun a => E0.isLimit ⟨a.val,a.property.1⟩=true) where
  sequence := cutFund bound
  below a n h := fundamental.below ⟨a.val,a.property.1⟩ n h
  increasing a m n h hmn := fundamental.increasing ⟨a.val,a.property.1⟩ m n h hmn
  cofinal a b h hlt := by
    obtain ⟨n,h'⟩ := fundamental.cofinal ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩ h hlt
    refine ⟨n,?_⟩
    rcases h' with he|hlt'
    · exact Or.inl (Subtype.ext (congrArg (fun z : E0 => z.val) he))
    · exact Or.inr hlt'

open OrdinalAnalysis.Adapters

def e0FundamentalTarget : FundamentalTarget RawE0 :=
  ⟨e0Order,fun a => E0.isLimit a=true⟩
def e0FundamentalProfile : Profile e0Key (FundamentalTarget RawE0) :=
  ⟨e0FundamentalTarget⟩
instance e0ProvidesFundamental : Provides e0FundamentalProfile FundamentalDictionary :=
  provide _ _ fundamental

def aca0FundamentalProfile : Profile aca0Key (FundamentalTarget RawE0) :=
  ⟨e0FundamentalTarget⟩
instance aca0ProvidesFundamental : Provides aca0FundamentalProfile FundamentalDictionary :=
  provide _ _ fundamental

def cutFundamentalTarget (bound : RawE0) : FundamentalTarget RawE0 :=
  ⟨cutOrder bound,fun a => E0.isLimit ⟨a.val,a.property.1⟩=true⟩
def rca0FundamentalProfile : Profile rca0Key (FundamentalTarget RawE0) :=
  ⟨cutFundamentalTarget (tower 2)⟩
def wkl0FundamentalProfile : Profile wkl0Key (FundamentalTarget RawE0) :=
  ⟨cutFundamentalTarget (tower 2)⟩
def towerFundamentalProfile (n : Nat) : Profile (towerKey n) (FundamentalTarget RawE0) :=
  ⟨cutFundamentalTarget (tower (n+1))⟩
instance rca0ProvidesFundamental : Provides rca0FundamentalProfile FundamentalDictionary :=
  provide _ _ (cutFundamental (tower 2))
instance wkl0ProvidesFundamental : Provides wkl0FundamentalProfile FundamentalDictionary :=
  provide _ _ (cutFundamental (tower 2))
instance towerProvidesFundamental (n : Nat) : Provides (towerFundamentalProfile n) FundamentalDictionary :=
  provide _ _ (cutFundamental (tower (n+1)))

#print axioms RawE0.limit_exact
#print axioms fundamental
#print axioms cutFundamental
#print axioms e0ProvidesFundamental
#print axioms towerProvidesFundamental
end OrdinalAnalysisAdaptersPAMathlib436
