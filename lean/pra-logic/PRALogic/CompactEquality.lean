import PRALogic.Certificates

/-! Structural equality for proof-table replay. It never constructs the
legacy recursive pairing codes of formulas or proof trees. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact
open Bridge

def prEq : {n : Nat} → PR n → PR n → Bool
  | _, .zero, .zero => true
  | _, .succ, .succ => true
  | _, .proj i, .proj j => i.val==j.val
  | _, @PR.comp _ m p ps, @PR.comp _ l q qs =>
    if h:m=l then
      prEq p (h.symm ▸ q) && allFin (fun i=>prEq (ps i) (qs (h ▸ i)))
    else false
  | _, .recN b s, .recN c t => prEq b c && prEq s t
  | _, _, _ => false
termination_by structural _ p _ => p

theorem prEqExact {n : Nat} (p q : PR n) : prEq p q=true ↔ p=q := by
  induction p with
  | zero=>cases q <;> simp [prEq]
  | succ=>cases q <;> simp [prEq]
  | proj i=>cases q <;> simp [prEq,Fin.ext_iff]
  | @comp n m p ps ihp ihs =>
    cases q with
    | zero=>simp [prEq]
    | proj=>simp [prEq]
    | succ=>simp [prEq]
    | recN=>simp [prEq]
    | @comp _ l q qs =>
      simp only [prEq]
      split
      · rename_i h
        subst l
        simp only [Bool.and_eq_true,allFin_exact,ihp,ihs]
        constructor
        · rintro ⟨rfl,h⟩
          rw [funext h]
        · intro h
          cases h
          exact ⟨rfl,fun _=>rfl⟩
      · constructor
        · intro h; contradiction
        · intro h
          cases h
          contradiction
  | recN b s ihb ihs =>
    cases q with
    | zero=>simp [prEq]
    | proj=>simp [prEq]
    | comp=>simp [prEq]
    | succ=>simp [prEq]
    | recN c t =>
      simp only [prEq,Bool.and_eq_true,ihb,ihs]
      constructor
      · rintro ⟨rfl,rfl⟩;rfl
      · intro h;cases h;exact ⟨rfl,rfl⟩

def tmEq : Tm → Tm → Bool
  | .var i,.var j=>i==j
  | @Tm.op n p ps,@Tm.op m q qs =>
    if h:n=m then prEq p (h.symm ▸ q) && allFin (fun i=>tmEq (ps i) (qs (h ▸ i))) else false
  | _,_=>false
termination_by structural p _ => p

theorem tmEqExact (p q : Tm) : tmEq p q=true ↔ p=q := by
  induction p generalizing q with
  | var i=>cases q <;> simp [tmEq]
  | @op n p ps ih =>
    cases q with
    | var=>simp [tmEq]
    | @op m q qs =>
      simp only [tmEq]
      split
      · rename_i h
        subst m
        simp only [Bool.and_eq_true,allFin_exact,prEqExact,ih]
        constructor
        · rintro ⟨rfl,h⟩;rw [funext h]
        · intro h;cases h;exact ⟨rfl,fun _=>rfl⟩
      · constructor
        · intro h; contradiction
        · intro h;cases h;contradiction

def fmEq : Fm → Fm → Bool
  | .eq t u,.eq a b=>tmEq t a && tmEq u b
  | .bot,.bot=>true
  | .imp p q,.imp a b=>fmEq p a && fmEq q b
  | _,_=>false

theorem fmEqExact (p q : Fm) : fmEq p q=true ↔ p=q := by
  induction p generalizing q with
  | eq t u=>cases q <;> simp [fmEq,tmEqExact]
  | bot=>cases q <;> simp [fmEq]
  | imp p r ih jh=>cases q <;> simp [fmEq,ih,jh]

def contextEq : List Fm → List Fm → Bool
  | [],[]=>true
  | p::ps,q::qs=>fmEq p q && contextEq ps qs
  | _,_=>false

theorem contextEqExact (Γ Δ : List Fm) : contextEq Γ Δ=true ↔ Γ=Δ := by
  induction Γ generalizing Δ with
  | nil=>cases Δ <;> simp [contextEq]
  | cons p ps ih=>cases Δ <;> simp [contextEq,fmEqExact,ih]

def judgmentEq (a b : Judgment) : Bool :=
  contextEq a.context b.context && fmEq a.conclusion b.conclusion

theorem judgmentEqExact (a b : Judgment) : judgmentEq a b=true ↔ a=b := by
  cases a;cases b
  simp [judgmentEq,contextEqExact,fmEqExact]

def hasFormula (Γ : List Fm) (p : Fm) : Bool := Γ.any (fun q=>fmEq p q)
theorem hasFormulaExact (Γ : List Fm) (p : Fm) : hasFormula Γ p=true ↔ p∈Γ := by
  simp only [hasFormula,List.any_eq_true,fmEqExact]
  constructor
  · rintro ⟨_,h,rfl⟩;exact h
  · intro h;exact ⟨p,h,rfl⟩

def side (r : Rule) : Bool :=
  match r with
  | .hyp Γ p=>hasFormula Γ p
  | .weaken Γ Δ _=>Γ.all (hasFormula Δ)
  | .induction Γ p _ k=>decide (cut Γ p≤k)
  | _=>true

theorem sideExact (r : Rule) : side r=true ↔ r.side=true := by
  cases r <;> simp [side,Rule.side,hasFormulaExact,includes_exact]

#print axioms prEqExact
#print axioms judgmentEqExact
end Aperture.PRA.Object.Certificates.Compact
