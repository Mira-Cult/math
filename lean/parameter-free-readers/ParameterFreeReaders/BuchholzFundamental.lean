import ParameterFreeReaders.BuchholzDefault

namespace ParameterFreeReaders.Buchholz

/-- Literal branch domains of finite-index raw Buchholz terms. -/
inductive FundDomain where
  | empty | successor | numeric | high (μ : Nat)
  deriving DecidableEq, Repr

def FundDomain.collapse (σ : Nat) : FundDomain → FundDomain
  | .empty => .empty
  | .successor => .numeric
  | .numeric => .numeric
  | .high μ => if μ<σ then .high μ else .numeric

def fundDomain : Term → FundDomain
  | .zero => .empty
  | .cons _ _ (.cons j b t) => fundDomain (.cons j b t)
  | .cons 0 .zero .zero => .successor
  | .cons (i+1) .zero .zero => .high i
  | .cons i (.cons j b t) .zero => (fundDomain (.cons j b t)).collapse i

/-- Successor and numeric domains use numerical indices; a high domain
uses an actual raw principal of the indicated level. -/
inductive FundIndex where
  | num (n : Nat)
  | high (u : Term)
  deriving DecidableEq, Repr

def FundIndex.number : FundIndex → Nat
  | .num n => n
  | .high _ => 0

def FundIndex.principal : FundIndex → Term
  | .num _ => .zero
  | .high u => u

def FundDomain.admits : FundDomain → FundIndex → Prop
  | .empty,_ => False
  | .successor,.num n => n=0
  | .numeric,.num _ => True
  | .high μ,.high u => ∃ a, u=D μ a
  | _,_ => False

def FundDomain.default : FundDomain → FundIndex
  | .high μ => .high (highSeed μ)
  | _ => .num 0

def rawConcat : Term → Term → Term
  | .zero,u => u
  | .cons i a t,u => .cons i a (rawConcat t u)

def rawRepeat (i : Nat) (a : Term) : Nat → Term
  | 0 => .zero
  | n+1 => .cons i a (rawRepeat i a n)

/-- Actual branch computation, using the argument's recursively computed
branch function. The collapsed high case iterates exactly u₀=sμ,
u_{j+1}=Dμ(a[u_j]), then returns Dσ(a[u_i]). This is defined also on raw
terms or inadmissible indices, but only admitted branches have claims
about the conventional order. -/
def fundBranch : Term → FundIndex → Term
  | .zero,_ => .zero
  | .cons i a (.cons j b t),z => .cons i a (fundBranch (.cons j b t) z)
  | .cons 0 .zero .zero,_ => .zero
  | .cons (_+1) .zero .zero,z => z.principal
  | .cons i (.cons j b t) .zero,z =>
    let a := Term.cons j b t
    match fundDomain a with
    | .empty => .zero
    | .successor => rawRepeat i (fundBranch a (.num 0)) (z.number+1)
    | .numeric => D i (fundBranch a z)
    | .high μ =>
      if μ<i then D i (fundBranch a z)
      else
        let u := Nat.rec (highSeed μ) (fun _ u => D μ (fundBranch a (.high u))) z.number
        D i (fundBranch a (.high u))
termination_by t _ => sizeOf t
decreasing_by all_goals (simp; omega)

theorem nonzeroDomain {t : Term} (h : t≠.zero) : fundDomain t≠.empty := by
  induction t with
  | zero => contradiction
  | cons i a t ia it =>
    cases t with
    | cons j b t => exact it (by intro e; cases e)
    | zero =>
      cases a with
      | zero => cases i <;> simp [fundDomain]
      | cons j b t =>
        have hne := ia (by intro e;cases e)
        rw [fundDomain]
        cases hd : fundDomain (.cons j b t) with
        | empty => exact False.elim (hne hd)
        | successor | numeric => simp [FundDomain.collapse]
        | high μ =>
          simp only [FundDomain.collapse]
          split <;> simp

theorem defaultAdmitted {t : Term} (h : t≠.zero) :
    (fundDomain t).admits (fundDomain t).default := by
  have hne := nonzeroDomain h
  cases hd : fundDomain t with
  | empty => exact False.elim (hne hd)
  | successor | numeric => trivial
  | high μ => cases μ <;> exact ⟨_,rfl⟩

theorem rawRepeatOne (i : Nat) (a : Term) : rawRepeat i a 1=D i a := rfl

/-- The weighted terminating default deletion above is literally the
selected fundamental branch, including the collapsed high branch zero. -/
theorem fundDefaultExact (t : Term) : fundBranch t (fundDomain t).default=defaultStep t := by
  induction t with
  | zero => simp [fundBranch,fundDomain,defaultStep]
  | cons i a t ia it =>
    cases t with
    | cons j b t =>
      rw [fundBranch,fundDomain,defaultStep,it]
    | zero =>
      cases a with
      | zero => cases i <;> simp [fundBranch,fundDomain,FundDomain.default,FundIndex.principal,defaultStep]
      | cons j b t =>
        have hne := nonzeroDomain (t:=.cons j b t) (by intro e;cases e)
        rw [fundBranch,fundDomain,defaultStep]
        cases hd : fundDomain (.cons j b t) with
        | empty => exact False.elim (hne hd)
        | successor =>
          simp only [FundDomain.collapse,FundDomain.default,FundIndex.number,rawRepeatOne,Nat.zero_add]
          simpa only [hd,FundDomain.default] using congrArg (D i) ia
        | numeric =>
          simp only [FundDomain.collapse,FundDomain.default]
          simpa only [hd,FundDomain.default] using congrArg (D i) ia
        | high μ =>
          by_cases hh : μ<i
          · simp only [FundDomain.collapse,hh,↓reduceIte,FundDomain.default]
            simpa only [hd,FundDomain.default] using congrArg (D i) ia
          · simp only [FundDomain.collapse,hh,↓reduceIte,FundDomain.default,FundIndex.number]
            change D i (fundBranch (.cons j b t) (.high (highSeed μ)))=D i (defaultStep (.cons j b t))
            simpa only [hd,FundDomain.default] using congrArg (D i) ia

theorem seedPrincipal (μ : Nat) : ∃ a, highSeed μ=D μ a := by
  cases μ <;> exact ⟨_,rfl⟩

theorem collapsedIterPrincipal (μ : Nat) (a : Term) (n : Nat) :
    ∃ b, Nat.rec (highSeed μ) (fun _ u => D μ (fundBranch a (.high u))) n = D μ b := by
  cases n with
  | zero => exact seedPrincipal μ
  | succ n => exact ⟨_,rfl⟩

/-- Every admitted raw branch is a strict syntactic predecessor. This is
a local relation, not a claim that the raw lexicographic order is
well-founded; only legal terms have that global order proof. -/
theorem fundBranchStrict (t : Term) (z : FundIndex) (h : (fundDomain t).admits z) :
    LT (fundBranch t z) t := by
  induction t generalizing z with
  | zero => exact False.elim h
  | cons i a t ia it =>
    cases t with
    | cons j b t =>
      rw [fundBranch]
      exact .tail (it z h)
    | zero =>
      cases a with
      | zero =>
        cases i with
        | zero =>
          rw [fundBranch]
          exact .zero
        | succ i =>
          cases z with
          | num n => exact False.elim h
          | high u =>
            obtain ⟨b,rfl⟩ := h
            rw [fundBranch]
            exact .index (Nat.lt_succ_self i)
      | cons j b t =>
        rw [fundBranch]
        rw [fundDomain] at h
        cases hd : fundDomain (.cons j b t) with
        | empty => rw [hd] at h; exact False.elim h
        | successor =>
          rw [hd] at h
          cases z with
          | high u => exact False.elim h
          | num n =>
            change LT (rawRepeat i (fundBranch (.cons j b t) (.num 0)) (n+1)) _
            apply LT.arg
            apply ia
            rw [hd]
            rfl
        | numeric =>
          rw [hd] at h
          apply LT.arg
          apply ia
          rw [hd]
          exact h
        | high μ =>
          rw [hd] at h
          by_cases hh : μ<i
          · simp only [hh,↓reduceIte]
            apply LT.arg
            apply ia
            rw [hd]
            exact (by simpa only [FundDomain.collapse,hh,↓reduceIte] using h)
          · simp only [hh,↓reduceIte]
            cases z with
            | high u =>
              simp [FundDomain.collapse,hh,FundDomain.admits] at h
            | num n =>
              apply LT.arg
              apply ia
              rw [hd]
              exact collapsedIterPrincipal μ (.cons j b t) n

#print axioms fundBranchStrict
#print axioms nonzeroDomain
#print axioms fundDefaultExact

end ParameterFreeReaders.Buchholz
