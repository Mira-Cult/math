import ArithmeticCalculus.Embedding

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourceScopeDemand
open Z3Source

structure Need where
  tagged : Bool
  width : Nat
  depth : Nat → Nat

def Fits (c : Ctx) (d : Need) : Prop :=
  d.tagged = true ∧ d.width ≤ c.length ∧ ∀ j, d.depth j ≤ c.getD j 0

def empty : Need := ⟨true,0,fun _ => 0⟩
def both (a b : Need) : Need :=
  ⟨a.tagged && b.tagged,max a.width b.width,fun j => max (a.depth j) (b.depth j)⟩
def sort (s : SortTy) : Need := ⟨true,s.level+1,fun _ => 0⟩
def var (s : SortTy) (i : Nat) : Need :=
  ⟨true,s.level+1,fun j => if j=s.level then i+1 else 0⟩
def tag (b : Bool) : Need := ⟨b,0,fun _ => 0⟩

def under (s : SortTy) (a : Need) : Need :=
  ⟨a.tagged,max (s.level+1) a.width,fun j => if j=s.level then a.depth j-1 else a.depth j⟩

theorem bothFits (c : Ctx) (a b : Need) : Fits c (both a b) ↔ Fits c a ∧ Fits c b := by
  constructor
  · rintro ⟨h,w,d⟩
    change a.tagged && b.tagged = true at h
    have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have ⟨w₁,w₂⟩ := Nat.max_le.mp w
    exact ⟨⟨h₁,w₁,fun j => (Nat.max_le.mp (d j)).1⟩,⟨h₂,w₂,fun j => (Nat.max_le.mp (d j)).2⟩⟩
  · rintro ⟨⟨h,w,d⟩,⟨h',w',d'⟩⟩
    exact ⟨Bool.and_eq_true_iff.mpr ⟨h,h'⟩,Nat.max_le.mpr ⟨w,w'⟩,fun j => Nat.max_le.mpr ⟨d j,d' j⟩⟩

theorem emptyFits (c : Ctx) : Fits c empty := ⟨rfl,Nat.zero_le _,fun _ => Nat.zero_le _⟩
theorem tagFits (c : Ctx) (b : Bool) : Fits c (tag b) ↔ b=true :=
  ⟨fun h => h.1,fun h => ⟨h,Nat.zero_le _,fun _ => Nat.zero_le _⟩⟩

theorem sortFits (c : Ctx) (s : SortTy) : Fits c (sort s) ↔ c.allows s=true := by
  simp [Fits,sort,Ctx.allows]
  omega

theorem varFits (c : Ctx) (s : SortTy) (i : Nat) :
    Fits c (var s i) ↔ (c.allows s && decide (i < c.depth s))=true := by
  simp only [Fits,var,true_and,Bool.and_eq_true_iff,decide_eq_true_eq,Ctx.depth, Ctx.allows]
  constructor
  · intro ⟨w,d⟩
    have exactD := d s.level
    rw [ite_eq_left rfl] at exactD
    exact ⟨Nat.lt_of_succ_le w,decide_eq_true (Nat.lt_of_succ_le exactD)⟩
  · intro ⟨w,d⟩
    refine ⟨by omega,?_⟩
    intro j
    by_cases h : j=s.level
    · subst j
      simpa using Nat.succ_le_of_lt (of_decide_eq_true d)
    · simp [h]

theorem bump (c : Ctx) (i j : Nat) (allowed : i<c.length) :
    (incAt i c).getD j 0 = c.getD j 0 + if j=i then 1 else 0 := by
  induction c generalizing i j with
  | nil => simp at allowed
  | cons x xs ih =>
    cases i with
    | zero => cases j <;> simp [incAt,List.getD]
    | succ i =>
      cases j with
      | zero => simp [incAt,List.getD]
      | succ j =>
        simp only [List.length_cons,Nat.succ_lt_succ_iff] at allowed
        simpa [incAt,List.getD] using ih i j allowed

theorem bindFits (c : Ctx) (s : SortTy) (a : Need) :
    Fits c (under s a) ↔ c.allows s=true ∧ Fits (c.push s) a := by
  constructor
  · rintro ⟨tagged,wide,ds⟩
    have ⟨hs,wa⟩ := Nat.max_le.mp wide
    have ix : s.level<c.length := by omega
    refine ⟨by simp [Ctx.allows,ix],⟨tagged,by simpa [Ctx.push_length] using wa,?_⟩⟩
    intro j
    have h := ds j
    change (if j=s.level then a.depth j-1 else a.depth j) ≤ c.getD j 0 at h
    rw [Ctx.push,bump c s.level j ix]
    by_cases eq : j=s.level
    · subst j
      simp at h ⊢ <;> omega
    · simpa [eq] using h
  · rintro ⟨hs,tagged,wa,ds⟩
    have ix : s.level<c.length := by simpa [Ctx.allows] using hs
    refine ⟨tagged,Nat.max_le.mpr ⟨by omega,by simpa [Ctx.push_length] using wa⟩,?_⟩
    intro j
    have h := ds j
    rw [Ctx.push,bump c s.level j ix] at h
    change (if j=s.level then a.depth j-1 else a.depth j) ≤ c.getD j 0
    by_cases eq : j=s.level
    · subst j
      simp at h ⊢ <;> omega
    · simpa [eq] using h

def num : NumTm → Need
  | .var i => var .nat i
  | .zero => sort .nat
  | .succ a => num a
  | .add a b | .mul a b => both (num a) (num b)

def tm : Tm → Need
  | .num a => num a
  | .setVar s i => var (.set s) i

def member (t : Tm) (s : SortTy) := both (tm t) (tag (decide (t.ty=s)))

def formula : Fm → Need
  | .bot => empty
  | .eq s x y => both (sort s) (both (member x s) (member y s))
  | .mem s x y => both (sort (.set s)) (both (member x s) (member y (.set s)))
  | .neg a => formula a
  | .imp a b | .and a b | .or a b => both (formula a) (formula b)
  | .all s a | .ex s a => under s (formula a)

theorem numExact (c : Ctx) (a : NumTm) : Fits c (num a) ↔ a.wf c=true := by
  induction a <;> simp [num,NumTm.wf,bothFits,varFits,sortFits] <;> simp_all

theorem tmExact (c : Ctx) (a : Tm) : Fits c (tm a) ↔ a.wf c=true := by
  cases a <;> simp [tm,Tm.wf,numExact,varFits]

theorem haveExact (c : Ctx) (a : Tm) (s : SortTy) : Fits c (member a s) ↔ a.has c s=true := by
  simp [member,Tm.has,bothFits,tagFits,tmExact]

theorem formulaExact (c : Ctx) (a : Fm) : Fits c (formula a) ↔ a.wf c=true := by
  induction a generalizing c <;> simp [formula,Fm.wf,bothFits,sortFits,haveExact,bindFits,
    emptyFits,and_assoc] <;> simp_all

def Supported (a : Need) : Prop := ∀ j, a.width ≤ j → a.depth j = 0

theorem bothSupported {a b : Need} (ha : Supported a) (hb : Supported b) : Supported (both a b) := by
  intro j h
  obtain ⟨ha',hb'⟩ := Nat.max_le.mp h
  change max (a.depth j) (b.depth j) = 0
  simp [ha j ha',hb j hb']

theorem varSupported (s : SortTy) (i : Nat) : Supported (var s i) := by
  intro j h
  have ne : j ≠ s.level := by
    change s.level+1 ≤ j at h
    omega
  simp [var,ne]

theorem bindSupported {a : Need} (s : SortTy) (h : Supported a) : Supported (under s a) := by
  intro j w
  obtain ⟨_,w⟩ := Nat.max_le.mp w
  simp [under,h j w]

theorem numSupported (a : NumTm) : Supported (num a) := by
  induction a with
  | var i => exact varSupported .nat i
  | zero => exact fun _ _ => rfl
  | succ a ih => exact ih
  | add a b ih jh | mul a b ih jh => exact bothSupported ih jh

theorem tmSupported (a : Tm) : Supported (tm a) := by
  cases a <;> first | exact numSupported _ | exact varSupported _ _

theorem memberSupported (a : Tm) (s : SortTy) : Supported (member a s) :=
  bothSupported (tmSupported a) (fun _ _ => rfl)

theorem formulaSupported (a : Fm) : Supported (formula a) := by
  induction a with
  | bot => exact fun _ _ => rfl
  | eq s x y =>
    exact bothSupported (show Supported (sort s) from fun _ _ => rfl) (bothSupported (memberSupported x s) (memberSupported y s))
  | mem s x y =>
    exact bothSupported (show Supported (sort (.set s)) from fun _ _ => rfl) (bothSupported (memberSupported x s) (memberSupported y (.set s)))
  | neg a ih => exact ih
  | imp a b ih jh | and a b ih jh | or a b ih jh => exact bothSupported ih jh
  | all s a ih | ex s a ih => exact bindSupported s ih

theorem finiteExact (c : Ctx) (a : Fm) :
    a.wf c=true ↔ (formula a).tagged=true ∧ (formula a).width≤c.length ∧
      ∀ j, j<c.length → (formula a).depth j≤c.getD j 0 := by
  rw [← formulaExact]
  constructor
  · rintro ⟨t,w,d⟩
    exact ⟨t,w,fun j _ => d j⟩
  · rintro ⟨t,w,d⟩
    refine ⟨t,w,?_⟩
    intro j
    by_cases small : j<c.length
    · exact d j small
    · rw [formulaSupported a j (by omega)]
      exact Nat.zero_le _

#print axioms finiteExact
#print axioms formulaExact
#print axioms bindFits
end StockIndexedSourceScopeDemand
