import OrdinalAnalysisExamples.DiagonalTreePR

/-! Full rooted tree with odd explicit finite chains. The rank proof
counts actual legal children, not a bounded simulation horizon. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace OrdinalProperties.Diagonal
open Ordinal Order

inductive TreeNode where
  | root
  | even (x : Node)
  | odd (e depth : Nat)
  deriving DecidableEq

def treeCode : TreeNode → Nat
  | .root => 0
  | .even x => encodeNode x
  | .odd e k => Nat.pair (2*e+1) k+1

def treeLegal (A : Target) : TreeNode → Prop
  | .root => True
  | .even x => valid actualReceipts A encodeNode x
  | .odd e k => k ≤ e

def treeChild (A : Target) : TreeNode → TreeNode → Prop
  | .even x,.root => x.packets = []
  | .odd _ k,.root => k=0
  | .even x,.even y => edge actualReceipts A encodeNode x y
  | .odd e k,.odd f l => e=f ∧ k=l+1 ∧ l<f
  | _,_ => False

theorem evenAcc (A : Target) (x : Node) : Acc (treeChild A) (.even x) := by
  induction accessible actualReceipts A encodeNode x with
  | intro x _ ih =>
    constructor
    intro y hy
    cases y with
    | root => contradiction
    | odd => contradiction
    | even z => exact ih z hy

theorem oddAcc (A : Target) (e k : Nat) : Acc (treeChild A) (.odd e k) := by
  suffices aux : ∀ n k, e-k = n → Acc (treeChild A) (.odd e k) by exact aux _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k eq
    constructor
    intro y hy
    cases y with
    | root => contradiction
    | even => contradiction
    | odd f l =>
      obtain ⟨ef,lk,lt⟩ := hy
      subst f
      subst l
      exact ih (e-(k+1)) (by omega) (k+1) rfl

theorem treeWF (A : Target) : WellFounded (treeChild A) := by
  constructor
  intro x
  cases x with
  | even p => exact evenAcc A p
  | odd e k => exact oddAcc A e k
  | root =>
    constructor
    intro y h
    cases y with
    | root => contradiction
    | even p => exact evenAcc A p
    | odd e k => exact oddAcc A e k

theorem uniqueNonrootChild (A : Target) {p x y : TreeNode} (nr : p ≠ .root)
    (hx : treeChild A x p) (hy : treeChild A y p) : x=y := by
  cases p with
  | root => contradiction
  | even q =>
    cases x <;> cases y <;> try contradiction
    congr 1
    exact childUnique actualReceipts A encodeNode hx hy
  | odd e k =>
    cases x <;> cases y <;> try contradiction
    rename_i a b c d
    obtain ⟨rfl,rfl,_⟩ := hx
    obtain ⟨rfl,rfl,_⟩ := hy
    rfl

theorem nonrootRankFinite (A : Target) :
    letI := treeWF A
    ∀ x, x ≠ .root → ∃ n : Nat, WellFounded.rank (treeChild A) x = n := by
  letI := treeWF A
  intro x
  induction x using (treeWF A).induction with
  | h x ih =>
    intro nr
    by_cases has : ∃ y, treeChild A y x
    · obtain ⟨y,hy⟩ := has
      have ne : y ≠ .root := by rintro rfl; cases x <;> contradiction
      obtain ⟨n,hn⟩ := ih y hy ne
      refine ⟨n+1,?_⟩
      rw [WellFounded.rank_eq]
      have eq : (⨆ a : {a // treeChild A a x}, Order.succ (WellFounded.rank (treeChild A) a.val)) =
          Order.succ (WellFounded.rank (treeChild A) y) := by
        apply le_antisymm
        · apply Ordinal.iSup_le
          intro a
          rw [uniqueNonrootChild A nr a.property hy]
        · exact Ordinal.le_iSup (fun a : {a // treeChild A a x} =>
            Order.succ (WellFounded.rank (treeChild A) a.val)) ⟨y,hy⟩
      rw [eq,hn,Nat.cast_succ]
      rfl
    · refine ⟨0,?_⟩
      rw [WellFounded.rank_eq,Nat.cast_zero]
      exact (Ordinal.iSup_eq_zero_iff).mpr (fun y => False.elim (has ⟨y.val,y.property⟩))

theorem oddRank (A : Target) (e k : Nat) :
    letI := treeWF A
    WellFounded.rank (treeChild A) (TreeNode.odd e k) = ↑(e-k) := by
  letI := treeWF A
  suffices aux : ∀ n k, e-k = n → WellFounded.rank (treeChild A) (.odd e k) = n by
    exact aux _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k eq
    by_cases lt : k<e
    · have h : treeChild A (.odd e (k+1)) (.odd e k) := ⟨rfl,rfl,lt⟩
      have rank := ih (e-(k+1)) (by omega) (k+1) rfl
      rw [WellFounded.rank_eq]
      have u : (⨆ a : {a // treeChild A a (.odd e k)}, Order.succ (WellFounded.rank (treeChild A) a.val)) =
          Order.succ (WellFounded.rank (treeChild A) (.odd e (k+1))) := by
        apply le_antisymm
        · apply Ordinal.iSup_le
          intro a
          rw [uniqueNonrootChild A (by simp) a.property h]
        · exact Ordinal.le_iSup (fun a : {a // treeChild A a (.odd e k)} =>
            Order.succ (WellFounded.rank (treeChild A) a.val)) ⟨_,h⟩
      rw [u,rank]
      have en : e-(k+1)+1=n := by omega
      rw [← en,Nat.cast_succ]
      rfl
    · have zn : n=0 := by omega
      rw [WellFounded.rank_eq,zn,Nat.cast_zero]
      apply (Ordinal.iSup_eq_zero_iff).mpr
      intro a
      cases h : a.val with
      | root => have := a.property; rw [h] at this; contradiction
      | even => have := a.property; rw [h] at this; contradiction
      | odd f l =>
        have hp := a.property
        rw [h] at hp
        obtain ⟨rfl,_,bad⟩ := hp
        exact False.elim (lt bad)

theorem rootRank (A : Target) :
    letI := treeWF A
    WellFounded.rank (treeChild A) TreeNode.root = ω := by
  letI := treeWF A
  rw [WellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    have nr : x.val ≠ .root := by
      rintro e
      have p := x.property
      rw [e] at p; contradiction
    obtain ⟨n,eq⟩ := nonrootRankFinite A x.val nr
    rw [eq]
    exact (Order.succ_le_iff).mpr (natCast_lt_omega0 n)
  · apply omega0_le.mpr
    intro n
    have h : treeChild A (.odd n 0) .root := rfl
    have ge := Ordinal.le_iSup (fun a : {a // treeChild A a .root} =>
        Order.succ (WellFounded.rank (treeChild A) a.val)) ⟨_,h⟩
    rw [oddRank] at ge
    exact (Order.le_succ _).trans (by simpa using ge)

/-- Any computable numerical decreasing labeller on all actual legal
nodes restricts to a forbidden label on the program-indexed branches. -/
theorem noTreeLabel (A : Target) (f : Nat → Nat) (cf : Computable f)
    (legal : ∀ x, treeLegal A x → A.legal (f (treeCode x))=true)
    (drop : ∀ x y, treeChild A y x → treeLegal A x → treeLegal A y →
      A.less (f (treeCode y)) (f (treeCode x))=true) : False := by
  apply actualNoLabel A encodeNode f cf
  · exact fun x hx => legal (.even x) hx
  · intro x y e
    have hy := (childResult actualReceipts A encodeNode e)
    obtain ⟨i,a,old,eq,hx,_,_,_,_⟩ := hy
    have ox : valid actualReceipts A encodeNode x := by simp [valid,hx]
    have oy : valid actualReceipts A encodeNode y := e.choose_spec.2
    exact drop (.even x) (.even y) e ox oy

#print axioms rootRank
#print axioms noTreeLabel
end OrdinalProperties.Diagonal
