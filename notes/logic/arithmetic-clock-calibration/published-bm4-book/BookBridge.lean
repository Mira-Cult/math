import BookModel
import Z2BM4.Source.Foundation.BMS.WellFoundedness
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000



namespace LegacySeed
open Z2LexicalBM4Shadow Z2LexicalClosedBookBM4 Z2LexicalCanonicalBootWorld
open Z2LexicalBM4PeelInvariant (supportHeight_ge)

def One (y x : Matrix) : Prop := ∃ n, Path x [n] y

theorem starts {a b : Matrix} {word : List Nat} (p : Path a word b) :
    validMatrix a = true := by
  cases p with
  | nil ok => exact ok
  | step ok _ _ => exact ok

theorem suffix {a b : Matrix} {word : List Nat}
    (ha : Acc Strict a) (p : Path a word b) : Acc Strict b := by
  by_cases e : word = []
  · subst word
    cases p
    exact ha
  · exact ha.inv ⟨word,e,p⟩

theorem strictOfOne {a : Matrix} (ha : Acc One a) : Acc Strict a := by
  induction ha with
  | intro a _ ih =>
    constructor
    rintro b ⟨word,ne,p⟩
    cases p with
    | nil _ => exact (ne rfl).elim
    | @step a n ns b ok changed tail =>
      have h : One (expand a n) a := ⟨n,.step ok changed (.nil (starts tail))⟩
      exact suffix (ih _ h) tail

theorem oneOfStrict {a : Matrix} (ha : Acc Strict a) : Acc One a := by
  induction ha with
  | intro a _ ih =>
    constructor
    rintro b ⟨n,p⟩
    exact ih _ ⟨[n],by simp,p⟩

theorem strictIffOne (a : Matrix) : Acc Strict a ↔ Acc One a :=
  ⟨oneOfStrict,strictOfOne⟩

theorem seedValid (h : Nat) : validMatrix (seed (h+1)) = true := by
  have hp : (List.replicate (h+1) 1)[h]? = some (1 : Nat) := by simp
  have hl := supportHeight_ge hp (by decide : 1 ≠ 0)
  let n := max (max 0 (supportHeight (List.replicate (h+1) 0)))
    (supportHeight (List.replicate (h+1) 1))
  have long : h+1 ≤ n := Nat.le_trans hl (Nat.le_max_right _ _)
  have tr : trim (seed (h+1)) = seed (h+1) := by
    change [(List.replicate (h+1) 0).take n, (List.replicate (h+1) 1).take n] = _
    rw [List.take_of_length_le (by simpa using long),List.take_of_length_le (by simpa using long)]
    rfl
  have rect : rectangular (seed (h+1)) = true := by simp [rectangular,seed]
  simp [validMatrix,tr,rect]

theorem literal (V : Nat) : (initial V).matrix = expand (seed (V+3)) (V+2) := rfl

theorem next {a : Matrix} (ha : Acc Strict a) (ok : validMatrix a = true)
    (n : Nat) : Acc Strict (expand a n) := by
  by_cases h : a = expand a n
  · rw [← h]; exact ha
  by_cases hv : validMatrix (expand a n) = true
  · exact ha.inv ⟨[n],by simp,.step ok h (.nil hv)⟩
  · constructor
    rintro b ⟨w,_,p⟩
    exact (hv (starts p)).elim

theorem fixed (V : Nat) (raw : Acc One (seed (V+3))) :
    Acc Strict (initial V).matrix := by
  rw [literal]
  exact next (strictOfOne raw) (seedValid (V+2)) _

/-- The imported relation can live on a domain of generated arrays.
    No simulation is required on malformed matrices outside the image. -/
theorem pull {X : Type} {R : X → X → Prop} {T : X → Matrix → Prop}
    (step : ∀ {x a b}, T x a → One b a → ∃ y, R y x ∧ T y b)
    {x : X} (acc : Acc R x) {a : Matrix} (rel : T x a) : Acc One a := by
  induction acc generalizing a with
  | intro x _ ih =>
    constructor
    intro b one
    obtain ⟨y,lt,t⟩ := step rel one
    exact ih y lt t

theorem viaGenerated {X : Type} {R : X → X → Prop} {T : X → Matrix → Prop}
    (wf : WellFounded R)
    (base : ∀ h, ∃ x, T x (seed (h+3)))
    (step : ∀ {x a b}, T x a → One b a → ∃ y, R y x ∧ T y b)
    (V : Nat) : Acc Strict (initial V).matrix := by
  obtain ⟨x,h⟩ := base V
  exact fixed V (pull step (wf.apply x) h)

#print axioms strictIffOne
#print axioms fixed
#print axioms viaGenerated
end LegacySeed

namespace LegacySeed
open Z2LexicalBM4Shadow
open Z2LexicalBM4ShadowTotal (parent_spec)
open Z2LexicalClosedBookBM4 Z2LexicalCanonicalBootWorld
namespace Raw

private theorem foldHeight (xs : List Nat) (b a : Nat) (h : a ≤ b) :
    (xs.zipIdx b).foldl (fun h (v,k) => if v == 0 then h else k+1) a =
      if YesMetaZFC.BMS.supportHeight xs = 0 then a else b + YesMetaZFC.BMS.supportHeight xs := by
  induction xs generalizing b a with
  | nil => rfl
  | cons v xs ih =>
    rw [List.zipIdx_cons, List.foldl_cons, YesMetaZFC.BMS.supportHeight_cons_l]
    have next : (if v == 0 then a else b+1) ≤ b+1 := by split <;> omega
    rw [ih (b+1) _ next]
    by_cases small : YesMetaZFC.BMS.supportHeight xs = 0 <;>
      by_cases zero : v = 0 <;> simp [small,zero] <;> omega

theorem support (xs : List Nat) : supportHeight xs = YesMetaZFC.BMS.supportHeight xs := by
  unfold supportHeight
  rw [foldHeight xs 0 0 (Nat.le_refl _)]
  by_cases h : YesMetaZFC.BMS.supportHeight xs = 0 <;> simp [h]

theorem trimEq (a : Matrix) : trim a = YesMetaZFC.BMS.trimZeroRows a := by
  simp only [trim, YesMetaZFC.BMS.trimZeroRows, YesMetaZFC.BMS.trimHeight, support]

theorem search (n : Nat) (p : Nat → Bool) :
    greatestBelow p n = YesMetaZFC.BMS.greatestBelow? n p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [greatestBelow, YesMetaZFC.BMS.greatestBelow?, ih]

theorem chain (p : Nat → Option Nat) (z n : Nat) :
    ancestors p z n = YesMetaZFC.BMS.ancestorChain p z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    cases e : p z <;> simp [ancestors, YesMetaZFC.BMS.ancestorChain, e, ih]

theorem parentEq (a : Matrix) (r : Nat) : parent a r = YesMetaZFC.BMS.parent r a := by
  induction r with
  | zero =>
    funext z
    simp only [parent, YesMetaZFC.BMS.parent, search, entryLt, entry, YesMetaZFC.BMS.entry?]
    apply congrArg (fun f : Nat → Bool =>
      if z < a.length then YesMetaZFC.BMS.greatestBelow? z f else none)
    funext i
    cases (a[i]?.bind fun xs => xs[0]?) <;> cases (a[z]?.bind fun xs => xs[0]?) <;> rfl
  | succ r ih =>
    funext z
    simp only [parent, YesMetaZFC.BMS.parent, search, chain, ih, entryLt, entry, YesMetaZFC.BMS.entry?]
    apply congrArg (fun f : Nat → Bool =>
      if z < a.length then YesMetaZFC.BMS.greatestBelow? z f else none)
    funext i
    cases (a[i]?.bind fun xs => xs[r+1]?) <;> cases (a[z]?.bind fun xs => xs[r+1]?) <;> rfl

theorem ancEq (a : Matrix) (k i z : Nat) : ancestor a k i z = YesMetaZFC.BMS.isAncestor a k i z := by
  simp only [ancestor, YesMetaZFC.BMS.isAncestor, chain, parentEq]

private theorem rows {a : Matrix} {r b z : Nat} (h : parent a r z = some b) :
    ∃ f l, a[b]? = some f ∧ a[z]? = some l ∧ r < f.length ∧ r < l.length := by
  have hlt := (parent_spec h).2
  cases hf : a[b]? with
  | none => simp [entryLt,entry,hf] at hlt
  | some f =>
    cases hl : a[z]? with
    | none =>
      cases h : f[r]? <;> simp [entryLt,entry,hf,hl,h] at hlt
    | some l =>
      refine ⟨f,l,rfl,rfl,?_,?_⟩
      · apply Nat.lt_of_not_ge
        intro notF
        have ht : f[r]? = none := List.getElem?_eq_none notF
        simp [entryLt,entry,hf,hl,ht] at hlt
      · apply Nat.lt_of_not_ge
        intro notL
        have ht : l[r]? = none := List.getElem?_eq_none notL
        cases h : f[r]? <;> simp [entryLt,entry,hf,hl,h,ht] at hlt

theorem copyEq {a : Matrix} {r b z : Nat} (h : parent a r z = some b) (j : Nat) :
    YesMetaZFC.BMS.copyBlock a (YesMetaZFC.BMS.slice a b (z-b)) r b j (a[z]?.getD []) =
     (block a b z).zipIdx.map fun (col,t) =>
        col.zipIdx.map fun (x,k) =>
          if k < r && (t == 0 || ancestor a k b (b+t)) then
            x + j * (digit a z k - digit a b k)
          else x := by
  obtain ⟨f,l,hf,hl,rf,rl⟩ := rows h
  have nz : z-b ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (parent_spec h).1)
  simp only [YesMetaZFC.BMS.copyBlock, YesMetaZFC.BMS.slice, block,
    List.head?_take, nz, ite_false, List.head?_drop, hf, hl, Option.getD_some, List.mapIdx_eq_zipIdx_map]
  apply List.map_congr_left
  rintro ⟨col,t⟩ _
  apply List.map_congr_left
  rintro ⟨x,k⟩ _
  by_cases low : k < r
  · have fk := List.getElem?_eq_getElem (Nat.lt_trans low rf)
    have lk := List.getElem?_eq_getElem (Nat.lt_trans low rl)
    simp [YesMetaZFC.BMS.ascending, low, ancEq, fk, lk, digit, entry, hf, hl]
  · simp [YesMetaZFC.BMS.ascending, low]

theorem expandEq (a : Matrix) (n : Nat) : expand a n = YesMetaZFC.BMS.expand a n := by
  cases len : a.length with
  | zero =>
    have h : a = [] := List.length_eq_zero_iff.mp len
    subst a
    rfl
  | succ z =>
    have hz : z < a.length := by omega
    have atZ := List.getElem?_eq_getElem hz
    simp only [expand, YesMetaZFC.BMS.expand, YesMetaZFC.BMS.expandRaw, len,
      Nat.add_sub_cancel, YesMetaZFC.BMS.maximalParentRow, topAt, atZ,
      Option.map_some, Option.getD_some, ← parentEq, ← search]
    cases rr : greatestBelow (fun k => (parent a k z).isSome) a[z].length with
    | none => simp [rr,trimEq]
    | some r =>
      cases pp : parent a r z with
      | none => simp [rr,pp,trimEq]
      | some b =>
        have cp : ∀ j, YesMetaZFC.BMS.copyBlock a (YesMetaZFC.BMS.slice a b (z-b)) r b j a[z] =
            (block a b z).zipIdx.map fun (col,t) =>
               col.zipIdx.map fun (x,k) =>
                 if k < r && (t == 0 || ancestor a k b (b+t)) then
                   x + j * (digit a z k - digit a b k)
                 else x := by
          intro j
          simpa only [atZ,Option.getD_some] using copyEq pp j
        simp [rr,pp,trimEq,cp]

#print axioms expandEq
end Raw
end LegacySeed

namespace LegacySeed
open Z2LexicalBM4Shadow Z2LexicalClosedBookBM4 Z2LexicalCanonicalBootWorld
open YesMetaZFC.BMS (Generated validSeed)
open YesMetaZFC.BMS.StabilityFrame

def tracks (g : GeneratedArray) (m : Matrix) : Prop := g.1.raw = m

theorem baseArray (h : Nat) : ∃ x, tracks x (seed (h+3)) :=
  ⟨⟨validSeed (h+3),.seed (h+3)⟩,rfl⟩

theorem oneArray {x : GeneratedArray} {a b : Matrix} (hx : tracks x a)
    (edge : One b a) : ∃ y, GeneratedStrictDescent y x ∧ tracks y b := by
  obtain ⟨n,p⟩ := edge
  cases p with
  | step _ changed trail =>
    cases trail
    have equal : (x.val.expand n).raw = expand a n := by
      rw [YesMetaZFC.BMS.ValidArray.raw_expand, Raw.expandEq, show x.val.raw = a from hx]
    refine ⟨⟨x.val.expand n, .expand x.property n⟩, Relation.TransGen.single ?_, equal⟩
    refine ⟨⟨n,rfl⟩,?_⟩
    intro bad
    exact changed ((show x.val.raw = a from hx).symm.trans
      ((congrArg (fun arr : YesMetaZFC.BMS.ValidArray => arr.raw) bad.symm).trans equal))

theorem fromUpstream
    (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (V : Nat) : Acc Strict (initial V).matrix :=
  viaGenerated wo.wellFounded baseArray oneArray V

#print axioms oneArray
#print axioms fromUpstream
end LegacySeed
