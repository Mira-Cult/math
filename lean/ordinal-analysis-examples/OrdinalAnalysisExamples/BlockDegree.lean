import OrdinalAnalysisExamples.ComparisonPR
import OrdinalAnalysisExamples.Blocks

/-! Numeric presentation and oracle degree of the computable copy from
Article 1 theorem 4.1. The new top is stored as code zero; every finite
block code is positive. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open Aperture Bridge Code Aperture.ComputabilityBridge
open OrdinalProperties.Blocks

def blockCode (c : Blocks.Code) : Nat :=
  Nat.pair c.block (match c.slot with | none => 0 | some (i,t) => Nat.pair i t+1)+1

def blockDecode (r : Nat) : Blocks.Code :=
  let (n,s) := Nat.unpair (r-1)
  if s = 0 then ⟨n,none⟩ else ⟨n,some (Nat.unpair (s-1))⟩

theorem blockCodec (c : Blocks.Code) : blockDecode (blockCode c) = c := by
  rcases c with ⟨n,_|⟨i,t⟩⟩ <;> simp [blockCode,blockDecode]

def blockIndex (r : Nat) : Nat := (Nat.unpair (r-1)).1
def slotIndex (r : Nat) : Nat := (Nat.unpair (r-1)).2
def slotValue (r : Nat) : Nat := (Nat.unpair (slotIndex r-1)).1
def slotReceipt (r : Nat) : Nat := (Nat.unpair (slotIndex r-1)).2

theorem blockIndexPR : Primrec blockIndex :=
  Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)
theorem slotIndexPR : Primrec slotIndex :=
  Primrec.snd.comp (Primrec.unpair.comp Primrec.pred)
theorem slotValuePR : Primrec slotValue :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp slotIndexPR))
theorem slotReceiptPR : Primrec slotReceipt :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp slotIndexPR))

def effectiveEmbedding (O : Oracle) (h : Hit) : Prop :=
  ∃ f : Increasing h, TotalIn O (fun r => f.image (blockDecode r))

theorem embeddingLower {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (eff : effectiveEmbedding O h) : Decides O (fun n => ∃ t, h n t = true) := by
  obtain ⟨f,fc⟩ := eff
  apply boundDecidesEffective hp f.standard.bound
  have lastPR : Primrec (fun n : Nat => Nat.pair n 0+1) :=
    Primrec.succ.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))
  apply Nat.RecursiveIn.of_eq (comp (prim Primrec.pred) (comp fc (prim lastPR)))
  intro n
  change Part.some ((f.image (blockDecode (Nat.pair n 0+1))).pred) = _
  rw [show blockDecode (Nat.pair n 0+1) = (⟨n,none⟩ : Blocks.Code) from blockCodec ⟨n,none⟩]
  rfl

theorem startEffective {O : Oracle} {h : Hit} (w : Times h) (wc : TotalIn O w.time) :
    TotalIn O (start w) := by
  have d := binary Primrec.nat_max (prim (O:=O) Primrec.id) wc
  have d2 := comp (prim (Primrec.nat_add.comp Primrec.id (Primrec.const 2))) d
  apply Nat.RecursiveIn.of_eq (prefixSum d2)
  intro n
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [startNext,← ih]; rfl

theorem embeddingUpper {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (unique : ∀ n i j, h n i = true → h n j = true → i=j)
    (dec : Decides O (fun n => ∃ t, h n t = true)) : effectiveEmbedding O h := by
  obtain ⟨w,wc⟩ := timesOfDecision hp unique dec
  let render := fun k bval : Nat => bif slotIndex k == 0 then bval+1 else slotValue k
  have rp : Primrec₂ render :=
    Primrec.cond (Primrec.beq.comp (slotIndexPR.comp Primrec.fst) (Primrec.const 0))
      (Primrec.succ.comp Primrec.snd) (slotValuePR.comp Primrec.fst)
  have bc : TotalIn O w.bound.value := binary Primrec.nat_max (prim Primrec.id) wc
  have ofc := binary rp (prim (O:=O) Primrec.id) (comp bc (prim blockIndexPR))
  have startc := comp (startEffective w wc) (prim blockIndexPR)
  refine ⟨iso w,?_⟩
  apply Nat.RecursiveIn.of_eq (binary Primrec.nat_add startc ofc)
  intro k
  change Part.some (start w (blockIndex k) + render k (w.bound.value (blockIndex k))) =
    Part.some (position w (blockDecode k))
  congr 1
  unfold render blockIndex blockDecode slotIndex slotValue position
  by_cases e : (Nat.unpair (k-1)).2 = 0 <;> simp [e,offset,slotIndex]

theorem embeddingDegree {C : Nat → Prop} (re : REPred C) :
    ∃ h : Hit, Primrec₂ h ∧ (∀ n, C n ↔ ∃ t, h n t = true) ∧
      ∀ O : Oracle, effectiveEmbedding O h ↔ Decides O C := by
  obtain ⟨h,hp,iff,unique,_⟩ := enumerableFirstHit re
  refine ⟨h,hp,iff,fun O => ⟨?_,?_⟩⟩
  · intro f
    obtain ⟨d,hd,ok⟩ := embeddingLower hp f
    exact ⟨d,hd,fun n => (ok n).trans (iff n).symm⟩
  · rintro ⟨d,hd,ok⟩
    exact embeddingUpper hp unique ⟨d,hd,fun n => (ok n).trans (iff n)⟩

def rawLegal (h : Hit) (r : Nat) : Bool :=
  bif r == 0 then true else bif slotIndex r == 0 then true else
    bif slotValue r ≤ blockIndex r then slotReceipt r == 0
    else (slotValue r ≤ slotReceipt r) && h (blockIndex r) (slotReceipt r)

def rawLess (r s : Nat) : Bool :=
  bif r == 0 then false else bif s == 0 then true else
  (blockIndex r < blockIndex s) ||
    ((blockIndex r == blockIndex s) &&
      ((slotIndex r != 0) && ((slotIndex s == 0) || slotValue r < slotValue s)))

theorem rawLegalExact (h : Hit) (c : Blocks.Code) :
    rawLegal h (blockCode c) = true ↔ legal h c := by
  rcases c with ⟨n,_|⟨j,t⟩⟩
  · simp [rawLegal,blockCode,slotIndex,legal]
  · simp [rawLegal,blockCode,slotIndex,slotValue,slotReceipt,blockIndex,legal]

theorem rawLessExact (c d : Blocks.Code) :
    rawLess (blockCode c) (blockCode d) = true ↔ before c d := by
  rcases c with ⟨n,_|⟨j,t⟩⟩ <;> rcases d with ⟨m,_|⟨k,u⟩⟩ <;>
    simp [rawLess,blockCode,slotIndex,slotValue,blockIndex,before,smaller]

theorem rawLegalPR {h : Hit} (hp : Primrec₂ h) : Primrec (rawLegal h) := by
  unfold rawLegal
  let leP : Primrec₂ (fun n t : Nat => decide (n ≤ t)) := Primrec.nat_le.decide
  exact Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)) (Primrec.const true)
    (Primrec.cond (Primrec.beq.comp slotIndexPR (Primrec.const 0)) (Primrec.const true)
      (Primrec.cond (leP.comp slotValuePR blockIndexPR)
        (Primrec.beq.comp slotReceiptPR (Primrec.const 0))
        (Primrec.and.comp (leP.comp slotValuePR slotReceiptPR) (hp.comp blockIndexPR slotReceiptPR))))

theorem rawLessPR : Primrec₂ rawLess := by
  unfold Primrec₂ rawLess
  let x : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let y : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let ltP : Primrec₂ (fun n t : Nat => decide (n < t)) := Primrec.nat_lt.decide
  let sx := Primrec.beq.comp (slotIndexPR.comp x) (Primrec.const 0)
  let sy := Primrec.beq.comp (slotIndexPR.comp y) (Primrec.const 0)
  exact Primrec.cond (Primrec.beq.comp x (Primrec.const 0)) (Primrec.const false)
    (Primrec.cond (Primrec.beq.comp y (Primrec.const 0)) (Primrec.const true)
      (Primrec.or.comp (ltP.comp (blockIndexPR.comp x) (blockIndexPR.comp y))
        (Primrec.and.comp (Primrec.beq.comp (blockIndexPR.comp x) (blockIndexPR.comp y))
          (Primrec.and.comp (Primrec.not.comp sx)
            (Primrec.or.comp sy (ltP.comp (slotValuePR.comp x) (slotValuePR.comp y)))))))

theorem literalBlockPresentation {h : Hit} (hp : Primrec₂ h) :
    ∃ d : PR 1, ∃ cmp : PR 2,
      unary d 0 = 1 ∧
      (∀ c, unary d (blockCode c) = 1 ↔ legal h c) ∧
      (∀ c, test cmp (blockCode c) 0 = 1 ∧ test cmp 0 (blockCode c) = 0) ∧
      (∀ c e, test cmp (blockCode c) (blockCode e) = 1 ↔ before c e) := by
  have pd : Primrec (fun r => bif rawLegal h r then 1 else 0) :=
    Primrec.cond (rawLegalPR hp) (Primrec.const 1) (Primrec.const 0)
  have pc : Primrec₂ (fun r s => bif rawLess r s then 1 else 0) :=
    Primrec.cond rawLessPR (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr pd)
  obtain ⟨c,hc⟩ := literalPR₂ pc
  refine ⟨d,c,?_,?_,?_,?_⟩
  · rw [unary,hd]; rfl
  · intro x
    rw [unary,hd]
    change (bif rawLegal h (blockCode x) then 1 else 0) = 1 ↔ _
    simp [rawLegalExact]
  · intro x
    rw [hc,hc]
    rcases x with ⟨n,_|⟨j,t⟩⟩ <;> simp [rawLess,blockCode]
  · intro x y; rw [hc]; simp [rawLessExact]

def rawBlockLabel (h : Hit) (k : Nat) : Nat :=
  bif k % 3 == 0 then 0 else
  bif k % 3 == 1 then Nat.pair (nodeFirst k) 0+1 else
  let n := nodeFirst k
  let t := nodeSecond k
  let j := work h n t-nodeThird k
  Nat.pair n (Nat.pair j (bif j ≤ n then 0 else t)+1)+1

theorem rawBlockLabelPR {h : Hit} (hp : Primrec₂ h) : Primrec (rawBlockLabel h) := by
  unfold rawBlockLabel
  let tag := Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  let j := Primrec.nat_sub.comp ((workPR hp).comp nodeFirstPR nodeSecondPR) nodeThirdPR
  let leP : Primrec₂ (fun a b : Nat => decide (a ≤ b)) := Primrec.nat_le.decide
  let rc := Primrec.cond (leP.comp j nodeFirstPR) (Primrec.const 0) nodeSecondPR
  exact Primrec.cond (Primrec.beq.comp tag (Primrec.const 0)) (Primrec.const 0)
    (Primrec.cond (Primrec.beq.comp tag (Primrec.const 1))
      (Primrec.succ.comp (Primrec₂.natPair.comp nodeFirstPR (Primrec.const 0)))
      (Primrec.succ.comp (Primrec₂.natPair.comp nodeFirstPR
        (Primrec.succ.comp (Primrec₂.natPair.comp j rc)))))

theorem blockLabelExact (h : Hit) (x : Node) :
    rawBlockLabel h (nodeCode x) =
    (match x with | .root => 0 | _ => blockCode (Blocks.code h x)) := by
  cases x with
  | root => rfl
  | first n => simp [rawBlockLabel,firstTag,firstNode,blockCode,Blocks.code]
  | tail n t j =>
    simp [rawBlockLabel,tailTag,(tailNode n t j).1,(tailNode n t j).2.1,
      (tailNode n t j).2.2,blockCode,Blocks.code,cell]

theorem literalBlockLabel {h : Hit} (hp : Primrec₂ h) :
    ∃ f : PR 1, ∀ x, unary f (nodeCode x) =
      (match x with | .root => 0 | _ => blockCode (Blocks.code h x)) := by
  obtain ⟨f,hf⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr (rawBlockLabelPR hp))
  exact ⟨f,fun x => by rw [unary,hf]; exact blockLabelExact h x⟩

def exactBlockMark {h : Hit} (w : Times h) (k : Nat) : Option Nat :=
  if k = 0 then none else some (position w (blockDecode k))

theorem positiveBlockCodec (r : Nat) (hr : r ≠ 0) :
    blockCode (blockDecode r) = r := by
  unfold blockDecode
  cases eq : Nat.unpair (r-1) with
  | mk n s =>
    have recovery := Nat.pair_unpair (r-1)
    rw [eq] at recovery
    change Nat.pair n s = r-1 at recovery
    by_cases es : s=0
    · subst s
      simp [blockCode]
      omega
    · have sr : Nat.pair (Nat.unpair (s-1)).1 (Nat.unpair (s-1)).2 = s-1 := Nat.pair_unpair _
      simp [es,blockCode,sr,show s-1+1=s by omega]
      omega

theorem actualBlockIsomorphism {h : Hit} (w : Times h) :
    (∀ a b, rawLegal h a = true → rawLegal h b = true →
      (rawLess a b = true ↔ natTop (exactBlockMark w a) (exactBlockMark w b))) ∧
    (∀ a b, rawLegal h a = true → rawLegal h b = true →
      exactBlockMark w a = exactBlockMark w b → a = b) ∧
    (∀ k : Option Nat, ∃ a, rawLegal h a = true ∧ exactBlockMark w a = k) := by
  have legalDecoded (a : Nat) (a0 : a ≠ 0) (ha : rawLegal h a = true) :
      legal h (blockDecode a) := by
    apply (rawLegalExact h _).mp
    rw [positiveBlockCodec a a0]; exact ha
  constructor
  · intro a b ha hb
    by_cases a0 : a=0
    · subst a; simp [rawLess,exactBlockMark,natTop]
    · by_cases b0 : b=0
      · subst b; simp [rawLess,exactBlockMark,natTop,a0]
      · simp only [exactBlockMark,a0,b0,ite_false,natTop]
        have c := (exactPosition w (legalDecoded a a0 ha) (legalDecoded b b0 hb)).1
        have d := rawLessExact (blockDecode a) (blockDecode b)
        rw [positiveBlockCodec a a0,positiveBlockCodec b b0] at d
        exact d.trans c
  constructor
  · intro a b ha hb eq
    by_cases a0 : a=0
    · subst a
      by_cases b0 : b=0
      · exact b0.symm
      · simp [exactBlockMark,b0] at eq
    · by_cases b0 : b=0
      · subst b; simp [exactBlockMark,a0] at eq
      · simp [exactBlockMark,a0,b0] at eq
        have c := (exactPosition w (legalDecoded a a0 ha) (legalDecoded b b0 hb)).2 eq
        rw [← positiveBlockCodec a a0,← positiveBlockCodec b b0,c]
  · intro k
    cases k with
    | none => exact ⟨0,rfl,rfl⟩
    | some n =>
      obtain ⟨c,hc,eq⟩ := onto w n
      refine ⟨blockCode c,(rawLegalExact h c).mpr hc,?_⟩
      have ne : blockCode c ≠ 0 := by unfold blockCode; omega
      simp [exactBlockMark,ne,blockCodec,eq]

#print axioms actualBlockIsomorphism
#print axioms literalBlockPresentation
#print axioms literalBlockLabel
#print axioms embeddingDegree
end OrdinalProperties.RelativeSearch
