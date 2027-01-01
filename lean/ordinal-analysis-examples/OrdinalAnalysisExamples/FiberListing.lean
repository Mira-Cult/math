import OrdinalAnalysisExamples.FiberRecord

set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace OrdinalProperties.Listing.Fiber
open Nat.Partrec (Code)
open Nat.Partrec.Code
open OrdinalProperties.RecursivePresentation
open Aperture Bridge Aperture.ComputabilityBridge
open OrdinalProperties.RelativeSearch
open Ordinal Order

def rawValid (I : Interpreter) (r : Nat) : Bool :=
  bif rawSlot r==0 then true else I.accept (rawBlock r) &&
    valid I (rawBlock r) (bound (rawEntry r)) (rawStage r) &&
    (lookup I (rawBlock r) (rawStage r) (2*rawEntry r) == 1)

def rawLess (I : Interpreter) (x y : Nat) : Bool :=
  (rawBlock x < rawBlock y) ||
  ((rawBlock x == rawBlock y) && (!(rawSlot x == 0)) &&
    (bif rawSlot y == 0 then true else
      lookup I (rawBlock x) (rawStage (if rawEntry x ≤ rawEntry y then y else x))
        (2*Nat.pair (rawEntry x) (rawEntry y)+1) == 1))

theorem rawValidPR (I : Interpreter) : Primrec (rawValid I) := by
  unfold rawValid
  exact Primrec.cond (Primrec.beq.comp slotPR (Primrec.const 0)) (Primrec.const true)
    (Primrec.and.comp (Primrec.and.comp (I.acceptPR.comp blockPR)
      ((validPR I).comp ((blockPR.pair (boundPR.comp entryPR)).pair stagePR)))
      (Primrec.beq.comp ((lookupPR I).comp ((blockPR.pair stagePR).pair
        (Primrec.nat_mul.comp (Primrec.const 2) entryPR))) (Primrec.const 1)))

theorem rawLessPR (I : Interpreter) : Primrec₂ (rawLess I) := by
  unfold Primrec₂ rawLess
  let x : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let y : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let xb := blockPR.comp x
  let yb := blockPR.comp y
  let xe := entryPR.comp x
  let ye := entryPR.comp y
  let eq := Primrec.beq.comp xb yb
  let ltP : Primrec₂ (fun a b : Nat => decide (a<b)) := Primrec.nat_lt.decide
  let leP : Primrec₂ (fun a b : Nat => decide (a≤b)) := Primrec.nat_le.decide
  let big := Primrec.cond (leP.comp xe ye) y x
  let query := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp xe ye))
  apply Primrec.of_eq (Primrec.or.comp (ltP.comp xb yb)
    (Primrec.and.comp (Primrec.and.comp eq
      (Primrec.not.comp (Primrec.beq.comp (slotPR.comp x) (Primrec.const 0))))
      (Primrec.cond (Primrec.beq.comp (slotPR.comp y) (Primrec.const 0)) (Primrec.const true)
        (Primrec.beq.comp ((lookupPR I).comp ((xb.pair (stagePR.comp big)).pair query)) (Primrec.const 1)))))
  intro ⟨x,y⟩
  by_cases h : rawEntry x ≤ rawEntry y <;> simp [h]

theorem validExact (I : Interpreter) (r : Nat) :
    rawValid I r = true ↔ I.certificates.valid (decodeItem r) ∧
      (rawSlot r = 0 ∨ valid I (rawBlock r) (bound (rawEntry r)) (rawStage r) = true) := by
  by_cases h : rawSlot r=0
  · simp [rawValid,decodeItem,Certificates.valid,Certificates.localLegal,h]
  · simp [rawValid,decodeItem,Certificates.valid,Certificates.localLegal,h]
    constructor
    · rintro ⟨⟨ac,v⟩,l⟩
      rw [lookupExact I ac v (boundMembership _)] at l
      simp [tableTest] at l
      exact ⟨⟨ac,l⟩,v⟩
    · rintro ⟨⟨ac,l⟩,v⟩
      refine ⟨⟨ac,v⟩,?_⟩
      rw [lookupExact I ac v (boundMembership _)]
      simp [tableTest,l]

theorem lessExact (I : Interpreter) (x y : Nat)
    (hx : rawValid I x = true) (hy : rawValid I y = true) :
    rawLess I x y = true ↔ I.certificates.less (decodeItem x) (decodeItem y) := by
  by_cases x0 : rawSlot x=0 <;> by_cases y0 : rawSlot y=0
  · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0]
  · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0]
  · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0]
  · have vx := ((validExact I x).mp hx).2.resolve_left x0
    have vy := ((validExact I y).mp hy).2.resolve_left y0
    have ax : I.accept (rawBlock x)=true := by
      exact (show I.certificates.accepted (rawBlock x)=true ∧ I.certificates.legal (rawBlock x) (rawEntry x)=true from
          by simpa [decodeItem,Certificates.valid,Certificates.localLegal,x0] using ((validExact I x).mp hx).1).1
    have ay : I.accept (rawBlock y)=true := by
      exact (show I.certificates.accepted (rawBlock y)=true ∧ I.certificates.legal (rawBlock y) (rawEntry y)=true from
          by simpa [decodeItem,Certificates.valid,Certificates.localLegal,y0] using ((validExact I y).mp hy).1).1
    by_cases b : rawBlock x = rawBlock y
    · by_cases en : rawEntry x ≤ rawEntry y
      · have enough := boundComparison (rawEntry x) (rawEntry y)
        rw [Nat.max_eq_right en] at enough
        have rc := lookupExact I ay vy enough
        simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0,b,en,rc,tableTest,
          show (2*Nat.pair (rawEntry x) (rawEntry y)+1)/2=Nat.pair (rawEntry x) (rawEntry y) by omega]
      · have enough := boundComparison (rawEntry x) (rawEntry y)
        rw [Nat.max_eq_left (by omega : rawEntry y ≤ rawEntry x)] at enough
        have rc := lookupExact I ax vx enough
        rw [b] at rc
        simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0,b,en,rc,tableTest,
          show (2*Nat.pair (rawEntry x) (rawEntry y)+1)/2=Nat.pair (rawEntry x) (rawEntry y) by omega]
    · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0,b]

theorem separatorValid (I : Interpreter) (p : Nat) :
    rawValid I (rawSeparator p) = true := by simp [rawValid,rawSeparator,rawSlot]

theorem entryValid (I : Interpreter) (p m t : Nat)
    (ac : I.accept p = true) (legal : I.certificates.legal p m = true)
    (record : valid I p (bound m) t = true) :
    rawValid I (entryCode p m t) = true := by
  apply (validExact I _).mpr
  rw [entryDecode]
  refine ⟨⟨ac,legal⟩,Or.inr ?_⟩
  simp [entryCode,rawBlock,rawSlot,rawEntry,rawStage,record]

theorem recordInject (I : Interpreter) {x y : Nat}
    (hx : rawValid I x = true) (hy : rawValid I y = true)
    (same : decodeItem x = decodeItem y) : x=y := by
  have xb := (congrArg Prod.fst same)
  change rawBlock x = rawBlock y at xb
  have pairx := Nat.pair_unpair x
  have pairy := Nat.pair_unpair y
  change Nat.pair (rawBlock x) (rawSlot x) = x at pairx
  change Nat.pair (rawBlock y) (rawSlot y) = y at pairy
  have se : rawSlot x=rawSlot y := by
    by_cases x0 : rawSlot x=0 <;> by_cases y0 : rawSlot y=0
    · omega
    · simp [decodeItem,x0,y0] at same
    · simp [decodeItem,x0,y0] at same
    · have et : rawEntry x=rawEntry y := by simpa [decodeItem,x0,y0] using congrArg Prod.snd same
      have vx := ((validExact I x).mp hx).2.resolve_left x0
      have vy := ((validExact I y).mp hy).2.resolve_left y0
      rw [xb,et] at vx
      have st := validUnique I vx vy
      have px := Nat.pair_unpair (rawSlot x-1)
      have py := Nat.pair_unpair (rawSlot y-1)
      change Nat.pair (rawEntry x) (rawStage x) = rawSlot x-1 at px
      change Nat.pair (rawEntry y) (rawStage y) = rawSlot y-1 at py
      rw [et,st,py] at px
      omega
  rw [xb,se,pairy] at pairx
  exact pairx.symm

theorem recordSurjective (I : Interpreter) (x : I.certificates.Listing) :
    ∃ r, rawValid I r = true ∧ decodeItem r = x.val := by
  rcases x with ⟨⟨p,_|m⟩,hx⟩
  · exact ⟨rawSeparator p,separatorValid I p,separatorDecode p⟩
  · obtain ⟨t,h,_⟩ := canonical I p (bound m) hx.1
    exact ⟨entryCode p m t,entryValid I p m t hx.1 hx.2 h,entryDecode p m t⟩

abbrev RawListing (I : Interpreter) := {r : Nat // rawValid I r = true}
def rawBefore (I : Interpreter) (x y : RawListing I) : Prop :=
  rawLess I x.val y.val = true

noncomputable def recordIso (I : Interpreter) :
    rawBefore I ≃r I.certificates.listingBefore where
  toFun x := ⟨decodeItem x.val,((validExact I x.val).mp x.property).1⟩
  invFun x := ⟨Classical.choose (recordSurjective I x),(Classical.choose_spec (recordSurjective I x)).1⟩
  left_inv x := Subtype.ext (recordInject I (Classical.choose_spec
    (recordSurjective I ⟨decodeItem x.val,((validExact I x.val).mp x.property).1⟩)).1 x.property
    (Classical.choose_spec (recordSurjective I ⟨decodeItem x.val,((validExact I x.val).mp x.property).1⟩)).2)
  right_inv x := Subtype.ext (Classical.choose_spec (recordSurjective I x)).2
  map_rel_iff' := by
    intro a b
    exact (lessExact I a.val b.val a.property b.property).symm

theorem listingType (I : Interpreter) (B : I.certificates.Builders)
    (M : Certificates.SumSemantics B)
    (sound : ∀ p, I.certificates.accepted p=true → IsWellOrder (I.certificates.Carrier p) (I.certificates.before p)) :
    letI := OrdinalProperties.Listing.listingWellOrder I.certificates sound
    letI := (recordIso I).toRelEmbedding.isWellOrder
    type (rawBefore I) = ceiling (T:=I.certificates) sound := by
  letI := OrdinalProperties.Listing.listingWellOrder I.certificates sound
  letI := (recordIso I).toRelEmbedding.isWellOrder
  exact (recordIso I).ordinalType_congr.trans (OrdinalProperties.Listing.listingType B M sound)

theorem literalListing (I : Interpreter) :
    ∃ dom : PR 1, ∃ cmp : PR 2,
      (∀ x, dom.eval (cons x Fin.elim0) = (bif rawValid I x then 1 else 0)) ∧
      (∀ x y, test cmp x y = (bif rawLess I x y then 1 else 0)) := by
  have dp : Primrec (fun x => bif rawValid I x then 1 else 0) :=
    Primrec.cond (rawValidPR I) (Primrec.const 1) (Primrec.const 0)
  have cp : Primrec₂ (fun x y => bif rawLess I x y then 1 else 0) :=
    Primrec.cond (rawLessPR I) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr dp)
  obtain ⟨c,hc⟩ := literalPR₂ cp
  exact ⟨d,c,fun x => hd _,hc⟩

#print axioms listingType
#print axioms literalListing
#print axioms recordIso
end OrdinalProperties.Listing.Fiber
