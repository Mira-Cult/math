import OrdinalAnalysisExamples.RecursivePresentation
import OrdinalAnalysis.ListingCalibration
import OrdinalAnalysisExamples.OrdinalRankCoverage

/-! Canonical bounded per-certificate records, with separators carrying
no evaluation record. Thus the upper witness remains literally PR on
the certificate code even if an unbounded interpreter is used for the
programs behind the certificates. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
namespace OrdinalProperties.Listing
open OrdinalProperties.RecursivePresentation
open Aperture Bridge Aperture.ComputabilityBridge
open OrdinalProperties.RelativeSearch
open Ordinal Order

def tableTest (T : Certificates) (p i : Nat) : Nat :=
  bif i%2==0 then (bif T.legal p (i/2) then 1 else 0)
  else (bif T.prior p (Nat.unpair (i/2)).1 (Nat.unpair (i/2)).2 then 1 else 0)

def uniformTest (T : Certificates) (i : Nat) : Nat :=
  tableTest T (Nat.unpair i).1 (Nat.unpair i).2

def bound (n : Nat) : Nat := 2*((n+1)*(n+1))+2
def recordBound (p n : Nat) : Nat := (max p (bound n)+1)*(max p (bound n)+1)

theorem boundPR : Primrec bound :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp Primrec.succ Primrec.succ)) (Primrec.const 2)

theorem recordBoundPR : Primrec₂ recordBound := by
  unfold Primrec₂ recordBound
  let m := Primrec.succ.comp (Primrec.nat_max.comp Primrec.fst (boundPR.comp Primrec.snd))
  exact Primrec.nat_mul.comp m m

theorem recordBoundEnough (p n i : Nat) (h : i < bound n) :
    Nat.pair p i < recordBound p n := by
  have lt := Nat.pair_lt_max_add_one_sq p i
  rw [pow_two] at lt
  unfold recordBound
  refine lt.trans_le (Nat.mul_le_mul ?_ ?_)
  all_goals
    have le : max p i ≤ max p (bound n) := max_le_max_left _ h.le
    omega

theorem boundMembership (m : Nat) : 2*m < bound m := by
  unfold bound
  have : m ≤ (m+1)*(m+1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  omega

theorem boundComparison (m n : Nat) : 2*Nat.pair m n+1 < bound (max m n) := by
  have lt := Nat.pair_lt_max_add_one_sq m n
  rw [pow_two] at lt
  unfold bound
  omega

structure RecordSystem (T : Certificates) where
  valid : Nat → Nat → Bool
  lookup : Nat → Nat → Nat
  validPR : Primrec₂ valid
  lookupPR : Primrec₂ lookup
  unique : ∀ n, ∃! t, valid n t = true
  correct : ∀ n t i, valid n t = true → i<n → lookup (Nat.pair n t) i = uniformTest T i

theorem recordsExist (T : Certificates) (ct : Computable (uniformTest T)) : Nonempty (RecordSystem T) := by
  obtain ⟨c,unique,correct,vp,lp⟩ := canonicalRecords (uniformTest T) ct
  exact ⟨⟨recordValid c,recordLookup c,vp,lp,unique,correct⟩⟩

def rawBlock (r : Nat) := (Nat.unpair r).1
def rawSlot (r : Nat) := (Nat.unpair r).2
def rawEntry (r : Nat) := (Nat.unpair (rawSlot r-1)).1
def rawStage (r : Nat) := (Nat.unpair (rawSlot r-1)).2
def rawRecord (r : Nat) := Nat.pair (recordBound (rawBlock r) (rawEntry r)) (rawStage r)

def rawSeparator (p : Nat) : Nat := Nat.pair p 0
def entryCode (p m t : Nat) : Nat := Nat.pair p (Nat.pair m t+1)

def rawValid {T : Certificates} (R : RecordSystem T) (r : Nat) : Bool :=
  bif rawSlot r==0 then true else T.accepted (rawBlock r) &&
  R.valid (recordBound (rawBlock r) (rawEntry r)) (rawStage r) &&
    (R.lookup (rawRecord r) (Nat.pair (rawBlock r) (2*rawEntry r)) == 1)

def rawLess {T : Certificates} (R : RecordSystem T) (x y : Nat) : Bool :=
  (rawBlock x < rawBlock y) ||
  ((rawBlock x == rawBlock y) && (!(rawSlot x == 0)) &&
    (bif rawSlot y == 0 then true else
      R.lookup (rawRecord (if rawEntry x ≤ rawEntry y then y else x))
        (Nat.pair (rawBlock x) (2*Nat.pair (rawEntry x) (rawEntry y)+1)) == 1))

theorem blockPR : Primrec rawBlock := Primrec.fst.comp Primrec.unpair
theorem slotPR : Primrec rawSlot := Primrec.snd.comp Primrec.unpair
theorem entryPR : Primrec rawEntry := Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp slotPR))
theorem stagePR : Primrec rawStage := Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp slotPR))
theorem recordPR : Primrec rawRecord :=
  Primrec₂.natPair.comp (recordBoundPR.comp blockPR entryPR) stagePR

theorem rawValidPR {T : Certificates} (R : RecordSystem T) (ac : Primrec T.accepted) : Primrec (rawValid R) := by
  unfold rawValid
  exact Primrec.cond (Primrec.beq.comp slotPR (Primrec.const 0)) (Primrec.const true)
    (Primrec.and.comp (Primrec.and.comp (ac.comp blockPR)
      (R.validPR.comp (recordBoundPR.comp blockPR entryPR) stagePR))
      (Primrec.beq.comp (R.lookupPR.comp recordPR (Primrec₂.natPair.comp blockPR
        (Primrec.nat_mul.comp (Primrec.const 2) entryPR))) (Primrec.const 1)))

theorem rawLessPR {T : Certificates} (R : RecordSystem T) : Primrec₂ (rawLess R) := by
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
  let query := Primrec₂.natPair.comp xb (Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.const 2) (Primrec₂.natPair.comp xe ye)))
  apply Primrec.of_eq (Primrec.or.comp (ltP.comp xb yb)
    (Primrec.and.comp (Primrec.and.comp eq
      (Primrec.not.comp (Primrec.beq.comp (slotPR.comp x) (Primrec.const 0))))
      (Primrec.cond (Primrec.beq.comp (slotPR.comp y) (Primrec.const 0)) (Primrec.const true)
        (Primrec.beq.comp (R.lookupPR.comp (recordPR.comp big) query) (Primrec.const 1)))))
  intro ⟨x,y⟩
  by_cases h : rawEntry x ≤ rawEntry y <;> simp [h]

def decodeItem (r : Nat) : Certificates.Item :=
  (rawBlock r,if rawSlot r=0 then none else some (rawEntry r))

theorem validExact {T : Certificates} (R : RecordSystem T) (r : Nat) :
    rawValid R r = true ↔ T.valid (decodeItem r) ∧
      (rawSlot r = 0 ∨ R.valid (recordBound (rawBlock r) (rawEntry r)) (rawStage r) = true) := by
  by_cases h : rawSlot r=0
  · simp [rawValid,decodeItem,Certificates.valid,Certificates.localLegal,h]
  · simp [rawValid,decodeItem,Certificates.valid,Certificates.localLegal,h]
    constructor
    · rintro ⟨⟨ac,v⟩,l⟩
      have rc := R.correct _ _ _ v (recordBoundEnough _ _ _ (boundMembership _))
      unfold rawRecord at l
      rw [rc] at l
      simp [uniformTest,tableTest] at l
      exact ⟨⟨ac,l⟩,v⟩
    · rintro ⟨⟨ac,l⟩,v⟩
      refine ⟨⟨ac,v⟩,?_⟩
      unfold rawRecord
      rw [R.correct _ _ _ v (recordBoundEnough _ _ _ (boundMembership _))]
      simp [uniformTest,tableTest,l]

theorem lessExact {T : Certificates} (R : RecordSystem T) (x y : Nat)
    (hx : rawValid R x = true) (hy : rawValid R y = true) :
    rawLess R x y = true ↔ T.less (decodeItem x) (decodeItem y) := by
  by_cases x0 : rawSlot x=0 <;> by_cases y0 : rawSlot y=0
  · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0]
  · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0]
  · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0]
  · have vx := ((validExact R x).mp hx).2
    have vy := ((validExact R y).mp hy).2
    have vx' := vx.resolve_left x0
    have vy' := vy.resolve_left y0
    by_cases b : rawBlock x = rawBlock y
    · by_cases en : rawEntry x ≤ rawEntry y
      · have enough := boundComparison (rawEntry x) (rawEntry y)
        rw [Nat.max_eq_right en] at enough
        have rc := R.correct _ _ _ vy' (recordBoundEnough (rawBlock y) _ _ (enough))
        simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0,b,en,rawRecord,rc,uniformTest,tableTest,
          show (2*Nat.pair (rawEntry x) (rawEntry y)+1)/2=Nat.pair (rawEntry x) (rawEntry y) by omega]
      · have enough := boundComparison (rawEntry x) (rawEntry y)
        rw [Nat.max_eq_left (by omega : rawEntry y ≤ rawEntry x)] at enough
        have rc := R.correct _ _ _ vx' (recordBoundEnough (rawBlock x) _ _ enough)
        rw [b] at rc
        simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0,b,en,rawRecord,rc,uniformTest,tableTest,
          show (2*Nat.pair (rawEntry x) (rawEntry y)+1)/2=Nat.pair (rawEntry x) (rawEntry y) by omega]
    · simp [rawLess,decodeItem,Certificates.less,Certificates.localBefore,x0,y0,b]

theorem separatorDecode (p : Nat) : decodeItem (rawSeparator p) = (p,none) := by
  simp [decodeItem,rawSeparator,rawBlock,rawSlot]

theorem separatorValid {T : Certificates} (R : RecordSystem T) (p : Nat) :
    rawValid R (rawSeparator p) = true := by simp [rawValid,rawSeparator,rawSlot]

theorem entryDecode (p m t : Nat) : decodeItem (entryCode p m t) = (p,some m) := by
  simp [decodeItem,entryCode,rawBlock,rawSlot,rawEntry]

theorem entryValid {T : Certificates} (R : RecordSystem T) (p m t : Nat)
    (ac : T.accepted p = true) (legal : T.legal p m = true)
    (record : R.valid (recordBound p m) t = true) :
    rawValid R (entryCode p m t) = true := by
  apply (validExact R _).mpr
  rw [entryDecode]
  refine ⟨⟨ac,legal⟩,Or.inr ?_⟩
  simp [entryCode,rawBlock,rawSlot,rawEntry,rawStage,record]

theorem recordInject {T : Certificates} (R : RecordSystem T) {x y : Nat}
    (hx : rawValid R x = true) (hy : rawValid R y = true)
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
      have vx := ((validExact R x).mp hx).2.resolve_left x0
      have vy := ((validExact R y).mp hy).2.resolve_left y0
      rw [xb,et] at vx
      obtain ⟨t,_,uniq⟩ := R.unique (recordBound (rawBlock y) (rawEntry y))
      have st := (uniq _ vx).trans (uniq _ vy).symm
      have px := Nat.pair_unpair (rawSlot x-1)
      have py := Nat.pair_unpair (rawSlot y-1)
      change Nat.pair (rawEntry x) (rawStage x) = rawSlot x-1 at px
      change Nat.pair (rawEntry y) (rawStage y) = rawSlot y-1 at py
      rw [et,st,py] at px
      omega
  rw [xb,se,pairy] at pairx
  exact pairx.symm

theorem recordSurjective {T : Certificates} (R : RecordSystem T) (x : T.Listing) :
    ∃ r, rawValid R r = true ∧ decodeItem r = x.val := by
  rcases x with ⟨⟨p,_|m⟩,hx⟩
  · exact ⟨rawSeparator p,separatorValid R p,separatorDecode p⟩
  · obtain ⟨t,h,_⟩ := R.unique (recordBound p m)
    exact ⟨entryCode p m t,entryValid R p m t hx.1 hx.2 h,entryDecode p m t⟩

abbrev RawListing {T : Certificates} (R : RecordSystem T) := {r : Nat // rawValid R r = true}
def rawBefore {T : Certificates} (R : RecordSystem T) (x y : RawListing R) : Prop :=
  rawLess R x.val y.val = true

noncomputable def recordIso {T : Certificates} (R : RecordSystem T) :
    rawBefore R ≃r T.listingBefore where
  toFun x := ⟨decodeItem x.val,((validExact R x.val).mp x.property).1⟩
  invFun x := ⟨Classical.choose (recordSurjective R x),(Classical.choose_spec (recordSurjective R x)).1⟩
  left_inv x := Subtype.ext (recordInject R (Classical.choose_spec
    (recordSurjective R ⟨decodeItem x.val,((validExact R x.val).mp x.property).1⟩)).1 x.property
    (Classical.choose_spec (recordSurjective R ⟨decodeItem x.val,((validExact R x.val).mp x.property).1⟩)).2)
  right_inv x := Subtype.ext (Classical.choose_spec (recordSurjective R x)).2
  map_rel_iff' := by
    intro a b
    exact (lessExact R a.val b.val a.property b.property).symm

theorem literalListing {T : Certificates} (R : RecordSystem T) (ac : Primrec T.accepted) :
    ∃ dom : PR 1, ∃ cmp : PR 2,
      (∀ x, dom.eval (cons x Fin.elim0) = (bif rawValid R x then 1 else 0)) ∧
      (∀ x y, test cmp x y = (bif rawLess R x y then 1 else 0)) := by
  have dp : Primrec (fun x => bif rawValid R x then 1 else 0) :=
    Primrec.cond (rawValidPR R ac) (Primrec.const 1) (Primrec.const 0)
  have cp : Primrec₂ (fun x y => bif rawLess R x y then 1 else 0) :=
    Primrec.cond (rawLessPR R) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr dp)
  obtain ⟨c,hc⟩ := literalPR₂ cp
  exact ⟨d,c,fun x => hd _,hc⟩

theorem rawSeparatorPR : Primrec rawSeparator :=
  Primrec₂.natPair.comp Primrec.id (Primrec.const 0)

theorem prefixPR {T : Certificates} (B : T.Builders)
    (ac : Primrec T.accepted) (sum : Primrec₂ B.orderedSumCode) :
    Primrec (Certificates.Builders.prefixCode T B) := by
  have block : Primrec (Certificates.Builders.blockCode T B) := by
    apply Primrec.of_eq (Primrec.cond ac (sum.comp Primrec.id (Primrec.const B.unitCode)) (Primrec.const B.unitCode))
    intro n
    cases h : T.accepted n <;> simp [Certificates.Builders.blockCode,h]
  apply Primrec.of_eq (Primrec.nat_rec₁ (Certificates.Builders.blockCode T B 0)
    (sum.comp Primrec.snd (block.comp (Primrec.succ.comp Primrec.fst))).to₂)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Certificates.Builders.prefixCode,← ih]

theorem witnessesPR {T : Certificates} (R : RecordSystem T) (B : T.Builders)
    (ac : Primrec T.accepted) (sum : Primrec₂ B.orderedSumCode) :
    ∃ upper lower : PR 1,
      (∀ p, upper.eval (cons p Fin.elim0)=rawSeparator p) ∧
      (∀ r, lower.eval (cons r Fin.elim0)=Certificates.Builders.prefixCode T B (rawBlock r)) ∧
      (∀ r, rawValid R r=true → T.accepted (Certificates.Builders.prefixCode T B (rawBlock r))=true) := by
  obtain ⟨up,hu⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr rawSeparatorPR)
  obtain ⟨lo,hl⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr ((prefixPR B ac sum).comp blockPR))
  exact ⟨up,lo,fun p => hu _,fun r => hl _,fun r _ => Certificates.Builders.prefixAccepted T B _⟩

theorem listingWellOrder (T : Certificates)
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p)) :
    IsWellOrder T.Listing T.listingBefore := by
  have tri (a b : T.Listing) : T.listingBefore a b ∨ a=b ∨ T.listingBefore b a := by
    rcases a with ⟨⟨p,x⟩,hx⟩
    rcases b with ⟨⟨q,y⟩,hy⟩
    rcases Nat.lt_trichotomy p q with lt|eq|gt
    · exact Or.inl (Or.inl lt)
    · subst q
      cases x with
      | none =>
        cases y with
        | none => exact Or.inr (Or.inl rfl)
        | some y => exact Or.inr (Or.inr (Or.inr ⟨rfl,trivial⟩))
      | some x =>
        cases y with
        | none => exact Or.inl (Or.inr ⟨rfl,trivial⟩)
        | some y =>
          letI := sound p hx.1
          have tr := (trichotomous_of (T.before p)
            (⟨x,hx.2⟩ : T.Carrier p) (⟨y,hy.2⟩ : T.Carrier p))
          rcases tr with lt|eq|gt
          · exact Or.inl (Or.inr ⟨rfl,lt⟩)
          · exact Or.inr (Or.inl (by have v : x=y := congrArg Subtype.val eq; subst y; rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl,gt⟩))
    · exact Or.inr (Or.inr (Or.inl gt))
  letI : Std.Trichotomous T.listingBefore := ⟨fun a b h1 h2 => by
    rcases tri a b with lt|eq|gt
    · exact False.elim (h1 lt)
    · exact eq
    · exact False.elim (h2 gt)⟩
  letI := T.listingWF (fun p ac => (sound p ac).wf)
  exact IsWellOrder.mk

theorem strictEmbedding {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    [wr : IsWellOrder A r] [ws : IsWellOrder B s] (f : A → B)
    (pres : ∀ {a b}, r a b → s (f a) (f b)) :
    Nonempty (r ↪r s) := by
  have inj : Function.Injective f := by
    intro a b eq
    rcases trichotomous_of r a b with lt|same|gt
    · have x := pres lt
      rw [eq] at x
      exact False.elim (ws.wf.irrefl.irrefl _ x)
    · exact same
    · have x := pres gt
      rw [eq] at x
      exact False.elim (ws.wf.irrefl.irrefl _ x)
  refine ⟨⟨⟨f,inj⟩,?_⟩⟩
  intro a b
  constructor
  · intro h
    rcases trichotomous_of r a b with p|p|p
    · exact p
    · subst b
      exact False.elim (ws.wf.irrefl.irrefl _ h)
    · exact False.elim (ws.wf.asymm.asymm (f a) (f b) h (pres p))
  · exact pres

theorem semanticBounds {T : Certificates} (B : T.Builders) (M : Certificates.SumSemantics B)
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p)) :
    letI := listingWellOrder T sound
    (∀ p (ok : T.accepted p=true),
      @type (T.Carrier p) (T.before p) (sound p ok) ≤ typein T.listingBefore (T.separator p)) ∧
    (∀ a : T.Listing,
      typein T.listingBefore a ≤ @type (T.Carrier (Certificates.Builders.prefixCode T B a.val.1))
        (T.before (Certificates.Builders.prefixCode T B a.val.1))
        (sound _ (Certificates.Builders.prefixAccepted T B _))) := by
  letI := listingWellOrder T sound
  constructor
  · intro p ok
    letI := sound p ok
    let emb : T.before p ↪r Subrel T.listingBefore (T.listingBefore · (T.separator p)) :=
      ⟨⟨fun a => ⟨T.embed p ok a,T.blockBelowSeparator p ok a⟩,
        fun _ _ e => by have v := congrArg (fun x => x.val.val.2) e; simp [Certificates.embed] at v; exact Subtype.ext v⟩,
        fun {a b} => T.embedExact p ok a b⟩
    exact emb.ordinal_type_le.trans_eq (type_subrel _ _)
  · intro a
    let d := a.val.1
    let c := Certificates.Builders.prefixCode T B d
    letI := sound c (Certificates.Builders.prefixAccepted T B d)
    let f : {x : T.Listing // T.listingBefore x a} → T.Carrier c :=
      fun b => M.prefixEmbedding B d ⟨b.val,by
        have lt := b.property
        rcases lt with lt | ⟨eq,_⟩ <;> omega⟩
    obtain ⟨emb⟩ := strictEmbedding (r:=Subrel T.listingBefore (T.listingBefore · a)) (s:=T.before c) f
      (fun {x y} h => M.prefixEmbeddingPreserves B d _ _ h)
    exact (type_subrel _ _).symm.le.trans emb.ordinal_type_le

noncomputable def ceiling {T : Certificates}
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p)) : Ordinal.{0} :=
  ⨆ p : {p // T.accepted p=true}, @type (T.Carrier p.val) (T.before p.val) (sound _ p.property)

theorem listingType {T : Certificates} (B : T.Builders) (M : Certificates.SumSemantics B)
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p)) :
    letI := listingWellOrder T sound
    type T.listingBefore = ceiling sound := by
  letI := listingWellOrder T sound
  have h := semanticBounds B M sound
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    obtain ⟨a,eq⟩ := typein_surj T.listingBefore lt
    let b := T.separator (a.val.1+1)
    have ba : T.listingBefore a b := Or.inl (Nat.lt_succ_self _)
    have lt' := (typein_lt_typein T.listingBefore).mpr ba
    have ub := h.2 b
    have sup := Ordinal.le_iSup
      (fun p : {p // T.accepted p=true} => @type (T.Carrier p.val) (T.before p.val) (sound _ p.property))
      ⟨Certificates.Builders.prefixCode T B b.val.1,Certificates.Builders.prefixAccepted T B _⟩
    rw [eq] at lt'
    exact (not_lt_of_ge (ub.trans sup)) lt'
  · apply Ordinal.iSup_le
    intro p
    exact (h.1 p.val p.property).trans (typein_lt_type T.listingBefore (T.separator p.val)).le

theorem rawListingType {T : Certificates} (R : RecordSystem T)
    (B : T.Builders) (M : Certificates.SumSemantics B)
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p)) :
    letI := listingWellOrder T sound
    letI := (recordIso R).toRelEmbedding.isWellOrder
    type (rawBefore R) = ceiling sound := by
  letI := listingWellOrder T sound
  letI := (recordIso R).toRelEmbedding.isWellOrder
  exact (recordIso R).ordinalType_congr.trans (listingType B M sound)

theorem rawSemanticBounds {T : Certificates} (R : RecordSystem T)
    (B : T.Builders) (M : Certificates.SumSemantics B)
    (sound : ∀ p, T.accepted p=true → IsWellOrder (T.Carrier p) (T.before p)) :
    letI := listingWellOrder T sound
    letI := (recordIso R).toRelEmbedding.isWellOrder
    (∀ p (ok : T.accepted p=true),
      @type (T.Carrier p) (T.before p) (sound p ok) ≤
      typein (rawBefore R) ⟨rawSeparator p,separatorValid R p⟩) ∧
    (∀ a : RawListing R, typein (rawBefore R) a ≤
      @type (T.Carrier (Certificates.Builders.prefixCode T B (rawBlock a.val)))
        (T.before (Certificates.Builders.prefixCode T B (rawBlock a.val)))
        (sound _ (Certificates.Builders.prefixAccepted T B _))) := by
  letI := listingWellOrder T sound
  letI := (recordIso R).toRelEmbedding.isWellOrder
  have b := semanticBounds B M sound
  constructor
  · intro p ok
    rw [← typein_apply (recordIso R).toInitialSeg]
    have eq : (recordIso R).toInitialSeg ⟨rawSeparator p,separatorValid R p⟩ = T.separator p :=
      Subtype.ext (separatorDecode p)
    rw [eq]
    exact b.1 p ok
  · intro a
    rw [← typein_apply (recordIso R).toInitialSeg]
    exact b.2 ((recordIso R) a)

#print axioms rawSemanticBounds
#print axioms rawListingType
#print axioms semanticBounds
#print axioms literalListing
#print axioms recordIso
#print axioms witnessesPR
#print axioms rawValidPR
#print axioms rawLessPR
#print axioms validExact
#print axioms lessExact
end OrdinalProperties.Listing
