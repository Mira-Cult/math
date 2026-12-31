import Mathlib.Computability.RecursiveIn
import OrdinalAnalysis.EffectivePosition
import OrdinalAnalysisMathlib.RelativeComputability
set_option autoImplicit false
namespace OrdinalAnalysisMathlib.EffectiveRanks
open OrdinalAnalysis EffectivePosition
open Primrec Encodable
open Computable
open RelativeComputability

abbrev RoundInput := List Nat × RawTrace × List Nat

theorem lookup_prim : Primrec₂ lookup := Primrec.list_getD 0

theorem addRound_prim : Primrec (fun p : RoundInput => addRound p.1 p.2.1 p.2.2) := by
  let xs := (Prod.fst : RoundInput→List Nat)
  let t := fun p : RoundInput => p.2.1
  let q := fun p : RoundInput => p.2.2
  have xsP : Primrec xs := Primrec.fst
  have tP : Primrec t := Primrec.fst.comp Primrec.snd
  have qP : Primrec q := Primrec.snd.comp Primrec.snd
  have qp : PrimrecPred (fun p : RoundInput => q p=[]) := Primrec.eq.comp qP (Primrec.const [])
  have fit : Primrec (fun p : RoundInput => (q p).all (fun i => decide (i<(xs p).length))) :=
    Primrec.list_all qP ((Primrec.nat_lt.comp Primrec.snd
      (Primrec.list_length.comp (xsP.comp Primrec.fst))).decide)
  have mapped : Primrec (fun p : RoundInput => (q p).map (lookup (xs p))) :=
    Primrec.list_map qP (lookup_prim.comp (xsP.comp Primrec.fst) Primrec.snd)
  have append : Primrec (fun p : RoundInput => some (t p++[(q p,(q p).map (lookup (xs p)))])) :=
    Primrec.option_some_iff.mpr (Primrec.list_concat.comp tP (qP.pair mapped))
  have inner := Primrec.cond fit append (Primrec.const (none : Option RawTrace))
  exact (Primrec.ite qp (Primrec.const (none : Option RawTrace)) inner).of_eq fun p =>
    by rcases p with ⟨a,b,c⟩; simp [xs,t,q,addRound,Bool.cond_eq_ite]

abbrev AdvanceInput := List Nat × Option RawTrace × Option (List Nat)

theorem advanceTrace_prim :
    Primrec (fun p : AdvanceInput => advanceTrace p.1 p.2.1 p.2.2) := by
  have hq : Primrec (fun p : AdvanceInput × RawTrace => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have base : Primrec₂ (fun (p : AdvanceInput × RawTrace) (q : List Nat) =>
      addRound p.1.1 p.2 q) := by
    exact addRound_prim.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have second := Primrec.option_casesOn hq (Primrec.const (none : Option RawTrace)) base
  exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
    (Primrec.const (none : Option RawTrace)) second.to₂).of_eq fun p => by
      rcases p with ⟨xs,o,q⟩
      cases o <;> cases q <;> rfl

theorem simulate_computable {O : Set (Nat→.Nat)} {F : RawTrace→Option (List Nat)}
    (hF : ComputableIn O F) (j : Nat) :
    ComputableIn O (fun xs : List Nat => simulate F xs j) := by
  induction j with
  | zero => exact ComputableIn.const (some [])
  | succ j ih =>
    have previous : ComputableIn O (fun xs : List Nat => (simulate F xs j).getD ([] : RawTrace)) :=
      prim_comp (Primrec.option_getD.comp Primrec.id (Primrec.const [])) ih
    have proposed := comp hF previous
    exact prim_comp advanceTrace_prim (pair ComputableIn.id (pair ih proposed))

def descIter (lt : Nat→Nat→Prop) [DecidableRel lt] (xs : List Nat) (k : Nat) : Bool :=
  k.rec true (fun i a => a && decide (lt (lookup xs (i+1)) (lookup xs i)))

theorem descIter_eq (lt : Nat→Nat→Prop) [DecidableRel lt] (xs : List Nat) (k : Nat) :
    descIter lt xs k=(List.range k).all (fun i => decide (lt (lookup xs (i+1)) (lookup xs i))) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [descIter,List.range_succ,List.all_append,←ih]

theorem checkPrefix_computable (lt : Nat→Nat→Prop) [DecidableRel lt] (top : Nat)
    (hc : Computable₂ (fun x y => decide (lt x y))) :
    Computable (checkPrefix lt top) := by
  have len : Primrec (fun xs : List Nat => xs.length-1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have ix : Computable (fun p : List Nat × (Nat×Bool) => p.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have last : Computable (fun p : List Nat × (Nat×Bool) => lookup p.1 p.2.1) :=
    lookup_prim.to_comp.comp Computable.fst ix
  have next : Computable (fun p : List Nat × (Nat×Bool) => lookup p.1 (p.2.1+1)) :=
    lookup_prim.to_comp.comp Computable.fst (Primrec.succ.to_comp.comp ix)
  have step : Computable₂ (fun (xs : List Nat) (p : Nat×Bool) =>
      p.2 && decide (lt (lookup xs (p.1+1)) (lookup xs p.1))) :=
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) (hc.comp next last)).to₂
  have desc : Computable (fun xs : List Nat => descIter lt xs (xs.length-1)) :=
    Computable.nat_rec len.to_comp (Computable.const true) step
  have all : Primrec (fun xs : List Nat => xs.all fun x => decide (x≠top)) :=
    Primrec.list_all Primrec.id ((Primrec.eq.comp Primrec.snd (Primrec.const top)).not.decide)
  have ne : Primrec (fun xs : List Nat => !xs.isEmpty) :=
    ((Primrec.eq.comp Primrec.id (Primrec.const ([] : List Nat))).not.decide).of_eq (by
      intro xs; cases xs <;> rfl)
  exact (Primrec.and.to_comp.comp ne.to_comp (Primrec.and.to_comp.comp all.to_comp desc)).of_eq
    (by intro xs; simp [checkPrefix,descIter_eq])

theorem lastOf_prim : Primrec (fun xs : List Nat => lookup xs (xs.length-1)) :=
  lookup_prim.comp Primrec.id (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))

theorem qualifies_computable {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt] (top : Nat)
    (hc : Computable₂ (fun x y => decide (lt x y))) (F : RawTrace→Option (List Nat))
    (hF : ComputableIn O F) (j : Nat) :
    ComputableIn O (fun p : Nat×List Nat => qualifies lt top F j p.1 p.2) := by
  have valid : ComputableIn O (fun p : Nat×List Nat => checkPrefix lt top p.2) :=
    comp (checkPrefix_computable lt top hc).computableIn ComputableIn.snd
  have greater : ComputableIn O (fun p : Nat×List Nat =>
      decide (lt p.1 (lookup p.2 (p.2.length-1)))) :=
    (hc.comp Computable.fst (lastOf_prim.to_comp.comp Computable.snd)).computableIn
  have sim : ComputableIn O (fun p : Nat×List Nat => simulate F p.2 j) :=
    comp (simulate_computable hF j) ComputableIn.snd
  have yes := prim_comp Primrec.option_isSome sim
  exact comp Primrec.and.computableIn₂ (pair valid (comp Primrec.and.computableIn₂ (pair greater yes)))

def decodeList (k : Nat) : List Nat := (decode (α:=List Nat) k).getD []

theorem decodeList_prim : Primrec decodeList :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def needSearch (lt : Nat→Nat→Prop) [DecidableRel lt] (top cp x : Nat) : Bool :=
  decide (x≠top) && decide (lt cp x)

theorem needSearch_comp (lt : Nat→Nat→Prop) [DecidableRel lt] (top cp : Nat)
    (hc : Computable₂ (fun x y => decide (lt x y))) :
    Computable (needSearch lt top cp) :=
  Primrec.and.to_comp.comp ((Primrec.eq.comp Primrec.id (Primrec.const top)).not.decide.to_comp)
    (hc.comp (Computable.const cp) Computable.id)

def searchTest (lt : Nat→Nat→Prop) [DecidableRel lt] (top cp : Nat)
    (F : RawTrace→Option (List Nat)) (j x n : Nat) : Bool :=
  !(needSearch lt top cp x) || qualifies lt top F j x (decodeList n)


theorem searchNeed {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt] (top cp : Nat)
    (hc : Computable₂ (fun x y => decide (lt x y))) :
    ComputableIn O (fun p : Nat×Nat => needSearch lt top cp p.1) :=
  RelativeComputability.comp (Computable.computableIn (needSearch_comp lt top cp hc)) (ComputableIn.fst : ComputableIn O (Prod.fst : Nat×Nat→Nat))

attribute [local irreducible] qualifies decodeList

theorem searchQual {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt] (top : Nat)
    (hc : Computable₂ (fun x y => decide (lt x y))) (F : RawTrace→Option (List Nat))
    (hF : ComputableIn O F) (j : Nat) :
    ComputableIn O (fun p : Nat×Nat => qualifies lt top F j p.1 (decodeList p.2)) := by
  have cd : ComputableIn O (fun p : Nat×Nat => decodeList p.2) :=
    (decodeList_prim.comp Primrec.snd).computableIn
  have inp : ComputableIn O (fun p : Nat×Nat => (p.1,decodeList p.2)) :=
    RelativeComputability.pair (ComputableIn.fst : ComputableIn O (Prod.fst : Nat×Nat→Nat)) cd
  exact RelativeComputability.comp (qualifies_computable lt top hc F hF j) inp

theorem boolNotOr {X : Type} [Primcodable X] {O : Set (Nat→.Nat)}
    {f g : X→Bool} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun x => !f x || g x) :=
  prim_comp (show Primrec (fun p : Bool×Bool => !p.1 || p.2) from
    Primrec.or.comp (Primrec.not.comp Primrec.fst) Primrec.snd) (pair hf hg)

theorem searchTest_comp {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt] (top cp : Nat)
    (hc : Computable₂ (fun x y => decide (lt x y))) (F : RawTrace→Option (List Nat))
    (hF : ComputableIn O F) (j : Nat) :
    ComputableIn O (fun p : Nat×Nat => searchTest lt top cp F j p.1 p.2) :=
  @boolNotOr (Nat×Nat) _ O
    (fun p : Nat×Nat => needSearch lt top cp p.1)
    (fun p : Nat×Nat => qualifies lt top F j p.1 (decodeList p.2))
    (searchNeed lt top cp hc) (searchQual lt top hc F hF j)

theorem searchTest_total {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : Copy lt) (S : (ReadingAdversary.batchProblem lt).Strategy)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (j c : Nat) (cof : Cofinal D S j) :
    ∀ x, ∃ n, searchTest lt D.top (D.point c) F j x n=true := by
  intro x
  cases hn : needSearch lt D.top (D.point c) x with
  | false => exact ⟨0,by simp [searchTest,hn]⟩
  | true =>
    have hx : x≠D.top := by
      simp only [needSearch,Bool.and_eq_true,decide_eq_true_eq] at hn
      exact hn.1
    obtain ⟨P,above⟩ := cof (D.position x)
    refine ⟨encode (prefixList P.p),?_⟩
    have h := qualifies_complete D S F spec P x hx above
    simp [searchTest,hn,decodeList,h]

def rawNeeded (xs q : List Nat) : Nat :=
  max 1 (q.foldl max 0+1-xs.length)

theorem rawNeeded_prim : Primrec₂ rawNeeded := by
  have maximum : Primrec (fun q : List Nat => q.foldl max 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.nat_max.comp (Primrec.const 1)
    (Primrec.nat_sub.comp (Primrec.succ.comp (maximum.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.fst))

def boundAt (lt : Nat→Nat→Prop) [DecidableRel lt] (top cp c : Nat)
    (F : RawTrace→Option (List Nat)) (j x code : Nat) : Nat :=
  if needSearch lt top cp x then
    let xs := decodeList code
    c+rawNeeded xs ((F ((simulate F xs j).getD [])).getD [])
  else c

attribute [local irreducible] boundAt simulate

theorem boundAt_comp {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt]
    (top cp c : Nat) (hc : Computable₂ (fun x y => decide (lt x y)))
    (F : RawTrace→Option (List Nat)) (hF : ComputableIn O F) (j : Nat) :
    ComputableIn O (fun p : Nat×Nat => boundAt lt top cp c F j p.1 p.2) := by
  have xs : ComputableIn O (fun p : Nat×Nat => decodeList p.2) :=
    prim_comp decodeList_prim ComputableIn.snd
  have sim := comp (simulate_computable hF j) xs
  have actual := comp hF (prim_comp (Primrec.option_getD.comp Primrec.id (Primrec.const [])) sim)
  have q := prim_comp (Primrec.option_getD.comp Primrec.id (Primrec.const [])) actual
  have needed := comp rawNeeded_prim.computableIn₂ (pair xs q)
  have plus := comp Primrec.nat_add.computableIn₂ (pair (ComputableIn.const c) needed)
  have cond : ComputableIn O (fun p : Nat×Nat => needSearch lt top cp p.1) :=
    comp (needSearch_comp lt top cp hc).computableIn ComputableIn.fst
  have choose : Primrec (fun p : Bool×Nat => if p.1 then p.2 else c) := by
    exact (Primrec.cond Primrec.fst Primrec.snd (Primrec.const c)).of_eq (fun p => by cases p.1 <;> rfl)
  unfold boundAt
  exact prim_comp choose (pair cond plus)

theorem boundAt_sound {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : Copy lt) (S : (ReadingAdversary.batchProblem lt).Strategy)
    (H : (ReadingAdversary.batchProblem lt).Correct S)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (j c : Nat) (bound : ∀ P : Committed D S (j+1),lastPos P≤c)
    (x : Nat) (hx : x≠D.top) (n : Nat)
    (test : searchTest lt D.top (D.point c) F j x n=true) :
    D.position x ≤ boundAt lt D.top (D.point c) c F j x n := by
  cases hn : needSearch lt D.top (D.point c) x with
  | false =>
    have h : ¬lt (D.point c) x := by
      intro comp
      simp [needSearch,hx,comp] at hn
    rw [boundAt,hn]
    simp only [Bool.false_eq_true,ite_false]
    exact Nat.le_of_not_gt (fun ltpos =>
      h (D.order_of_pos _ _ (D.point_ne_top _) hx (by simpa [D.point_position] using ltpos)))
  | true =>
    have yes : qualifies lt D.top F j x (decodeList n)=true := by
      simpa [searchTest,hn] using test
    obtain ⟨P,hlen,above,sim⟩ := qualifies_sound D S F spec j x (decodeList n) hx yes
    obtain ⟨q,hq⟩ := nextRequest D S H P (by omega)
    have raw : F (erase P.t)=some q.val := by simpa [rawAction,hq] using spec P.t
    have strict := bound_of_next D S j c bound P x hx above q hq
    have res : boundAt lt D.top (D.point c) c F j x n=c+needed P.p q := by
      simp [boundAt,hn,sim,raw,rawNeeded,needed,ReadingAdversary.horizon,hlen]
    rw [res]
    exact strict.le

/-- Actual relative-computable extraction, with a given finite bound on
the number of rounds.  The search code checks real finite prefixes
against the supplied executable request projection, and uses the next
horizon; the ordinal finite positions themselves are never computed. -/
theorem finiteDepthComputableBound {O : Set (Nat→.Nat)}
    {lt : Nat→Nat→Prop} [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y)))
    (D : Copy lt) (S : (ReadingAdversary.batchProblem lt).Strategy)
    (H : (ReadingAdversary.batchProblem lt).Correct S)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (hF : ComputableIn O F)
    (r : Nat) (depth : ∀ f t, (ReadingAdversary.batchProblem lt).Reachable S f t → t.length≤r) :
    ∃ b : Nat→Nat, ComputableIn O b ∧ ∀ x, x≠D.top → D.position x≤b x := by
  classical
  obtain ⟨j,c,_,cof,bound⟩ := transition D S H r depth
  let p := searchTest lt D.top (D.point c) F j
  have total := searchTest_total D S F spec j c cof
  let w := leastWitness p total
  have wc := leastWitness_computable total (searchTest_comp lt D.top (D.point c) hc F hF j)
  let b := fun x => boundAt lt D.top (D.point c) c F j x (w x)
  have bc : ComputableIn O b :=
    comp (boundAt_comp lt D.top (D.point c) c hc F hF j) (pair ComputableIn.id wc)
  refine ⟨b,bc,?_⟩
  intro x hx
  exact boundAt_sound D S H F spec j c bound x hx (w x) (Nat.find_spec (total x))


#print axioms finiteDepthComputableBound
#print axioms searchTest_comp
#print axioms simulate_computable
end OrdinalAnalysisMathlib.EffectiveRanks
