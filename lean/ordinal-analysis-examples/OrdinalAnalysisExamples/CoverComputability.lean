import OrdinalAnalysisExamples.ReaderPR
import OrdinalAnalysisExamples.CoverSearch

/-! Effective content of exact labels, Article 1 Proposition 4.3.
Unbounded search appears only in obtaining a covering child. Once a child
operation is supplied, path translation has a primitive-recursive oracle
realization. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open Encodable CoverSearch Chronological

variable {T S : CoverSearch.Tree} {D : Nat → Nat → Bool} {O : Oracle}
private abbrev available (Q : Oracle) : Set (Nat → Nat) := {f | TotalIn Q f}

private theorem actual {f : Nat → Nat} (h : PrimrecIn (available O) f) : TotalIn O f :=
  h.realized (fun _ h => h)

def boolCode (b : Bool) : Nat := bif b then 1 else 0

@[simp] theorem boolCodeOne (b : Bool) : boolCode b = 1 ↔ b = true := by cases b <;> decide

private theorem oneAndPR : Primrec₂ (fun a b : Nat => if a = 1 ∧ b = 1 then 1 else 0) :=
  Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).and
    (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0)

private theorem oneOrPR : Primrec₂ (fun a b : Nat => if a = 1 ∨ b = 1 then 1 else 0) :=
  Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).or
    (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0)

private theorem oneEqPR : Primrec₂ (fun a b : Nat => if a = b then 1 else 0) :=
  Primrec.ite Primrec.eq (Primrec.const 1) (Primrec.const 0)

/-- A total raw search predicate: inadmissible requests succeed immediately,
so the resulting numerical search terminates on every raw code. -/
def requestTest (check : History → Bool) (v : Label T D) (a n : Nat) : Nat :=
  let p := historyDecode (Nat.unpair a).1
  let d := (Nat.unpair a).2
  if check p = true ∧ D d (v.value p) = true then
    if test check v p d n = true then 0 else 1
  else 0

theorem requestTestRecursive (check : History → Bool) (v : Label T D)
    (hc : TotalIn O (fun p => boolCode (check (historyDecode p))))
    (hv : TotalIn O (fun p => v.value (historyDecode p)))
    (hd : TotalIn O (fun p => boolCode (D (Nat.unpair p).1 (Nat.unpair p).2))) :
    TotalIn O (fun p => requestTest check v (Nat.unpair p).1 (Nat.unpair p).2) := by
  let req := Primrec.fst.comp Primrec.unpair
  let n := Primrec.snd.comp Primrec.unpair
  let p := Primrec.fst.comp (Primrec.unpair.comp req)
  let d := Primrec.snd.comp (Primrec.unpair.comp req)
  let child := prependCodePR.comp n p
  let c : PrimrecIn (available O) (fun k => boolCode (check (historyDecode k))) := .oracle hc
  let v' : PrimrecIn (available O) (fun k => v.value (historyDecode k)) := .oracle hv
  let D' : PrimrecIn (available O) (fun k => boolCode (D (Nat.unpair k).1 (Nat.unpair k).2)) := .oracle hd
  let valid := PrimrecIn.binary oneAndPR (.comp c (.prim p))
    (.comp D' (.pair (.prim d) (.comp v' (.prim p))))
  let pairval := PrimrecIn.binary oneEqPR (.prim d) (.comp v' (.prim child))
  let dlt := PrimrecIn.comp D' (.pair (.prim d) (.comp v' (.prim child)))
  let hit := PrimrecIn.binary oneAndPR (.comp c (.prim child)) (PrimrecIn.binary oneOrPR pairval dlt)
  have outPR : Primrec₂ (fun a b : Nat => if a = 1 ∧ b ≠ 1 then 1 else 0) :=
    Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).and
      ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).not)) (Primrec.const 1) (Primrec.const 0)
  apply actual
  apply PrimrecIn.ofEq (PrimrecIn.binary outPR valid hit)
  intro k
  dsimp [req,n,p,d,child,requestTest]
  simp only [Nat.unpair_pair,prependCode,historyRoundTrip,boolCodeOne]
  generalize check (historyDecode (Nat.unpair (Nat.unpair k).1).1) = c₀
  generalize D (Nat.unpair (Nat.unpair k).1).2 (v.value (historyDecode (Nat.unpair (Nat.unpair k).1).1)) = d₀
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  generalize check ((Nat.unpair k).2 :: historyDecode (Nat.unpair (Nat.unpair k).1).1) = c₁
  generalize D (Nat.unpair (Nat.unpair k).1).2 (v.value ((Nat.unpair k).2 :: historyDecode (Nat.unpair (Nat.unpair k).1).1)) = d₁
  by_cases e : (Nat.unpair (Nat.unpair k).1).2 = v.value ((Nat.unpair k).2 :: historyDecode (Nat.unpair (Nat.unpair k).1).1) <;>
    cases c₀ <;> cases d₀ <;> cases c₁ <;> cases d₁ <;> simp [e]

theorem recursiveChoice (check : History → Bool)
    (exactCheck : ∀ p, check p = true ↔ T.legal p) (v : Label T D)
    (cover : Cover.Local (fun x y => D x y = true) (val v) (r:=CoverSearch.Edge T))
    (hc : TotalIn O (fun p => boolCode (check (historyDecode p))))
    (hv : TotalIn O (fun p => v.value (historyDecode p)))
    (hd : TotalIn O (fun p => boolCode (D (Nat.unpair p).1 (Nat.unpair p).2))) :
    ∃ c : ChoiceMap T v,
      TotalIn O (fun a => c.choose (historyDecode (Nat.unpair a).1) (Nat.unpair a).2) := by
  have existsZero : ∀ a, ∃ n, requestTest check v a n = 0 := by
    intro a
    by_cases h : check (historyDecode (Nat.unpair a).1) = true ∧ D (Nat.unpair a).2 (v.value (historyDecode (Nat.unpair a).1)) = true
    ·
      obtain ⟨_,n,_,ok,cof⟩ := localSearch check exactCheck v cover _
        ((exactCheck _).mp h.1) _ h.2
      exact ⟨n,by simp [requestTest,h,test,(exactCheck _).mpr ok,cof]⟩
    · exact ⟨0,by simp [requestTest,h]⟩
  obtain ⟨f,hf,found,_⟩ := leastRelative (requestTestRecursive check v hc hv hd) existsZero
  let choose := fun (p : History) (d : Nat) => f (Nat.pair (encode p) d)
  have sound : ∀ p d, T.legal p → D d (v.value p) = true →
      T.legal (choose p d :: p) ∧ (d = v.value (choose p d :: p) ∨ D d (v.value (choose p d :: p)) = true) := by
    intro p d ok lt
    have h := found (Nat.pair (encode p) d)
    simp only [requestTest,Nat.unpair_pair,historyRoundTrip,(exactCheck _).mpr ok,lt,true_and,ite_true] at h
    split at h
    · rename_i h'
      simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h'
      exact ⟨(exactCheck _).mp h'.1,h'.2⟩
    · contradiction
  refine ⟨⟨choose,sound⟩,?_⟩
  exact comp hf (prim (Primrec₂.natPair.comp
    (Primrec.encode.comp (historyDecodePR.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.snd.comp Primrec.unpair)))

/-- Path translation remains oracle primitive recursive even when the
covering choice itself is provided by general total recursive search. -/
def rawTranslateStep (v : Label T D) (b : Label S D) (c : ChoiceMap T v)
    (h i a : Nat) : Nat :=
  prependCode (c.choose (historyDecode a) (b.value (historyDecode (prefixCode h (i+1))))) a

def rawTranslate (v : Label T D) (b : Label S D) (c : ChoiceMap T v)
    (root : History) (h : Nat) : Nat :=
  (historyDecode h).length.rec (encode root) (rawTranslateStep v b c h)

theorem rawTranslateExact (v : Label T D) (b : Label S D) (c : ChoiceMap T v)
    (root : History) (h : Nat) :
    rawTranslate v b c root h = encode (translate v b c root (historyDecode h)) := by
  let p := (historyDecode h).reverse
  have aux : ∀ i ≤ p.length, i.rec (encode root) (rawTranslateStep v b c h) =
      encode (translate v b c root (p.take i).reverse) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < p.length := by omega
      have hs := List.take_succ_eq_append_getElem lt
      change rawTranslateStep v b c h i (i.rec (encode root) (rawTranslateStep v b c h)) = _
      rw [ih (Nat.le_of_lt lt)]
      unfold rawTranslateStep prefixCode prependCode
      rw [historyRoundTrip,historyRoundTrip]
      change encode (c.choose (translate v b c root (p.take i).reverse)
        (b.value (p.take (i+1)).reverse) :: translate v b c root (p.take i).reverse) = _
      rw [hs,List.reverse_append]
      rfl
  have e := aux p.length (Nat.le_refl _)
  rw [List.take_length] at e
  simpa [p,rawTranslate] using e

variable {Q : Set (Nat → Nat)}

theorem translatePrimitive (v : Label T D) (b : Label S D) (c : ChoiceMap T v)
    (root : History)
    (hb : PrimrecIn Q (fun p => b.value (historyDecode p)))
    (hc : PrimrecIn Q (fun a => c.choose (historyDecode (Nat.unpair a).1) (Nat.unpair a).2)) :
    PrimrecIn Q (fun h => encode (translate v b c root (historyDecode h))) := by
  let a : Nat → Nat := fun k => (Nat.unpair (Nat.unpair k).2).2
  let i : Nat → Nat := fun k => (Nat.unpair (Nat.unpair k).2).1
  let p : Nat → Nat := fun k => (Nat.unpair k).1
  have aPR : Primrec a := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have iPR : Primrec i := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have pPR : Primrec p := Primrec.fst.comp Primrec.unpair
  have child := PrimrecIn.comp hc (.pair (.prim aPR) (.comp hb (.prim (prefixCodePR.comp pPR (Primrec.succ.comp iPR)))))
  have childExact : PrimrecIn Q (fun k => c.choose (historyDecode (a k)) (b.value (historyDecode (prefixCode (p k) (i k+1))))) :=
    PrimrecIn.ofEq child (by intro k; simp)
  have step : PrimrecIn Q (fun k => rawTranslateStep v b c (p k) (i k) (a k)) :=
    PrimrecIn.binary prependCodePR childExact (.prim aPR)
  apply PrimrecIn.ofEq (PrimrecIn.iterate (.prim (Primrec.const (encode root))) step
    (.prim (Primrec.list_length.comp historyDecodePR)))
  intro k
  have e : ((historyDecode k).length.rec (encode root) (fun n a' =>
      rawTranslateStep v b c (p (Nat.pair k (Nat.pair n a'))) (i (Nat.pair k (Nat.pair n a')))
        (a (Nat.pair k (Nat.pair n a'))))) = rawTranslate v b c root k := by
    simp [p,i,a,rawTranslate]
  exact e.trans (rawTranslateExact v b c root k)

theorem translateRecursive (v : Label T D) (b : Label S D) (c : ChoiceMap T v)
    (root : History)
    (hb : TotalIn O (fun p => b.value (historyDecode p)))
    (hc : TotalIn O (fun a => c.choose (historyDecode (Nat.unpair a).1) (Nat.unpair a).2)) :
    TotalIn O (fun h => encode (translate v b c root (historyDecode h))) :=
  actual (translatePrimitive v b c root (.oracle hb) (.oracle hc))

/-- Uniformity in both the starting node and the canonical descent history:
one map on paired raw codes, not a nonuniform family of fixed-node programs. -/
theorem uniformCanonicalRecursive (v : Label T D) (c : ChoiceMap T v)
    (hv : TotalIn O (fun p => v.value (historyDecode p)))
    (hc : TotalIn O (fun a => c.choose (historyDecode (Nat.unpair a).1) (Nat.unpair a).2)) :
    TotalIn O (fun p =>
      let root := historyDecode (Nat.unpair p).1
      encode (translate v (descentLabel D (v.value root)) c root (historyDecode (Nat.unpair p).2))) := by
  let a : Nat → Nat := fun k => (Nat.unpair (Nat.unpair k).2).2
  let i : Nat → Nat := fun k => (Nat.unpair (Nat.unpair k).2).1
  let p : Nat → Nat := fun k => (Nat.unpair k).1
  let r : Nat → Nat := fun k => (Nat.unpair (p k)).1
  let h : Nat → Nat := fun k => (Nat.unpair (p k)).2
  have aPR : Primrec a := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have iPR : Primrec i := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have pPR : Primrec p := Primrec.fst.comp Primrec.unpair
  have rPR : Primrec r := Primrec.fst.comp (Primrec.unpair.comp pPR)
  have hPR : Primrec h := Primrec.snd.comp (Primrec.unpair.comp pPR)
  have epPR : Primrec₂ (fun q n : Nat => endpoint n (historyDecode q)) := by
    have e : Primrec (fun p : Nat × Nat => endpoint p.2 (historyDecode p.1)) := by
      apply Primrec.of_eq (Primrec.list_casesOn (historyDecodePR.comp Primrec.fst) Primrec.snd
        ((Primrec.fst.comp Primrec.snd).to₂))
      intro x; cases historyDecode x.1 <;> rfl
    exact e.to₂
  have label := PrimrecIn.binary epPR (.prim (prefixCodePR.comp hPR (Primrec.succ.comp iPR)))
    (.comp (.oracle hv : PrimrecIn (available O) _) (.prim rPR))
  have child := PrimrecIn.comp (.oracle hc : PrimrecIn (available O) _) (.pair (.prim aPR) label)
  have childExact : PrimrecIn (available O) (fun k => c.choose (historyDecode (a k))
    ((descentLabel D (v.value (historyDecode (r k)))).value
      (historyDecode (prefixCode (h k) (i k+1))))) :=
    PrimrecIn.ofEq child (by intro k; simp [descentLabel])
  have step : PrimrecIn (available O) (fun k =>
      rawTranslateStep v (descentLabel D (v.value (historyDecode (r k)))) c (h k) (i k) (a k)) :=
    PrimrecIn.binary prependCodePR childExact (.prim aPR)
  have base := Primrec.encode.comp (historyDecodePR.comp (Primrec.fst.comp Primrec.unpair))
  have bound := Primrec.list_length.comp (historyDecodePR.comp (Primrec.snd.comp Primrec.unpair))
  apply actual
  apply PrimrecIn.ofEq (PrimrecIn.iterate (.prim base) step (.prim bound))
  intro k
  let root := historyDecode (Nat.unpair k).1
  have e : ((historyDecode (Nat.unpair k).2).length.rec (encode root) (fun n a' =>
      rawTranslateStep v (descentLabel D (v.value (historyDecode (r (Nat.pair k (Nat.pair n a'))))))
        c (h (Nat.pair k (Nat.pair n a'))) (i (Nat.pair k (Nat.pair n a')))
        (a (Nat.pair k (Nat.pair n a'))))) =
        rawTranslate v (descentLabel D (v.value root)) c root (Nat.unpair k).2 := by
    unfold rawTranslate
    have eq : (fun n a' =>
      rawTranslateStep v (descentLabel D (v.value (historyDecode (r (Nat.pair k (Nat.pair n a'))))))
        c (h (Nat.pair k (Nat.pair n a'))) (i (Nat.pair k (Nat.pair n a')))
        (a (Nat.pair k (Nat.pair n a')))) =
      rawTranslateStep v (descentLabel D (v.value root)) c (Nat.unpair k).2 := by
      funext n a'
      have er : r (Nat.pair k (Nat.pair n a')) = (Nat.unpair k).1 := by
        unfold r p
        rw [Nat.unpair_pair]
      have eh : h (Nat.pair k (Nat.pair n a')) = (Nat.unpair k).2 := by
        unfold h p
        rw [Nat.unpair_pair]
      rw [er,eh]
      simp [i,a,root]
    rw [eq]
  exact e.trans (rawTranslateExact v _ c root _)

#print axioms recursiveChoice
#print axioms translatePrimitive
#print axioms translateRecursive
#print axioms uniformCanonicalRecursive
end OrdinalProperties.RelativeSearch
