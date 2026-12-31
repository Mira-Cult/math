import OrdinalAnalysisExamples.GeneralComparisonPR

/-! Article 1, Theorem 2.2: both original history maps have numerical
primitive-recursive realizations relative to the supplied witness map.
No search, minimization or choice of a successor is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open Encodable
namespace Chronological
open Reader

def codeMark : Reader.Mark → Nat
  | .bottom => 0
  | .top => 1
  | .value n => n+2

def updateRaw (D : Test) (q a : Nat) : Nat :=
  if q = 0 then 0 else if q = 1 then a+2 else
    bif D a (q-2) then a+2 else 0

theorem updateRawExact (D : Test) (q : Reader.Mark) (a : Nat) :
    updateRaw D (codeMark q) a = codeMark (Reader.update D q a) := by
  cases q <;> simp [codeMark,Reader.update,updateRaw]
  split <;> rfl

theorem updateRawPR {D : Test} (hD : Primrec₂ D) : Primrec₂ (updateRaw D) := by
  unfold Primrec₂ updateRaw
  let q : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let a : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let output := Primrec.nat_add.comp a (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp q (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp q (Primrec.const 1)) output
      (Primrec.cond (hD.comp a (Primrec.nat_sub.comp q (Primrec.const 2))) output (Primrec.const 0)))

def runRaw (D : Test) (z : Reader.Mark) (h : Nat) :=
  (historyDecode h).reverse.foldl (updateRaw D) (codeMark z)

theorem runRawPR {D : Test} (hD : Primrec₂ D) (z : Reader.Mark) :
    Primrec (runRaw D z) :=
  Primrec.list_foldl (Primrec.list_reverse.comp historyDecodePR) (Primrec.const _)
    ((updateRawPR hD).comp Primrec.fst Primrec.snd |>.comp Primrec.snd |>.to₂)

theorem runRawExact (D : Test) (z : Reader.Mark) (p : History) :
    p.reverse.foldl (updateRaw D) (codeMark z) = codeMark (Reader.run D z p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,Reader.run]
    rw [ih,updateRawExact]

def answerRaw (q r : Nat) : Nat := if r ≥ 2 then r-2 else if q ≥ 2 then q-2 else 0

theorem answerRawExact (q r : Reader.Mark) :
    answerRaw (codeMark q) (codeMark r) = Reader.answer q r := by
  cases q <;> cases r <;> simp [answerRaw, codeMark, Reader.answer]

theorem answerRawPR : Primrec₂ answerRaw := by
  unfold Primrec₂ answerRaw
  let q : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let r : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) r)
    (Primrec.nat_sub.comp r (Primrec.const 2))
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) q)
      (Primrec.nat_sub.comp q (Primrec.const 2)) (Primrec.const 0))

def prefixCode (h i : Nat) : Nat :=
  encode (((historyDecode h).reverse.take i).reverse)

theorem prefixCodePR : Primrec₂ prefixCode :=
  Primrec.encode.comp (Primrec.list_reverse.comp (Primrec.list_take.comp Primrec.snd
    (Primrec.list_reverse.comp (historyDecodePR.comp Primrec.fst))))

def prependCode (a h : Nat) : Nat := encode (a :: historyDecode h)

theorem prependCodePR : Primrec₂ prependCode :=
  Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst (historyDecodePR.comp Primrec.snd))

variable {S : Reader.Tree} {D : Test} {z : Reader.Mark} {O : Set (Nat → Nat)}

theorem comparisonPullPR (hD : Primrec₂ D) (f : Reader.Comparison S D z)
    (h : PrimrecIn O (fun p => encode (f.map (historyDecode p)))) :
    PrimrecIn O (fun p => codeMark (f.pull.code (historyDecode p))) := by
  apply PrimrecIn.ofEq (.comp (.prim (runRawPR hD z)) h)
  intro p
  unfold runRaw
  rw [historyRoundTrip,runRawExact]
  rfl

def writeStep (b : Reader.Labelling S D z) (h i a : Nat) : Nat :=
  prependCode
    (answerRaw (codeMark (b.code (historyDecode (prefixCode h i))))
      (codeMark (b.code (historyDecode (prefixCode h (i+1)))))) a

def rawWrite (b : Reader.Labelling S D z) (h : Nat) : Nat :=
  (historyDecode h).length.rec (encode ([] : List Nat)) (writeStep b h)

theorem rawWriteExact (b : Reader.Labelling S D z) (h : Nat) :
    rawWrite b h = encode (b.write (historyDecode h)) := by
  let p := (historyDecode h).reverse
  have aux : ∀ i ≤ p.length, i.rec (encode ([] : List Nat)) (writeStep b h) =
      encode (b.write (p.take i).reverse) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < p.length := by omega
      have hs := List.take_succ_eq_append_getElem lt
      change writeStep b h i (i.rec (encode ([] : List Nat)) (writeStep b h)) = _
      rw [ih (Nat.le_of_lt lt)]
      unfold writeStep prefixCode prependCode
      rw [historyRoundTrip,historyRoundTrip,historyRoundTrip]
      change encode (answerRaw (codeMark (b.code (p.take i).reverse))
        (codeMark (b.code (p.take (i+1)).reverse)) :: b.write (p.take i).reverse) = _
      rw [answerRawExact,hs,List.reverse_append]
      rfl
  have e := aux p.length (Nat.le_refl _)
  rw [List.take_length] at e
  simpa [p,rawWrite] using e

theorem labellingWritePR (b : Reader.Labelling S D z)
    (h : PrimrecIn O (fun p => codeMark (b.code (historyDecode p)))) :
    PrimrecIn O (fun p => encode (b.write (historyDecode p))) := by
  let a : Nat → Nat := fun k => (Nat.unpair (Nat.unpair k).2).2
  let i : Nat → Nat := fun k => (Nat.unpair (Nat.unpair k).2).1
  let p : Nat → Nat := fun k => (Nat.unpair k).1
  have aPR : Primrec a := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have iPR : Primrec i := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have pPR : Primrec p := Primrec.fst.comp Primrec.unpair
  have step : PrimrecIn O (fun k => writeStep b (p k) (i k) (a k)) :=
    PrimrecIn.binary prependCodePR
      (PrimrecIn.binary answerRawPR
        (.comp h (.prim (prefixCodePR.comp pPR iPR)))
        (.comp h (.prim (prefixCodePR.comp pPR (Primrec.succ.comp iPR))))) (.prim aPR)
  apply PrimrecIn.ofEq (PrimrecIn.iterate (.prim (Primrec.const (encode ([] : List Nat))))
    step (.prim (Primrec.list_length.comp historyDecodePR)))
  intro k
  have e : ((historyDecode k).length.rec (encode ([] : List Nat)) (fun n a' =>
      writeStep b (p (Nat.pair k (Nat.pair n a'))) (i (Nat.pair k (Nat.pair n a')))
        (a (Nat.pair k (Nat.pair n a'))))) = rawWrite b k := by
    simp [p,i,a,rawWrite]
  exact e.trans (rawWriteExact b k)

theorem relativeReaderConversions (hD : Primrec₂ D) (irr : Reader.Irreflexive D) :
    (∃ f : Reader.Comparison S D z, PrimrecIn O (fun p => encode (f.map (historyDecode p)))) ↔
      ∃ b : Reader.Labelling S D z, PrimrecIn O (fun p => codeMark (b.code (historyDecode p))) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.pull,comparisonPullPR hD f h⟩
  · rintro ⟨b,h⟩
    exact ⟨b.compare irr,labellingWritePR b h⟩
#print axioms relativeReaderConversions
end Chronological
end OrdinalProperties.RelativeSearch
