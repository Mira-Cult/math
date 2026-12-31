import OrdinalAnalysisExamples.EnumerableStages
import ArithmeticCoding.Numeric

/-! A recursive table of natural-number tests is represented by
canonical first-success finite computation records, with literal PR
membership and lookup. This avoids pretending that unbounded execution
of an arbitrary program index is PR. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RecursivePresentation
open Nat.Partrec (Code)
open Nat.Partrec.Code
open OrdinalProperties.RelativeSearch
open Aperture Bridge Aperture.ComputabilityBridge

def tabulate (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => tabulate f n ++ [f n]

theorem tabulateLen (f : Nat → Nat) (n : Nat) : (tabulate f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tabulate,ih]

theorem tabulateLookup (f : Nat → Nat) (n i : Nat) (lt : i < n) :
    (tabulate f n)[i]? = some (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases old : i < n
    · rw [tabulate,List.getElem?_append_left (by rw [tabulateLen]; exact old),ih old]
    · have eq : i=n := by omega
      subst i
      rw [tabulate,List.getElem?_append_right (by rw [tabulateLen])]
      simp [tabulateLen]

theorem tabulateComputable (f : Nat → Nat) (cf : Computable f) :
    Computable (tabulate f) := by
  have h : Computable₂ (fun _ : Nat => fun p : Nat × List Nat => p.2 ++ [f p.1]) :=
    (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
      ((Primrec.list_cons.to_comp.comp (cf.comp (Computable.fst.comp Computable.snd))
        (Computable.const [])))).to₂
  have comp := Computable.nat_rec (Computable.id : Computable (id : Nat → Nat))
    (Computable.const ([] : List Nat)) h
  apply comp.of_eq
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp [tabulate,← ih]

def recordResult (c : Code) (n t : Nat) : Option (List Nat) :=
  (evaln t c n).bind Encodable.decode

def recordValid (c : Code) (n t : Nat) : Bool :=
  firstHit c n t && (recordResult c n t).isSome

theorem recordResultPR (c : Code) : Primrec₂ (recordResult c) :=
  Primrec.option_bind (primrec_evaln.comp
    ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))
    (Primrec.decode.comp Primrec.snd).to₂

theorem recordValidPR (c : Code) : Primrec₂ (recordValid c) :=
  Primrec.and.comp (firstHitPrim c) (Primrec.option_isSome.comp (recordResultPR c))

def recordLookup (c : Code) (raw i : Nat) : Nat :=
  let (n,t) := Nat.unpair raw
  ((recordResult c n t).getD [])[i]?.getD 0

theorem recordLookupPR (c : Code) : Primrec₂ (recordLookup c) := by
  unfold Primrec₂ recordLookup
  let u := Primrec.unpair.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat))
  let n := Primrec.fst.comp u
  let t := Primrec.snd.comp u
  let tbl := Primrec.option_getD_default.comp ((recordResultPR c).comp n t)
  exact Primrec.option_getD_default.comp (Primrec.list_getElem?.comp tbl Primrec.snd)

theorem recordReadback (f : Nat → Nat) (c : Code)
    (eq : eval c = fun n => Part.some (Encodable.encode (tabulate f n))) {n t : Nat}
    (h : recordValid c n t = true) :
    recordResult c n t = some (tabulate f n) := by
  simp only [recordValid,Bool.and_eq_true] at h
  have hit := ((firstHitIff c n t).mp h.1).1
  unfold hitBy at hit
  cases et : evaln t c n with
  | none => simp [et] at hit
  | some v =>
    have ev := evaln_sound (k:=t) (show v ∈ evaln t c n by simp [et])
    rw [eq,Part.mem_some_iff] at ev
    simp [recordResult,et,ev]

theorem recordComplete (f : Nat → Nat) (c : Code)
    (eq : eval c = fun n => Part.some (Encodable.encode (tabulate f n))) (n : Nat) :
    ∃ t, recordValid c n t = true := by
  obtain ⟨t,h⟩ := (firstHitComplete c n).mpr (by rw [eq]; trivial)
  refine ⟨t,?_⟩
  have hit := ((firstHitIff c n t).mp h).1
  unfold hitBy at hit
  cases et : evaln t c n with
  | none => simp [et] at hit
  | some v =>
    have ev := evaln_sound (k:=t) (show v ∈ evaln t c n by simp [et])
    rw [eq,Part.mem_some_iff] at ev
    simp [recordValid,h,recordResult,et,ev]

theorem recordLookupExact (f : Nat → Nat) (c : Code)
    (eq : eval c = fun n => Part.some (Encodable.encode (tabulate f n)))
    {n t i : Nat} (h : recordValid c n t = true) (lt : i<n) :
    recordLookup c (Nat.pair n t) i = f i := by
  simp [recordLookup,recordReadback f c eq h,tabulateLookup f n i lt]

theorem canonicalRecords (f : Nat → Nat) (cf : Computable f) :
    ∃ c : Code,
      (∀ n, ∃! t, recordValid c n t = true) ∧
      (∀ n t i, recordValid c n t = true → i<n → recordLookup c (Nat.pair n t) i = f i) ∧
      Primrec₂ (recordValid c) ∧ Primrec₂ (recordLookup c) := by
  have pf := (Computable.encode.comp (tabulateComputable f cf)).partrec
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp pf)
  refine ⟨c,?_,?_,recordValidPR c,recordLookupPR c⟩
  · intro n
    obtain ⟨t,h⟩ := recordComplete f c hc n
    refine ⟨t,h,fun y hy => ?_⟩
    simp only [recordValid,Bool.and_eq_true] at hy h
    exact firstHitUnique c hy.1 h.1
  · exact fun n t i => recordLookupExact f c hc

#print axioms canonicalRecords
end OrdinalProperties.RecursivePresentation
