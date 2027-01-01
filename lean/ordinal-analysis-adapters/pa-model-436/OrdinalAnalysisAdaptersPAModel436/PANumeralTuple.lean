import OrdinalAnalysisAdaptersPAModel436.PAFixedInstantiation

/-! Fixed finite tuples of arbitrary-model numeral instances. The
actual all-binder and body are read from the canonical input formula,
the existing substitution and checked proof operations are reused at
each step, and remaining all-binder shape is preserved exactly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def topName (f : PR k) := one first (raw (raw f))
def topBody (f : PR k) := canonF (raw (raw (raw f)))

theorem topNameEval (f : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (topName f) v=F (G (G (Aperture.PRA.eval f v))) := by
  rw [topName,oneE,rawModel,rawModel,fE]

theorem topBodyEval (f : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (topBody f) v=canonFN (G (G (G (Aperture.PRA.eval f v)))) := by
  rw [topBody,canonFE,rawModel,rawModel,rawModel]

theorem topBodyRaw (f : PR k) (v : Fin k→M) :
    G (Aperture.PRA.eval (topBody f) v)=G (G (G (Aperture.PRA.eval f v))) := by
  rw [topBodyEval,sndPair]

theorem allView (n : M) (h : F n=lit 5) :
    n=pairN (lit 5) (pairN (F (G n)) (G (G n))) := by
  conv => lhs; rw [←decodePair n,h,←decodePair (G n)]

theorem topBodyValid (f : PR k) (v : Fin k→M)
    (hf : VForm (Aperture.PRA.eval f v))
    (htag : F (G (Aperture.PRA.eval f v))=lit 5) :
    VForm (Aperture.PRA.eval (topBody f) v) := by
  rw [topBodyEval,canonFValid]
  have h := ((vFormIff _).mp hf).2
  rw [allView _ htag,formAll] at h
  exact (by unfold uHM at h;split at h <;> simp_all)

theorem topRecombine (f : PR k) (v : Fin k→M)
    (hf : VForm (Aperture.PRA.eval f v))
    (htag : F (G (Aperture.PRA.eval f v))=lit 5) :
    Aperture.PRA.eval (mkAll (topName f) (topBody f)) v=Aperture.PRA.eval f v := by
  rw [mkAll,canonFE,all,binModel,topNameEval,rawModel,topBodyRaw]
  rw [←allView _ htag]
  change pairN (at1 formHeightPR (G (Aperture.PRA.eval f v))) (G (Aperture.PRA.eval f v))=_
  rw [←((vFormIff _).mp hf).1,decodePair]

def instTopForm (f n : PR k) := instNumeralForm (topName f) (topBody f) n
def instTopProof (c f n : PR k) := instNumeralProof (topName f) (topBody f) c n

theorem instTopValid (c f n : PR k) (v : Fin k→M)
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval f v))
    (htag : F (G (Aperture.PRA.eval f v))=lit 5) :
    VProof (Aperture.PRA.eval (instTopProof c f n) v)
      (Aperture.PRA.eval (instTopForm f n) v) := by
  have hf := (proofRead hc).2.2
  apply instNumeralValid
  · exact topBodyValid f v hf htag
  · rw [topRecombine f v hf htag]
    exact hc

theorem instTopRaw (f n : PR k) (v : Fin k→M) :
    G (Aperture.PRA.eval (instTopForm f n) v)=
    at2 formSubPR (G (G (G (Aperture.PRA.eval f v))))
      (pairN (F (G (G (Aperture.PRA.eval f v)))) (at1 numeralRaw (Aperture.PRA.eval n v))) := by
  rw [instTopForm,instNumeralFormRaw,topBodyRaw,topNameEval]

/-- Externally fixed finite number of immediate universal binders.
The body may be nonstandard model syntax. -/
def AllPrefix : Nat → M → Prop
  | 0,_ => True
  | m+1,f => F f=lit 5 ∧ AllPrefix m (G (G f))

theorem allPrefixSub (m : Nat) (f x t : M) (h : AllPrefix m f) :
    AllPrefix m (at2 formSubPR f (pairN x t)) := by
  induction m generalizing f with
  | zero => trivial
  | succ m ih =>
    obtain ⟨htag,hbody⟩ := h
    have hf := allView f htag
    rw [hf,subAll]
    by_cases e : x=F (G f)
    · rw [ite_eq_left e,←hf]
      exact ⟨htag,hbody⟩
    · rw [ite_eq_right e]
      refine ⟨?_,?_⟩
      · rw [fstPair]
      · rw [sndPair,sndPair]
        exact ih _ hbody

def specialize (args : List (PR k)) (c f : PR k) : PR k × PR k :=
  match args with
  | [] => (c,f)
  | n::rest => specialize rest (instTopProof c f n) (instTopForm f n)

theorem specializeValid (args : List (PR k)) (c f : PR k) (v : Fin k→M)
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval f v))
    (ha : AllPrefix args.length (G (Aperture.PRA.eval f v))) :
    VProof (Aperture.PRA.eval (specialize args c f).1 v)
      (Aperture.PRA.eval (specialize args c f).2 v) := by
  induction args generalizing c f with
  | nil => exact hc
  | cons n rest ih =>
    obtain ⟨htag,hbody⟩ := ha
    apply ih _ _ (instTopValid c f n v hc htag)
    rw [instTopRaw]
    exact allPrefixSub _ _ _ _ hbody

def forallMany (xs : List Nat) (p : PALogic.Spec.PA.Form) : PALogic.Spec.PA.Form :=
  xs.foldr PALogic.Spec.PA.Form.all p

theorem allPrefixFixed (xs : List Nat) (p : PALogic.Spec.PA.Form) :
    AllPrefix xs.length (lit (formCode (forallMany xs p)) : M) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    change AllPrefix (xs.length+1) (lit (Aperture.Batch.encode 5
      (Aperture.Batch.encode x (formCode (forallMany xs p)))) : M)
    rw [←pairLit,←pairLit]
    refine ⟨?_,?_⟩
    · rw [fstPair]
    · rw [sndPair,sndPair]
      exact ih

def tupleArgs (m : Nat) : List (PR m) := List.ofFn (fun i=>.proj i)
def tupleSpecialize (xs : List Nat) (p : PALogic.Spec.PA.Form) (c : Nat) :
    PR xs.length × PR xs.length :=
  specialize (tupleArgs xs.length) (constant c) (constant (encodeFormula (forallMany xs p)))

theorem tupleSpecializeValid (xs : List Nat) (p : PALogic.Spec.PA.Form) (c : Nat)
    (h : test checkedPR c (encodeFormula (forallMany xs p))=1)
    (v : Fin xs.length→M) :
    VProof (Aperture.PRA.eval (tupleSpecialize xs p c).1 v)
      (Aperture.PRA.eval (tupleSpecialize xs p c).2 v) := by
  apply specializeValid _ _ _ _
  · exact fixedProof _ _ h _
  · rw [tupleArgs,List.length_ofFn,constE,rawLitFormula]
    exact allPrefixFixed xs p

#print axioms topRecombine
#print axioms instTopValid
#print axioms instTopRaw
#print axioms specializeValid
#print axioms tupleSpecializeValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
