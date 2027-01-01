import OrdinalAnalysisExamples.FiberListing

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing.Fiber
open Nat.Partrec (Code)
open Nat.Partrec.Code
open OrdinalProperties.RelativeSearch
open Aperture Bridge Aperture.ComputabilityBridge
open OrdinalProperties.RecursivePresentation

-- A known time bound gives the canonical local record by bounded search.
def boundedStage (I : Interpreter) (p n b : Nat) : Nat :=
  (List.range (b+1)).findIdx (valid I p n)

theorem boundedStagePR (I : Interpreter) :
    Primrec (fun a : (Nat × Nat) × Nat => boundedStage I a.1.1 a.1.2 a.2) := by
  unfold boundedStage
  refine Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_
  unfold Primrec₂
  exact (validPR I).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)

theorem boundedStageValid (I : Interpreter) {p n b : Nat}
    (h : finished I p n b = true) : valid I p n (boundedStage I p n b) = true := by
  obtain ⟨s,hs,hv⟩ := leastValid I h
  have existsHit : ∃ x ∈ List.range (b+1), valid I p n x :=
    ⟨s,List.mem_range.mpr (by omega),hv⟩
  have ix := List.findIdx_lt_length_of_exists existsHit
  have step := @List.findIdx_getElem Nat (valid I p n) (List.range (b+1)) ix
  simpa [boundedStage] using step

def seed (I : Interpreter) (p n b : Nat) : Nat :=
  entryCode p n (boundedStage I p (bound n) b)

theorem seedPR (I : Interpreter) :
    Primrec (fun a : (Nat × Nat) × Nat => seed I a.1.1 a.1.2 a.2) := by
  unfold seed entryCode
  let p := Primrec.fst.comp (Primrec.fst : Primrec (Prod.fst : (Nat × Nat) × Nat → Nat × Nat))
  let n := Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : (Nat × Nat) × Nat → Nat × Nat))
  exact Primrec₂.natPair.comp p (Primrec.succ.comp (Primrec₂.natPair.comp n
    ((boundedStagePR I).comp ((p.pair (boundPR.comp n)).pair Primrec.snd))))

theorem seedValid (I : Interpreter) {p n b : Nat} (ac : I.accept p = true)
    (legal : I.certificates.legal p n = true) (h : finished I p (bound n) b = true) :
    rawValid I (seed I p n b) = true :=
  entryValid I p n _ ac legal (boundedStageValid I h)

theorem seedDescent (I : Interpreter) {p n b c : Nat} (ac : I.accept p = true)
    (legal : ∀ m, I.certificates.legal p m = true)
    (step : I.certificates.prior p (n+1) n = true)
    (h : finished I p (bound n) b = true)
    (h' : finished I p (bound (n+1)) c = true) :
    rawLess I (seed I p (n+1) c) (seed I p n b) = true := by
  apply (lessExact I _ _ (seedValid I ac (legal _) h') (seedValid I ac (legal _) h)).2
  simp [seed,entryDecode,Certificates.less,Certificates.localBefore,step]

/-- All-raw code map: the contradiction checker and transformed certificate
are fixed PR programs. Only accepted contradiction inputs require the
specified local computation bound and reverse comparator. This is a host
theorem about the literal PR syntax, not a materialized PRA derivation. -/
theorem certifiedDescendingMap (I : Interpreter)
    (bad : Nat → Bool) (cert time : Nat → Nat)
    (cp : Primrec cert) (tp : Primrec time)
    (ok : ∀ q, bad q=true → I.accept (cert q)=true)
    (legal : ∀ q, bad q=true → ∀ n, I.certificates.legal (cert q) n = true)
    (step : ∀ q, bad q=true → ∀ n, I.certificates.prior (cert q) (n+1) n = true)
    (bounded : ∀ q, bad q=true → ∀ n, finished I (cert q) (bound n) (time n) = true) :
    ∃ F : Nat → Nat → Nat, Primrec₂ F ∧
      (∀ q n, bad q=true → rawValid I (F q n)=true) ∧
      (∀ q n, bad q=true → rawLess I (F q (n+1)) (F q n)=true) := by
  refine ⟨fun q n => seed I (cert q) n (time n),?_,?_,?_⟩
  · exact (seedPR I).comp (((cp.comp Primrec.fst).pair Primrec.snd).pair (tp.comp Primrec.snd))
  · intro q n h
    exact seedValid I (ok q h) (legal q h n) (bounded q h n)
  · intro q n h
    exact seedDescent I (ok q h) (legal q h) (step q h n) (bounded q h n) (bounded q h (n+1))

theorem literalCertifiedDescendingMap (I : Interpreter)
    (bad : Nat → Bool) (cert time : Nat → Nat)
    (cp : Primrec cert) (tp : Primrec time)
    (ok : ∀ q, bad q=true → I.accept (cert q)=true)
    (legal : ∀ q, bad q=true → ∀ n, I.certificates.legal (cert q) n = true)
    (step : ∀ q, bad q=true → ∀ n, I.certificates.prior (cert q) (n+1) n = true)
    (bounded : ∀ q, bad q=true → ∀ n, finished I (cert q) (bound n) (time n) = true) :
    ∃ F : PR 2,
      (∀ q n, bad q=true → rawValid I (test F q n)=true) ∧
      (∀ q n, bad q=true → rawLess I (test F q (n+1)) (test F q n)=true) := by
  obtain ⟨f,hf,hv,hd⟩ := certifiedDescendingMap I bad cert time cp tp ok legal step bounded
  obtain ⟨F,hF⟩ := literalPR₂ hf
  exact ⟨F,fun q n h => by rw [hF]; exact hv q n h,
    fun q n h => by rw [hF,hF]; exact hd q n h⟩

#print axioms boundedStageValid
#print axioms certifiedDescendingMap
#print axioms literalCertifiedDescendingMap
end OrdinalProperties.Listing.Fiber
