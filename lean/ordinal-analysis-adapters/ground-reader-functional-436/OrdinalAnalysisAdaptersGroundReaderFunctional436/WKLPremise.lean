import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaSource
import L2Logic.WeakKonigPaths
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Negative
open L2Logic L2Logic.L2

theorem wklNumClosed : WKL0.sentence.freeNumVars=[] := by decide
theorem wklSetClosed : WKL0.sentence.freeSetVars=[] := by decide

/-- Eliminate the distinguished WKL leaf as a nonlogical leaf, retaining
the exact original sentence as one common closed assumption. All logical
rules and RCA source obligations are unchanged. -/
def abstractWKL {ps p} (d : ND (Obligation true) ps p) :
    ND (Obligation false) (ps++[WKL0.sentence]) p :=
  match d with
  | .hypothesis h=>.hypothesis (List.mem_append_left _ h)
  | .leaf (.arithmetic a k v allowed)=>.leaf (.arithmetic a k v allowed)
  | .leaf (.extra q h)=>by
    by_cases hd : RCA0.deltaCheck q=true
    · exact .leaf (.extra q (.inl ((RCA0.deltaExact q).mp hd)))
    · have eq := (h.resolve_left (fun e=>hd ((RCA0.deltaExact q).mpr e))).2
      exact .hypothesis (List.mem_append_right _ (by simp [eq]))
  | .weakening inc a=>.weakening (fun q h=>by
      rcases List.mem_append.mp h with l|r
      · exact List.mem_append_left _ (inc q l)
      · exact List.mem_append_right _ r) (abstractWKL a)
  | .impI a=>.impI (abstractWKL a)
  | .impE a b=>.impE (abstractWKL a) (abstractWKL b)
  | .negI a=>.negI (abstractWKL a)
  | .negE a b=>.negE (abstractWKL a) (abstractWKL b)
  | .abort a=>.abort (abstractWKL a)
  | .atomStable a=>.atomStable a
  | .all0I fresh a=>.all0I (fun q h=>by
      rcases List.mem_append.mp h with l|r
      · exact fresh q l
      · have eq:=List.mem_singleton.mp r
        subst q
        simp [wklNumClosed]) (abstractWKL a)
  | .all0E t safe a=>.all0E t safe (abstractWKL a)
  | .all1I fresh a=>.all1I (fun q h=>by
      rcases List.mem_append.mp h with l|r
      · exact fresh q l
      · have eq:=List.mem_singleton.mp r
        subst q
        simp [wklSetClosed]) (abstractWKL a)
  | .all1E Y safe a=>.all1E Y safe (abstractWKL a)
  | .eqRefl t=>.eqRefl t
  | .eqSubst s r a b=>.eqSubst s r (abstractWKL a) (abstractWKL b)

#print axioms abstractWKL
end Ground.Negative

namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Ground.Negative

def actualWKLAsPremise (c : ACA0.Certificate) (p : Form) (h : RCA0.check true c p=true)
    (Γ : List Ty) (e : Env Γ) : SequentCode Γ [WKL0.sentence] p :=
  compileProof actualRCALeaves (abstractWKL (Ground.Negative.checked true c p h)) Γ e

theorem actualWKLAsPremise_valid (c : ACA0.Certificate) (p : Form) (h : RCA0.check true c p=true)
    (Γ : List Ty) (e : Env Γ) : (actualWKLAsPremise c p h Γ e).Valid e :=
  compileProof_valid _ actualRCALeavesSound _ _ _

#print axioms actualWKLAsPremise
#print axioms actualWKLAsPremise_valid
end Ground.Elementary.Functional
