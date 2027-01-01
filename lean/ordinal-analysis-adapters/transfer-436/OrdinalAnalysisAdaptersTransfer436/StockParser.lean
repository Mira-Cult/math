import PrimitiveDescent.Internal.PRDescentReviewChecker
import OrdinalAnalysisAdaptersTransfer436.StockTransfer
import OrdinalAnalysis.DecisionTransfer
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import ArithmeticCalculus.Scope

/-!
# Numerical Stock proof parsing and checking
Search terms · raw certificate | checker | canonical parser | malformed judgment |
primitive recursive realization

The input to the checker is a pair of a proof code and a **variable**
sentence code. The latter need not parse. The checker compares the complete
inferred sequent with a closed singleton built from that number. Equality
itself forces canonical syntax and the source checker forces scope.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.Stock
open OrdinalAnalysis Z3Source DescentReview
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Batch
open Aperture.Graded.PrimitiveDescent.Walk (proof form sequent arg argE)
open Aperture.Graded.PrimitiveDescent.Index (encEq serialFast)
open Aperture.Code (E unary inc left right constant)

variable (k : Nat)

private def goalCode (j : Nat) := encode 0 (encode j 0 + 1)

private theorem singleton_iff (s : Seq) (j : Nat) :
    sequent s = goalCode j ↔ ∃ a : Fm, form a = j ∧ s = ⟨[],[a]⟩ := by
  constructor
  · intro h
    have e := congrArg Read.readSeq h
    rw [Read.readSeq_ok] at e
    have shape : s = ⟨[],[Read.readForm j]⟩ := by
      simpa only [goalCode, Read.readSeq, decoded, Aperture.KB.unpack, List.map_nil,
        List.map_cons] using e
    rw [shape] at h
    change encode 0 (encode (form (Read.readForm j)) 0 + 1) =
      encode 0 (encode j 0 + 1) at h
    exact ⟨_, (encEq.mp (Nat.succ.inj (encEq.mp h).2)).1, shape⟩
  · rintro ⟨a,rfl,rfl⟩
    rfl

private theorem raw_iff (p j : Nat) :
    (∃ s, (Read.parse p).bind (infer (Ctx.empty k)) = some s ∧ sequent s = goalCode j) ↔
    Calculus.RawAccepted (stock k) (proofCodec k) (judgmentCodec k) p j := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨a,rfl,rfl⟩ := (singleton_iff s j).mp h
    obtain ⟨d,hd,hq⟩ := Option.bind_eq_some_iff.mp hs
    have hw : a.wf (Ctx.empty k) = true := by simpa [Seq.wf] using OpenWf.checked hq
    exact ⟨d, ⟨a,hw⟩, hd, (judgmentCodec k).decodeEncode ⟨a,hw⟩, hq⟩
  · rintro ⟨d,a,hd,ha,hq⟩
    change Read.parse p = some d at hd
    refine ⟨⟨[],[a.val]⟩, ?_, (singleton_iff _ _).mpr
      ⟨a.val, (judgmentCodec k).canonical _ _ ha, rfl⟩⟩
    rw [hd]
    exact hq

/-- Canonical Stock codes survive unchanged inside the option tag.
Every failed grammar check returns zero, including a noncanonical payload
that a defaulting tree reader could silently accept. -/
def parseCode : E := Aperture.Code.eqIf Q.normProof arg (inc arg) (constant 0)

theorem parseCode_exact (n : Nat) :
    unary parseCode n = (proofCodec k).withFailure.encode ((proofCodec k).decode n) := by
  rw [parseCode,Aperture.Code.ifEq,Q.normProof_ok n (n+1) (Nat.lt_succ_self _),
    Aperture.Code.incEq,argE,Aperture.Code.constEq]
  change _ = (proofCodec k).withFailure.encode (Read.parse n)
  unfold Read.parse
  dsimp only
  split
  · rename_i h
    change n+1 = proof (Read.getPf (n+1) n) + 1
    rw [h]
  · rfl

def decoder : Capability.Realization.ProofDecoderRealization (stock k) (proofCodec k)
    abi (proofCodec k).withFailure where
  index := serialFast parseCode
  exact := ⟨check_fastSerial _, fun n =>
    (denote_fastSerial parseCode n).trans (parseCode_exact k n)⟩

private theorem answer_iff (p j : Nat) :
    Q.ans ((Read.parse p).bind (infer (Ctx.empty k))) = goalCode j + 1 ↔
    Calculus.RawAccepted (stock k) (proofCodec k) (judgmentCodec k) p j := by
  rw [← raw_iff]
  cases (Read.parse p).bind (infer (Ctx.empty k)) <;> simp [Q.ans]

/-- Matching against a variable singleton judgment. A failure of inference
is disjoint from every candidate because the latter has an outer successor. -/
private def matchGoal (inference : E) := Q.same inference
  (Q.yes Q.fail (Q.yes (right arg) Q.fail)) (constant 1)

private theorem matchGoal_bit (inference : E) (n : Nat) :
    unary (matchGoal inference) n = 0 ∨
      unary (matchGoal inference) n = 1 := by
  rw [matchGoal,Q.same_ok,Aperture.Code.constEq]
  split <;> simp

private theorem matchGoal_iff (inference : E) (n : Nat)
    (h : unary inference n =
         Q.ans ((Read.parse (decode n).1).bind (infer (Ctx.empty k)))) :
    unary (matchGoal inference) n = 1 ↔
    ∃ p j, pairDecode.decode n = some (p,j) ∧
      Calculus.RawAccepted (stock k) (proofCodec k) (judgmentCodec k) p j := by
  rw [matchGoal,Q.same_ok,Q.yes_ok,Q.yes_ok,Q.stop,Aperture.Code.rightEq,argE,
    Aperture.Code.constEq,h]
  simp only [pairDecode,decodeFast_eq,Option.some.injEq]
  change (if Q.ans _ = goalCode (decode n).2 + 1 then (1:Nat) else 0) = 1 ↔ _
  split
  · rename_i e
    exact iff_of_true rfl ⟨_,_,rfl,(answer_iff k _ _).mp e⟩
  · rename_i e
    refine iff_of_false (by decide) ?_
    rintro ⟨p,j,hpj,hacc⟩
    apply e
    rw [hpj]
    exact (answer_iff k _ _).mpr hacc

open Aperture.Graded.PrimitiveDescent.Walk (node via oneE)
open Aperture.Code (pair bit)

private def paired {A B : Type} (a : CodeEncoding A) (b : CodeEncoding B) :
    CodeEncoding (A × B) where
  encode x := encode (a.encode x.1) (b.encode x.2)
  decode n := do
    let x ← a.decode (decode n).1
    let y ← b.decode (decode n).2
    return (x,y)
  decodeEncode x := by simp [decoded,a.decodeEncode,b.decodeEncode]
  canonical n x h := by
    obtain ⟨u,hu,hy⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,hx⟩ := Option.bind_eq_some_iff.mp hy
    cases hx
    simp only [a.canonical _ _ hu,b.canonical _ _ hv,encoded]

def dischargeInput : CodeEncoding ((under k).Proof × (under k).Judgment) :=
  paired (proofCodec k) (paired (formulaCodec k) (formulaCodec k))

private def sentenceCode (x : E) : E :=
  Q.same (Q.normalized x) x (Q.wf (Q.emptyCtx (constant k)) x)

private theorem sentenceCode_exact (x : E) (n : Nat) :
    unary (sentenceCode k x) n =
      bit ((decodeSentence k (unary x n)).isSome) := by
  rw [sentenceCode,Q.same_ok,Q.normalized_ok]
  have ec : unary (Q.emptyCtx (constant k)) n = Q.context (Ctx.empty k) := by
    rw [Q.emptyCtx_ok,Aperture.Code.constEq]
  split
  · rename_i h
    rw [Q.wf_ok ec h.symm]
    simp [decodeSentence,h]
    split <;> simp_all
  · rename_i h
    simp [decodeSentence,h,Aperture.Code.bit]

def dischargeCode : E :=
  let p := left arg
  let j := right arg
  Q.g (via parseCode p)
    (Q.g (sentenceCode k (left j))
      (Q.g (sentenceCode k (right j))
        (inc (pair (constant 13) (pair Q.fail (pair p Q.fail))))))

theorem dischargeCode_exact (n : Nat) :
    unary (dischargeCode k) n =
      (proofCodec k).withFailure.encode (((dischargeInput k).decode n).map
        (fun x => (translate k).transform x.1 x.2)) := by
  simp only [dischargeCode, Q.g_ok, oneE, parseCode_exact k, sentenceCode_exact, clock_code]
  simp only [dischargeInput, paired, CodeEncoding.withFailure, formulaCodec, proofCodec,
    translate, Aperture.Code.bit, stock, under]
  rcases Option.eq_none_or_eq_some (Read.parse (decode n).1) with hp | ⟨p,hp⟩
  · simp [hp]
  simp only [hp, (Read.parse_ok p _).mp hp]
  rcases Option.eq_none_or_eq_some (decodeSentence k (decode (decode n).2).1)
    with h | ⟨x,h⟩ <;>
    rcases Option.eq_none_or_eq_some (decodeSentence k (decode (decode n).2).2)
      with e | ⟨y,e⟩ <;> simp [h,e,proof,node,(Read.parse_ok p _).mp hp]

def numericalDischarge : Capability.Realization.NumericProofTranslation (translate k)
    abi (dischargeInput k) (proofCodec k).withFailure where
  index := serialFast (dischargeCode k)
  checked := check_fastSerial _
  exact n := (denote_fastSerial _ n).trans (dischargeCode_exact k n)

private def inferCode (k : Nat) := Q.checkAt (constant k) (left arg)

private theorem inferCode_exact (n : Nat) :
    unary (inferCode k) n = Q.ans ((Read.parse (decode n).1).bind (infer (Ctx.empty k))) := by
  rw [inferCode,Q.checkAt_ok,Aperture.Code.constEq,Aperture.Code.leftEq,argE]

def rawChecker : Capability.Realization.RawProofCheck (stock k)
    (proofCodec k) (judgmentCodec k) abi pairDecode where
  index := serialFast (matchGoal (inferCode k))
  checked := check_fastSerial _
  bit n := by
    rw [denote_fastSerial]
    exact matchGoal_bit _ _
  exact n := by
    rw [denote_fastSerial]
    exact matchGoal_iff _ _ _ (inferCode_exact k n)

end OrdinalAnalysisAdapters.Stock
