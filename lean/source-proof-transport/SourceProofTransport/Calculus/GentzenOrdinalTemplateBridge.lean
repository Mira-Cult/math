import SourceProofTransport.Calculus.GentzenOrdinalGeneratedSource

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote
open Z3Source
open Aperture.Pure.Oracle (E Data Job Run Eval Dialogue Has follow reached)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open StockProfiles

/-- Compare the old scalar global Bill with a genuine selected
constructor tape, without using the unrelated role-use count. -/
theorem Bill.coversSelected {j t n} (b : Bill j t n) (g : Stream) :
    ∀ {y m}, Actual g j y m → m.length ≤ n := by
  induction b with
  | ret => intro _ _ h; cases h; decide
  | lam => intro _ _ h; cases h; decide
  | zero => intro _ _ h; cases h; decide
  | succ _ => intro _ _ h; cases h; decide
  | read => intro _ _ h; cases h; exact Nat.le_refl 1
  | base => intro _ _ h; cases h; decide
  | call _ ih =>
    intro _ _ h
    cases h with
    | call h => have q := ih h; simp only [List.length_cons]; omega
  | beta _ ih =>
    intro _ _ h
    cases h with
    | beta h => have q := ih h; simp only [List.length_cons]; omega
  | @bind m body ρ t k n r head tail ih jh =>
    intro _ _ h
    cases h with
    | bind first second =>
      have branchRet := (first.erases.unique (head.readback.runOn g)).symm ▸ reached g t
      have a := ih first
      have b := jh _ branchRet second
      simp only [List.length_cons,List.length_append]
      omega
  | @step z f i n r t k head tail ih jh =>
    intro _ _ h
    cases h with
    | step first second =>
      have branchRet := (first.erases.unique (head.readback.runOn g)).symm ▸ reached g t
      have a := ih first
      have b := jh _ branchRet second
      simp only [List.length_cons,List.length_append]
      omega
  | @advance f a i n r t k head tail ih jh =>
    intro _ _ h
    cases h with
    | advance first second =>
      have branchRet := (first.erases.unique (head.readback.runOn g)).symm ▸ reached g t
      have a := ih first
      have b := jh _ branchRet second
      simp only [List.length_cons,List.length_append]
      omega
  | pad _ le ih => intro _ _ h; exact Nat.le_trans (ih h) le

/-- The old checked finite template is a valid quiet child inside
a larger born query plan. Genuine normal-form endpoint evidence is
explicit; we do not reword a possibly branching old proof as quiet. -/
theorem Template.quiet_online {g R c L K} {W : Worlds c} {d : Source.Proof c L K} {s : Shape d}
    (template : Template g R s W) (w : W.Index) (Δ : Source.Frame c) (l : Source.Ls Δ L)
    (k : Source.Rs Δ K) (ρ : Env) (f : (W.frame w).Profile) (p : Pos (W.family w) L)
    (q : Neg (W.family w) K) (ready : (W.frame w).holds Δ ρ f)
    (pos : Fits ρ (W.family w).Value l p) (neg : Fits ρ (consumer (W.family w) R) k q)
    {out : Data} (quiet : Eval (.run (d.term Δ l k) ρ) (.leaf out)) :
    ∃ cert : Exact (.run (d.term Δ l k) ρ) (.leaf out), Depth 0 cert.plan ∧
      R out ∧ ∀ sourceReplies, (cert.plan.trace sourceReplies).length ≤ (template.compile w).quote f p q := by
  obtain ⟨t,b,valid⟩ := (template.compile w).sound Δ l k ρ f p q ready pos neg
  have e := b.readback.unique quiet
  cases e
  obtain ⟨cert⟩ := exactPlanFromEval b.readback
  exact ⟨cert,cert.funded .leaf,valid _ .here,fun replies => Bill.coversSelected b replies (cert.actual replies)⟩

/-- The whole point of the ordinal stage: constructing a suffix requires
the actual numeric return produced by the held oracle value.
Prefix shape and current scope are explicit in the after family. -/
def afterActualRead {ρ : Env} {i s l : Nat} (a : ρ s = .oracle)
    (d : ρ l = .num i) {body : E} {P : Data → Type}
    (after : (n : Nat) → Clocked (.run body (extend (.num n) ρ)) P 0) :
    Clocked (.run (.bind (.call s l) body) ρ) P 1 := by
  have read : Clocked (.invoke (ρ s) (ρ l)) (fun x => {n : Nat // x = .num n}) 1 :=
    a.symm ▸ d.symm ▸ Clocked.read i
  exact (read.changeJob (Actual.call (ρ:=ρ) (i:=s) (j:=l))).bindE
    (fun _ r => r.2.symm ▸ after r.1)

#print axioms Bill.coversSelected
#print axioms Template.quiet_online
#print axioms afterActualRead
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote
