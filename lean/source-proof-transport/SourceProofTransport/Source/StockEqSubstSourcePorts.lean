import SourceProofTransport.Source.StockSingletonSourcePorts

/-! Exact original equality, subject, and result port ordering.
This does not synthesize either of the two operand proofs. -/
namespace StockEqSubstSourcePorts
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockIndOriginalGuardTable

def seq (t : SortTy) (x y : Tm) (a : Fm) : Seq :=
  ⟨[.eq t x y,a.subst t 0 x],[a.subst t 0 y]⟩

def tail (t : SortTy) (x y : Tm) (a : Fm) (ν : Names) (i : Nat) : List Port :=
  [⟨i,.equalityInput,.left 0,pos (form ν (.eq t x y))⟩,
   ⟨i+1,.subjectInput,.left 1,pos (form ν (a.subst t 0 x))⟩,
   ⟨i+2,.result,.right 0,neg (form ν (a.subst t 0 y))⟩]

theorem origin {p : Pf} {t : SortTy} {x y : Tm} {a : Fm}
    (h : asRule p = some (.eqSubst t x y a)) : p = .eqSubst t x y a := by
  cases p <;> simp_all [asRule]

structure Original (r : Request) (t : SortTy) (x y : Tm) (a : Fm) : Prop where
  context : r.context.allows t = true
  left : x.has r.context t = true
  right : y.has r.context t = true
  matrix : a.wf (r.context.push t) = true
  issued : reserve r.root r.sourcePath = some r
  table : Table r
  tags : ∃ P, r.ports = P ++ tail t x y a (nominal r.scope) P.length

theorem source {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (x y : Tm) (a : Fm)
    (rule : s.request.rule = .eqSubst t x y a) : Original s.request t x y a := by
  let r := s.request
  obtain ⟨N,q,S,I,V⟩ := StockTheorySourceView.ownView s
  have p := origin (V.sourceRule.trans (congrArg some rule))
  have infer' : infer N.ctx (.eqSubst t x y a) = some q := by rwa [← p]
  have src : q = seq t x y a ∧ ((N.ctx.allows t && x.has N.ctx t && y.has N.ctx t) &&
      a.wf (N.ctx.push t)) = true := by
    unfold infer at infer'
    split at infer'
    · rename_i good
      exact ⟨(Option.some.inj infer').symm,good⟩
    · contradiction
  have infs := Bool.and_eq_true_iff.mp src.2
  have hx := Bool.and_eq_true_iff.mp infs.1
  have ho := Bool.and_eq_true_iff.mp hx.1
  have causal : reserveAt R path N q = some r := by
    have e := s.issued
    unfold reserve at e
    rw [S] at e
    change (infer N.ctx N.proof).bind (reserveAt R path N) = _ at e
    rwa [I] at e
  let ν := nominal N.binders
  let gs := guardPorts N
  let ps := gs ++ tail t x y a ν gs.length
  let C := StockNominalShells.bracket ν N.ctx (seq t x y a)
  rw [src.1] at causal
  unfold reserveAt at causal
  rw [p] at causal
  change (if ps.map Port.row = C ∧ ps.map Port.index = List.range C.length then
    some (Request.mk R path N.targetPath N.binders N.ctx (.eqSubst t x y a) (seq t x y a) ps C) else none) = some r at causal
  split at causal
  · rename_i matched
    have H := Option.some.inj causal
    have hp : r.ports = ps := (congrArg Request.ports H).symm
    have hc : r.target = C := (congrArg Request.target H).symm
    refine ⟨V.context.symm ▸ ho.1,V.context.symm ▸ ho.2,V.context.symm ▸ hx.2,
      V.context.symm ▸ infs.2,StockPreparedTheorySource.reserveSame s,?_,?_⟩
    · refine ⟨by rw [hp,hc]; exact matched.1,by rw [hp,hc]; exact matched.2,?_,?_⟩
      · intro u at' v i key
        rw [hp] at at'
        rcases List.mem_append.mp at' with g | tk
        · rw [V.scope]
          exact sign g key
        · simp only [tail,List.mem_cons,List.mem_nil_iff,or_false] at tk
          rcases tk with h | h | h <;> rw [h] at key <;> cases key
      · intro v i allow index
        rw [V.context] at allow index
        obtain ⟨z,at',h⟩ := boxed N v i allow index
        exact ⟨z,by rw [hp]; exact List.mem_append_left _ at',h⟩
    · exact ⟨gs,by rw [hp,V.scope]⟩
  · contradiction

end StockEqSubstSourcePorts
