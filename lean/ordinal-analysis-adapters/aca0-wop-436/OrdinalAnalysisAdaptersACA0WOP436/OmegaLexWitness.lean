import OrdinalAnalysisAdaptersACA0WOP436.OmegaLinearSource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open ParameterFreeReaders.PackedWords
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def prefixBody : Relation 4 :=
  .imp (ltR (.proj 0) (.proj 1)) (eqR (elem (.proj 0) (.proj 2)) (elem (.proj 0) (.proj 3)))
def prefixEq : Relation 3 := .all prefixBody

def properPrefixBody : Relation 3 :=
  .imp (ltR (.proj 0) (len (.proj 1))) (eqR (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2)))

def firstDiffBody : Relation 3 :=
  .and (ltR (.proj 0) (len (.proj 1)))
   (.and (ltR (.proj 0) (len (.proj 2)))
    (.and (lessX (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2))) prefixEq))

theorem prefixEqAt (k u v i a b:Term)
    (pref:D T Γ (prefixEq.compile (v3 k u v)))
    (lt:D T Γ (.lt i k))
    (ga:D T Γ (graph entryPR (v2 i u) a))
    (gb:D T Γ (graph entryPR (v2 i v) b)):
    D T Γ (.eq a b) := by
  have h:=allCompileElim prefixBody (v3 k u v) i pref
  have e:(Fin.cases i (v3 k u v):Fin 4→Term)=v4 i k u v:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) q) l) j
  rw [e] at h
  have ti:=(ltFlagRead (.proj 0) (.proj 1) (v4 i k u v) i k (eqRefl _) (eqRefl _)).mpr lt
  have eq:=mp h ti
  exact (eqFlagRead (elem (.proj 0) (.proj 2)) (elem (.proj 0) (.proj 3)) (v4 i k u v) a b
    (entryProjected 0 2 (v4 i k u v) a ga) (entryProjected 0 3 (v4 i k u v) b gb)).mp eq

theorem prefixEqIntro (k u v:Term)
    (point:∀ (Δ:List L2.Form)(i a b:Term),(∀ f∈Γ,f∈Δ)→
      D T Δ (.lt i k) → D T Δ (graph entryPR (v2 i u) a) →
      D T Δ (graph entryPR (v2 i v) b)→D T Δ (.eq a b)):
    D T Γ (prefixEq.compile (v3 k u v)) := by
  apply allCompileIntroFresh prefixBody (v3 k u v) []
  intro i _ _ _
  have e:(Fin.cases (.var i) (v3 k u v):Fin 4→Term)=v4 (.var i) k u v:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) q) l) j
  rw [e]
  apply introImp
  let Δ:=Γ++[(ltR (.proj 0) (.proj 1)).compile (v4 (.var i) k u v)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have chk:D T Δ ((ltR (.proj 0) (.proj 1)).compile (v4 (.var i) k u v)):=hyp (by simp [Δ])
  have lt:D T Δ (.lt (.var i) k):=
    (ltFlagRead (.proj 0) (.proj 1) (v4 (.var i) k u v) (.var i) k (eqRefl _) (eqRefl _)).mp chk
  let goal:=(eqR (elem (.proj 0) (.proj 2)) (elem (.proj 0) (.proj 3))).compile (v4 (.var i) k u v)
  apply withGraphValue entryPR (v2 (.var i) u) goal []
  intro a _ ga
  let Θ:=Δ++[graph entryPR (v2 (.var i) u) (.var a)]
  have ex2:∀ f∈Δ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue entryPR (v2 (.var i) v) goal []
  intro b _ gb
  let Ψ:=Θ++[graph entryPR (v2 (.var i) v) (.var b)]
  have ex3:∀ f∈Θ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have ex4:∀ f∈Δ,f∈Ψ:=fun f hf=>ex3 f (ex2 f hf)
  have eq:=point Ψ (.var i) (.var a) (.var b) (fun f hf=>ex4 f (ext f hf))
    (weaken lt ex4) (weaken ga ex3) gb
  exact (eqFlagRead (elem (.proj 0) (.proj 2)) (elem (.proj 0) (.proj 3))
    (v4 (.var i) k u v) (.var a) (.var b)
    (entryProjected 0 2 (v4 (.var i) k u v) _ (weaken ga ex3))
    (entryProjected 0 3 (v4 (.var i) k u v) _ gb)).mpr eq

theorem properPrefixLength (u v m n:Term)
    (pr:D T Γ (properPrefix.compile (v2 u v)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (lv:D T Γ (graph lengthPR (fun _=>v) n)):
    D T Γ (.lt m n) :=
  (ltFlagRead (len (.proj 0)) (len (.proj 1)) (v2 u v) m n
    (lengthValue 0 (v2 u v) m lu) (lengthValue 1 (v2 u v) n lv)).mp (mp ((under T Γ).and_left _ _) pr)

theorem properPrefixEq (u v m:Term)
    (pr:D T Γ (properPrefix.compile (v2 u v)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m)):
    D T Γ (prefixEq.compile (v3 m u v)) := by
  apply prefixEqIntro
  intro Δ i a b ext lt ga gb
  have all:D T Δ ((Relation.all properPrefixBody).compile (v2 u v)):=
    mp ((under T Δ).and_right _ _) (weaken pr ext)
  have h:=allCompileElim properPrefixBody (v2 u v) i all
  have e:(Fin.cases i (v2 u v):Fin 3→Term)=v3 i u v:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) k) j
  rw [e] at h
  have tg:=(ltFlagRead (.proj 0) (len (.proj 1)) (v3 i u v) i m (eqRefl _)
    (lengthValue 1 (v3 i u v) m (weaken lu ext))).mpr lt
  exact (eqFlagRead (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2)) (v3 i u v) a b
    (entryProjected 0 1 (v3 i u v) a ga) (entryProjected 0 2 (v3 i u v) b gb)).mp (mp h tg)

theorem firstDiffValues (u v j m n a b:Term)
    (h:D T Γ (firstDiffBody.compile (v3 j u v)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (lv:D T Γ (graph lengthPR (fun _=>v) n))
    (ga:D T Γ (graph entryPR (v2 j u) a))
    (gb:D T Γ (graph entryPR (v2 j v) b)):
    (D T Γ (.lt j m)) ∧ (D T Γ (.lt j n)) ∧
      (D T Γ (orderedPair a b)) ∧ (D T Γ (prefixEq.compile (v3 j u v))) := by
  change D T Γ (.and ((ltR (.proj 0) (len (.proj 1))).compile (v3 j u v))
    (.and ((ltR (.proj 0) (len (.proj 2))).compile (v3 j u v))
      (.and ((lessX (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2))).compile (v3 j u v))
        (prefixEq.compile (v3 j u v))))) at h
  let H:=under T Γ
  have h1:=mp (H.and_right _ _) h
  have h2:=mp (H.and_right _ _) h1
  exact ⟨(ltFlagRead (.proj 0) (len (.proj 1)) (v3 j u v) j m (eqRefl _) (lengthValue 1 (v3 j u v) m lu)).mp (mp (H.and_left _ _) h),
    (ltFlagRead (.proj 0) (len (.proj 2)) (v3 j u v) j n (eqRefl _) (lengthValue 2 (v3 j u v) n lv)).mp (mp (H.and_left _ _) h1),
    (lessXRead (elem (.proj 0) (.proj 1)) (elem (.proj 0) (.proj 2)) (v3 j u v) a b
      (entryProjected 0 1 (v3 j u v) a ga) (entryProjected 0 2 (v3 j u v) b gb)).mp (mp (H.and_left _ _) h2),
    mp (H.and_right _ _) h2⟩

theorem withFirstDiff (u v m n:Term)(goal:L2.Form)
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (lv:D T Γ (graph lengthPR (fun _=>v) n))
    (d:D T Γ (firstDifference.compile (v2 u v)))
    (branch:∀ (Δ:List L2.Form)(j a b:Term),(∀ f∈Γ,f∈Δ)→
      D T Δ (.lt j m)→D T Δ (.lt j n)→
      D T Δ (graph entryPR (v2 j u) a)→D T Δ (graph entryPR (v2 j v) b)→
      D T Δ (orderedPair a b)→D T Δ (prefixEq.compile (v3 j u v))→D T Δ goal):
    D T Γ goal := by
  apply existsCompileElimFresh firstDiffBody (v2 u v) goal d []
  intro j _ _ _ _
  have e:(Fin.cases (.var j) (v2 u v):Fin 3→Term)=v3 (.var j) u v:=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) k) i
  rw [e]
  let Δ:=Γ++[firstDiffBody.compile (v3 (.var j) u v)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have h:D T Δ (firstDiffBody.compile (v3 (.var j) u v)):=hyp (by simp [Δ])
  apply withGraphValue entryPR (v2 (.var j) u) goal []
  intro a _ ga
  let Θ:=Δ++[graph entryPR (v2 (.var j) u) (.var a)]
  have ex2:∀ f∈Δ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue entryPR (v2 (.var j) v) goal []
  intro b _ gb
  let Ψ:=Θ++[graph entryPR (v2 (.var j) v) (.var b)]
  have ex3:∀ f∈Θ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have ex4:∀ f∈Δ,f∈Ψ:=fun f hf=>ex3 f (ex2 f hf)
  have ex5:∀ f∈Γ,f∈Ψ:=fun f hf=>ex4 f (ext f hf)
  obtain ⟨lm,ln,cmp,pref⟩ := firstDiffValues u v (.var j) m n (.var a) (.var b)
    (weaken h ex4) (weaken lu ex5) (weaken lv ex5) (weaken ga ex3) gb
  exact branch Ψ (.var j) (.var a) (.var b) ex5 lm ln (weaken ga ex3) gb cmp pref

#print axioms prefixEqAt
#print axioms prefixEqIntro
#print axioms properPrefixEq
#print axioms withFirstDiff
end L2Logic.OmegaExponent
