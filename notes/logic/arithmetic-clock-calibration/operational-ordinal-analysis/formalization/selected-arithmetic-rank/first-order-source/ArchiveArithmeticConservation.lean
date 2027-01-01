import ModeAcaDerive
import ArchiveProofSoundness
import ArchiveClosedPrint
import ArithmeticHenkin.FirstOrderModelAxioms

/-! Exact first-order conservation for an original preprocessor
derivation whose endsequent is arithmetic and whose two free set
parameters are fixed. Interior set quantifiers are allowed in the
supplied original derivation. The output is genuine first-order
Hilbert derivation data, via the checked first-order completeness. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Subclock.Deduction.Aca.Model
open Subclock.Deduction Subclock.Deduction.Model
open L2Logic.L2 L2Logic.ACA0.DefinableSets
open L2Logic.ACA0.FirstOrder (Derives close complete)

def namedCtx (G:Context 0 2):List Form:=G.map (fun a=>print0 a.2)

theorem nameNames (a:Formula 0 2)(h:a.degree=0):L2Logic.ACA0.FirstOrder.twoNames (print0 a):=by
  intro X hx
  obtain ⟨i,rfl⟩:=printSets a.val h Fin.elim0 Fin.val X hx
  omega

def sequentForm (G:List Form)(p:Form):Form:=G.foldr Form.imp p
theorem closeExact (G:List Form)(p:Form):close (fun _=>False) G p=sequentForm G p:=by
  induction G with
  | nil=>rfl
  | cons a G ih=>change Form.imp a (close _ G p)=_;rw [ih];rfl
theorem sequentArith (G:List Form)(p:Form)(h:∀ a∈G,IsArith a)(hp:IsArith p):IsArith (sequentForm G p):=by
  induction G with
  | nil=>exact hp
  | cons a G ih=>exact ⟨h a (.head _),ih (fun b hb=>h b (.tail _ hb))⟩
theorem sequentNames (G:List Form)(p:Form)(h:∀ a∈G,L2Logic.ACA0.FirstOrder.twoNames a)
    (hp:L2Logic.ACA0.FirstOrder.twoNames p):L2Logic.ACA0.FirstOrder.twoNames (sequentForm G p):=by
  induction G with
  | nil=>exact hp
  | cons a G ih=>
    intro X hX
    exact (List.mem_append.mp hX).elim (h a (.head _) X) ((ih (fun b hb=>h b (.tail _ hb))) X)

theorem sequentTruth {M:Type}(A:Arithmetic M){P Q:M→Prop}
    (G:List Form)(p:Form)(a:Nat→M)(b:SEnv A P Q):
    holds A (sequentForm G p) a b↔((∀ f∈G,holds A f a b)→holds A p a b):=by
  induction G with
  | nil=>exact ⟨fun hp _=>hp,fun hp=>hp (by simp)⟩
  | cons f G ih=>
    constructor
    · intro h e
      exact ih.mp (h (e f (.head _))) (fun g hg=>e g (.tail _ hg))
    · intro h hf
      apply ih.mpr
      intro hg
      apply h
      intro g m
      exact (List.mem_cons.mp m).elim (fun e=>e ▸ hf) (hg g)

theorem arithmeticConservation (G:Context 0 2)(p:Formula 0 2)
    (sign:∀ v∈G,v.1=false)(flat:∀ v∈G,v.2.degree=0)(hf:p.degree=0)
    (d:Deriv arithmeticLeaves G p):
    Derives (fun _=>False) (close (fun _=>False) (namedCtx G) (print0 p)) := by
  rw [closeExact]
  apply complete
  · apply sequentArith
    · intro a ha
      obtain ⟨f,hf,rfl⟩:=List.mem_map.mp ha
      exact print0Arith f.2 (flat f hf)
    · exact print0Arith _ hf
  · apply sequentNames
    · intro a ha
      obtain ⟨f,hf,rfl⟩:=List.mem_map.mp ha
      exact nameNames f.2 (flat f hf)
    · exact nameNames _ hf
  · intro M A P Q H a
    rw [sequentTruth]
    intro hctx
    let b:SEnv A P Q:=baseSets A P Q
    let bs:Fin 2→DSet A P Q:=fun i=>b i.val
    have sound:=proofSound A (H.expansion A P Q) d.proof Fin.elim0 bs
    have parity (f:Formula 0 2)(hf:f.degree=0):
        holds A (print0 f) a b↔truth A f.val Fin.elim0 bs:=by
      have h:=printTruth A f.val hf f.property Fin.elim0 Fin.val a b (fun i=>i.elim0)
      have e:(fun i : Fin 0=>a (Fin.elim0 i))=Fin.elim0:=funext fun i=>i.elim0
      rwa [e] at h
    apply Classical.byContradiction
    intro hgoal
    apply sound
    apply deniedCons A (a:=Fin.elim0) (b:=bs) (v:=pos p)
    · exact fun t=>hgoal ((parity _ hf).mpr t)
    · intro v hv
      have sg:=sign v hv
      have hn:print0 v.2∈namedCtx G:=List.mem_map.mpr ⟨v,hv,rfl⟩
      unfold Denied
      rw [sg]
      exact (parity _ (flat v hv)).mp (hctx _ hn)

#print axioms arithmeticConservation
end Subclock.Deduction.Aca.Model
