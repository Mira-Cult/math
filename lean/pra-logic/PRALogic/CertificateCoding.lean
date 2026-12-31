import PRALogic.Certificates

/-! Canonical executable numeric serialization of the real finite PRA
certificates. The serialized value is independent of proof correctness.
Only the inverse chosen from injectivity is used by the host adapter;
this module does not claim a primitive-recursive raw proof decoder. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates
open Bridge Batch

def listCode : List Nat → Nat
  | [] => 0
  | a::as => encode a (listCode as) + 1

theorem listCode_injective {a b : List Nat} (h : listCode a = listCode b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [listCode]
  | cons a as ih =>
    cases b with
    | nil => simp [listCode] at h
    | cons b bs =>
      have h' := encodeInj.mp (Nat.succ.inj h)
      rw [h'.1,ih h'.2]

def contextCode (Γ : List Fm) : Nat := listCode (Γ.map Fm.code)

theorem contextCode_eq {Γ Δ : List Fm} : contextCode Γ = contextCode Δ ↔ Γ = Δ :=
  ⟨fun h => mapCode_inj _ _ (listCode_injective h), congrArg contextCode⟩

theorem fmCode_eq {p q : Fm} : p.code=q.code ↔ p=q := ⟨Fm.codeInj,congrArg Fm.code⟩
theorem tmCode_eq {t u : Tm} : t.code=u.code ↔ t=u := ⟨Tm.codeInj,congrArg Tm.code⟩
theorem prCode_eq {k : Nat} {f g : PR k} : prCode f=prCode g ↔ f=g := ⟨prInj,congrArg prCode⟩

def JudgCode (p : Judgment) : Nat := encode (contextCode p.context) p.conclusion.code

theorem judgCode_injective {a b : Judgment} (h : JudgCode a = JudgCode b) : a = b := by
  cases a; cases b
  have h' := encodeInj.mp h
  simp only [Judgment.mk.injEq]
  exact ⟨contextCode_eq.mp h'.1,fmCode_eq.mp h'.2⟩

def tmVectorCode {k : Nat} (v : Fin k → Tm) := arrayCode (fun i => (v i).code)
def prVectorCode {k m : Nat} (v : Fin m → PR k) := arrayCode (fun i => prCode (v i))

theorem tmVectorCode_eq {k : Nat} {v w : Fin k → Tm} : tmVectorCode v = tmVectorCode w ↔ v=w :=
  ⟨fun h => funext (fun i => Tm.codeInj (arrayInj h i)),congrArg tmVectorCode⟩
theorem prVectorCode_eq {k m : Nat} {v w : Fin m → PR k} : prVectorCode v = prVectorCode w ↔ v=w :=
  ⟨fun h => funext (fun i => prInj (arrayInj h i)),congrArg prVectorCode⟩

def Rule.key : Rule → List Nat
  | .hyp Γ p => [0,contextCode Γ,p.code]
  | .weaken Γ Δ p => [1,contextCode Γ,contextCode Δ,p.code]
  | .refl Γ t => [2,contextCode Γ,t.code]
  | .symm Γ t u => [3,contextCode Γ,t.code,u.code]
  | .trans Γ t u v => [4,contextCode Γ,t.code,u.code,v.code]
  | @Rule.cong Γ k f v w => [5,contextCode Γ,k,prCode f,tmVectorCode v,tmVectorCode w]
  | .nz Γ t => [6,contextCode Γ,t.code]
  | .inj Γ t u => [7,contextCode Γ,t.code,u.code]
  | @Rule.zero Γ k v => [8,contextCode Γ,k,tmVectorCode v]
  | @Rule.proj Γ k i v => [9,contextCode Γ,k,i.val,tmVectorCode v]
  | @Rule.comp Γ k m f g v => [10,contextCode Γ,k,m,prCode f,prVectorCode g,tmVectorCode v]
  | @Rule.recZ Γ k b r v => [11,contextCode Γ,k,prCode b,prCode r,tmVectorCode v]
  | @Rule.recS Γ k b r t v => [12,contextCode Γ,k,prCode b,prCode r,t.code,tmVectorCode v]
  | .falseE Γ p => [13,contextCode Γ,p.code]
  | .impI Γ p q => [14,contextCode Γ,p.code,q.code]
  | .impE Γ p q => [15,contextCode Γ,p.code,q.code]
  | .classical Γ p => [16,contextCode Γ,p.code]
  | .induction Γ p t k => [17,contextCode Γ,p.code,t.code,k]

set_option linter.unusedSimpArgs false in
theorem Rule.keyInj {a b : Rule} (h : a.key=b.key) : a=b := by
  cases a <;> cases b <;> simp [Rule.key,contextCode_eq,fmCode_eq,tmCode_eq] at h
  all_goals try contradiction
  all_goals try (simp_all only [Rule.hyp.injEq,Rule.weaken.injEq,Rule.refl.injEq,Rule.symm.injEq,Rule.trans.injEq,Rule.nz.injEq,Rule.inj.injEq,Rule.falseE.injEq,Rule.impI.injEq,Rule.impE.injEq,Rule.classical.injEq,Rule.induction.injEq])
  all_goals try (rcases h with ⟨rfl,rfl,h⟩; simp_all [prCode_eq,tmVectorCode_eq,prVectorCode_eq])
  case proj.proj => exact Fin.ext h.1
  case comp.comp =>
    rcases h with ⟨rfl,hf,hg,hv⟩
    simp_all [prCode_eq,prVectorCode_eq]

def Rule.code (r : Rule) : Nat := listCode r.key

theorem Rule.codeInj {a b : Rule} (h : a.code=b.code) : a=b := Rule.keyInj (listCode_injective h)

def Proof.code : Proof → Nat
  | .node r cs => encode r.code (arrayCode (fun i => (cs i).code))

theorem Proof.codeInj {a b : Proof} (h : a.code=b.code) : a=b := by
  induction a generalizing b with
  | node r cs ih =>
    cases b with
    | node s ds =>
      have he := encodeInj.mp h
      have eq := Rule.codeInj he.1
      subst s
      have hd := funext (fun i => ih i (arrayInj he.2 i))
      subst ds
      rfl

#print axioms Rule.codeInj
#print axioms Proof.codeInj
#print axioms judgCode_injective
end Aperture.PRA.Object.Certificates
