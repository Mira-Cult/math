import NativeRawLongBridge
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress
noncomputable section
variable {B : Base}

/-- The public raw term constructors with forward conversion and the
long-ladder grade checks on binder/operand types. Checked adapter for
this explicitly stated raw grammar, not a claim that the absent old
TypedFwd and LongTerm definitions were imported. -/
inductive RawTypedFwd (grade : Nat) : (Nat → Nat) → List Ty → NativeLongAsk.Term → Ty → Prop where
  | var {ctx Γ i a} : Γ[i]?=some a → RawTypedFwd grade ctx Γ (.var i) a
  | lam {ctx Γ a b m} : RawLongTy grade ctx a 0 → RawTypedFwd grade ctx (a::Γ) m b →
      RawTypedFwd grade ctx Γ (.lam a m) (.arr a b)
  | app {ctx Γ f x a b} : RawTypedFwd grade ctx Γ f (.arr a b) → RawTypedFwd grade ctx Γ x a →
      RawTypedFwd grade ctx Γ (.app f x) b
  | gen {ctx Γ n b m} : (kindSort n).level<grade →
      RawTypedFwd grade (setExtend n ctx) (Γ.map (fun a => a.ren (·+1))) m b →
      RawTypedFwd grade ctx Γ (.gen (levelKind n) m) (.all (levelKind n) b)
  | spec {ctx Γ f n b a} : RawTypedFwd grade ctx Γ f (.all (levelKind n) b) → RawLongTy grade ctx a n →
      RawTypedFwd grade ctx Γ (.spec f a) (b.plug a)
  | ask {ctx Γ f a} : RawTypedFwd grade ctx Γ f (.arr NativeLongAsk.CN a) →
      RawTypedFwd grade ctx Γ (.ask f) a
  | conv {ctx Γ m a b} : RawTypedFwd grade ctx Γ m a → RawTyFwd a b → RawTypedFwd grade ctx Γ m b

def HContext (grade : Nat) (ctx : Nat → Nat) (Γ : List HType) :=
  ∀ A ∈ Γ, A.level=0 ∧ HWellAt grade ctx A

theorem annotatedContextLift (ctx : Nat → Nat) (n : Nat) (Γ : List HType)
    (hΓ : HContext B.level ctx Γ) :
    HContext B.level (setExtend n ctx) (Γ.map (fun A => A.ren (·+1))) := by
  intro A hA
  obtain ⟨T,ht,e⟩ := List.mem_map.mp hA
  subst A
  have h := hΓ T ht
  exact ⟨(T.renLevel _).trans h.1,hWellRen _ _ _ _ (fun _ => rfl) h.2⟩

theorem annotatedContextErase (Γ : List HType) :
    (Γ.map (fun a => a.ren (·+1))).map HType.ty =
      (Γ.map HType.ty).map (fun a => a.ren (·+1)) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  exact HType.tyRen _ _

theorem hCNTy : hCN.ty = NativeLongAsk.CN := rfl

theorem annotateRawTyped {ctx Γ t a} (ht : RawTypedFwd B.level ctx Γ t a) :
    ∀ (Γ' : List HType), Γ'.map HType.ty=Γ → HContext B.level ctx Γ' →
      (∀ i, Admitted B (ctx i)) →
      ∃ A : HType, A.ty=a ∧ HTyped B.level ctx Γ' t A := by
  induction ht with
  | var h =>
    rename_i ctx Γ i a
    intro Γ' hΓ hw hc
    rw [←hΓ,List.getElem?_map] at h
    cases e : Γ'[i]? with
    | none => simp [e] at h
    | some A =>
      simp [e] at h
      have hm := List.mem_of_getElem? e
      exact ⟨A,h,.var e (hw A hm).1 (hw A hm).2⟩
  | lam hA ht ih =>
    rename_i ctx Γ a b m
    intro Γ' hΓ hw hc
    obtain ⟨A,eA,lA,hA'⟩ := annotateRawLongTy hA
    have hΓ' : (A::Γ').map HType.ty=a::Γ := by simp [eA,hΓ]
    have hw' : HContext B.level ctx (A::Γ') := by
      intro Y hy
      rcases List.mem_cons.mp hy with eq|hh
      · subst Y; exact ⟨lA,hA'⟩
      · exact hw _ hh
    obtain ⟨D,eD,hD⟩ := ih (A::Γ') hΓ' hw' hc
    refine ⟨.arr A D,by simp [HType.ty,eA,eD],?_⟩
    rw [← eA]
    exact .lam lA hA' hD
  | app hf hx ihf ihx =>
    rename_i ctx Γ f x a b
    intro Γ' hΓ hw hc
    obtain ⟨F,eF,hF⟩ := ihf Γ' hΓ hw hc
    obtain ⟨A,eA,hA⟩ := ihx Γ' hΓ hw hc
    cases F <;> simp [HType.ty] at eF
    rename_i L R
    have hwa := hTypedWell hA hc
    have hwf := (hTypedWell hF hc).2
    have eLA := hTypeUniqueAnnotation B.level ctx L A hwf.2.2.1 hwa.2 (eF.1.trans eA.symm)
    subst L
    exact ⟨R,eF.2,.app hF hA⟩
  | gen hn ht ih =>
    rename_i ctx Γ n b m
    intro Γ' hΓ hw hc
    have hΓ' := annotatedContextErase Γ'
    rw [hΓ] at hΓ'
    obtain ⟨A,eA,hA⟩ := ih (Γ'.map (fun a => a.ren (·+1))) hΓ' (annotatedContextLift ctx n Γ' hw)
      (admittedCtxExtend ctx hc n hn)
    exact ⟨.all n A,by simp [HType.ty,eA],.gen hn hA⟩
  | spec hf hA ih =>
    rename_i ctx Γ f n b a
    intro Γ' hΓ hw hc
    obtain ⟨F,eF,hF⟩ := ih Γ' hΓ hw hc
    obtain ⟨A,eA,lA,hA'⟩ := annotateRawLongTy hA
    cases F <;> simp [HType.ty] at eF
    rename_i m D
    have en := levelKindInjective eF.1
    subst m
    refine ⟨D.plug ctx A,by rw [HType.tyPlug,eA,eF.2],?_⟩
    rw [← eA]
    exact .spec hF lA hA'
  | ask hf ih =>
    rename_i ctx Γ f a
    intro Γ' hΓ hw hc
    obtain ⟨F,eF,hF⟩ := ih Γ' hΓ hw hc
    cases F <;> simp [HType.ty] at eF
    rename_i L R
    have hwf := (hTypedWell hF hc).2
    have eLC := hTypeUniqueAnnotation B.level ctx L hCN hwf.2.2.1 (hCNWell ctx) (eF.1.trans hCNTy.symm)
    subst L
    exact ⟨R,eF.2,.ask hF⟩
  | conv ht hcv ih =>
    rename_i ctx Γ m a b
    intro Γ' hΓ hw hc
    obtain ⟨A,eA,hA⟩ := ih Γ' hΓ hw hc
    have hwa := hTypedWell hA hc
    obtain ⟨D,eD,lD,hwD,cD⟩ := liftRawTyFwd hcv ctx hc A eA hwa.2
    exact ⟨D,eD,.conv hA cD (lD.trans hwa.1) hwD⟩

theorem rawRootAt (B : Base) (t : NativeLongAsk.Term) (a : Ty)
    (ht : RawTypedFwd B.level (fun _ => 0) [] t a) :
    ∃ A, A.ty=a ∧ HTyped B.level (fun _=>0) [] t A :=
  annotateRawTyped ht [] rfl (by intro A h; simp at h) (fun _ => admittedZero B)

/-- Same-grade actual historical numerical comparator from raw forward
typing and a fixed literal initial trace. The two syntactic certificates
are ordinary finite data; the kernel conclusion is actual Stock proof
existence at the stated grade. -/
theorem rawHistoricalRootStock {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term) (a : Ty)
    (ht : RawTypedFwd k (fun _ => 0) [] t a) (hscope : tmScoped 0 0 t)
    (quiet : NativeLongAsk.Term)
    (htrace : LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode quiet)) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula (beforeCodePR HistoricalCodec.markerNative (HistoricalCodec.tCode quiet)))]⟩ := by
  rw [HistoricalCodec.markerExact,←HistoricalCodec.tmCodeExact t] at *
  apply (iffStock _ hk).mpr
  intro M
  let B : Base := ⟨k,hk,M⟩
  obtain ⟨A,_,hA⟩ := rawRootAt B t a ht
  obtain ⟨C,hC⟩ := hRootRelated B t A hA hscope
  exact ccompToLiteralOrder HistoricalCodec.quietPR _ C (literalTracePreserves C _ _ htrace hC)

#print axioms annotateRawTyped
#print axioms rawHistoricalRootStock
end
end NativeLongAsk.FinitePlan.Numeric
