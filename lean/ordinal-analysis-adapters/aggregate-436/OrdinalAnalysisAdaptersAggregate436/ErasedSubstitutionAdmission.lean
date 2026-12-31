import OrdinalAnalysisAdaptersAggregate436.ErasedSubstitutionRuntime
import OrdinalAnalysisAdaptersAggregate436.ErasedAddresses
import OrdinalAnalysisAdaptersAggregate436.PureSilentRuntime
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeQuery.NativeAnnotationErasure

theorem exponentMemberSize (xs : List Address) (x : Address) (h : x∈xs) :
    sizeOf x<sizeOf (Address.exponent xs) := by
  induction xs with
  | nil=>simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [Address.exponent];omega
    · have hi:=ih h
      simp [Address.exponent];omega

theorem SValRel.admitsAt {a : Address}
    (down : ∀ b : Address,sizeOf b<sizeOf a→∀ v w,SValRel v w→(SAdmits v b ↔ SAdmits w b))
    {v w : SValue} (h : SValRel v w) : SAdmits v a ↔ SAdmits w a := by
  induction h with
  | refl=>rfl
  | trans h k ih ik=>exact ih.trans ik
  | closure | poly | plusLeft | timesLeft=>constructor <;> intro h <;> cases h
  | @add v₁ v₂ w₁ w₂ h₁ h₂ _ _ =>
    cases a with
    | left b =>
      have h := down b (by simp <;> omega) _ _ h₁
      constructor
      · intro g;cases g with | left g=>exact .left (h.mp g)
      · intro g;cases g with | left g=>exact .left (h.mpr g)
    | right b =>
      have h := down b (by simp <;> omega) _ _ h₂
      constructor
      · intro g;cases g with | right g=>exact .right (h.mp g)
      · intro g;cases g with | right g=>exact .right (h.mpr g)
    | _=>constructor <;> intro h <;> cases h
  | @product v₁ v₂ w₁ w₂ h₁ h₂ _ _ =>
    cases a with
    | product b c =>
      have h := down c (by simp;omega) _ _ h₁
      have k := down b (by simp <;> omega) _ _ h₂
      constructor
      · intro g;cases g with | product g₁ g₂=>exact .product (k.mp g₁) (h.mp g₂)
      · intro g;cases g with | product g₁ g₂=>exact .product (k.mpr g₁) (h.mpr g₂)
    | _=>constructor <;> intro h <;> cases h
  | @exp v w h _ =>
    constructor
    · intro g
      obtain ⟨xs,eq,hv,hs⟩ := g.expInv
      rw [eq]
      exact .exponent (fun x hx=>(down x (by rw [eq];exact exponentMemberSize xs x hx) _ _ h).mp (hv x hx)) hs
    · intro g
      obtain ⟨xs,eq,hv,hs⟩ := g.expInv
      rw [eq]
      exact .exponent (fun x hx=>(down x (eq ▸ exponentMemberSize xs x hx) _ _ h).mpr (hv x hx)) hs
  | @indexed f g h _ =>
    cases a with
    | indexed n b =>
      constructor
      · intro g
        cases g with
        | indexed he ha =>
          obtain ⟨v,hv,hr⟩ := he.appSubForward h (.refl _)
          exact .indexed hv ((down b (by simp <;> omega) _ _ hr).mp ha)
      · intro g
        cases g with
        | indexed he ha =>
          obtain ⟨v,hv,hr⟩ := he.appSubBackward h (.refl _)
          exact .indexed hv ((down b (by simp <;> omega) _ _ hr).mpr ha)
    | _=>constructor <;> intro h <;> cases h

theorem SValRel.admitsIff {v w : SValue} (h : SValRel v w) (a : Address) :
    SAdmits v a ↔ SAdmits w a := by
  have H : ∀ n (a : Address),sizeOf a=n→∀ v w,SValRel v w→(SAdmits v a↔SAdmits w a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha v w h
      apply h.admitsAt
      intro b hb x y g
      exact ih (sizeOf b) (by omega) b rfl x y g
  exact H (sizeOf a) a rfl _ _ h

theorem compiledSilentAddressRuntime {t u : Shape} (h : NativeLongAsk.OrderTraversalShape.S.Step t none u)
    (o p s : Nat) (k : Shape) (hk : NativeLongAsk.OrderTraversalShape.S.Value k)
    {e : List SValue} {v : SValue}
    (hr : SRun (.eval (.app (OrderCPS.compileShape o p s t) k) e) v) :
    ∃ w,SRun (.eval (.app (OrderCPS.compileShape o p s u) k) e) w ∧
      ∀ a,SAdmits v a↔SAdmits w a := by
  obtain ⟨w,z,hw,h₁,h₂⟩ := compiledSilentRuntime h o p s k hk hr
  exact ⟨w,hw,fun a=>(h₁.admitsIff a).trans (h₂.admitsIff a).symm⟩

#print axioms SValRel.admitsIff
#print axioms compiledSilentAddressRuntime
end NativeLongAsk.OrderSemantic