import PALogic.PRRepresentation
/-! Executable syntactic check for the independently defined nonempty
composition grammar. -/
set_option autoImplicit false
namespace PALogic.PRRepresentation
open Aperture.Bridge
def PositiveComp : {n : Nat} → PR n → Prop
  | _, .zero => True
  | _, .succ => True
  | _, .proj _ => True
  | _, @PR.comp _ m f gs => 0<m ∧ PositiveComp f ∧ ∀ i,PositiveComp (gs i)
  | _, .recN b r => PositiveComp b ∧ PositiveComp r

def positiveCheck : {n : Nat} → PR n → Bool
  | _, .zero => true
  | _, .succ => true
  | _, .proj _ => true
  | _, @PR.comp _ m f gs => decide (0<m) && positiveCheck f &&
      (List.ofFn fun i=>positiveCheck (gs i)).all id
  | _, .recN b r => positiveCheck b && positiveCheck r

theorem positiveCheckExact {n : Nat} (p : PR n) :
    positiveCheck p=true ↔ PositiveComp p := by
  induction p with
  | zero => simp [positiveCheck,PositiveComp]
  | succ => simp [positiveCheck,PositiveComp]
  | proj _ => simp [positiveCheck,PositiveComp]
  | @comp _ m f gs ih jh =>
    simp only [positiveCheck,PositiveComp,Bool.and_eq_true,decide_eq_true_eq,ih,List.all_eq_true,List.mem_ofFn]
    constructor
    · rintro ⟨⟨hm,hf⟩,hg⟩
      exact ⟨hm,hf,fun i=>(jh i).mp (hg _ ⟨i,rfl⟩)⟩
    · rintro ⟨hm,hf,hg⟩
      exact ⟨⟨hm,hf⟩,fun _ ⟨i,e⟩=>e ▸ (jh i).mpr (hg i)⟩
  | recN b r ih jh => simp [positiveCheck,PositiveComp,ih,jh]
end PALogic.PRRepresentation
