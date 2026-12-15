import TMLibPA.TraceBeta

namespace TMLibPA.TraceSlots
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.TraceWitness TMLibPA.TraceInduction
set_option autoImplicit false

def readSlot (x b c : Nat) (i : Term) : Form :=
  (Trace3Seed.slot b c i (.var x)).toForm

/-- Scope-preserving elimination of one actual trace row binder. -/
theorem open_slot (x b c : Nat) (i : Term) (g h : Form) (p : PosForm)
    (fresh : x ∉ (Form.imp g h).freeVars)
    (proof : Derives (.imp (.and g (readSlot x b c i)) (.imp p.toForm h))) :
    Derives (.imp g (.imp (Trace3Seed.withSlot x b c i p).toForm h)) := by
  let z := Form.and (readSlot x b c i) p.toForm
  let w := Form.and (.lt (.var x) (.succ (.var b))) z
  let ctx := Form.and w g
  have betaFact : Derives (.imp ctx (readSlot x b c i)) :=
    imp_syl (imp_syl (and_left _ _) (and_right _ _)) (and_left _ _)
  have body : Derives (.imp ctx p.toForm) :=
    imp_syl (imp_syl (and_left _ _) (and_right _ _)) (and_right _ _)
  have came : Derives (.imp ctx (.and g (readSlot x b c i))) :=
    and_ctx (and_right _ _) betaFact
  have hproof := imp_mp_ctx (imp_syl came proof) body
  exact imp_swap (ex_close x fresh (discharge_and hproof))

theorem open_ignored (x b c : Nat) (i : Term) (g h : Form) (p : PosForm)
    (fresh : x ∉ (Form.imp g h).freeVars)
    (proof : Derives (.imp g (.imp p.toForm h))) :
    Derives (.imp g (.imp (Trace3Seed.withSlot x b c i p).toForm h)) :=
  open_slot x b c i g h p fresh (imp_syl (and_left _ _) proof)

end TMLibPA.TraceSlots
