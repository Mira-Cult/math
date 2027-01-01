import GradedClocks.ClosedOpening.Board


namespace Aperture.Graded.Port.Plan
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false
variable {n d i : Nat} {q : Plan}

/-- Deterministic compiler of each admitted local action to the original
numeric digit ABI; no proof enumeration or future history input. -/
def pickDigit (q : Plan) (i : Nat) : Nat := if q.fuel=0 then i else 5*i
def bindDigit : Nat := 1
def feedDigit (d : Nat) (a : Form) : Nat := 2+5*Form.put d a 0
def sealDigit (d : Nat) (f a : Form) : Nat := 3+5*Form.put d f (Form.put d a 0)
def replayDigit (d : Nat) (f : Form) : Nat := 4+5*Form.put d f 0

theorem nonPickEnabled (hq : q.valid n d=true) (hbase : (!q.base || !q.goal.flat)=true)
    (raw : Action Nat Nat) : q.enabled n d raw=true := by
  unfold enabled
  rw [hq]
  cases hb : q.base <;> cases hf : q.goal.flat <;> simp_all

theorem selectPick (h : i < q.pool.length) :
    (clock 0 d).select q.fuel q.pool.length (pickDigit q i) = .pick i := by
  unfold pickDigit
  cases hq : q.fuel with
  | zero => simp [clock,Nat.mod_eq_of_lt h]
  | succ p =>
    simp [clock,Nat.mul_div_cancel_left _ (by decide : 0<5),Nat.mod_eq_of_lt h]

theorem buildPick (hq : q.valid n d=true) (hi : q.has i=true) :
    q.build n d q.pool.length (pickDigit q i) = some (.pick i) := by
  have hl : i < q.pool.length := by
    by_cases h : i < q.pool.length
    · exact h
    · simp [has,List.getElem?_eq_none (Nat.le_of_not_gt h)] at hi
  unfold build
  rw [selectPick hl]
  simp [enabled,hq,choice,(q.matching).mpr hi]

theorem selectBind (h : 0<q.fuel) :
    (clock 0 d).select q.fuel q.pool.length bindDigit = .bind (q.fuel-1) := by
  cases he : q.fuel with
  | zero => omega
  | succ f => simp [clock,bindDigit]

theorem buildBind {v : Plan} (hq : q.valid n d=true)
    (hb : (!q.base || !q.goal.flat)=true) (hf : 0<q.fuel)
    (hc : q.childBind=some v) (hv : v.valid n d=true) :
    q.build n d q.pool.length bindDigit = some (.bind v) := by
  unfold build
  rw [selectBind hf]
  simp [nonPickEnabled hq hb,choice,hc,hv]

theorem selectFeed (a : Form) (h : 0<q.fuel) :
    (clock 0 d).select q.fuel q.pool.length (feedDigit d a) =
      .feed (q.fuel-1) (q.fuel-1) := by
  cases he : q.fuel with
  | zero => omega
  | succ f => simp [clock,feedDigit,Nat.add_mul_mod_self_left]

theorem buildFeed (a : Form) (hq : q.valid n d=true)
    (hb : (!q.base || !q.goal.flat)=true) (hf : 0<q.fuel)
    (hs : a.fits q.depth=true) (hz : q.depth≤d+1) (hd : a.heightCode≤d)
    (hu : (q.child (.arr a q.goal)).valid n d=true) (hv : (q.child a).valid n d=true) :
    q.build n d q.pool.length (feedDigit d a) =
      some (.feed (q.child (.arr a q.goal)) (q.child a)) := by
  unfold build
  rw [selectFeed a hf]
  simp [nonPickEnabled hq hb,feedDigit,choice,Nat.add_mul_div_left _ _ (by decide : 0<5),
    Form.unpack _ hs hz (Nat.lt_succ_of_le hd) 0,hu,hv]

theorem selectSeal (f a : Form) (h : 0<q.fuel) :
    (clock 0 d).select q.fuel q.pool.length (sealDigit d f a) =
      .seal (q.fuel-1) d := by
  cases he : q.fuel with
  | zero => omega
  | succ k => simp [clock,sealDigit,Nat.add_mul_mod_self_left]

theorem buildSeal (f a b : Form) (hq : q.valid n d=true)
    (hb : (!q.base || !q.goal.flat)=true) (hf : 0<q.fuel)
    (hz : q.depth≤d+1) (hsf : f.fits q.depth=true) (hdf : f.heightCode≤d)
    (hsa : a.fits q.depth=true) (hda : a.heightCode≤d)
    (hfb : f.body=some b) (hvf : (q.child f).valid n d=true)
    (hcan : q.canSeal n d f a b=true) (hw : b.wire.height≤d) :
    q.build n d q.pool.length (sealDigit d f a) =
      some (.seal (q.child f) ⟨d,b.wire,hw⟩) := by
  unfold build
  rw [selectSeal f a hf]
  simp [nonPickEnabled hq hb,sealDigit,choice,Nat.add_mul_div_left _ _ (by decide : 0<5),
    Form.unpack _ hsf hz (Nat.lt_succ_of_le hdf) (Form.put d a 0),
    Form.unpack _ hsa hz (Nat.lt_succ_of_le hda) 0,hfb,hvf,hcan,hw]

theorem selectReplay (f : Form) (h : 0<q.fuel) :
    (clock 0 d).select q.fuel q.pool.length (replayDigit d f) =
      .replay (q.fuel-1) := by
  cases he : q.fuel with
  | zero => omega
  | succ k => simp [clock,replayDigit,Nat.add_mul_mod_self_left]

theorem buildReplay (f b : Form) (hq : q.valid n d=true)
    (hb : (!q.base || !q.goal.flat)=true) (hf : 0<q.fuel)
    (hz : q.depth≤d+1) (hsf : f.fits q.depth=true) (hdf : f.heightCode≤d)
    (hfb : f.body=some b) (hvf : (q.child f).valid n d=true)
    (hcan : q.canReplay f b=true) :
    q.build n d q.pool.length (replayDigit d f) =
      some (.replay (q.child f)) := by
  unfold build
  rw [selectReplay f hf]
  simp [nonPickEnabled hq hb,replayDigit,choice,Nat.add_mul_div_left _ _ (by decide : 0<5),
    Form.unpack _ hsf hz (Nat.lt_succ_of_le hdf) 0,hfb,hvf,hcan]

#print axioms buildPick
#print axioms buildBind
#print axioms buildFeed
#print axioms buildSeal
#print axioms buildReplay
end Aperture.Graded.Port.Plan
