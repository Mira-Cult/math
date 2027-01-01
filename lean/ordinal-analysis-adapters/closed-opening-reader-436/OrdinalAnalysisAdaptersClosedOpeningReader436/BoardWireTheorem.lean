import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireBlank
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem plugFits (B D : Form) (z : Nat) (hb : B.fits 1) (hd : D.fits z) :
    (Form.plug D B).fits z := by
  induction B with
  | out => rfl
  | slot => exact hd
  | arr a b ia ib =>
    obtain ⟨ha,hb⟩:=(Bool.and_eq_true _ _).mp hb
    exact (Bool.and_eq_true _ _).mpr ⟨ia ha,ib hb⟩
  | closed | fold => exact hb

theorem markedPadIn (B D : Form) :
    inputPadRaw (markedShape D B) false=padRaw B := oldPadMarked D B
theorem markedPadOut (B D : Form) :
    outputPadRaw (markedShape D B) true=padRaw B := oldPadMarked D B

theorem closedWireExact (b : Form) (hb : b.fits 1) :
    (Form.closed b).wire=.pair b.blankTree := by
  change Raw.Wire.pair (b.stencil 1)=_
  rw [Form.silent hb (Nat.le_refl 1)]

theorem foldWireExact (b : Form) (hb : b.fits 1) :
    (Form.fold b).wire=.pair b.blankTree := by
  change Raw.Wire.pair (b.stencil 1)=_
  rw [Form.silent hb (Nat.le_refl 1)]

theorem pairDecision (w : Raw.Stencil 0) (u : Raw.Wire 0) (he : w.u=.pair u) :
    ∃ hu : u.height≤w.h-1,Raw.decide w=.paired ⟨w.h-1,u,hu⟩ := by
  cases w with
  | mk h v hfit =>
    change v=.pair u at he
    subst v
    exact ⟨by change u.height≤h-1; simp [Raw.Wire.height] at hfit; omega,rfl⟩

/-- The exact specialization wire and its reverse for the actual
marked body, with arbitrary related operand payloads and ambient
candidate bank. Under a retained binder the stencil is blank. -/
theorem markedWireBoth (m d : Nat) (op : ParameterFreeReaders.Op) (B D : Form)
    (z r : Nat) (Q R : SlotBank) (hb : B.fits 1) (hd : D.fits z)
    (eq : Q 0=Related m d op D r R) (hq : ∀ i,Stable (Q i)) (hr : ∀ i,Stable (R i))
    (h : Nat) (hw : B.wire.height≤h) :
    (∀ x v e,Related m d op B (r+1) Q x v →
      LocalSim m d op (Related m d op (Form.plug D B) r R) (.run x [.wire ⟨h,B.wire,hw⟩ 0 false])
        (wireConfigDir (markedShape D B) false v e)) ∧
    (∀ x v e,Related m d op (Form.plug D B) r R x v →
      LocalSim m d op (Related m d op B (r+1) Q) (.run x [.wire ⟨h,B.wire,hw⟩ 0 true])
        (wireConfigDir (markedShape D B) true v e)) := by
  induction B generalizing h with
  | out =>
    refine ⟨fun x v e hv=>?_,fun x v e hv=>?_⟩
    · exact wireBlankCore (m:=m) (d:=d) (op:=op) (relatedStable m d op .out r R hr) .out x v e h 0 false
        (relatedGroundGuard (gapGround 0 r (by omega)).flip hv)
    · exact wireBlankCore (m:=m) (d:=d) (op:=op) (relatedStable m d op .out (r+1) Q hq) .out x v e h 0 true
        (relatedGroundGuard (gapGround 0 r (by omega)) hv)
  | slot i =>
    have hi : i<1 := of_decide_eq_true hb
    have e : i=0 := by omega
    subst i
    exact ⟨fun x v e hv=>wireMarkedForward hd hr eq x v e h hv,
      fun x v e hv=>wireMarkedReverse hd hr hq eq x v e h hv⟩
  | arr a b ia ib =>
    obtain ⟨ha,hb'⟩:=(Bool.and_eq_true _ _).mp hb
    have hu : a.wire.height≤h-1 := by
      change max a.wire.height b.wire.height+1≤h at hw
      omega
    have hv : b.wire.height≤h-1 := by
      change max a.wire.height b.wire.height+1≤h at hw
      omega
    let u : Raw.Stencil 0 := ⟨h-1,a.wire,hu⟩
    let t : Raw.Stencil 0 := ⟨h-1,b.wire,hv⟩
    have hu' := ia ha (h-1) hu
    have hv' := ib hb' (h-1) hv
    have hf := plugFits (.arr a b) D z hb hd
    refine ⟨fun x v e rel=>?_,fun x v e rel=>?_⟩
    · exact wireArrowCore (markedShape D a) (markedShape D b) false 0 (r+1) r 1 z Q R hq hr hb hf
        (markedPadIn (.arr a b) D) rfl _ u t rfl hu'.2 hv'.1 x v e rel
    · exact wireArrowCore (markedShape D a) (markedShape D b) true 0 r (r+1) z 1 R Q hr hq hf hb
        rfl (markedPadOut (.arr a b) D) _ u t rfl hu'.1 hv'.2 x v e rel
  | closed b ih =>
    let w : Raw.Stencil 0 := ⟨h,(Form.closed b).wire,hw⟩
    obtain ⟨hu,hdec⟩:=pairDecision w b.blankTree (closedWireExact b hb)
    let u : Raw.Stencil 0 := ⟨h-1,b.blankTree,hu⟩
    have htarget : (Form.closed b).fits z := hb
    have bankEq (T : Cell→Value→Prop) : ∀ i,i<1→extendSlots T Q i=extendSlots T R i := by
      intro i hi
      have ei : i=0:=by omega
      subst i
      rfl
    refine ⟨fun x v e rel=>?_,fun x v e rel=>?_⟩
    · exact wirePairCore (blankShape b) (.closed (blankShape b)) false 0 (r+1) r 1 z Q R hq hr hb htarget
        (fun _ _ _ _=>Iff.rfl) rfl w u hdec
        (fun T hT=> (blankWireBoth m d op b 1 (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          hb (bankEq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).1) x v e rel
    · exact wirePairCore (blankShape b) (.closed (blankShape b)) true 0 r (r+1) z 1 R Q hr hq htarget hb
        (fun _ _ _ _=>Iff.rfl) rfl w u hdec
        (fun T hT=> (blankWireBoth m d op b 1 (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          hb (bankEq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).2) x v e rel
  | fold b ih =>
    have hf := ((Bool.and_eq_true _ _).mp hb).1
    let w : Raw.Stencil 0 := ⟨h,(Form.fold b).wire,hw⟩
    obtain ⟨hu,hdec⟩:=pairDecision w b.blankTree (foldWireExact b hf)
    let u : Raw.Stencil 0 := ⟨h-1,b.blankTree,hu⟩
    have htarget : (Form.fold b).fits z := hb
    have bankEq (T : Cell→Value→Prop) : ∀ i,i<1→extendSlots T Q i=extendSlots T R i := by
      intro i hi
      have ei : i=0:=by omega
      subst i
      rfl
    refine ⟨fun x v e rel=>?_,fun x v e rel=>?_⟩
    · exact wirePairCore (blankShape b) (.fold (blankShape b)) false 0 (r+1) r 1 z Q R hq hr hb htarget
        (fun _ _ _ _=>Iff.rfl) rfl w u hdec
        (fun T hT=> (blankWireBoth m d op b 1 (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          hf (bankEq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).1) x v e rel
    · exact wirePairCore (blankShape b) (.fold (blankShape b)) true 0 r (r+1) z 1 R Q hr hq htarget hb
        (fun _ _ _ _=>Iff.rfl) rfl w u hdec
        (fun T hT=> (blankWireBoth m d op b 1 (r+1) (extendSlots T Q) (extendSlots T R) (by omega)
          hf (bankEq T) (stableExtend hT hq) (stableExtend hT hr) (h-1) hu).2) x v e rel

#print axioms markedWireBoth
end Aperture.Graded.Port.DirectReader
