import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPoolCapture
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem openPoolQuiet {q : Plan} {m d : Nat} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (vs defs : List Value) (w : Value)
    (hlen : vs.length=(poolTypes q.pool).length) :
    ArgsQuiet op (w::(vs++defs)) (poolRead (q.pool.map Entry.raise) (openPoolRead h)).args vs := by
  apply poolReadQuiet
  · intro i A hi v hv
    have hi' : i<vs.length := (List.getElem?_eq_some_iff.mp hv).choose
    change QuietPath op (.eval (.var (i+1)) (w::(vs++defs)) .done) (.ret v .done)
    apply quietVariable
    change (vs++defs)[i]?=some v
    rw [List.getElem?_append_left hi']
    exact hv
  · rw [poolTypesRaise q.pool q.depth (poolFits h),List.length_map]
    exact hlen

theorem openDefaultsQuiet {q : Plan} {m d : Nat} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (vs defs : List Value) (w : Value)
    (hlen : vs.length=(poolTypes q.pool).length) (hdefs : defs.length=q.depth) :
    ArgsQuiet op (w::(vs++defs)) (argsRead (defaultTypes (q.depth+1)) (openDefaultsRead h)) (w::defs) := by
  apply argsReadQuiet
  · intro i A hi v hv
    cases i with
    | zero =>
      cases hv
      change QuietPath op (.eval (.var 0) (w::(vs++defs)) .done) (.ret w .done)
      exact quietVariable rfl
    | succ i =>
      unfold openDefaultsRead
      simp only [Nat.succ_ne_zero,Checked.var]
      apply quietVariable
      have eq : (poolTypes q.pool).length+(i+1)=vs.length+i+1 := by omega
      rw [eq]
      change (vs++defs)[vs.length+i]?=some v
      rw [List.getElem?_append_right (by omega)]
      simpa using hv
  · simp [defaultTypes,hdefs]

theorem raisedCaptureSound {q : Plan} {m d : Nat} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (Q : SlotBank) (T : Cell→Value→Prop) (w : Value)
    (stable : ∀ i,Stable (Q i)) (hT : Stable T) (B : Form)
    (xs : List Cell) (e : List Value) (hp : EnvPool m d op q Q xs e) :
    ∃ us,EnvPool m d op (q.enter B) (extendSlots T Q) (xs.map (.guard d (.shift 1) false)) us ∧
      ArgsQuiet op (w::e) (raisedCapture h B) us := by
  obtain ⟨vs,defs,rfl,hp,hdefs⟩:=hp
  have hlen:=hp.lengths.2
  let p := poolRead (q.pool.map Entry.raise) (openPoolRead h)
  have hq := openPoolQuiet h op vs defs w hlen
  obtain ⟨rs,hr,hra⟩:=poolRaiseQuiet hp hq q.depth (poolFits h) stable hT
  have hd := openDefaultsQuiet h op vs defs w hlen hdefs
  refine ⟨rs++w::defs,⟨rs,w::defs,rfl,hr,by simp [Plan.enter,hdefs]⟩,?_⟩
  exact hra.append hd

theorem frozenCaptureSound {q : Plan} {m d : Nat} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (Q : SlotBank) (T : Cell→Value→Prop) (w : Value)
    (stable : ∀ i,Stable (Q i)) (hT : Stable T) (B : Form)
    (xs : List Cell) (e : List Value) (hp : EnvPool m d op q Q xs e) :
    ∃ us,EnvPool m d op (q.store B) (extendSlots T Q) (xs.map (.guard d (.shift 1) false)) us ∧
      ArgsQuiet op (w::e) (frozenCapture h B) us := by
  obtain ⟨vs,defs,rfl,hp,hdefs⟩:=hp
  have hlen:=hp.lengths.2
  have hq := openPoolQuiet h op vs defs w hlen
  obtain ⟨rs,hr,hra⟩:=poolRaiseQuiet hp hq q.depth (poolFits h) stable hT
  obtain ⟨ts,ht,hta⟩:=freezePoolQuiet q.pool _ rs _ hr hra
  have hd := openDefaultsQuiet h op vs defs w hlen hdefs
  refine ⟨ts++w::defs,⟨ts,w::defs,rfl,ht,by simp [Plan.store,hdefs]⟩,?_⟩
  exact hta.append hd

#print axioms raisedCaptureSound
#print axioms frozenCaptureSound
end Aperture.Graded.Port.DirectReader
