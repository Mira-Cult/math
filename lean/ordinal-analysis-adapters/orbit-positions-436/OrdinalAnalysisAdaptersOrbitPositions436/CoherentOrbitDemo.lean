import OrdinalAnalysisAdaptersOrbitPositions436.PrependOneCoherent
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def zeroTags:CoherentTags zeroIndex where
  kind _:=.zero
  bottomValid:=rfl
  bottomZero:=rfl
  zeroExact:=by intro i hi h;simpa [zeroIndex] using hi
  min:=by intro i hi;exact .inl (by simpa [zeroIndex] using hi)
  succValid:=by intro i j hi h;cases h
  limitValid:=by intro i f hi h;cases h
  limitCover:=by intro i f hi h;cases h

theorem zeroImmediate:ImmediateSuccessors zeroTags where
  cover:=by intro i j hi h;cases h
theorem zeroGreatest:GreatestTag zeroIndex where
  valid:=rfl
  max:=by intro i hi;exact .inl (by simpa [zeroIndex] using hi)
theorem zeroRecursiveChildren:RecursiveTagChildren zeroTags where
  limitComp:=by intro i f h;cases h

def CoherentEffectiveIndex.zero:CoherentEffectiveIndex where
  effective:=EffectiveIndex.zero
  tags:=zeroTags
  immediate:=zeroImmediate
  greatest:=zeroGreatest
  recursiveChildren:=zeroRecursiveChildren

def CoherentEffectiveIndex.one:CoherentEffectiveIndex:=
  CoherentEffectiveIndex.zero.prependOne

noncomputable def CoherentEffectiveIndex.GOrbit (a:CoherentEffectiveIndex):Nat→CoherentEffectiveIndex
 | 0=>a
 | n+1=>(GOrbit a n).G

/-- Every external finite G iteration is an actual coherent index with
recursive position-map data. This is not the effective uniform ordinal
spectrum of the entire orbit, nor an ordinary ordinal-value theorem. -/
noncomputable def CoherentEffectiveIndex.GOrbitPositions (a:CoherentEffectiveIndex)(n:Nat):
    RecursivePositionMap (a.GOrbit n).effective.index:=
  (a.GOrbit n).effective.positions

#print axioms CoherentEffectiveIndex.GOrbit
#print axioms CoherentEffectiveIndex.GOrbitPositions
end NativeLongAsk.OrderSemantic.OrbitPosition
