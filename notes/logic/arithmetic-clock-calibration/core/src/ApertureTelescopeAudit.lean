import ApertureHeightAudit
import ApertureTelescopeSeparation
import ApertureWidePrefix

/-! New end-to-end axiom checks. The compiler, all finite-level
calibrations and arithmetic checker are imported from the frozen cone. -/

#print axioms Aperture.Graded.Wide.transition
#print axioms Aperture.Graded.Wide.legalCodeExact
#print axioms Aperture.Graded.Wide.decides
#print axioms Aperture.Graded.Wide.historyStrict
#print axioms Aperture.Graded.Wide.fixedSlice
#print axioms Aperture.Names.Mixed.Telescopic.decodePacked
#print axioms Aperture.Names.Mixed.Telescopic.interpret
#print axioms Aperture.Names.Mixed.Telescopic.determined
#print axioms Aperture.Names.Mixed.Telescopic.tabulate
#print axioms Aperture.Names.Mixed.Telescopic.solution
#print axioms Aperture.Names.Mixed.Telescopic.pivot
#print axioms Aperture.Names.Mixed.Telescopic.Scope.support
#print axioms Aperture.Names.Mixed.Telescopic.formScope
#print axioms Aperture.Names.Mixed.Telescopic.transports
#print axioms Aperture.Names.Mixed.Telescopic.wires
#print axioms Aperture.Names.Mixed.Telescopic.builds
#print axioms Aperture.Names.Mixed.Telescopic.loops
#print axioms Aperture.Names.Mixed.Telescopic.launch
#print axioms Aperture.Names.Mixed.Numerics.Width.Machine.transition
#print axioms Aperture.Names.Mixed.Numerics.Width.Machine.localRules
#print axioms Aperture.Names.Mixed.Numerics.Width.Machine.implementation
#print axioms Aperture.Names.Mixed.Numerics.Telescope.valid_at
#print axioms Aperture.Names.Mixed.Numerics.Telescope.laws
#print axioms Aperture.Names.Mixed.Numerics.Telescope.propagate
#print axioms Aperture.Names.Mixed.Numerics.Telescope.startActive
#print axioms Aperture.Names.Mixed.Numerics.Telescope.follow
#print axioms Aperture.Names.Mixed.Numerics.Telescope.freeFront
#print axioms Aperture.Names.Mixed.Numerics.Telescope.terminates
#print axioms Aperture.Names.Mixed.Numerics.Telescope.jump
#print axioms Aperture.Levels.jumps
#print axioms Aperture.Levels.growth
#print axioms Aperture.Levels.strictGrowth
#print axioms Aperture.Levels.levelStrictUnion
#print axioms Aperture.Levels.allLaunches
#print axioms Aperture.Levels.notEarlier
#print axioms Aperture.Levels.sharp
#print axioms Aperture.Levels.minimalProof
