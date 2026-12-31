import OrdinalAnalysis.Registry

set_option autoImplicit false
namespace OrdinalAnalysis.Registry

universe u v

/-- One chosen target per named profile. The contract instantiations
below are optional and may be protocol-specific; no giant combined
structure is required. -/
structure Profile (key : Key) (Target : Type u) where
  target : Target

/-- A capability's witness type depends on the *same fixed target* as
the profile. This lets different profiles of one theory coexist without
accidentally combining proof witnesses from different representations. -/
structure ProfileEntry {key : Key} {Target : Type u}
    (P : Profile key Target) (Contract : Target → Sort v) where
  evidence : Contract P.target

end OrdinalAnalysis.Registry
