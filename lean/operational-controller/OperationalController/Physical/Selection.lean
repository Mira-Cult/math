import OperationalController.Physical.InputCore
/-! The existing selector's list combinator, factored from concrete
cut and direct occurrence decoders. This does not implement those
decoders or prove their correctness. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Physical
namespace Selection
variable {W : Type}
abbrev Site := List Nat
def choices (cutAt directAt : Site → Option W) (a : Site) : List W :=
  (cutAt a).toList ++ (directAt a).toList
def menu (sites : List Site) (cutAt directAt : Site → Option W) : List W :=
  sites.flatMap (choices cutAt directAt)
def select (sites : List Site) (cutAt directAt : Site → Option W) : Option W :=
  (menu sites cutAt directAt).head?

theorem membership {sites : List Site} {c d : Site → Option W} {w : W} :
    w ∈ menu sites c d ↔ ∃ a ∈ sites, c a = some w ∨ d a = some w := by
  simp [menu,choices,List.mem_flatMap,Option.mem_toList]

theorem exhausted {sites : List Site} {c d : Site → Option W} :
    select sites c d = none ↔ ∀ a ∈ sites, c a = none ∧ d a = none := by
  constructor
  · intro h a ha
    have em := List.head?_eq_none_iff.mp h
    have no (w : W) (hw : c a = some w ∨ d a = some w) : False := by
      have q := membership.mpr ⟨a,ha,hw⟩
      rw [em] at q
      exact List.not_mem_nil q
    constructor
    · cases e : c a with
      | none => rfl
      | some w => exact (no w (.inl e)).elim
    · cases e : d a with
      | none => rfl
      | some w => exact (no w (.inr e)).elim
  · intro h
    apply List.head?_eq_none_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨a,ha,hw⟩ := membership.mp hw
    rcases h a ha with ⟨hc,hd⟩
    rcases hw with hw|hw
    · simp [hc] at hw
    · simp [hd] at hw

theorem cut_first {a : Site} {sites : List Site} {c d : Site → Option W} {w : W}
    (h : c a = some w) : select (a::sites) c d = some w := by
  simp [select,menu,choices,h]

theorem direct_first {a : Site} {sites : List Site} {c d : Site → Option W} {w : W}
    (hc : c a = none) (hd : d a = some w) :
    select (a::sites) c d = some w := by
  simp [select,menu,choices,hc,hd]

#print axioms membership
#print axioms exhausted
#print axioms cut_first
#print axioms direct_first
end Selection
end StockSponsor.Live.Gentzen.Physical
