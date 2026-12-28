namespace LaverTools.FiniteLD.Doubling

abbrev GoodRow := {R : CoherentRows // R.Good}

def GoodRow.app (a b : GoodRow) : GoodRow :=
  ⟨a.val.app b.val, a.val.good_app b.val a.property b.property⟩

def GoodRow.comp (a b : GoodRow) : GoodRow :=
  ⟨a.val.comp b.val, a.val.good_comp b.val a.property b.property⟩

def GoodRow.one : GoodRow := ⟨CoherentRows.one, CoherentRows.good_one⟩

noncomputable def GoodRow.J (a : GoodRow) (r : Nat) : Nat :=
  a.val.action a.property r

noncomputable def GoodRow.cr (a : GoodRow) : Nat := a.val.crit

def GoodRow.tr (r : Nat) (a b : GoodRow) : Prop := a.val.a r=b.val.a r

theorem GoodRow.nonidentity (a : GoodRow) (h : a≠GoodRow.one) :
    a.val≠CoherentRows.one := by
  intro he
  exact h (Subtype.ext he)

theorem GoodRow.strict_mono (a : GoodRow) (x y : Nat) (h : x<y) :
    a.J x<a.J y :=
  LaverGap.crossing_strict a.val.periodTrace (a.val.action_cross a.property x)
    (a.val.action_cross a.property y) h

theorem GoodRow.trace_transport (r : Nat) (a b c : GoodRow) (h : GoodRow.tr r b c) :
    GoodRow.tr (a.J r) (a.app b) (a.app c) := by
  have he : b.val.value r=c.val.value r := congrArg (fun z : Rank (canonicalRank r) => (cycle z).val) h
  have hrow := LaverGap.trace_transport a.val.periodTrace (a.val.action_cross a.property r)
    b.val.value_coherent c.val.value_coherent he
  rw [← a.val.app_value b.val, ← a.val.app_value c.val] at hrow
  exact cycle_injective (Fin.ext hrow)

/-- Full abstract §2 gap-lemma structure on actual good coherent canonical
    rows. LT is not required for this structure's existence: LT is needed
    to prove that the monogenic generator belongs to it. -/
noncomputable def canonicalGoodAlgebra : LaverGap.GoodAlgebra GoodRow where
  app := GoodRow.app
  comp := GoodRow.comp
  one := GoodRow.one
  J := GoodRow.J
  cr := GoodRow.cr
  tr := GoodRow.tr
  mono := fun a x y h => by
    by_cases he : x=y
    · rw [he]; exact Nat.le_refl _
    · exact Nat.le_of_lt (a.strict_mono x y (by omega))
  strictMono := GoodRow.strict_mono
  fixes := fun a ha x hx =>
    a.val.fixes_below_critical (a.val.crit_rank (a.nonidentity ha)) hx
      (a.val.action_cross a.property x)
  moves := fun a ha x hx =>
    a.val.moves_above_critical (a.val.crit_rank (a.nonidentity ha)) a.J
      (a.val.action_cross a.property) x hx
  critical_app := fun a b hb => by
    have h := a.val.critical_app_eq b.val a.property (b.nonidentity hb)
    refine ⟨?_, h.2⟩
    intro he
    exact h.1 (congrArg Subtype.val he)
  app_action := fun a b r => a.val.action_app b.val a.property b.property r
  comp_action := fun a b r => a.val.action_comp b.val a.property b.property r
  braid := fun a b => Subtype.ext (a.val.braid b.val)
  comp_app := fun a b x => Subtype.ext (a.val.comp_app b.val x.val)
  ld := fun a b c => Subtype.ext (a.val.ld b.val c.val)
  one_app := fun a => Subtype.ext a.val.one_app
  tr_refl := fun _ _ => rfl
  tr_symm := fun _ _ _ h => h.symm
  tr_trans := fun _ _ _ _ h k => h.trans k
  tr_down := fun r s a b hrs hab => a.val.rows_down b.val r hab s hrs
  tr_app := fun r a b c d hab hcd => by
    change canonical r (a.val.a r) (c.val.a r) = canonical r (b.val.a r) (d.val.a r)
    rw [show a.val.a r=b.val.a r from hab, show c.val.a r=d.val.a r from hcd]
  tr_high := fun a ha r hr => (a.val.value_zero r).mp
    ((a.val.crit_rank (a.nonidentity ha) r).mpr hr)
  tr_transport := GoodRow.trace_transport
  tr_action := fun r a b x h _ hbelow =>
    a.val.trace_action_locality b.val h (a.val.action_cross a.property x)
      (b.val.action_cross b.property x) hbelow

/-- The formerly conditional alternate-copy gap theorem now applies to
    actual coherent good canonical Laver rows. -/
theorem canonical_alternate_copy_gap (l t : GoodRow) (ht : t≠GoodRow.one)
    (hδ : 0<l.J t.cr) (xs : List GoodRow)
    (hp : ∀ y ∈ canonicalGoodAlgebra.prefixes (l.comp t) xs,
      canonicalGoodAlgebra.CriticalBelow y (l.J t.cr)) :
    ∀ y ∈ canonicalGoodAlgebra.prefixes (l.comp t) xs,
      canonicalGoodAlgebra.Avoid y (l.J t.cr) (l.J (t.J t.cr)) :=
  canonicalGoodAlgebra.alternate_copy_gap l t ht hδ xs hp

#print axioms canonicalGoodAlgebra
#print axioms canonical_alternate_copy_gap
end LaverTools.FiniteLD.Doubling
