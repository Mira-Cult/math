module

public import Algebra.Variety

/-!
# Agreement of the syntactic and recognition conventions

A monoid with compatible order recognizes a language if and only if
the language's all-context syntactic monoid divides that monoid.
-/

@[expose] public section

namespace UnaryDyn

variable {α M : Type} [Monoid M] [PartialOrder M]

/-- In an upward recognizer, a comparison between two products implies
the corresponding comparison in every left and right context. The image
of the word morphism therefore maps monotonically onto the syntactic monoid. -/
theorem Recognizes.divides {L : Language α} (h : Recognizes M L) (ord : StableOrder M) :
    OrderDivides (Syntactic L) M := by
  obtain ⟨f, U, hU, hf⟩ := h
  have pres (x y : List α) (hp : letterProd f x ≤ letterProd f y) :
      synClass L x ≤ synClass L y := by
    rw [synClass_le]
    intro l r hx
    rw [hf, letterProd_append, letterProd_append] at hx ⊢
    exact hU (ord (ord le_rfl hp) le_rfl) hx
  let S : Submonoid M :=
    { carrier := Set.range (letterProd f)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x ++ y, letterProd_append f x y⟩ }
  have rep : ∀ s : S, ∃ x : List α, letterProd f x = s.val := fun s => s.property
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice rep
  let p (s : S) := synClass L (r s)
  have hp (s : S) (x : List α) (hx : letterProd f x = s.val) : p s = synClass L x :=
    le_antisymm (pres _ _ ((hr s).trans hx.symm).le) (pres _ _ (hx.trans (hr s).symm).le)
  let q : S →* Syntactic L :=
    { toFun := p
      map_one' := hp 1 [] rfl
      map_mul' := by
        intro x y
        apply hp (x * y) (r x ++ r y)
        rw [letterProd_append, hr, hr]
        rfl }
  refine ⟨S, q, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := synClass_surjective L a
    let s : S := ⟨letterProd f x, ⟨x, rfl⟩⟩
    exact ⟨s, hp s x rfl⟩
  · intro x y hxy
    exact pres (r x) (r y) (by rw [hr, hr]; exact hxy)

theorem recognizes_iff_divides (L : Language α) (ord : StableOrder M) :
    Recognizes M L ↔ OrderDivides (Syntactic L) M :=
  ⟨fun h => h.divides ord, fun d => d.recognizes (synLetter_spec L).recognizes⟩

/-- One may equivalently use the whole product as a recognizer. -/
theorem sigmaTwoGroup_iff_recognizes (L : Language α) :
    SigmaTwoGroup L ↔
      ∃ (M G : Type) (_ : Finite M) (_ : Finite G) (_ : Monoid M) (_ : PartialOrder M)
        (_ : Group G) (_ : MulDistribMulAction G M),
        SigmaTwoMonoid M ∧ MonotoneAction M G ∧ Recognizes (Cascade M G) L := by
  constructor
  · rintro ⟨M, G, fm, fg, mm, pm, gg, act, h, a, d⟩
    exact ⟨M, G, fm, fg, mm, pm, gg, act, h, a, d.recognizes (synLetter_spec L).recognizes⟩
  · rintro ⟨M, G, fm, fg, mm, pm, gg, act, h, a, r⟩
    exact ⟨M, G, fm, fg, mm, pm, gg, act, h, a, r.divides (cascade_stable h.stable a)⟩

end UnaryDyn
