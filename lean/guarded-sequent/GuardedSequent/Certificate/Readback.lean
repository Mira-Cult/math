import GuardedSequent.Semantics.Sound
/-! Finite cut-free theorem for every checked stock proof at any finite
level k≥2. The conclusion has a fixed, computable guarded translation. -/
namespace RichGentzen
open Z3Source Signed
variable {k : Nat} {c : Ctx} {p : Pf} {q : Seq} {s : S} {i : Nat} {a : Fm}

def names : Names := fun t j => .p t.level j

def freeGuards (c : Ctx) : Br :=
  (List.range c.length).flatMap fun r =>
    let s := SortTy.ofLevel r
    (List.range (c.depth s)).map fun i => pos (.guard s (names s i))

def translate (c : Ctx) (q : Seq) : Br :=
  freeGuards c ++ (q.ant.map (fun a => pos (form names a))) ++
    (q.suc.map (fun a => neg (form names a)))

def typed (k : Nat) (C : Br) := ∀ m ∈ C, match m with
  | .pos a | .neg a => OK k [] a .fm

theorem fromLevel (s : S) : SortTy.ofLevel s.level = s :=
  SortTy.level_injective (SortTy.level_ofLevel _)

theorem free_mem (a : c.allows s = true) (d : i < c.depth s) :
    pos (E.guard s (names s i)) ∈ freeGuards c := by
  apply List.mem_flatMap.mpr
  refine ⟨s.level,List.mem_range.mpr (of_decide_eq_true a),?_⟩
  simp only [fromLevel]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr d,rfl⟩

theorem free_fits (len : c.length = k) :
    Fits (plain k) c names (fun _ => fresh k) := by
  have e : names = namesOf (fresh k) := by
    funext s i
    exact (fresh_tag k s i).symm
  rw [e]
  exact baseFits _ len

theorem free_stable (hk : 1 < k) (len : c.length = k) (q : Seq) :
    Stable c (fresh k) (fresh k) (translate c q) := by
  intro s i a d
  apply Good.refl hk
  apply (((free_fits len s i a d).good hk (allowed len a)).ground).positive
  exact List.mem_append_left _ (List.mem_append_left _ (free_mem a d))

theorem typed_free (hk : 1 < k) (len : c.length = k) : typed k (freeGuards c) := by
  intro m u
  obtain ⟨r,b,t⟩ := List.mem_flatMap.mp u
  obtain ⟨j,d,rfl⟩ := List.mem_map.mp t
  have f : c.allows (SortTy.ofLevel r) = true := by
    simp [Ctx.allows,SortTy.level_ofLevel,List.mem_range.mp b]
  exact ((free_fits len _ _ f (List.mem_range.mp d)).good hk (allowed len f)).wf

theorem typed_translate (hk : 1 < k) (len : c.length = k) (w : q.wf c = true) :
    typed k (translate c q) := by
  simp only [Seq.wf,Bool.and_eq_true,List.all_eq_true] at w
  intro m u
  rcases List.mem_append.mp u with g|g
  · rcases List.mem_append.mp g with f|f
    · exact typed_free hk len m f
    · obtain ⟨a,h,rfl⟩ := List.mem_map.mp f
      exact ((free_fits len).form hk len (w.1 a h)).wf
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp g
    exact ((free_fits len).form hk len (w.2 a h)).wf

theorem readback (hk : 1 < k) (len : c.length = k) (w : q.wf c = true) (h : Valid k c q) :
    CF k (translate c q) := by
  simp only [Seq.wf,Bool.and_eq_true,List.all_eq_true] at w
  apply Proves.finite (f := true)
  apply h _ _ (free_stable hk len q)
  · intro a u
    apply (((free_fits len).form hk len (w.1 a u)).ground).positive
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,u,rfl⟩))
  · intro a u
    apply (((free_fits len).form hk len (w.2 a u)).ground).negative
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a,u,rfl⟩)

/-- No closure or source-side condition beyond checker acceptance and
having a first predicate sort. The right side is literally cut-free. -/
theorem elimination (hk : 1 < c.length) (pOK : infer c p = some q) :
    typed c.length (translate c q) ∧ CF c.length (translate c q) :=
  ⟨typed_translate hk rfl (OpenWf.checked pOK),
    readback hk rfl (OpenWf.checked pOK) (valid hk rfl pOK)⟩

theorem guards_empty (k : Nat) : freeGuards (Ctx.empty k) = [] := by
  simp only [freeGuards,List.flatMap_eq_nil_iff]
  intro r h
  have a : r < k := by simpa [Ctx.empty] using h
  simp [Ctx.depth, Ctx.empty, SortTy.level_ofLevel, List.getD_eq_getElem?_getD, a]

theorem closed (hk : 1 < k) (pOK : infer (Ctx.empty k) p = some ⟨[],[a]⟩) :
    OK k [] (form names a) .fm ∧ CF k [neg (form names a)] := by
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  have r := elimination (by rwa [l]) pOK
  rw [l] at r
  simp only [translate,guards_empty,List.map_nil,List.map_cons,List.append_nil,List.nil_append] at r
  exact ⟨r.1 _ List.mem_cons_self, r.2⟩

#print axioms elimination
#print axioms closed
end RichGentzen
