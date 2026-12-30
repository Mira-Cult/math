import FiniteOrderAnalysis.Internal.ApertureDiagramUnary

/-! Literal PR formulas are natural in every simultaneous block of
natural parameters. This is separate from evaluating a PR function on
standard inputs. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram
variable {k n m : Nat} {M : Henkin k}

def Graph (M : Henkin k) (p : PR n) (xs : Terms n) (y : NumTm) :=
  M.truth (represent p xs y)

theorem bundleShape {a : Fm} (g : 2 ≤ k) (m : Nat) (h : Shape k a) :
    Shape k (exVec m a) := by
  induction m generalizing a with
  | zero => exact h
  | succ _ u => exact u (a := .ex .nat a) ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) g,h⟩

theorem joinShape {f : Fin m → Fm} (h : ∀ i, Shape k (f i)) :
    Shape k (conjunction m f) := by
  induction m with
  | zero => trivial
  | succ _ u => exact ⟨h 0,u fun i => h i.succ⟩

theorem graphShape (g : 2 ≤ k) (p : PR n) (xs : Terms n) (y : NumTm) :
    Shape k (represent p xs y) := by
  have a : 0 < k := by omega
  have b : 1 < k := g
  induction p generalizing y with
  | zero | succ | proj => exact ⟨a,rfl,rfl⟩
  | @comp n m f gs hf hg =>
    rw [represent]
    exact bundleShape g m ⟨joinShape fun i => hg i _ _,hf _ _⟩
  | recN f s hf hs =>
    simp [represent,Shape,graph,Fm.memN,SortTy.real,SortTy.level,Tm.ty,a,b,hf,hs]

inductive Numeric : Assign.Map → Prop
  | empty : Numeric (Assign.embed Ren.idMap)
  | one (i : Nat) (u : NumTm) : Numeric (Assign.pick i (.num u))
  | pair {r q} : Numeric r → Numeric q → Numeric (Assign.comp r q)

theorem Numeric.up {q} (h : Numeric q) : Numeric (Assign.up q .nat) := by
  induction h with
  | empty => rw [Assign.up_embed,Ren.id_up]; exact .empty
  | one i u =>
    rw [Assign.up_pick (show (Tm.num u).ty = .nat from rfl)]
    exact .one _ _
  | pair _ _ l r => rw [Assign.up_comp]; exact .pair l r

theorem Numeric.form {q} (h : Numeric q) (p : PR n) (xs : Terms n) (y : NumTm) :
    Assign.fm q (represent p xs y) =
      represent p (fun i => Assign.num q.nv (xs i)) (Assign.num q.nv y) := by
  induction h generalizing xs y with
  | empty => simp only [Assign.fm_embed,Ren.id_fm,Assign.num_embed,Ren.id_num]
  | one i u =>
    rw [Assign.fm_pick (show (Tm.num u).ty = .nat from rfl)]
    simp only [Assign.num_pick]
    exact fillRep p xs y u i
  | pair _ _ l r => simp only [Assign.fm_comp,r,l,Assign.num_comp]

theorem numeric (z : Terms m) : Numeric (env z) := by
  induction m with
  | zero => exact .empty
  | succ j h => rw [env]; exact .pair (.one _ _) (h _).up

theorem Defined.graph (M : Henkin k) (g : 2 ≤ k) (p : PR m)
    {f : Terms n → Terms m} {q : Terms n → NumTm}
    (a : ∀ i, Computed n fun xs => f xs i) (b : Computed n q) :
    Defined M n (fun xs => Graph M p (f xs) (q xs)) := by
  obtain ⟨y,l⟩ := b
  let z : Terms m := fun i => Classical.choose (a i)
  have h (i : Fin m) (xs : Terms n) : Assign.num (env xs).nv (z i) = f xs i :=
    Classical.choose_spec (a i) xs
  refine ⟨_,graphShape g p z y,?_⟩
  intro xs
  simp only [(numeric xs).form,l,h,Graph]

theorem openVec (M : Henkin k) (g : 2 ≤ k) (m : Nat) {a : Fm} (s : Shape k a) :
    M.truth (exVec m a) ↔ ∃ z : Terms m, M.truth (Assign.fm (env z) a) := by
  induction m generalizing a with
  | zero =>
    simp only [exVec,env,Assign.fm_embed,Ren.id_fm]
    exact ⟨fun t => ⟨Fin.elim0,t⟩,fun ⟨_,t⟩ => t⟩
  | succ j h =>
    have d : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
    have u (z : Terms j) :
        M.truth (Assign.fm (env z) (.ex .nat a)) ↔
        ∃ x, M.truth (Assign.fm (env (terms x z)) a) := by
      refine Says.someN (x := Assign.fm (Assign.up (env z) .nat) a)
        (F := fun x => M.truth (Assign.fm (env (terms x z)) a))
        (fun x _ => ?_) (Shape.ready ⟨d,s.assign _⟩)
      rw [envOpen]; rfl
    rw [exVec,h (a := .ex .nat a) ⟨d,s⟩]
    constructor
    · rintro ⟨z,t⟩
      obtain ⟨x,v⟩ := (u z).mp t
      exact ⟨terms x z,v⟩
    · rintro ⟨z,t⟩
      exact ⟨tail z,(u _).mpr ⟨z 0,by rw [←unfoldTerms z]; exact t⟩⟩

theorem joinOpen (M : Henkin k) {a : Fin m → Fm} (s : ∀ i, Shape k (a i))
    (q : Assign.Map) :
    M.truth (Assign.fm q (conjunction m a)) ↔ ∀ i, M.truth (Assign.fm q (a i)) := by
  induction m with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,fun _ => ?_⟩
    have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
    exact ((M.laws l).neg (x := .bot) rfl).mpr (M.laws l).zero
  | succ j h =>
    have u := h (fun i => s i.succ)
    have r : Shape k (.and (Assign.fm q (a 0))
        (Assign.fm q (conjunction j (fun i => a i.succ)))) :=
      ⟨(s 0).assign _,(joinShape fun i => s i.succ).assign _⟩
    rw [conjunction,Assign.fm,(Says.conj (M := M) (Says.same _) (Says.same _) r.ready),u]
    exact ⟨fun ⟨f,b⟩ i => Fin.cases f b i,fun z => ⟨z 0,fun i => z i.succ⟩⟩

theorem compGraph (g : 2 ≤ k) (p : PR m) (ps : Fin m → PR n) (xs : Terms n) (y : NumTm) :
    Graph M (.comp p ps) xs y ↔
      ∃ zs : Terms m, (∀ i, Graph M (ps i) xs (zs i)) ∧ Graph M p zs y := by
  have b (i : Fin m) := graphShape g (ps i) (fun j => shift m (xs j)) (.var i)
  have a := graphShape g p (fun i => .var i) (shift m y)
  unfold Graph
  rw [represent,openVec M g m (show Shape k (.and _ _) from ⟨joinShape b,a⟩)]
  apply exists_congr
  intro zs
  have r := Shape.ready (x := .and _ _) (k := k)
    ⟨(joinShape b).assign (env zs),a.assign (env zs)⟩
  rw [Assign.fm,(Says.conj (M := M) (Says.same _) (Says.same _) r),joinOpen M b]
  simp only [(numeric zs).form,envOld,Assign.num,envVar]

end Aperture.Names

