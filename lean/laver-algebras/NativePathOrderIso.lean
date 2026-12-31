import NativeIntrinsicClassGeometry
import NativeCompileGreatestClass

/-! Exact extension-first history order of the native chart compiler. -/
namespace NativeOrderAssembly

structure WOData (A : Type) (r : A → A → Prop) : Prop where
  wf : WellFounded r
  trans : ∀ {a b c}, r a b → r b c → r a c
  tri : ∀ a b, r a b ∨ a=b ∨ r b a

theorem WOData.irrefl {A : Type} {r : A→A→Prop} (W : WOData A r) (a : A) : ¬ r a a :=
  W.wf.induction (C:=fun b => ¬r b b) a (fun b ih h=>ih b h h)

structure Iso {A B : Type} (r : A→A→Prop) (s : B→B→Prop) where
  f : A → B
  inj : Function.Injective f
  surj : Function.Surjective f
  order : ∀ a b, s (f a) (f b) ↔ r a b

def sumLt {A B : Type} (r : A→A→Prop) (s : B→B→Prop) : Sum A B → Sum A B → Prop
  | .inl a,.inl b => r a b
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr a,.inr b => s a b

def tagLt {B : Nat→Type} (s : ∀ i,B i→B i→Prop) :
    (Σ i,B i)→(Σ i,B i)→Prop
  | ⟨i,a⟩,⟨j,b⟩ => i<j ∨ ∃ h:i=j, s i a (cast (congrArg B h.symm) b)

theorem sumTri {A B : Type} {r : A→A→Prop} {s : B→B→Prop}
    (R : ∀ a b, r a b∨a=b∨r b a) (S : ∀ a b, s a b∨a=b∨s b a) :
    ∀ a b,sumLt r s a b∨a=b∨sumLt r s b a := by
  intro a b
  cases a with
  | inl a => cases b with
    | inl b =>
      rcases R a b with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    | inr b => exact Or.inl (by trivial)
  | inr a => cases b with
    | inl b => exact Or.inr (Or.inr (by trivial))
    | inr b =>
      rcases S a b with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)

theorem tagTri {B : Nat→Type} {s : ∀ i,B i→B i→Prop}
    (S : ∀ i a b, s i a b∨a=b∨s i b a) :
    ∀ a b,tagLt s a b∨a=b∨tagLt s b a := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact Or.inl (Or.inl h)
  · rcases S i a b with h|rfl|h
    · exact Or.inl (Or.inr ⟨rfl,h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Initial embeddings between well-orders are unique. -/
theorem initialUnique {A B : Type} {r : A→A→Prop} {s : B→B→Prop}
    (R : WOData A r) (S : WOData B s) (f g : A→B)
    (F : NativeFiniteActorLD.InitialEmbedding r s f)
    (G : NativeFiniteActorLD.InitialEmbedding r s g) : ∀ a, f a = g a := by
  intro a
  induction a using R.wf.induction with
  | h a ih =>
    rcases S.tri (f a) (g a) with h | e | h
    · obtain ⟨b,hb⟩ := G.initial a (f a) h
      have l : r b a := (G.order b a).1 (hb.symm ▸ h)
      have eq := ih b l
      have ba : b=a := F.injective (eq.trans hb)
      exact False.elim (R.irrefl a (ba ▸ l))
    · exact e
    · obtain ⟨b,hb⟩ := F.initial a (g a) h
      have l : r b a := (F.order b a).1 (hb.symm ▸ h)
      have eq := ih b l
      have ba : b=a := G.injective (eq.symm.trans hb)
      exact False.elim (R.irrefl a (ba ▸ l))

theorem initialCompose {A B C : Type} {r : A→A→Prop} {s : B→B→Prop} {t : C→C→Prop}
    {f : A→B} {g : B→C} (F : NativeFiniteActorLD.InitialEmbedding r s f)
    (G : NativeFiniteActorLD.InitialEmbedding s t g) :
    NativeFiniteActorLD.InitialEmbedding r t (g ∘ f) where
  injective := fun _ _ h => F.injective (G.injective h)
  order := fun a b => (G.order (f a) (f b)).trans (F.order a b)
  initial := by
    intro a c h
    obtain ⟨b,rfl⟩ := G.initial (f a) c h
    obtain ⟨x,rfl⟩ := F.initial a b ((G.order b (f a)).1 h)
    exact ⟨x,rfl⟩

theorem rangeEarlier {A : Nat→Type} {U : Type} (e : ∀ i,A i→U)
    (f : ∀ i,A i→A (i+1)) (compat : ∀ i x,e (i+1) (f i x)=e i x)
    (i j : Nat) (h:i≤j) (x:A i) : ∃ y:A j,e j y=e i x := by
  induction j with
  | zero =>
    have hi:i=0 := by omega
    subst i
    exact ⟨x,rfl⟩
  | succ j ih =>
    by_cases hi:i=j+1
    · subst i
      exact ⟨x,rfl⟩
    · obtain ⟨y,hy⟩ := ih (by omega)
      exact ⟨f j y,(compat j y).trans hy⟩

/-- An increasing union of initial order segments whose increments are
specified disjoint ordered blocks. -/
def unionMap {A B : Nat→Type} {U : Type}
    {a : ∀ i,A i→A i→Prop} {b : ∀ i,B i→B i→Prop}
    (e : ∀ i,A i→U) (blocks : ∀ i,Iso (sumLt (a i) (b i)) (a (i+1))) :
    Sum (A 0) (Σ i,B i) → U
  | .inl x => e 0 x
  | .inr ⟨i,x⟩ => e (i+1) ((blocks i).f (.inr x))

theorem unionOrder {A B : Nat→Type} {U : Type}
    {a : ∀ i,A i→A i→Prop} {b : ∀ i,B i→B i→Prop} {r : U→U→Prop}
    (R : WOData U r) (e : ∀ i,A i→U)
    (E : ∀ i,NativeFiniteActorLD.InitialEmbedding (a i) r (e i))
    (blocks : ∀ i,Iso (sumLt (a i) (b i)) (a (i+1)))
    (compat : ∀ i x,e (i+1) ((blocks i).f (.inl x))=e i x)
    (x y : Sum (A 0) (Σ i,B i)) :
    r (unionMap e blocks x) (unionMap e blocks y) ↔ sumLt (a 0) (tagLt b) x y := by
  have earlier (i j : Nat) (h:i≤j) (x:A i) :=
    rangeEarlier e (fun i x=>(blocks i).f (.inl x)) compat i j h x
  have step (i : Nat) (x : A i) (y : B i) :
      r (e i x) (e (i+1) ((blocks i).f (.inr y))) := by
    rw [←compat i x]
    exact (E (i+1)).order _ _ |>.2 ((blocks i).order _ _ |>.2 (by trivial))
  have sep (i j : Nat) (h:i≤j) (x:A i) (y:B j) :
      r (e i x) (e (j+1) ((blocks j).f (.inr y))) := by
    obtain ⟨z,hz⟩ := earlier i j h x
    rw [←hz]
    exact step j z y
  cases x with
  | inl x => cases y with
    | inl y => exact (E 0).order x y
    | inr y =>
      obtain ⟨j,y⟩ := y
      exact ⟨fun _=>True.intro,fun _=>sep 0 j (by omega) x y⟩
  | inr x => cases y with
    | inl y =>
      obtain ⟨i,x⟩ := x
      refine ⟨?_,False.elim⟩
      intro h
      exact R.irrefl _ (R.trans h (sep 0 i (by omega) y x))
    | inr y =>
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact ⟨fun _=>Or.inl h,fun _=>sep (i+1) j (by omega) ((blocks i).f (.inr x)) y⟩
      · change r (e i.succ ((blocks i).f (.inr x))) (e i.succ ((blocks i).f (.inr y))) ↔
          i<i ∨ ∃ h:i=i,b i x (cast (congrArg B h.symm) y)
        rw [(E (i+1)).order,(blocks i).order]
        change b i x y ↔ _
        simp
      · constructor
        · intro lt
          exact False.elim (R.irrefl _ (R.trans lt (sep (j+1) i (by omega) ((blocks j).f (.inr y)) x)))
        · intro ht
          rcases ht with lt|⟨eq,_⟩ <;> omega

def unionIso {A B : Nat→Type} {U : Type}
    {a : ∀ i,A i→A i→Prop} {b : ∀ i,B i→B i→Prop} {r : U→U→Prop}
    (R : WOData U r) (e : ∀ i,A i→U)
    (E : ∀ i,NativeFiniteActorLD.InitialEmbedding (a i) r (e i))
    (blocks : ∀ i,Iso (sumLt (a i) (b i)) (a (i+1)))
    (compat : ∀ i x,e (i+1) ((blocks i).f (.inl x))=e i x)
    (exhaust : ∀ x,∃ i,∃ y:A i,e i y=x)
    (aTri : ∀ x y,a 0 x y∨x=y∨a 0 y x)
    (bTri : ∀ i x y,b i x y∨x=y∨b i y x) :
    Iso (sumLt (a 0) (tagLt b)) r where
  f := unionMap e blocks
  order := unionOrder R e E blocks compat
  inj := by
    intro x y eq
    rcases sumTri aTri (tagTri bTri) x y with h|h|h
    · exact False.elim (R.irrefl _ (eq ▸ (unionOrder R e E blocks compat x y).2 h))
    · exact h
    · exact False.elim (R.irrefl _ (eq ▸ (unionOrder R e E blocks compat y x).2 h))
  surj := by
    intro x
    obtain ⟨i,y,rfl⟩ := exhaust x
    induction i with
    | zero => exact ⟨.inl y,rfl⟩
    | succ i ih =>
      obtain ⟨z,rfl⟩ := (blocks i).surj y
      cases z with
      | inl z =>
        obtain ⟨t,ht⟩ := ih z
        exact ⟨t,ht.trans (compat i z).symm⟩
      | inr z => exact ⟨.inr ⟨i,z⟩,rfl⟩

#print axioms initialUnique
#print axioms unionIso
end NativeOrderAssembly


namespace NativeOrderAssembly

def Iso.refl {A : Type} (r : A→A→Prop) : Iso r r where
  f := id
  inj := fun _ _ e=>e
  surj := fun a=>⟨a,rfl⟩
  order := fun _ _=>Iff.rfl

def Iso.trans {A B C : Type} {r : A→A→Prop} {s : B→B→Prop} {t : C→C→Prop}
    (F : Iso r s) (G : Iso s t) : Iso r t where
  f := G.f ∘ F.f
  inj := fun _ _ h => F.inj (G.inj h)
  surj := fun c=>by
    obtain ⟨b,rfl⟩ := G.surj c
    obtain ⟨a,rfl⟩ := F.surj b
    exact ⟨a,rfl⟩
  order := fun a b=>(G.order _ _).trans (F.order _ _)

noncomputable def Iso.symm {A B : Type} {r : A→A→Prop} {s : B→B→Prop}
    (F : Iso r s) : Iso s r where
  f := fun b=>Classical.choose (F.surj b)
  inj := fun a b h=>by
    have h₁:=Classical.choose_spec (F.surj a)
    have h₂:=Classical.choose_spec (F.surj b)
    change Classical.choose (F.surj a) = Classical.choose (F.surj b) at h
    rw [h] at h₁
    exact h₁.symm.trans h₂
  surj := fun a=>⟨F.f a,F.inj (Classical.choose_spec (F.surj (F.f a)))⟩
  order := fun a b=>by
    rw [←F.order,Classical.choose_spec (F.surj a),Classical.choose_spec (F.surj b)]

def sumMap {A B C : Type} (f : B→C) : Sum A B→Sum A C
  | .inl a=>.inl a
  | .inr b=>.inr (f b)

def sumIsoRight {A B C : Type} (r : A→A→Prop) {s : B→B→Prop} {t : C→C→Prop}
    (F : Iso s t) : Iso (sumLt r s) (sumLt r t) where
  f := sumMap F.f
  inj := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (F.inj (Sum.inr.inj h))
  surj := fun c=>by
    cases c with
    | inl a=>exact ⟨.inl a,rfl⟩
    | inr c=>
      obtain ⟨b,rfl⟩:=F.surj c
      exact ⟨.inr b,rfl⟩
  order := by
    intro a b
    cases a <;> cases b <;> simp [sumMap,sumLt,F.order]

def assocFun {A B C : Type} : Sum (Sum A B) C → Sum A (Sum B C)
  | .inl (.inl a)=>.inl a
  | .inl (.inr b)=>.inr (.inl b)
  | .inr c=>.inr (.inr c)

def assocIso {A B C : Type} (r : A→A→Prop) (s : B→B→Prop) (t : C→C→Prop) :
    Iso (sumLt (sumLt r s) t) (sumLt r (sumLt s t)) where
  f := assocFun
  inj := by
    intro a b h
    rcases a with (a|a)|a <;> rcases b with (b|b)|b <;> simp_all [assocFun]
  surj := by
    intro a
    rcases a with a|(a|a)
    · exact ⟨.inl (.inl a),rfl⟩
    · exact ⟨.inl (.inr a),rfl⟩
    · exact ⟨.inr a,rfl⟩
  order := by
    intro a b
    rcases a with (a|a)|a <;> rcases b with (b|b)|b <;> rfl

theorem isoLeftInitial {A B C : Type} {r : A→A→Prop} {s : B→B→Prop} {t : C→C→Prop}
    (I : Iso (sumLt r s) t) :
    NativeFiniteActorLD.InitialEmbedding r t (fun a=>I.f (.inl a)) where
  injective := fun _ _ h=>Sum.inl.inj (I.inj h)
  order := fun a b=>I.order (.inl a) (.inl b)
  initial := by
    intro a c h
    obtain ⟨b,rfl⟩:=I.surj c
    have l := (I.order b (.inl a)).1 h
    cases b with
    | inl b=>exact ⟨b,rfl⟩
    | inr b=>exact False.elim l

def unitLt (_ _ : Unit) := False

def kbLt : List Nat→List Nat→Prop
  | [],_ => False
  | _::_,[] => True
  | i::xs,j::ys => i<j∨i=j∧kbLt xs ys

theorem kbTri (x y : List Nat) : kbLt x y∨x=y∨kbLt y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [kbLt]
  | cons i x ih =>
    cases y with
    | nil => exact Or.inl (by trivial)
    | cons j y =>
      rcases Nat.lt_trichotomy i j with h|rfl|h
      · exact Or.inl (Or.inl h)
      · rcases ih y with h|rfl|h
        · exact Or.inl (Or.inr ⟨rfl,h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

open NativeLazyReceipt.Semantic

def validPath {S : Type} (G : SourceGraph S) (q : S) : List Nat→Prop
  | [] => True
  | i::w => G.active q=true ∧ validPath G (G.next q i) w

abbrev Paths {S : Type} (G : SourceGraph S) (q : S) := {w : List Nat // validPath G q w}
def pathLt {S : Type} (G : SourceGraph S) (q : S) (a b : Paths G q) := kbLt a.val b.val

theorem pathTri {S : Type} (G : SourceGraph S) (q : S) (a b : Paths G q) :
    pathLt G q a b∨a=b∨pathLt G q b a := by
  rcases kbTri a.val b.val with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr h)

def rootPath {S : Type} (G : SourceGraph S) (q : S) : Paths G q := ⟨[],True.intro⟩

def attachPath {S : Type} (G : SourceGraph S) (q : S) (act : G.active q=true)
    (i : Nat) (p : Paths G (G.next q i)) : Paths G q := ⟨i::p.val,act,p.property⟩

def activePathMap {S : Type} (G : SourceGraph S) (q : S) (act : G.active q=true) :
    Sum (Σ i, Paths G (G.next q i)) Unit → Paths G q
  | .inl ⟨i,p⟩=>attachPath G q act i p
  | .inr _=>rootPath G q

def activePathIso {S : Type} (G : SourceGraph S) (q : S) (act : G.active q=true) :
    Iso (sumLt (tagLt (fun i=>pathLt G (G.next q i))) unitLt) (pathLt G q) where
  f := activePathMap G q act
  inj := by
    intro a b h
    have eq:=congrArg Subtype.val h
    rcases a with ⟨i,p⟩|a <;> rcases b with ⟨j,q'⟩|b
    · change i::p.val=j::q'.val at eq
      obtain ⟨rfl,e⟩:=List.cons.inj eq
      have e' : p=q' := Subtype.ext e
      cases e'
      rfl
    · change i::p.val=[] at eq
      cases eq
    · change []=j::q'.val at eq
      cases eq
    · cases a;cases b;rfl
  surj := by
    rintro ⟨w,h⟩
    cases w with
    | nil=>exact ⟨.inr (),rfl⟩
    | cons i w=>exact ⟨.inl ⟨i,⟨w,h.2⟩⟩,rfl⟩
  order := by
    intro a b
    rcases a with ⟨i,p⟩|a <;> rcases b with ⟨j,q'⟩|b
    · change i<j∨i=j∧kbLt p.val q'.val ↔ i<j∨∃ h:i=j,pathLt G (G.next q i) p (cast _ q')
      by_cases e:i=j
      · subst j;simp [pathLt]
      · simp [e]
    · rfl
    · rfl
    · rfl

def terminalPathIso {S : Type} (G : SourceGraph S) (q : S) (h : G.active q=false) :
    Iso unitLt (pathLt G q) where
  f := fun _=>rootPath G q
  inj := by intro a b _;cases a;cases b;rfl
  surj := by
    rintro ⟨w,hw⟩
    cases w with
    | nil=>exact ⟨(),rfl⟩
    | cons i w=>exact False.elim (Bool.noConfusion (h.symm.trans hw.1))
  order := fun _ _=>Iff.rfl

#print axioms activePathIso
#print axioms terminalPathIso
end NativeOrderAssembly


namespace NativeOrderAssembly
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
theorem classWO {M : Carrier} (G : Good M) (P : LocalStair G) :
    WOData (RankClass G P) (classLt G P) :=
  ⟨classWF G P,fun h k=>classLTTrans G P _ _ _ h k,classLTTri G P⟩

def sumMapLeft {A B C : Type} (f : A→B) : Sum A C→Sum B C
  | .inl a=>.inl (f a)
  | .inr c=>.inr c

def sumIsoLeft {A B C : Type} {r : A→A→Prop} {s : B→B→Prop}
    (t : C→C→Prop) (F : Iso r s) : Iso (sumLt r t) (sumLt s t) where
  f := sumMapLeft F.f
  inj := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b=>exact congrArg Sum.inl (F.inj (Sum.inl.inj h))
      | inr b=>cases h
    | inr a =>
      cases b with
      | inl b=>cases h
      | inr b=>exact congrArg Sum.inr (Sum.inr.inj h)
  surj := by
    intro c
    cases c with
    | inl c=>
      obtain ⟨b,rfl⟩:=F.surj c
      exact ⟨.inl b,rfl⟩
    | inr c=>exact ⟨.inr c,rfl⟩
  order := by
    intro a b
    cases a <;> cases b <;> simp [sumMapLeft,sumLt,F.order]

/-- The exact disjoint order decomposition of the actual lifted chart. -/
def liftIso {M : Carrier} (G : Good M) (P : LocalStair G) (r : NTerm)
    (hi : ¬M (Marker r)) (hr : M r) :
    Iso (sumLt (classLt G P) unitLt) (classLt (G.lift hi hr) (localStairLift G P r hi hr)) := by
  let H:=G.lift hi hr
  let Q:=localStairLift G P r hi hr
  let f:=classEmbedding G P H Q (GameExtension.safe_lift G hi hr)
  let z:=rankMk H Q (specialPair G r hi hr)
  have h:=liftClassSuccessor G P r hi hr
  change InitialEmbedding (classLt G P) (classLt H Q) f ∧
      (∀ x,classLt H Q (f x) z) ∧ (∀ y,y=z∨∃ x,f x=y) at h
  let F : Sum (RankClass G P) Unit → RankClass H Q := fun
    | .inl x=>f x
    | .inr _=>z
  refine ⟨F,?_,?_,?_⟩
  · intro a b eq
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl (h.1.injective eq)
      | inr b=>
        have l := h.2.1 a
        change f a=z at eq
        rw [eq] at l
        exact False.elim (classLTIrrefl H Q z l)
    | inr a=>
      cases b with
      | inl b=>
        have l := h.2.1 b
        change z=f b at eq
        rw [←eq] at l
        exact False.elim (classLTIrrefl H Q z l)
      | inr b=>cases a;cases b;rfl
  · intro c
    rcases h.2.2 c with rfl | ⟨x,rfl⟩
    · exact ⟨.inr (),rfl⟩
    · exact ⟨.inl x,rfl⟩
  · intro a b
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact h.1.order a b
      | inr b=>exact ⟨fun _=>True.intro,fun _=>h.2.1 a⟩
    | inr a=>
      cases b with
      | inl b=>exact ⟨fun l=>classLTIrrefl H Q z (classLTTrans H Q _ _ _ l (h.2.1 b)),False.elim⟩
      | inr b=>exact ⟨classLTIrrefl H Q z,False.elim⟩

def chartTransport {M N : Carrier} (e:M=N) (G : Good M) (H : Good N)
    (P : LocalStair G) (Q : LocalStair H) : Iso (classLt G P) (classLt H Q) := by
  subst N
  exact Iso.refl _

def boardTransport {B C : PlainBoard} (e:B=C) (P : LocalStair B.good)
    (Q : LocalStair C.good) : Iso (classLt B.good P) (classLt C.good Q) := by
  subst C
  exact Iso.refl _

def compileStopIso {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (h : G.active q=false) (P : LocalStair B.good) :
    Iso (sumLt (classLt B.good P) (pathLt G q))
        (classLt (compile_stop G q B h).board.good (compileStopStair G q B h P)) :=
  (sumIsoRight _ (terminalPathIso G q h).symm).trans
    (liftIso B.good P B.reserve B.reserved.2.1 B.reserved.1)

/-- The actual active compile step has the old class interval followed
by the full extension-first path order of the fairly scheduled source. -/
def compileStepIso {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (act : G.active q=true)
    (rec : ∀ t,G.edge t q→∀ B,CompileResult G t B)
    (preserve : ∀ t (h : G.edge t q) (B : PlainBoard),LocalStair B.good→LocalStair (rec t h B).board.good)
    (typeChild : ∀ t (ht : G.edge t q) (B : PlainBoard) (P : LocalStair B.good),
      Iso (sumLt (classLt B.good P) (pathLt G t))
        (classLt (rec t ht B).board.good (preserve t ht B P)))
    (P : LocalStair B.good) :
    Iso (sumLt (classLt B.good P) (pathLt G q))
      (classLt (compile_step G q B act rec).board.good (compileStepStair G q B act rec preserve P)) := by
  let run : Nat → PlainBoard := Nat.rec B (fun i b => (rec (G.next q i) (G.step q act i) b).board)
  let returns (i : Nat) : CompileResult G (G.next q i) (run i) := rec (G.next q i) (G.step q act i) (run i)
  have next (i : Nat) : run (i+1)=(returns i).board := rfl
  let ds : Nat→Desc := fun i => (run i).desc
  let Ms : Nat→Carrier := fun i => (run i).desc.sem
  let ts : Nat→NTerm := fun i => (run i).reserve
  let ss : Nat→NTerm := fun i => (returns i).spareReserve
  have game : GameChain Ms := fun i => by
    change GameExtension (run i).desc.sem (run (i+1)).desc.sem
    rw [next i];exact (returns i).extension
  have chain : Chain Ms := fun i => (game i).1
  have Gs : ∀ i, Good (Ms i) := fun i => (run i).good
  have Ps : ∀ i, LocalStair (Gs i) := by
    intro i
    induction i with
    | zero=>exact P
    | succ i ih=>exact preserve _ (G.step q act i) (run i) ih
  let blocks (i : Nat) : Iso
      (sumLt (classLt (Gs i) (Ps i)) (pathLt G (G.next q i)))
      (classLt (Gs (i+1)) (Ps (i+1))) :=
    typeChild _ (G.step q act i) (run i) (Ps i)
  let Gun := Good.union_rank_free game Gs
  let Pun := localStairUnion game Gs Ps
  let e (i : Nat) := classEmbedding (Gs i) (Ps i) Gun Pun (game.union_game Gs i)
  have E (i : Nat) : InitialEmbedding (classLt (Gs i) (Ps i)) (classLt Gun Pun) (e i) :=
    gameClassInitial (Gs i) (Ps i) _ _ _
  have ex : ∀ x,∃ i,∃ y:RankClass (Gs i) (Ps i),e i y=x :=
    unionClassExhaustion game Gs Ps
  have compat (i : Nat) (x : RankClass (Gs i) (Ps i)) :
      e (i+1) ((blocks i).f (.inl x))=e i x :=
    initialUnique (classWO (Gs i) (Ps i)) (classWO Gun Pun) _ _
      (initialCompose (isoLeftInitial (blocks i)) (E (i+1))) (E i) x
  let U := unionIso (classWO Gun Pun) e E blocks compat ex
    (classLTTri (Gs 0) (Ps 0)) (fun i=>pathTri G (G.next q i))
  have sm : ∀ i, SmallStable (Ms i) (Ms (i+1)) (ts i) := fun i => by
    change SmallStable (run i).desc.sem (run (i+1)).desc.sem (run i).reserve
    rw [next i];exact (returns i).small
  have growth : ∀ i, leaves (ts i) < leaves (ts (i+1)) := fun i => by
    change leaves (run i).reserve < leaves (run (i+1)).reserve
    rw [next i];exact Nat.lt_trans (returns i).growth.1 (returns i).growth.2
  let frozen := ss 0
  have fRes1 : Reserve (Ms 1) frozen := (returns 0).spare_reserved
  have fslt : leaves frozen < leaves (ts 1) := (returns 0).growth.2
  have fstsmall := direct_union_small chain sm growth 1
  have frozenRes : Reserve (Union Ms) frozen :=
    ⟨⟨1,fRes1.1⟩,fun h => fRes1.2.1 ((fstsmall (.pair frozen .leaf) (by simp [leaves]; omega)).mp h),fRes1.2.2⟩
  let D := Desc.lift (.union ds) frozen
  have semEq : D.sem = Lift (Union Ms) (.pair frozen .leaf) := by
    change (Desc.lift (.union ds) frozen).sem = _
    rw [compile_lift_sem,compile_union_sem ds ts chain sm growth]
  let V := liftIso Gun Pun frozen frozenRes.2.1 frozenRes.1
  let J := sumIsoRight (classLt B.good P) (activePathIso G q act).symm
  let K := (assocIso (classLt B.good P) (tagLt (fun i=>pathLt G (G.next q i))) unitLt).symm
  let L := sumIsoLeft unitLt U
  let T := chartTransport semEq.symm (Gun.lift frozenRes.2.1 frozenRes.1)
    (compile_step G q B act rec).board.good
    (localStairLift Gun Pun frozen frozenRes.2.1 frozenRes.1)
    (compileStepStair G q B act rec preserve P)
  exact (((J.trans K).trans L).trans V).trans T

/-- An arbitrary real compiled chart has exactly its old class interval
followed by legal finite paths through the fair source, ordered by
extension-first Kleene--Brouwer comparison. No ordinal valuation appears. -/
theorem compilePathIsoExists {S : Type} (G : SourceGraph S) (q : S) :
    ∀ (B : PlainBoard) (P : LocalStair B.good),
    Nonempty (Iso (sumLt (classLt B.good P) (pathLt G q))
      (classLt (Compile.compute G q B).board.good (compileLocalStair G q B P))) := by
  induction q using G.wf.induction with
  | h q ih =>
    intro B P
    have eq : Compile.compute G q B=compileBody G q (fun t _ B=>Compile.compute G t B) B := by
      unfold Compile.compute;rw [WellFounded.fix_eq]
    by_cases a:G.active q=true
    · have e : Compile.compute G q B=compile_step G q B a (fun t _ B=>Compile.compute G t B) := by
        rw [eq];unfold compileBody;rw [dite_eq_left a]
      let I := compileStepIso G q B a _ (fun t _ b p=>compileLocalStair G t b p)
          (fun t ht b p=>Classical.choice (ih t ht b p)) P
      exact ⟨I.trans (boardTransport (congrArg CompileResult.board e).symm _ _)⟩
    · have f:G.active q=false:=by cases e:G.active q <;> simp_all
      have e : Compile.compute G q B=compile_stop G q B f := by
        rw [eq];unfold compileBody;rw [dite_eq_right a]
      exact ⟨(compileStopIso G q B f P).trans (boardTransport (congrArg CompileResult.board e).symm _ _)⟩

#print axioms liftIso
#print axioms compilePathIsoExists
end
end NativeOrderAssembly


namespace NativeOrderAssembly
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
noncomputable section
set_option maxHeartbeats 1000000

def baseIso : Iso unitLt (classLt NativeLazyReceipt.Semantic.Polynomial.baseGood localStairBase) := by
  let G := NativeLazyReceipt.Semantic.Polynomial.baseGood
  let P := localStairBase
  have z (c:RankClass G P) : c=classZero G P := by
    obtain ⟨a,rfl⟩:=Quotient.exists_rep c
    apply (rankMkZero G P a).2
    intro e
    rcases a with ⟨⟨a,b⟩,_⟩
    cases e
  refine ⟨fun _=>classZero G P,?_ ,?_,?_⟩
  · intro x y _
    cases x;cases y;rfl
  · intro c
    exact ⟨(),(z c).symm⟩
  · intro x y
    exact ⟨classLTIrrefl G P _,False.elim⟩

/-- The genuine two-label seed has precisely the two ordered seed classes. -/
def twoSeedIso : Iso (sumLt unitLt unitLt) (classLt CompileCanary.seed.good compileSeedStair) := by
  have e : CompileCanary.seed.desc.sem=Lift NativeLazyReceipt.Semantic.Polynomial.Base (.pair .leaf .leaf) := by
    change (Desc.lift .base .leaf).sem=_
    rw [compile_lift_sem]
    congr
    funext t;apply propext
    simp [Desc.sem,Desc.member,NativeLazyReceipt.Semantic.Polynomial.Base]
  let G:=NativeLazyReceipt.Semantic.Polynomial.baseGood
  have hi : ¬NativeLazyReceipt.Semantic.Polynomial.Base (Marker .leaf) := by intro h;cases h
  have hr : NativeLazyReceipt.Semantic.Polynomial.Base .leaf := rfl
  let V:= liftIso G localStairBase .leaf hi hr
  let T:=chartTransport e.symm (G.lift hi hr) CompileCanary.seed.good
    (localStairLift G localStairBase .leaf hi hr) compileSeedStair
  exact ((sumIsoLeft unitLt baseIso).trans V).trans T

theorem compileSeedPathIso {S : Type} (G : SourceGraph S) (q : S) :
    Nonempty (Iso (sumLt (sumLt unitLt unitLt) (pathLt G q))
      (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q))) := by
  obtain ⟨I⟩ := compilePathIsoExists G q CompileCanary.seed compileSeedStair
  exact ⟨(sumIsoLeft (pathLt G q) twoSeedIso).trans I⟩

#print axioms baseIso
#print axioms twoSeedIso
#print axioms compileSeedPathIso
end
end NativeOrderAssembly


namespace NativeOrderAssembly
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
noncomputable section

theorem actualStepClassLt {M : Carrier} (G : Good M) (P : LocalStair G)
    (q p : Paired M) (h : Step M p.val q.val) :
    classLt G P (rankMk G P p) (rankMk G P q) := by
  obtain ⟨ha,s,rfl⟩ := (stepIffAct G q p).mp h
  have hq : rankMk G P q ≠ classZero G P := fun e => ((rankMkZero G P q).mp e) ha
  change classLt G P (classMul G P (rankMk G P q) (rankMk G P s)) (rankMk G P q)
  rw [classProductExact]
  by_cases hlt : classLt G P (rankMk G P s) (rankMk G P q)
  · rw [ite_eq_left (Or.inr hlt)]
    exact hlt
  · rw [ite_eq_right (fun h=>h.elim hq hlt)]
    exact classZeroLower G P _ hq

/-- The intrinsic quotient order identifies exactly all attainable
lower classes of a fixed actual actor, not merely a simulation. -/
theorem classLowerIffMove {M : Carrier} (G : Good M) (P : LocalStair G)
    (c : RankClass G P) (q : Paired M) :
    classLt G P c (rankMk G P q) ↔
      ∃ p : Paired M, Step M p.val q.val ∧ rankMk G P p=c := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩:=Quotient.exists_rep c
    change lowerRank G p q at h
    exact ⟨act G q p,(stepIffAct G q _).2 ⟨h.1,p,rfl⟩,
      (rankMkEq G P _ _).2 (lowerRankSelect G P h)⟩
  · rintro ⟨p,h,rfl⟩
    exact actualStepClassLt G P q p h

theorem Iso.apply_symm {A B : Type} {r : A→A→Prop} {s : B→B→Prop}
    (I : Iso r s) (b : B) : I.f (I.symm.f b)=b :=
  Classical.choose_spec (I.surj b)

theorem Iso.symm_apply {A B : Type} {r : A→A→Prop} {s : B→B→Prop}
    (I : Iso r s) (a : A) : I.symm.f (I.f a)=a :=
  I.inj (I.apply_symm (I.f a))

/-- An address is strictly below the current address exactly if some
genuine right-multiplication move attains that address. -/
theorem addressLowerIffMove {A : Type} {r : A→A→Prop} {M : Carrier}
    (G : Good M) (P : LocalStair G) (I : Iso r (classLt G P))
    (a : A) (q : Paired M) :
    r a (I.symm.f (rankMk G P q)) ↔
      ∃ p : Paired M, Step M p.val q.val ∧ I.symm.f (rankMk G P p)=a := by
  rw [←I.order,I.apply_symm,classLowerIffMove G P]
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,h,by rw [e,I.symm_apply]⟩
  · rintro ⟨p,h,e⟩
    exact ⟨p,h,by rw [←e,I.apply_symm]⟩

abbrev ChartAddress {S : Type} (G : SourceGraph S) (q : S) :=
  Sum (Sum Unit Unit) (Paths G q)
def chartAddressLt {S : Type} (G : SourceGraph S) (q : S) :
    ChartAddress G q→ChartAddress G q→Prop :=
  sumLt (sumLt unitLt unitLt) (pathLt G q)

noncomputable def compileAddressIso {S : Type} (G : SourceGraph S) (q : S) :
    Iso (chartAddressLt G q)
      (classLt (Compile.compute G q CompileCanary.seed).board.good (allCompiledStair G q)) :=
  Classical.choice (compileSeedPathIso G q)

noncomputable def address {S : Type} (G : SourceGraph S) (q : S)
    (a : Paired (Compile.compute G q CompileCanary.seed).board.desc.sem) :
    ChartAddress G q :=
  (compileAddressIso G q).symm.f (rankMk _ _ a)

theorem compileAddressMoveIff {S : Type} (G : SourceGraph S) (q : S)
    (a : Paired (Compile.compute G q CompileCanary.seed).board.desc.sem)
    (b : ChartAddress G q) :
    chartAddressLt G q b (address G q a) ↔
      ∃ p : Paired (Compile.compute G q CompileCanary.seed).board.desc.sem,
        Step (Compile.compute G q CompileCanary.seed).board.desc.sem p.val a.val ∧
          address G q p=b :=
  addressLowerIffMove _ _ (compileAddressIso G q) b a

theorem compileAddressStep {S : Type} (G : SourceGraph S) (q : S)
    (a p : Paired (Compile.compute G q CompileCanary.seed).board.desc.sem)
    (h : Step (Compile.compute G q CompileCanary.seed).board.desc.sem p.val a.val) :
    chartAddressLt G q (address G q p) (address G q a) :=
  (compileAddressMoveIff G q a (address G q p)).2 ⟨p,h,rfl⟩

#print axioms classLowerIffMove
#print axioms addressLowerIffMove
#print axioms compileAddressMoveIff
#print axioms compileAddressStep
end
end NativeOrderAssembly
