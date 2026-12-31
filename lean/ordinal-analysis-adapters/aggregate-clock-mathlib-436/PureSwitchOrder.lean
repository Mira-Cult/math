import PureRootOrd
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis Ordinal Aperture.Bridge
open OrderGradedTyping OrderFormation OrderPotential
noncomputable section
def zeroRoot (g : Nat) : RootExpr g := ⟨.var 0,.var rfl (rootIGraded g),.var 0⟩
def flagOne : PR 2 := .comp .succ (fun _=>.zero)
theorem flagOneTest (c n : Nat) : test flagOne c n=1 := rfl
def omegaRoot (g : Nat) : RootExpr g := switchRoot .zero 0 (zeroRoot g)
def repeatRoot {g : Nat} (t : RootExpr g) : RootExpr g := switchRoot flagOne 0 t

theorem omegaAdmits (g : Nat) (a : Address) :
    Admits (omegaRoot g).value a ↔ ∃ n,a=.indexed n (.right .unit) := by
  rw [omegaRoot,switchRootAdmits]
  constructor
  · rintro (h|⟨n,z,_,hn,_⟩)
    · exact h
    · exact False.elim (hn rfl)
  · exact Or.inl

theorem repeatAdmits {g : Nat} (t : RootExpr g) (a : Address) :
    Admits (repeatRoot t).value a ↔
      (∃ n,a=.indexed n (.right .unit)) ∨ (∃ n z,a=.indexed n (.left z) ∧ Admits t.value z) := by
  rw [repeatRoot,switchRootAdmits]
  constructor
  · rintro (h|⟨n,z,e,_,hz⟩)
    · exact .inl h
    · exact .inr ⟨n,z,e,hz⟩
  · rintro (h|⟨n,z,e,hz⟩)
    · exact .inl h
    · exact .inr ⟨n,z,e,by rw [flagOneTest];decide,hz⟩

theorem identityOrdLe {g : Nat} (a b : RootExpr g)
    (h : ∀ x,Admits a.value x→Admits b.value x) : a.ord≤b.ord :=
  addressOrdLe a b id h (fun _ _ _ _ e=>e) (fun _ _ _ _=>Iff.rfl)

theorem switchNoHit {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g)
    (hn : ∀ n,test p c n=0) : (switchRoot p c t).ord=(omegaRoot g).ord := by
  apply le_antisymm
  · apply identityOrdLe
    intro a h
    rw [omegaAdmits]
    rcases (switchRootAdmits p c t a).mp h with h|⟨n,z,e,hx,hz⟩
    · exact h
    · exact False.elim (hx (hn n))
  · apply identityOrdLe
    intro a h
    exact (switchRootAdmits p c t a).mpr (.inl ((omegaAdmits g a).mp h))

def indexShift (s : Nat) : Address→Address
  | .indexed n a=>.indexed (n+s) a
  | a=>a

theorem repeatIndex {g : Nat} {t : RootExpr g} {a : Address}
    (h : Admits (repeatRoot t).value a) : ∃ n b,a=.indexed n b := by
  rcases (repeatAdmits t a).mp h with ⟨n,e⟩|⟨n,b,e,h⟩
  · exact ⟨n,_,e⟩
  · exact ⟨n,_,e⟩
theorem switchEventually {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) (s : Nat)
    (hn : ∀ n,s≤n→test p c n≠0) : (switchRoot p c t).ord=(repeatRoot t).ord := by
  apply le_antisymm
  · apply identityOrdLe
    intro a h
    apply (repeatAdmits t a).mpr
    rcases (switchRootAdmits p c t a).mp h with h|⟨n,z,e,_,hz⟩
    · exact .inl h
    · exact .inr ⟨n,z,e,hz⟩
  · apply addressOrdLe _ _ (indexShift s)
    · intro a h
      apply (switchRootAdmits p c t _).mpr
      rcases (repeatAdmits t a).mp h with ⟨n,rfl⟩|⟨n,z,rfl,hz⟩
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨_,_,rfl,hn _ (by omega),hz⟩
    · intro a b ha hb h
      obtain ⟨n,x,rfl⟩:=repeatIndex ha
      obtain ⟨m,y,rfl⟩:=repeatIndex hb
      simp [indexShift] at h
      exact congrArg₂ Address.indexed (by omega : n=m) h.2
    · intro a b ha hb
      obtain ⟨n,x,rfl⟩:=repeatIndex ha
      obtain ⟨m,y,rfl⟩:=repeatIndex hb
      simp [indexShift,Address.before]

theorem repeatMajor {g : Nat} (t : RootExpr g) : t.ord≤(repeatRoot t).ord := by
  apply addressOrdLe _ _ (fun a=>.indexed 0 (.left a))
  · intro a ha
    exact (repeatAdmits t _).mpr (.inr ⟨0,a,rfl,ha⟩)
  · intro a b _ _ e
    simpa using e
  · intro a b _ _
    simp [Address.before]

def rootIn {X : Type} {r : X→X→Prop} {g : Nat} (t : RootExpr g) (f : X→Address)
    (hi : Function.Injective f) (hv : ∀ x,Admits t.value (f x))
    (hc : ∀ x y,Address.before (f x) (f y)=true ↔ r x y) : RelEmbedding r t.order.lt := by
  let B:=t.names
  let z (x : X) := Classical.choose (B.complete _ (hv x))
  have hz (x : X): B.name (z x)=f x:=Classical.choose_spec (B.complete _ (hv x))
  refine ⟨⟨z,fun {x y} e=>hi ((hz x).symm.trans ((congrArg B.name e).trans (hz y)))⟩,?_⟩
  intro x y
  change t.order.lt (z x) (z y) ↔ r x y
  rw [←B.exact,hz,hz]
  exact hc _ _
theorem rootInName {X : Type} {r : X→X→Prop} {g : Nat} (t : RootExpr g) (f : X→Address)
    (hi : Function.Injective f) (hv : ∀ x,Admits t.value (f x))
    (hc : ∀ x y,Address.before (f x) (f y)=true ↔ r x y) (x : X) :
    t.names.name (rootIn t f hi hv hc x)=f x:=
  Classical.choose_spec (t.names.complete _ (hv x))

def rootOut {X : Type} {r : X→X→Prop} {g : Nat} (t : RootExpr g) (f : Address→X)
    (hi : ∀ x y,Admits t.value x→Admits t.value y→f x=f y→x=y)
    (hc : ∀ x y,Admits t.value x→Admits t.value y→(r (f x) (f y) ↔ Address.before x y=true)) :
    RelEmbedding t.order.lt r := by
  let B:=t.names
  refine ⟨⟨fun x=>f (B.name x),fun {x y} h=>B.injective x y (hi _ _ (B.valid x) (B.valid y) h)⟩,?_⟩
  intro x y
  change r (f (B.name x)) (f (B.name y)) ↔ t.order.lt x y
  rw [←B.exact]
  exact hc _ _ (B.valid x) (B.valid y)

def omegaName (n : Nat) : Address := .indexed n (.right .unit)
def omegaDecode (a : Address) : Nat := match a with | .indexed n _=>n | _=>0
theorem omegaRootOrd (g : Nat) : (omegaRoot g).ord=Ordinal.omega0 := by
  let t:=omegaRoot g
  letI:=t.wo
  have a : RelEmbedding (fun n m : Nat=>n<m) t.order.lt :=
    rootIn t omegaName (by intro x y e;simpa [omegaName] using e)
      (fun n=>(omegaAdmits g _).mpr ⟨n,rfl⟩)
      (by intro n m;simp [omegaName,Address.before])
  have b : RelEmbedding t.order.lt (fun n m : Nat=>n<m) :=
    rootOut t omegaDecode
      (by intro x y hx hy h;obtain ⟨n,rfl⟩:=(omegaAdmits g x).mp hx
          obtain ⟨m,rfl⟩:=(omegaAdmits g y).mp hy
          simpa [omegaDecode] using h)
      (by intro x y hx hy;obtain ⟨n,rfl⟩:=(omegaAdmits g x).mp hx
          obtain ⟨m,rfl⟩:=(omegaAdmits g y).mp hy
          simp [omegaDecode,Address.before])
  have h₁:=a.ordinal_type_le
  have h₂:=b.ordinal_type_le
  change Ordinal.type ((·<·) : Nat→Nat→Prop)≤t.ord at h₁
  change t.ord≤Ordinal.type ((·<·) : Nat→Nat→Prop) at h₂
  rw [←Ordinal.type_nat_lt]
  exact le_antisymm h₂ h₁

def omegaSquareName (x : Nat×Nat) : Address :=
  .indexed x.1 (.left (omegaName x.2))
def omegaSquareDecode (a : Address) : Nat×Nat :=
  match a with
  | .indexed n (.left z)=> (2*n,omegaDecode z)
  | .indexed n (.right _)=> (2*n+1,0)
  | _=>(0,0)

abbrev NatLex := Prod.Lex ((·<·) : Nat→Nat→Prop) ((·<·) : Nat→Nat→Prop)
theorem squarePositions (g : Nat) (a : Address) :
    Admits (repeatRoot (omegaRoot g)).value a ↔
      (∃ n,a=.indexed n (.right .unit)) ∨ (∃ n m,a=omegaSquareName (n,m)) := by
  rw [repeatAdmits]
  constructor
  · rintro (h|⟨n,z,e,hz⟩)
    · exact .inl h
    · obtain ⟨m,rfl⟩:=(omegaAdmits g z).mp hz
      exact .inr ⟨n,m,e⟩
  · rintro (h|⟨n,m,rfl⟩)
    · exact .inl h
    · exact .inr ⟨n,_,rfl,(omegaAdmits g _).mpr ⟨m,rfl⟩⟩
theorem natLexIff (a b : Nat×Nat) : NatLex a b ↔ a.1<b.1 ∨ a.1=b.1 ∧ a.2<b.2 := by
  cases a with | mk n m =>
    cases b with | mk r s =>
      constructor
      · intro h;cases h with |left _ _ h=>exact .inl h |right _ h=>exact .inr ⟨rfl,h⟩
      · rintro (h|⟨e,h⟩)
        · exact .left _ _ h
        · cases e;exact .right _ h

theorem omegaSquareOrd (g : Nat) : (repeatRoot (omegaRoot g)).ord=Ordinal.omega0*Ordinal.omega0 := by
  let t:=repeatRoot (omegaRoot g)
  letI:=t.wo
  have a : RelEmbedding NatLex t.order.lt :=
    rootIn t omegaSquareName (by intro x y e;cases x;cases y;simp [omegaSquareName,omegaName] at e ⊢;exact e)
      (fun x=>(squarePositions g _).mpr (.inr ⟨x.1,x.2,by cases x;rfl⟩))
      (by intro x y;rw [natLexIff];simp [omegaSquareName,omegaName,Address.before])
  have b : RelEmbedding t.order.lt NatLex :=
    rootOut t omegaSquareDecode
      (by
        intro x y hx hy h
        rcases (squarePositions g x).mp hx with ⟨n,rfl⟩|⟨n,m,rfl⟩ <;>
          rcases (squarePositions g y).mp hy with ⟨r,rfl⟩|⟨r,s,rfl⟩ <;>
          simp [omegaSquareDecode,omegaSquareName,omegaName,omegaDecode] at h ⊢ <;> omega)
      (by
        intro x y hx hy
        rw [natLexIff]
        rcases (squarePositions g x).mp hx with ⟨n,rfl⟩|⟨n,m,rfl⟩ <;>
          rcases (squarePositions g y).mp hy with ⟨r,rfl⟩|⟨r,s,rfl⟩ <;>
          simp [omegaSquareDecode,omegaSquareName,omegaName,omegaDecode,Address.before] <;> omega)
  have h₁:=a.ordinal_type_le
  have h₂:=b.ordinal_type_le
  change Ordinal.type NatLex≤t.ord at h₁
  change t.ord≤Ordinal.type NatLex at h₂
  rw [←Ordinal.type_nat_lt,←Ordinal.type_prod_lex]
  exact le_antisymm h₂ h₁

#print axioms omegaRootOrd
#print axioms omegaSquareOrd
#print axioms switchNoHit
#print axioms switchEventually
#print axioms repeatMajor
end
end NativeLongAsk.OrderSemantic
