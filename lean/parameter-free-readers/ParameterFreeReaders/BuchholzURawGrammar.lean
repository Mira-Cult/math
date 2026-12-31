import ParameterFreeReaders.BuchholzUGenerated

/-! A finite raw grammar for the generated ordinary image of U_N:
the final principal records the constructor and its entire argument,
including every recursively generated opaque atom. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz

def opaqueBounds (n : Nat) : Term→Bool
  | .zero=>true
  | .cons i a t=>if i=0 then opaqueBounds n t
      else decide (i≤n) && opaqueBounds n a && opaqueBounds n t

theorem opaqueBoundsExact (n : Nat) (t : Term) :
    opaqueBounds n t=true ↔ Bounds n (erase t) := by
  induction t with
  | zero=>simp [opaqueBounds,Bounds,erase]
  | cons i a t ia it=>
    by_cases h:i=0
    · subst i; simpa [opaqueBounds,erase,Bounds] using it
    · simp [opaqueBounds,erase,Bounds,h,ia,it,show 0<i by omega,and_assoc]

theorem eraseLegalOpaque (n : Nat) (t : Term) (ht : Buchholz.Legal t)
    (hb : Bounds n (erase t)) : Legal n LT (erase t) := by
  have tail_ok {i : Nat} {a t : Term} (h : headLE i a t) :
      tailBelow LT (erase (D i a)) (erase t) := by
    cases t with
    | zero=>exact Or.inl rfl
    | cons j b t=>
      have hh : head (erase (.cons j b t))=erase (D j b) := by
        by_cases e:j=0 <;> simp [erase,head,D,e]
      rw [tailBelow,hh]
      rcases headLE_iff.mp h with e|e
      · cases e; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (erase_before (D_lt_iff.mpr e)))
  induction t with
  | zero=>trivial
  | cons i a t ia it=>
    have tail:=tail_ok ht.2.2.2
    by_cases hi:i=0
    · subst i
      have hbt:Bounds n (erase t):=by simpa [erase,Bounds] using hb
      have tail':tailBelow LT (.atom a .zero) (erase t):=tail
      change Legal n LT (.atom a (erase t))
      exact ⟨it ht.2.1 hbt,tail'⟩
    · have hp:0<i:=by omega
      have hb':(0<i ∧ i≤n) ∧ Bounds n (erase a) ∧ Bounds n (erase t):=by
        simpa [erase,hi,Bounds] using hb
      have tail':tailBelow LT (.pos i (erase a) .zero) (erase t):=by
        simpa [D,erase,hi] using tail
      rw [erase,ite_eq_right hi]
      refine ⟨hb'.1,ia ht.1 hb'.2.1,it ht.2.1 hb'.2.2,?_,tail'⟩
      intro q hq
      rw [gen_erase hp] at hq
      obtain ⟨b,hb',rfl⟩:=List.mem_map.mp hq
      exact erase_before (ht.2.2.1 b hb')

def rawPad (tag : Nat) (arg : Term) : Term :=
  appendPrincipal tag arg (maxWord (G 0 (D tag arg)))

def rawTag (n : Nat) (separator : Bool) : Nat := if separator then 2*n+2 else 2*n+1

def rawValid (n : Nat) (separator : Bool) (a : Term) : Prop :=
  if separator then a=.zero else Buchholz.Legal a ∧ Bounds n (erase a)

inductive RawGenerated (N : Nat) : Term→Prop where
  | node (n : Nat) (sep : Bool) (a : Term)
      (pos : 0<n) (bound : n≤N) (valid : rawValid n sep a)
      (children : ∀ x∈Support (erase a),RawGenerated N x) :
      RawGenerated N (rawPad (rawTag n sep) a)

def RawCarrier (N : Nat) := {a : Term // RawGenerated N a}

theorem expandMap {X Y : Type} (f : X→Y) (g : Y→Term) (w : Word X) :
    expand g (map f w)=expand (g ∘ f) w := by
  induction w <;> simp_all [expand,map]

theorem boundsMap {X Y : Type} (f : X→Y) (n : Nat) (w : Word X) :
    Bounds n w→Bounds n (map f w) := by
  induction w <;> simp_all [Bounds,map]

theorem rawPad_legal_of_label (N : Nat) (l : FiniteLabel (@cutLT (finiteIndex N)) N) :
    Buchholz.Legal (D 0 ((finiteUpper N).theta l).val) ∧ Bounded (finiteIndex N) ((finiteUpper N).theta l).val :=
  ((finiteUpper N).theta l).property

/-- Raw bound eligibility follows from the actual label since low
atoms are preserved without inspecting their internal high indices. -/
theorem rawGenerated_of_generated (N : Nat) (x : GeneratedCarrier (finiteUpper N)) :
    RawGenerated N x.val.val := by
  obtain ⟨x,hx⟩:=x
  induction hx with
  | node l hchild ih =>
    let v := mapLabel (r:=@cutLT (finiteIndex N)) (s:=argLT)
      (fun x=>⟨x.val,x.property.1⟩) (fun _ _ h=>h) l.val
    change RawGenerated N (pad v)
    cases e:l.val.data with
    | none =>
      have ve:v.data=none:=by simp [v,mapLabel,e]
      have ht: v.tag=rawTag l.val.n true := by simp [Label.tag,rawTag,v,mapLabel,e]
      have ha:arg v=.zero:=by simp [arg,ve]
      change RawGenerated N (rawPad v.tag (arg v))
      rw [ht,ha]
      exact .node _ true .zero l.val.positive l.property rfl (by simp [erase,Support])
    | some w =>
      have ve:v.data=some (map (fun x=>⟨x.val,x.property.1⟩) w):=by simp [v,mapLabel,e]
      have ht:v.tag=rawTag l.val.n false:=by simp [Label.tag,rawTag,v,mapLabel,e]
      have ha:arg v=expand Subtype.val w:=by
        simp only [arg,ve,expandMap]
        rfl
      have hw:=l.val.valid w e
      have he : erase (expand Subtype.val w)=map Subtype.val w :=
        erase_expand _ _ _ (bounds_of_legal _ hw)
      change RawGenerated N (rawPad v.tag (arg v))
      rw [ht,ha]
      apply RawGenerated.node _ false _ l.val.positive l.property
      · change Buchholz.Legal (expand Subtype.val w) ∧ Bounds l.val.n (erase (expand Subtype.val w))
        refine ⟨expand_legal (fun _ _ h=>h) (fun x=>x.property.1) w hw,?_⟩
        rw [he]
        exact boundsMap _ _ _ (bounds_of_legal _ hw)
      · intro t ht
        rw [he,map_support] at ht
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ht
        exact ih x (by simpa [Label.support,e] using hx)

theorem generated_of_rawGenerated (N : Nat) (a : Term) (h : RawGenerated N a) :
    ∃ x : GeneratedCarrier (finiteUpper N),x.val.val=a := by
  induction h with
  | node n sep a hp hn valid children ih =>
    cases sep with
    | true =>
      have e:a=.zero:=valid
      subst a
      let l : FiniteLabel (@cutLT (finiteIndex N)) N:=⟨⟨n,hp,none,fun _ e=>by cases e⟩,hn⟩
      refine ⟨⟨(finiteUpper N).theta l,.node l (by simp [l,Label.support])⟩,?_⟩
      rfl
    | false =>
      have legal : Buchholz.Legal a := valid.1
      have bounds : Bounds n (erase a) := valid.2
      have hchild : ∀ x∈Support (erase a), Buchholz.Legal (D 0 x) ∧ Bounded (finiteIndex N) x := by
        intro x hx
        obtain ⟨y,hy⟩:=ih x hx
        rw [←hy]
        exact y.val.property
      let w := attach (fun x=>Buchholz.Legal (D 0 x) ∧ Bounded (finiteIndex N) x) (erase a) hchild
      have hw : Legal n (@cutLT (finiteIndex N)) w := by
        apply map_legal_reflect (f:=Subtype.val) (s:=LT) (r:=cutLT) (fun _ _ h=>Subtype.ext h) (fun _ _ h=>h)
        rw [map_attach]
        exact eraseLegalOpaque n a legal bounds
      let l : FiniteLabel (@cutLT (finiteIndex N)) N:=⟨⟨n,hp,some w,fun _ e=>by cases e; exact hw⟩,hn⟩
      have hchildren : ∀ x∈l.val.support,Generated (finiteUpper N) x := by
        intro x hx
        change x∈Support w at hx
        have hmem := List.mem_map_of_mem (f:=Subtype.val) hx
        rw [←map_support,map_attach] at hmem
        obtain ⟨y,hy⟩:=ih x.val hmem
        have e:y.val=x:=Subtype.ext hy
        rw [←e]
        exact y.property
      refine ⟨⟨(finiteUpper N).theta l,.node l hchildren⟩,?_⟩
      let v := mapLabel (r:=@cutLT (finiteIndex N)) (s:=argLT)
        (fun x=>⟨x.val,x.property.1⟩) (fun _ _ h=>h) l.val
      change rawPad v.tag (arg v)=rawPad (rawTag n false) a
      have tagEq:v.tag=rawTag n false:=rfl
      have argEq:arg v=a:=by
        change expand Subtype.val (map (fun x=>⟨x.val,x.property.1⟩) w)=a
        rw [expandMap]
        change expand Subtype.val w=a
        change expand (id ∘ Subtype.val) w=a
        rw [←expandMap (f:=Subtype.val) (g:=id) w,map_attach,expand_erase]
      rw [tagEq,argEq]

theorem rawGeneratedExact (N : Nat) (a : Term) :
    RawGenerated N a ↔ ∃ x : GeneratedCarrier (finiteUpper N),x.val.val=a :=
  ⟨generated_of_rawGenerated N a,fun ⟨x,e⟩=>e ▸ rawGenerated_of_generated N x⟩

#print axioms rawGeneratedExact
#print axioms rawGenerated_of_generated
end ParameterFreeReaders.Buchholz.Relative
