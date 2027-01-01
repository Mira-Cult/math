import ParameterFreeReadersPhysicalRank.CPS.NamedCPSShadow
import ParameterFreeReadersPhysical.CPSAdmission
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Tier
set_option autoImplicit false
set_option linter.unusedSimpArgs false

structure PoolAligned (n : Nat) (ns : List Nat) (Γ : List Aperture.Tier.Ty) (ctx : List PoolMark) : Prop where
  namesNodup : ns.Nodup
  lenTy : Γ.length=ns.length
  lenPool : ctx.length=ns.length+1
  port : ∀ j, ctx[j]?=some .port → j=ns.length
  active : ∀ (j i : Nat) (a : Form), ctx[j]?=some (.val i a) →
    ns[j]?=some i ∧ Γ[j]?=some a.view ∧ a.fits n

theorem findNameGet {ns : List Nat} {i j : Nat} (hn : ns.Nodup) (h : ns[j]?=some i) :
    findName i ns=some j := by
  induction ns generalizing i j with
  | nil=>simp at h
  | cons a as ih=>
    cases j with
    | zero=>simp at h; subst i; simp [findName]
    | succ j=>
      have hh : as[j]?=some i := h
      have htail:=List.nodup_cons.mp hn
      have ni : i≠a := by intro he; subst i; exact htail.1 (List.mem_of_getElem? hh)
      simp [findName,ni,ih htail.2 hh]

theorem PoolAligned.lookup {n : Nat} {ns : List Nat} {Γ : List Aperture.Tier.Ty} {ctx : List PoolMark}
    (h : PoolAligned n ns Γ ctx) {i j : Nat} {a : Form} (he : findMark (.val i a) ctx=some j) :
    findName i ns=some j ∧ Γ[j]?=some a.view := by
  obtain ⟨hn,hΓ,_⟩:=h.active j i a (findMarkSlot he)
  exact ⟨findNameGet h.namesNodup hn,hΓ⟩

theorem PoolAligned.root : PoolAligned 0 [] [] [.port] :=
  ⟨by simp,rfl,rfl,by intro j h; cases j <;> simp_all,by intro j i a h; cases j <;> simp at h⟩

theorem PoolAligned.lam {n : Nat} {ns : List Nat} {Γ : List Aperture.Tier.Ty} {ctx : List PoolMark}
    (h : PoolAligned n ns Γ ctx) {i : Nat} {a : Form}
    (hi : i∉ns) (ha : a.fits n) :
    PoolAligned n (i::ns) (a.view::Γ) (.val i a::ctx) := by
  refine ⟨List.nodup_cons.mpr ⟨hi,h.namesNodup⟩,by simp [h.lenTy],by simp [h.lenPool],?_,?_⟩
  · intro j he
    cases j with
    | zero=>simp at he
    | succ j=>have e:=h.port j he; simp [e]
  · intro j k b he
    cases j with
    | zero=>simp at he; obtain ⟨rfl,rfl⟩:=he; exact ⟨rfl,rfl,ha⟩
    | succ j=>exact h.active _ _ _ he

theorem PoolAligned.raise {n : Nat} {ns : List Nat} {Γ : List Aperture.Tier.Ty} {ctx : List PoolMark}
    (h : PoolAligned n ns Γ ctx) :
    PoolAligned (n+1) ns (Γ.map (rename (bump 0))) (ctx.map PoolMark.raise) := by
  refine ⟨h.namesNodup,by simp [h.lenTy],by simp [h.lenPool],?_,?_⟩
  · intro j he
    cases e : ctx[j]? with
    | none=>simp [List.getElem?_map,e] at he
    | some p=>cases p <;> simp [List.getElem?_map,e,PoolMark.raise] at he
              exact h.port j e
  · intro j i a he
    cases e:ctx[j]? with
    | none=>simp [List.getElem?_map,e] at he
    | some p=>
      cases p with
      | port | dead=>simp [List.getElem?_map,e,PoolMark.raise] at he
      | val k b=>
        simp [List.getElem?_map,e,PoolMark.raise] at he
        obtain ⟨rfl,rfl⟩:=he
        obtain ⟨hn,ht,hf⟩:=h.active _ _ _ e
        obtain ⟨hF,_,hV⟩:=Form.allocated hf
        exact ⟨hn,by simp [List.getElem?_map,ht,hV],hF⟩

theorem PoolAligned.freeze {n : Nat} {ns : List Nat} {Γ : List Aperture.Tier.Ty} {ctx : List PoolMark}
    (h : PoolAligned n ns Γ ctx) :
    PoolAligned (n+1) ns (Γ.map (rename (bump 0))) (ctx.map PoolMark.freeze) := by
  refine ⟨h.namesNodup,by simp [h.lenTy],by simp [h.lenPool],?_,?_⟩
  · intro j he
    cases e:ctx[j]? with
    | none=>simp [List.getElem?_map,e] at he
    | some p=>cases p <;> simp [List.getElem?_map,e,PoolMark.freeze] at he
              rename_i i a; cases a <;> simp [PoolMark.freeze] at he
  · intro j i a he
    cases e:ctx[j]? with
    | none=>simp [List.getElem?_map,e] at he
    | some p=>
      cases p with
      | port | dead=>simp [List.getElem?_map,e,PoolMark.freeze] at he
      | val k b=>
        cases b <;> simp [List.getElem?_map,e,PoolMark.freeze] at he
        obtain ⟨rfl,rfl⟩:=he
        obtain ⟨hn,ht,hf⟩:=h.active _ _ _ e
        obtain ⟨hF,_,hV⟩:=Form.allocated hf
        exact ⟨hn,by simp [List.getElem?_map,ht,←hV,Form.raise],hF⟩
#print axioms PoolAligned.lookup
#print axioms PoolAligned.freeze
end ParameterFreeReaders.PhysicalPlacement
