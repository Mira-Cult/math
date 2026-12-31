import ParameterFreeReaders.AliasTyping

set_option autoImplicit false
namespace ParameterFreeReaders

/-- The naming compiler preserves the exact original result type after
expansion. The hypotheses require actual universal occurrences to occur
in the selected finite roster, not semantic type witnesses. -/
theorem Ty.localizeExpand (E : List Ty) (a : Ty) (h : a.Covered E) :
    (a.localize E).expand (aliasGet E)=a := by
  induction a with
  | nat | var=>rfl
  | arr a b ia ib=>
    change (NamedTy.arr (a.localize E) (b.localize E)).expand (aliasGet E)=Ty.arr a b
    rw [NamedTy.expand,ia (fun u hu=>h u (List.mem_append.mpr (Or.inl hu))),
      ib (fun u hu=>h u (List.mem_append.mpr (Or.inr hu)))]
  | all a=>
    have ha : Ty.all a∈E:=h _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    change aliasGet E (E.idxOf (.all a))=.all a
    rw [aliasGet,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha),List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)]
    rfl

theorem RosterTyped.resultCovered {P Γ t a} (h : RosterTyped P Γ t a) : a.Covered (aliasPool P) := by
  induction h with
  | var _ ha=>exact aliasPoolCovers P ha
  | num | draw | prim=>intro u hu; cases hu
  | lam ha ht ih=>
    intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · exact aliasPoolCovers P ha u hu
    · exact ih u hu
  | app hf hx ihf ihx=>
    intro u hu; exact ihf u (List.mem_append.mpr (Or.inr hu))
  | gen ha ht ih=>exact aliasPoolCovers P ha
  | spec ha hb hc ht ih=>exact aliasPoolCovers P hc
  | recur ha hn hz hs i₁ i₂ i₃=>exact aliasPoolCovers P ha

theorem aliasGet_take_left {E : List Ty} {n j : Nat} (hj : j<n) : aliasGet (E.take n) j=aliasGet E j := by
  simp [aliasGet,hj]

/-- Expanding the canonical named declaration bank in dependency order
recovers the original universal roster literally, not just some valid
interpretation of those names. -/
theorem AliasRoster.declarationsExact {E : List Ty} (h : AliasRoster E) : Declarations (namedBank E) E := by
  have aux : ∀ n,n≤E.length → Declarations ((namedBank E).take n) (E.take n) := by
    intro n
    induction n with
    | zero=>intro _; exact .nil
    | succ n ih=>
      intro hn
      have hlt : n<E.length:=by omega
      have hltD : n<(namedBank E).length:=by simpa [namedBank] using hlt
      obtain ⟨b,hb,hpf⟩:=h.shape E[n] (List.getElem_mem _)
      have he : (namedBank E)[n]=.all (b.localize E) := by simp [namedBank,hb,aliasDecl]
      have hbpf : (.all b : Ty).parameterFree:=by rwa [hb] at hpf
      have hidx : E[n]?=some (.all b) := by rw [List.getElem?_eq_getElem hlt,hb]
      have hnames : (b.localize E).namesBelow n:=Ty.localizeNames E b n (h.earlier n b hidx)
      have hcov : b.Covered E:=fun u hu=>List.idxOf_lt_length_iff.mp (Nat.lt_trans (h.earlier n b hidx u hu) hlt)
      have hex : (b.localize E).expand (aliasGet (E.take n))=b := by
        rw [NamedTy.expand_agree hnames (fun j hj=>aliasGet_take_left hj)]
        exact Ty.localizeExpand E b hcov
      rw [List.take_succ_eq_append_getElem hltD,List.take_succ_eq_append_getElem hlt,he,hb]
      have hlen : ((namedBank E).take n).length=n := by simp [namedBank,Nat.min_eq_left (by omega : n≤E.length)]
      have hdecl:=Declarations.snoc (ih (by omega)) (A:=.all (b.localize E))
        (Ty.localizeGeneral E b) (Ty.localizeClosed E b hbpf.1) (by simpa [hlen,NamedTy.namesBelow] using hnames)
      change Declarations (((namedBank E).take n)++[.all (b.localize E)]) ((E.take n)++[(NamedTy.all (b.localize E)).expand (aliasGet (E.take n))]) at hdecl
      rw [NamedTy.expand,hex] at hdecl
      exact hdecl
  have h' := aux E.length (Nat.le_refl _)
  simpa only [List.take_of_length_le (Nat.le_refl E.length),List.take_of_length_le (by simp [namedBank] : (namedBank E).length≤E.length)] using h'

/-- Type annotation certificate: all computational data are the finite
actual source roster. Localization, declaration construction, and grade
assignment are the existing computable operators `aliasPool`,
`namedBank`, `localize`, and `aliasLevel`. No alias dictionaries occur in
this syntax-to-syntax interface. -/
structure NamedCompilation (t : Term) (a : Ty) where
  roster : List Ty
  parameterFree : ∀ u∈roster,u.parameterFree
  typing : RosterTyped roster [] t a

namespace NamedCompilation

def aliases {t a} (c : NamedCompilation t a) : List Ty := aliasPool c.roster
def bank {t a} (c : NamedCompilation t a) : List NamedTy := namedBank c.aliases
def result {t a} (c : NamedCompilation t a) : NamedTy := a.localize c.aliases

theorem acyclic {t a} (c : NamedCompilation t a) : Acyclic c.bank :=
  (aliasPoolRoster c.roster c.parameterFree).bankAcyclic

theorem declarations {t a} (c : NamedCompilation t a) : Declarations c.bank c.aliases :=
  (aliasPoolRoster c.roster c.parameterFree).declarationsExact

theorem positive {t a} (c : NamedCompilation t a) : PositiveTyped c.bank [] t c.result :=
  c.typing.toPositive c.parameterFree (fun _ h=>False.elim (by cases h))

theorem exactResult {t a} (c : NamedCompilation t a) : c.result.expand (aliasGet c.aliases)=a :=
  Ty.localizeExpand c.aliases a c.typing.resultCovered

theorem dependencyLevel {t a} (c : NamedCompilation t a) (m : Nat) (hl : ∀ u∈c.roster,u.level≤m) :
    ∀ i U,c.bank[i]?=some U → 0<aliasLevel c.aliases i ∧ aliasLevel c.aliases i≤m ∧
      ∀ j∈U.references,aliasLevel c.aliases j<aliasLevel c.aliases i :=
  aliasPoolLevel c.roster c.parameterFree m hl
end NamedCompilation

theorem Typed.namedCompilation {t a} (h : Typed [] t a) : Nonempty (NamedCompilation t a) := by
  obtain ⟨P,hP,d⟩:=h.roster
  exact ⟨⟨P,hP,d⟩⟩

theorem LevelTyped.namedCompilation {m t a} (h : LevelTyped m [] t a) :
    Nonempty {c : NamedCompilation t a // ∀ u∈c.roster,u.level≤m} := by
  obtain ⟨P,hP,d⟩:=h.roster
  exact ⟨⟨⟨P,fun u hu=>(hP u hu).1,d⟩,fun u hu=>(hP u hu).2⟩⟩

#print axioms Ty.localizeExpand
#print axioms AliasRoster.declarationsExact
#print axioms NamedCompilation.exactResult
#print axioms Typed.namedCompilation
#print axioms LevelTyped.namedCompilation
end ParameterFreeReaders
