import ParameterFreeReadersCoding.PRGraphSource

namespace ParameterFreeReaders.Buchholz.ID.PRSource
open Aperture.Bridge

def shiftTerms (xs : List NTerm) (k : Nat) : List NTerm :=
  xs.map (NTerm.rename (fun i=>i+k))

theorem shiftTermsZero (xs : List NTerm) : shiftTerms xs 0=xs := by
  unfold shiftTerms
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,ih]
    congr 1
    cases t <;> rfl

theorem shiftTermsAdd (xs : List NTerm) (a b : Nat) :
    shiftTerms (shiftTerms xs a) b=shiftTerms xs (a+b) := by
  simp only [shiftTerms,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t ht
  exact NTerm.renameAdd t a b

theorem shiftTermsLength (xs : List NTerm) (k : Nat) : (shiftTerms xs k).length=xs.length := by
  simp [shiftTerms]

theorem shiftRename (a : Formula) (k l : Nat) :
    (a.rename (fun i=>i+k)).rename (fun i=>i+l)=a.rename (fun i=>i+(k+l)) := by
  rw [Formula.rename_comp]
  congr 1
  funext i
  simp [Nat.add_assoc]

/-- Final context after opening one existential output binder per
argument graph. Every old numerical variable is shifted at each step;
the new output has index zero and its graph literal is negated in the
one-sided sequent. -/
def graphContext {n : Nat} : List (PR n) → List NTerm → Sequent → Sequent
  | [],_,Γ => Γ
  | p::ps,xs,Γ =>
    graphContext ps (shiftTerms xs 1)
      ((graphAtom p (shiftTerms xs 1) (.var 0)).neg::Γ.map (Formula.rename Nat.succ))

/-- Actual finite composition of the ordinary existential elimination
rules with each graph's own totality proof. -/
def bindGraphs {B truth n} (ps : List (PR n)) (xs : List NTerm) (hxs : xs.length=n) (Γ : Sequent)
    (totals : ∀ p∈ps,∀ z : List NTerm,z.length=n → StandardProof B truth [total p z])
    (k : StandardProof B truth (graphContext ps xs Γ)) : StandardProof B truth Γ :=
  match ps with
  | [] => k
  | p::ps =>
    bindGraphClosed p xs Γ (totals p (by simp) xs hxs)
      (bindGraphs ps (shiftTerms xs 1) (by simpa [shiftTerms] using hxs)
        ((graphAtom p (shiftTerms xs 1) (.var 0)).neg::Γ.map (Formula.rename Nat.succ))
        (fun q h=>totals q (List.mem_cons_of_mem _ h)) k)

theorem graphContextKeep {n : Nat} (ps : List (PR n)) (xs : List NTerm) (Γ : Sequent)
    {A : Formula} (ha : A∈Γ) :
    A.rename (fun i=>i+ps.length)∈graphContext ps xs Γ := by
  induction ps generalizing xs Γ A with
  | nil =>
    change A.rename id ∈ Γ
    rw [Formula.rename_id]
    exact ha
  | cons p ps ih =>
    have h := ih (shiftTerms xs 1)
      ((graphAtom p (shiftTerms xs 1) (.var 0)).neg::Γ.map (Formula.rename Nat.succ))
      (A:=A.rename Nat.succ) (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨A,ha,rfl⟩)))
    have he : (A.rename Nat.succ).rename (fun i=>i+ps.length)=A.rename (fun i=>i+(p::ps).length) := by
      rw [Formula.rename_comp]
      congr 1
      funext i
      simp
      omega
    rw [he] at h
    exact h

theorem graphContextArg {n : Nat} (ps : List (PR n)) (xs : List NTerm) (Γ : Sequent)
    {i : Nat} (hi : i<ps.length) :
    (graphAtom ps[i] (shiftTerms xs ps.length) (.var (ps.length-1-i))).neg∈graphContext ps xs Γ := by
  induction ps generalizing xs Γ i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      have h := graphContextKeep ps (shiftTerms xs 1)
        ((graphAtom p (shiftTerms xs 1) (.var 0)).neg::Γ.map (Formula.rename Nat.succ))
        (A:=(graphAtom p (shiftTerms xs 1) (.var 0)).neg) (by simp)
      have he : ((graphAtom p (shiftTerms xs 1) (.var 0)).neg).rename (fun i=>i+ps.length)=
          (graphAtom p (shiftTerms xs (ps.length+1)) (.var ps.length)).neg := by
        rw [Formula.neg_rename,graphRename]
        have he : (shiftTerms xs 1).map (NTerm.rename (fun i=>i+ps.length))=shiftTerms xs (ps.length+1) := by
          change shiftTerms (shiftTerms xs 1) ps.length = _
          rw [shiftTermsAdd,Nat.add_comm 1 ps.length]
        rw [he]
        simp [NTerm.rename]
      rw [he] at h
      simpa [graphContext] using h
    | succ i =>
      have hi' : i<ps.length := by simpa using hi
      have h := ih (shiftTerms xs 1)
        ((graphAtom p (shiftTerms xs 1) (.var 0)).neg::Γ.map (Formula.rename Nat.succ)) hi'
      rw [shiftTermsAdd,Nat.add_comm 1 ps.length] at h
      simpa [graphContext, Nat.sub_sub, Nat.add_comm] using h

/-- Indexed proof producers avoid selecting program codes from a proposition. -/
def bindGraphFns {B truth n} (m : Nat) (ps : Fin m → PR n)
    (xs : List NTerm) (hxs : xs.length=n) (Γ : Sequent)
    (totals : ∀ i,∀ z : List NTerm,z.length=n → StandardProof B truth [total (ps i) z])
    (k : StandardProof B truth (graphContext (List.ofFn ps) xs Γ)) :
    StandardProof B truth Γ :=
  match m with
  | 0 => by simpa [List.ofFn_zero,graphContext] using k
  | m+1 =>
    bindGraphClosed (ps 0) xs Γ (totals 0 xs hxs)
      (bindGraphFns m (fun i=>ps i.succ) (shiftTerms xs 1)
        (by simpa [shiftTerms] using hxs)
        ((graphAtom (ps 0) (shiftTerms xs 1) (.var 0)).neg::Γ.map (Formula.rename Nat.succ))
        (fun i=>totals i.succ) (by simpa only [List.ofFn_succ,graphContext] using k))

/-- All argument graph facts and the outer graph give precisely the
actual PR composition graph as a universally true finite literal
clause. No semantic existential is admitted. -/
def compositionClause {B truth n m} (parity : GraphParity truth)
    (f : PR m) (args : Fin m → PR n) (xs vals : List NTerm)
    (hxs : xs.length=n) (hvals : vals.length=m) (y : NTerm) :
    StandardProof B truth
      (graphAtom (.comp f args) xs y :: (graphAtom f vals y).neg ::
        List.ofFn (fun i : Fin m=> (graphAtom (args i) xs vals[i.val]).neg)) :=
  .arithmeticClause _ (by
    intro p hp
    simp only [List.mem_cons,List.mem_ofFn] at hp
    rcases hp with rfl|rfl|⟨i,rfl⟩ <;> trivial)
    (by
      intro env
      classical
      by_cases hf : truth (graphSymbol f) (y.eval env::vals.map (NTerm.eval env))=true
      · by_cases hargs : ∀ i : Fin m,
          truth (graphSymbol (args i)) (vals[i.val].eval env::xs.map (NTerm.eval env))=true
        · refine ⟨graphSymbol (.comp f args),y::xs,true,by simp [graphAtom],?_⟩
          apply (parity (.comp f args) _ _ (by simpa using hxs)).mpr
          have he := (parity f _ _ (by simpa using hvals)).mp hf
          rw [he,PR.eval]
          congr 1
          funext i
          have hv : i.val<vals.length := by omega
          rw [evalNth env vals hv]
          exact (parity (args i) _ _ (by simpa using hxs)).mp (hargs i)
        · have hx : ∃ i : Fin m,
              truth (graphSymbol (args i)) (vals[i.val].eval env::xs.map (NTerm.eval env))=false := by
            by_cases hh : ∃ i : Fin m,
                truth (graphSymbol (args i)) (vals[i.val].eval env::xs.map (NTerm.eval env))=false
            · exact hh
            · exfalso
              apply hargs
              intro i
              cases ht : truth (graphSymbol (args i)) (vals[i.val].eval env::xs.map (NTerm.eval env))
              · exact False.elim (hh ⟨i,ht⟩)
              · rfl
          obtain ⟨i,hi⟩ := hx
          exact ⟨graphSymbol (args i),vals[i.val]::xs,false,
            List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))),
            hi⟩
      · have hf' : truth (graphSymbol f) (y.eval env::vals.map (NTerm.eval env))=false := by
          cases h : truth (graphSymbol f) (y.eval env::vals.map (NTerm.eval env)) <;> simp_all
        exact ⟨graphSymbol f,y::vals,false,by simp [graphAtom,Formula.neg],hf'⟩)

def compTotal {B truth n m} (parity : GraphParity truth) (f : PR m) (args : Fin m → PR n)
    (xs : List NTerm) (hxs : xs.length=n)
    (hf : ∀ z : List NTerm,z.length=m → StandardProof B truth [total f z])
    (hargs : ∀ i : Fin m,∀ z : List NTerm,z.length=n → StandardProof B truth [total (args i) z]) :
    StandardProof B truth [total (.comp f args) xs] :=
  let ps := List.ofFn args
  let Γ := [total (.comp f args) xs]
  let Δ := graphContext ps xs Γ
  let vals := List.ofFn (fun i : Fin m=>NTerm.var (m-1-i.val))
  let xs' := shiftTerms xs (m+1)
  let vals' := shiftTerms vals 1
  let context := (graphAtom f vals' (.var 0)).neg::Δ.map (Formula.rename Nat.succ)
  let h := compositionClause (B:=B) parity f args xs' vals' (by simpa [xs',shiftTerms] using hxs)
    (by simp [vals',vals,shiftTerms]) (.var 0)
  let hh := h.weaken (Δ:=graphAtom (.comp f args) xs' (.var 0)::context) (by
    intro a ha
    simp only [List.mem_cons,List.mem_ofFn] at ha
    rcases ha with rfl|rfl|⟨i,rfl⟩
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    · apply List.mem_cons.mpr
      apply Or.inr
      apply List.mem_cons.mpr
      apply Or.inr
      have hi : i.val<ps.length := by simp [ps]
      have hm := graphContextArg ps xs Γ hi
      have he : ps[i.val]=args i := by simp [ps]
      rw [he] at hm
      apply List.mem_map.mpr
      refine ⟨_,hm,?_⟩
      rw [Formula.neg_rename,graphRename]
      have hshift : (shiftTerms xs ps.length).map (NTerm.rename Nat.succ)=xs' := by
        change shiftTerms (shiftTerms xs ps.length) 1 = shiftTerms xs (m+1)
        rw [shiftTermsAdd]
        simp [ps]
      rw [hshift]
      congr 2
      simp [vals',vals,shiftTerms,NTerm.rename,ps])
  let htotal := introGraph (PR.comp f args) xs' (.var 0) context hh
  let htotal' := htotal.weaken (Δ:=context) (by
    intro a hu
    rcases List.mem_cons.mp hu with ha|ha
    · subst a
      apply List.mem_cons.mpr
      apply Or.inr
      have hk := graphContextKeep ps xs Γ (A:=total (.comp f args) xs) (by simp [Γ])
      apply List.mem_map.mpr
      refine ⟨_,hk,?_⟩
      rw [totalRename,totalRename]
      congr 1
      change shiftTerms (shiftTerms xs ps.length) 1 = xs'
      rw [shiftTermsAdd]
      simp [ps,xs']
    · exact ha)
  let out := bindGraphClosed f vals Δ (hf vals (by simp [vals])) htotal'
  bindGraphFns m args xs hxs Γ hargs out

#print axioms bindGraphs
#print axioms compositionClause
#print axioms compTotal

end ParameterFreeReaders.Buchholz.ID.PRSource
