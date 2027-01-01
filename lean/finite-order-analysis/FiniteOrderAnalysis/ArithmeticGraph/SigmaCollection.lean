import FiniteOrderAnalysis.ArithmeticGraph.SigmaBound

/-! Finite witness bounding in the actual source Henkin quotient.
Every induction predicate is witnessed by a literal source formula. -/
namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}

theorem CT.witness {n : Nat} (t : CT n) {Y : Type} {a : Y→Assign.Map} {xs : Y→Args B n}
    (h : ∀ i, Term a (fun y=>xs y i)) (r : Rich a) :
    Term a (fun y=>t.value (xs y)) := by
  induction t with
  | var i=>exact h i
  | zero=>exact Term.fixed r 0
  | succ _ ih=>exact ih.next
  | add _ _ ih jh=>exact ih.add jh
  | mul _ _ ih jh=>exact ih.mul jh

theorem witnessPush {n : Nat} {Y : Type} {a : Y→Assign.Map} {xs : Y→Args B n}
    (h : ∀ i, Term a (fun y=>xs y i)) (i : Fin (n+1)) :
    Term (ext .nat a) (fun z=>addArg (lit B z.1) (xs z.2) i) := by
  cases i using Fin.cases with
  | zero=>exact Term.here B a
  | succ i=>exact (h i).old

theorem SigmaProof.witness {n : Nat} {f : CF n} (s : SigmaProof f)
    {Y : Type} {a : Y→Assign.Map} {xs : Y→Args B n} {cap : Y→Q B}
    (h : ∀ i, Term a (fun y=>xs y i)) (hc : Term a cap) (r : Rich a) :
    Form B.table a (fun y=>s.bMeaning (xs y) (cap y)) := by
  induction s generalizing Y with
  | truth=>exact (same hc hc).iffOf (fun _=>by simp [SigmaProof.bMeaning])
  | eq t u=>exact same (t.witness h r) (u.witness h r)
  | conj _ _ ih jh=>exact Form.conj (ih h hc r) (jh h hc r)
  | ex _ ih=>
    apply someQ
    exact Form.conj (seenLt (Term.here B _) hc.old) (ih (witnessPush h) hc.old (r.next .nat))
  | bAll t _ ih=>
    apply allQ
    exact Form.arr (seenLt (Term.here B _) (t.witness h r).old) (ih (witnessPush h) hc.old (r.next .nat))

theorem finiteBounds {n : Nat} {f : CF (n+1)} (s : SigmaProof f)
    (xs : Args B n) (limit : Q B)
    (h : ∀ i, i<limit → ∃ cap, s.bMeaning (addArg i xs) cap) :
    ∃ cap, ∀ i, i<limit → s.bMeaning (addArg i xs) cap := by
  let P := fun t : Q B=>t≤limit → ∃ cap, ∀ i, i<t → s.bMeaning (addArg i xs) cap
  have pred : Predicate B P := by
    apply Form.arr
    · exact seenLe (Term.here B _) (Term.fixed (root.next .nat) limit)
    · apply someQ; apply allQ; apply Form.arr
      · exact seenLt (Term.here B _) (Term.third B base)
      · apply s.witness (hc:=Term.prior B _)
        · intro i
          cases i using Fin.cases with
          | zero=>exact Term.here B _
          | succ i=>exact Term.fixed (((root.next .nat).next .nat).next .nat) (xs i)
        · exact ((root.next .nat).next .nat).next .nat
  have start : P 0 := by
    intro _
    exact ⟨0,fun i e=>False.elim (no_lt_zero i e)⟩
  have advance (t : Q B) (ht : P t) : P (S t) := by
    intro hst
    obtain ⟨a,ha⟩:=ht (le_trans (le_s _) hst)
    obtain ⟨b,hb⟩:=h t hst
    refine ⟨a+b,?_⟩
    intro i hi
    by_cases e : i=t
    · subst i
      exact s.mono _ (plusLeft _ _) hb
    · have l := lt_of_le (le_of_lt_s hi) e
      exact s.mono _ (plusRight _ _) (ha i l)
  exact inductionQ pred start advance limit (le_refl _)

theorem SigmaProof.complete {n : Nat} {f : CF n} (s : SigmaProof f)
    (xs : Args B n) : f.holds xs→∃ cap, s.bMeaning xs cap := by
  induction s with
  | truth=>intro _;exact ⟨0,trivial⟩
  | eq _ _=>intro h;exact ⟨0,h⟩
  | conj a b ih jh=>
    rintro ⟨h,k⟩
    obtain ⟨u,hu⟩:=ih _ h
    obtain ⟨v,hv⟩:=jh _ k
    exact ⟨u+v,a.mono _ (plusRight _ _) hu,b.mono _ (plusLeft _ _) hv⟩
  | ex a ih=>
    rintro ⟨i,h⟩
    obtain ⟨u,hu⟩:=ih _ h
    exact ⟨S i+u,i,plusRight _ _,a.mono _ (plusLeft _ _) hu⟩
  | bAll t a ih=>
    intro h
    exact finiteBounds a xs (t.value xs)
      (fun i e=>ih _ ((CF.bAllHolds t _ xs).mp h i e))

theorem SigmaProof.boundIff {n : Nat} {f : CF n} (s : SigmaProof f) (xs : Args B n) :
    f.holds xs ↔ ∃ cap, s.bMeaning xs cap :=
  ⟨s.complete xs,fun ⟨cap,h⟩=>s.sound xs cap h⟩

#print axioms finiteBounds
#print axioms SigmaProof.boundIff
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax

