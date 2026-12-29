import OperationalCommon.WOCompulsory.StockSponsorLiveWOCompulsory
import SourceProofTransport.Indexed.StockIndexedAuthoredEigen
import OperationalCommon.Transport.StockInferVisitBound


/-!
**Search terms** · converse scoped lookup, executable position selector with
authoritative source and target paths, actual binder provenance and
checked child sequents. Uses StockIndexedAuthoredEigen.foldSourcePath
and StockInferVisitBound.seekSmaller.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


open StockIndexedSourceScopedRoute (stateOf)
open StockInferVisitBound (nodes)
abbrev Address := StockTheoryLeafEnvelope.Cursor

variable {c d : Ctx} {p q : Pf} {a b : Address} {j : Nat}
  {r : Z3Source.Seq} {w : Z3Source.Site} {P : Fm → Bool}

theorem accepted (h : infer c p = some r)
    (e : scopedChild (c,p) j = some (d,q)) : ∃ s, infer d q = some s := by
  rcases j with _|_|j <;>
    cases p <;>
    simp only [scopedChild,child,Option.map_some,Option.map_none,Option.some.injEq,
      Option.elim,Prod.mk.injEq,reduceCtorEq] at e <;> try contradiction
  all_goals
    obtain ⟨rfl,rfl⟩ := e
    rw [infer] at h
    repeat' first | contradiction | split at h
    exact ⟨_,by assumption⟩

theorem step (h : infer a.ctx a.proof = some r)
    (e : scopedChild (stateOf a) j = some (d,q)) :
    ∃ b, move a j = some b ∧ stateOf b = (d,q) := by
  rcases a with ⟨c,s,t,p,l⟩
  simp only at h
  rcases j with _|_|j <;> cases p <;>
    simp [stateOf,scopedChild,child] at e <;> obtain ⟨rfl,rfl⟩ := e <;>
    simp [move,StockTheoryLeafEnvelope.moveWith,h,stateOf]

theorem continuePath (h : infer a.ctx a.proof = some r)
    (e : w.foldlM scopedChild (stateOf a) = some (d,q)) :
    ∃ b s, w.foldlM move a = some b ∧ stateOf b = (d,q) ∧ infer d q = some s := by
  induction w generalizing a r with
  | nil =>
    have e₁ : stateOf a = (d,q) := Option.some.inj e
    refine ⟨a,r,rfl,e₁,?_⟩
    exact (congrArg (fun z => infer z.1 z.2) e₁.symm).trans h
  | cons j w ih =>
    rw [List.foldlM_cons] at e
    cases u : scopedChild (stateOf a) j with
    | none => rw [u] at e; contradiction
    | some p =>
      obtain ⟨c,p⟩ := p
      rw [u] at e
      obtain ⟨k,f⟩ := accepted h u
      obtain ⟨b,m,v⟩ := step h u
      have x : infer b.ctx b.proof = some k :=
        (congrArg (fun z => infer z.1 z.2) v).trans f
      obtain ⟨t,s,y,z,g⟩ := ih x (by rw [v]; exact e)
      exact ⟨t,s,by rw [List.foldlM_cons,m]; exact y,z,g⟩

theorem reached (h : infer c p = some r) (e : lookupScope ⟨c,p⟩ w = some (d,q)) :
    ∃ b s, seek ⟨c,p⟩ w = some b ∧ b.sourcePath = w ∧ b.ctx = d ∧ b.proof = q ∧
      infer d q = some s ∧ nodes q + w.length ≤ nodes p := by
  obtain ⟨b,s,g,f,l⟩ := continuePath (a := ⟨c,[],[],p,[]⟩) h e
  have m : seek ⟨c,p⟩ w = some b := by unfold seek; rw [h]; exact g
  have v := StockIndexedAuthoredEigen.foldSourcePath _ _ _ g
  obtain ⟨bc,bp⟩ := Prod.mk.inj f
  have z := StockInferVisitBound.seekSmaller m
  rw [bp] at z
  exact ⟨b,s,m,v,bc,bp,l,z⟩

end Pivot

end StockSponsor.Live.WOEditor
