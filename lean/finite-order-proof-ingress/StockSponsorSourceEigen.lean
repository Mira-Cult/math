import SourceProofTransport.Sponsor.StockSponsorRoster
import SourceProofTransport.Sponsor.StockSponsorStaticRows
import SourceProofTransport.Indexed.StockIndexedSourcePRRoute

/-! Replay the true original bound name at the source edge. AllR uses the
ordinary inferred parent roof; ExL uses the same roof with its additional
negative universal aperture. The latest anchor is not a free depth/index. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceEigen
open Z3Source RichGentzen RichGentzen.Signed
open StockSponsor.Static
open StockTheoryLeafEnvelope (Cursor Root Binder nominal move moveWith seek)
open StockNominalShells (exBody bracket)

def allLabel (l : Scope) (c : Ctx) (q : Seq) : Nat :=
  bound (Scope.roof l c q)

def exLabel (l : Scope) (c : Ctx) (q : Seq) (s : SortTy) (a : Fm) : Nat :=
  let U := E.all s.level (.neg (exBody s (form (enter (Scope.names l) s) a)))
  bound (neg U :: Scope.roof l c q)

theorem trace_snoc (bs : List Binder) (b : Binder) :
    Scope.trace (bs ++ [b]) = (Scope.trace bs).hold b.sort (.p b.sort.level b.nominal) := by
  simp only [Scope.trace,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem allScope {N out : Cursor} {s : SortTy} {a : Fm} {b : Seq} {p : Pf} {q : Seq}
    (h : N.proof = .allR s a b p) (checked : infer N.ctx N.proof = some q)
    (edge : move N 0 = some out) :
    Scope.trace out.binders =
      (Scope.trace N.binders).hold s (.p s.level (allLabel (Scope.trace N.binders) N.ctx q)) := by
  unfold move at edge
  rw [checked] at edge
  simp only [moveWith,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at edge
  rw [← edge,trace_snoc,allLabel,Scope.roof,Scope.trace_eq]

theorem exScope {N out : Cursor} {s : SortTy} {a : Fm} {b : Seq} {p : Pf} {q : Seq}
    (h : N.proof = .exL s a b p) (checked : infer N.ctx N.proof = some q)
    (edge : move N 0 = some out) :
    Scope.trace out.binders =
      (Scope.trace N.binders).hold s (.p s.level (exLabel (Scope.trace N.binders) N.ctx q s a)) := by
  unfold move at edge
  rw [checked] at edge
  simp only [moveWith,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at edge
  rw [← edge,trace_snoc,exLabel,Scope.roof,Scope.trace_eq]

open StockSponsor.Static.Rep
variable {X : Type} {input : X → Nat} {l : X → Scope} {c : X → Ctx} {q : X → Seq}
  {s : X → SortTy} {a : X → Fm}

def allRep (L : Rep input l) (C : Rep input c) (Q : Rep input q) :
    Rep input (fun x => allLabel (l x) (c x) (q x)) :=
  (L.Scope_roof C Q).RichGentzen_bound

def exRep (L : Rep input l) (C : Rep input c) (Q : Rep input q)
    (S : Rep input s) (A : Rep input a) :
    Rep input (fun x => exLabel (l x) (c x) (q x) (s x) (a x)) := by
  let f := L.under S A
  let g := S.E_guard (Rep.K 0).E_slot
  exact ((S.level.E_all ((g.E_conj f).E_neg)).Signed_neg.cons
    (L.Scope_roof C Q)).RichGentzen_bound

#print axioms allScope
#print axioms exScope
#print axioms exRep
end StockSponsorSourceEigen
