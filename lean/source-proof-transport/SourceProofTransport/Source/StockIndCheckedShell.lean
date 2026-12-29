import SourceProofTransport.Source.StockIndPlugRoute

/-! Pure local checker laws for an enclosing literal proof context.
This is a constructor-level proof certificate, not a final output-audit
premise. Both ordered arms have independent material. -/
namespace StockIndCheckedShell
open Z3Source RichGentzen RichGentzen.Signed StockIndMatrixEnvelope
open StockIndPlugRoute

inductive Shell (k : Nat) : Br → Br → (Tree → Tree) → Prop where
  | here (C : Br) : Shell k C C id
  | notT {C H f} (a : E) : pos (.neg a) ∈ C → Shell k (neg a::C) H f →
    Shell k C H (fun u => .notT a (f u))
  | notF {C H f} (a : E) : neg (.neg a) ∈ C → Shell k (pos a::C) H f →
    Shell k C H (fun u => .notF a (f u))
  | andT {C H f} (a b : E) : pos (.conj a b) ∈ C → Shell k (pos a::pos b::C) H f →
    Shell k C H (fun u => .andT a b (f u))
  | andFL {C H f} (a b : E) (q : Tree) :
    neg (.conj a b) ∈ C → q.check k (neg b::C) = true → Shell k (neg a::C) H f →
    Shell k C H (fun u => .andF a b (f u) q)
  | andFR {C H f} (a b : E) (p : Tree) :
    neg (.conj a b) ∈ C → p.check k (neg a::C) = true → Shell k (neg b::C) H f →
    Shell k C H (fun u => .andF a b p (f u))
  | allT {C H f} (s : Nat) (a x : E) :
    pos (.all s a) ∈ C → OK k [] x (.obj s) → Shell k (pos (E.plug x 0 a)::C) H f →
    Shell k C H (fun u => .allT s a x (f u))
  | fresh {C H f} (s : Nat) (a : E) (n : Nat) :
    neg (.all s a) ∈ C → bound C ≤ n → Shell k (neg (E.plug (.p s n) 0 a)::C) H f →
    Shell k C H (fun u => .fresh s a n (f u))
  | betaT {C H f} (s : Nat) (a x : E) :
    pos (.ap (.abs s a) x) ∈ C → Shell k (pos (E.plug x 0 a)::C) H f →
    Shell k C H (fun u => .betaT s a x (f u))
  | betaF {C H f} (s : Nat) (a x : E) :
    neg (.ap (.abs s a) x) ∈ C → Shell k (neg (E.plug x 0 a)::C) H f →
    Shell k C H (fun u => .betaF s a x (f u))

theorem shellCheck {k : Nat} {C H : Br} {f : Tree → Tree}
    (s : Shell k C H f) (u : Tree) (checked : u.check k H = true) :
    (f u).check k C = true := by
  induction s with
  | here C => exact checked
  | notT a h _ ih | notF a h _ ih => simp [Tree.check,h,ih checked]
  | andT a b h _ ih => simp [Tree.check,h,ih checked]
  | andFL a b q h qOK _ ih | andFR a b q h qOK _ ih => simp [Tree.check,h,qOK,ih checked]
  | allT s a x h xOK _ ih => simp [Tree.check,h,xOK.check,ih checked]
  | fresh s a n h freshOK _ ih => simp [Tree.check,h,freshOK,ih checked]
  | betaT s a x h _ ih | betaF s a x h _ ih => simp [Tree.check,h,ih checked]

/-- The shared shell and two branches are proved independent of the final
proof. The two route proofs then certify the exact original fill order. -/
theorem finishExact {r : StockTheoryLeafEnvelope.Request} (p : Prepared r)
    {a b : SiteHole} (sequence : p.plan.holes = [a,b])
    {u v : Tree} (uAudit : u.audit r.context.length a.work.roof = true)
    (vAudit : v.audit r.context.length b.work.roof = true)
    {C : Br} {A B : E} {outer left right f : Tree → Tree}
    (outerOK : Shell r.context.length r.target C outer)
    (principal : neg (.conj A B) ∈ C)
    (leftOK : Shell r.context.length (neg A::C) a.work.roof left)
    (rightOK : Shell r.context.length (neg B::C) b.work.roof right)
    (first : Route r.target a.work.roof p.plan.draft a.path f)
    (second : ∀ x, Route r.target b.work.roof (f x) b.path
      (fun y => outer (.andF A B (left x) (right y))))
    (wellRoot : well r.context.length r.target = true) :
    let out := outer (.andF A B (left u) (right v))
    finish r p u v = some out ∧ out.audit r.context.length r.target = true := by
  let k := r.context.length
  have lc : (left u).check k (neg A::C) = true :=
    shellCheck leftOK u (Bool.and_eq_true_iff.mp uAudit).2
  have rc : (right v).check k (neg B::C) = true :=
    shellCheck rightOK v (Bool.and_eq_true_iff.mp vAudit).2
  have both : (Tree.andF A B (left u) (right v)).check k C = true := by
    simp [Tree.check,principal,lc,rc]
  have root := shellCheck outerOK _ both
  have aud : (outer (.andF A B (left u) (right v))).audit r.context.length r.target = true :=
    Bool.and_eq_true_iff.mpr ⟨wellRoot,root⟩
  refine ⟨?_,aud⟩
  simp [finish,sequence,plugExact first uAudit,plugExact (second u) vAudit,aud]

end StockIndCheckedShell
