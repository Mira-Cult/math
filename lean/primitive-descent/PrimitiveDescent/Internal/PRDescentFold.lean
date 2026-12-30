import PrimitiveDescent.Internal.PRDescentCongr

/-! A total raw-code compiler for the pinned 29 cases.
    Descriptor recovery is needed only for implication-right.
    The defaults on bad indices and malformed proofs are not a checker:
    the input premise remains the original Z3Source.infer equation. -/
namespace Aperture.Graded.PrimitiveDescent.Source
open Z3Source
variable {g : Nat}

def front (xs : Env g) := get xs 0
def focus (i : Nat) (xs : Env g) := get xs i :: xs.eraseIdx i
def rightTop (ctx : Ctx) (p : Pf) : Fm :=
  match infer ctx p with
  | some q => q.suc.head?.getD .bot
  | none => .bot

/-- The three lists are numerical locals, antecedent values, and
    right-hand continuations. At each recursive call their entries are
    *ordinary variables*. Contraction aliases names, not code. -/
def fold : Ctx → Pf → Env g → Env g → Env g → E g
  | _,.id _,_,l,r => app (front r) (front l)
  | _,.botL,_,l,_ => front l
  | c,.wkL _ p,n,l,r => fold c p n l.tail r
  | c,.wkR _ p,n,l,r => fold c p n l r.tail
  | c,.ctrL p,n,l,r => fold c p n (front l::l) r
  | c,.ctrR p,n,l,r => fold c p n l (front r::r)
  | c,.unfocusL i p,n,l,r => fold c p n (focus i l) r
  | c,.unfocusR i p,n,l,r => fold c p n l (focus i r)
  | c,.cut _ p q,n,l,r => share (lam fun x => fold c q n (x::l) r)
      fun k => fold c p n l (k::r)
  | c,.negL p,n,l,r => fold c p n l.tail (front l::r)
  | c,.negR p,n,l,r => app (front r) (lam fun a => fold c p n (a::l) r.tail)
  | c,.impL p q,n,l,r =>
    share (lam fun a => share (app (front l) a) fun b => fold c q n (b::l.tail) r)
      fun k => fold c p n l.tail (k::r)
  | c,.impR p,n,l,r => app (front r) (lam fun a =>
    app (stability (rightTop c p)) (lam fun k => fold c p n (a::l) (k::r.tail)))
  | c,.andL1 _ p,n,l,r =>
    app (front l) (lam fun a => lam fun _ => fold c p n (a::l.tail) r)
  | c,.andL2 _ p,n,l,r =>
    app (front l) (lam fun _ => lam fun b => fold c p n (b::l.tail) r)
  | c,.andR p q,n,l,r => app (front r) (lam fun h =>
    share (lam fun a => share (lam fun b => twice h a b) fun k => fold c q n l (k::r.tail))
      fun j => fold c p n l (j::r.tail))
  | c,.orL p q,n,l,r => twice (front l)
    (lam fun a => fold c p n (a::l.tail) r)
    (lam fun b => fold c q n (b::l.tail) r)
  | c,.orR1 _ p,n,l,r => app (front r) (lam fun f => lam fun _ => fold c p n l (f::r.tail))
  | c,.orR2 _ p,n,l,r => app (front r) (lam fun _ => lam fun f => fold c p n l (f::r.tail))
  | c,.allL s a w p,n,l,r =>
    share (applyAt n w (front l) (mark g s 0 a)) fun x => fold c p n (x::l.tail) r
  | c,.allR s a _ p,n,l,r => app (front r) (absAt s fun x =>
    app (stability a) (lam fun k => fold (c.push s) p (extend s x n) l (k::r.tail)))
  | c,.exR s a w p,n,l,r => app (front r) (lam fun h =>
    share (applyAt n w h (neg (mark g s 0 a))) fun k => fold c p n l (k::r.tail))
  | c,.exL s _ _ p,n,l,r => app (front l) (absAt s fun x =>
    lam fun a => fold (c.push s) p (extend s x n) (a::l.tail) r)
  | _,.comp s a,n,_,r => app (front r) (compre s a n)
  | _,.ext s,_,_,r => app (front r) (ext s)
  | _,.ind _,_,_,r => app (front r) inductionTerm
  | _,.eqRefl s _,_,_,r => app (front r) (reflAt s)
  | _,.eqSubst s _ _ a,n,l,r =>
    app (front r) (substAt s a n (front l) (get l 1))
  | _,.pa ax,_,_,r => app (front r) (arithmetic ax)

/-- 0 is the outside ordinary token's *level*, not necessarily its
    index. No free logical port is attached at an empty sequent. -/
def code (g : Nat) (p : Pf) : Raw.Prog g := fold (Ctx.empty (g+2)) p [] [] [] 1

def body (g : Nat) (p : Pf) (reserve : Nat) :
    Raw.Body g (max reserve (code g p).width) :=
  Raw.annotate (code g p) (Nat.le_max_right ..)

def seed (g : Nat) (p : Pf) (reserve : Nat) : Nat := Encoded.seed (body g p reserve)

theorem bottomCut {c : Ctx} {p : Pf} (h : infer c p = some ⟨[],[.bot]⟩) :
    infer c (.cut .bot p .botL) = some ⟨[],[]⟩ := by
  simp [infer,h,Fm.wf]

#print axioms code
#print axioms seed
#print axioms bottomCut
end Aperture.Graded.PrimitiveDescent.Source
