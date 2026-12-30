import SourceProofTransport.Sponsor.StockSponsorCalls
import SourceProofTransport.Source.StockCanonicalSpec

/-!
**Search terms** · primitive recursive canonical identity | Comp specification |
exact idGo | arbitrary ordered signed bracket | variable-depth closing stack

Read the original syntactic subformula at each recursive site. The
bracket and substitution grow on descent under all. In particular the
new binder is named using the *current* computed bound.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)


namespace Identity

open Lean in
local macro "oldID" : term => do
  pure (← StockCanonicalSpec.internalIdent `idGo)

abbrev Data := E × List E × Br

def out (q : Data) := oldID q.1 (resolve q.2.1) q.2.2
def weight (q : Data) := termWord q.1
def rel := Below (code : Data → Nat) weight (fun x => code (out x))

def lower (q z : X → Data) (p : Rep (fun x => code (q x)) z)
    (small : ∀ x, weight (z x) < weight (q x)) :
    Task (fun x => code (q x)) (fun x => rel (q x)) (fun x => out (z x)) :=
  Task.call p _ (fun x => ⟨z x,small x,rfl,rfl⟩)

def atom (k : Nat) (ctor : E → E → E) (shape : ∀ a b, termWord (ctor a b) =
    nodeCode k [termWord a,termWord b]) (finish : E → E → Tree)
    (result : ∀ a b l C, oldID (ctor a b) (resolve l) C =
      finish (E.close (resolve l) 0 a) (E.close (resolve l) 0 b))
    (make : ∀ {X : Type} {u : X → Nat} {a b : X → E}, Rep u a → Rep u b →
      Rep u (fun x => finish (a x) (b x))) :
    let q := fun x : E × E × List E × Br => (ctor x.1 x.2.1,x.2.2)
    Task (fun x => code (q x)) (fun x => rel (q x)) (fun x => out (q x)) := by
  intro q
  have z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; change inspectWord (termWord (ctor _ _)) 1 = _; rw [shape]; simp [inspectNode]; rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; change inspectWord (termWord (ctor _ _)) 2 = _; rw [shape]; simp [inspectNode]; rfl)
  exact ((make (z.second.first.closing (Rep.K 0) a)
    (z.second.first.closing (Rep.K 0) b)).change (fun x => (result ..).symm)).finish

def eqCase := atom 8 E.eq (fun _ _ => rfl) (fun x y => .clashE (.hyp x y))
  (by intros; rfl) (fun p q => (p.Line_hyp q).Tree_clashE)
def apCase := atom 9 E.ap (fun _ _ => rfl) Tree.clash
  (by intros; rfl) (fun p q => p.Tree_clash q)

def negIn (x : Data) : Data := (.neg x.1,x.2)
def negSub (x : Data) : Data :=
  let a := E.close (resolve x.2.1) 0 x.1
  (x.1,x.2.1,pos a :: neg a :: x.2.2)

def negCase : Task (fun x => code (negIn x)) (fun x => rel (negIn x))
    (fun x => out (negIn x)) := by
  let z := Rep.ofInput negIn
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; change inspectWord (termWord (.neg x.1)) 1 = _; simp [termWord,inspectNode]; rfl)
  have t := z.second.first.closing (Rep.K 0) a
  have c := lower negIn negSub
    (a.pair (z.second.first.pair ((Rep.Signed_pos t).cons ((Rep.Signed_neg t).cons z.second.second))))
    (fun x => word_child _ [termWord x.1] 10 (List.mem_cons_self ..))
  refine c.endWith ?_
  intro k p s
  have e := t.via id p
  exact (e.Tree_notT (e.Tree_notF s)).change (fun x => rfl)


abbrev Double := E × E × List E × Br
def andIn (x : Double) : Data := (.conj x.1 x.2.1,x.2.2)

def andSub (f : Double → E) (x : Double) : Data :=
  let t := E.close (resolve x.2.2.1) 0
  (f x,x.2.2.1,neg (t (f x)) :: pos (t x.1) :: pos (t x.2.1) :: x.2.2.2)

def andCase : Task (fun x => code (andIn x)) (fun x => rel (andIn x))
    (fun x => out (andIn x)) := by
  let z := Rep.ofInput andIn
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; change inspectWord (termWord (.conj x.1 x.2.1)) 1 = _; simp [termWord,inspectNode]; rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; change inspectWord (termWord (.conj x.1 x.2.1)) 2 = _; simp [termWord,inspectNode]; rfl)
  have l := z.second.first.closing (Rep.K 0) a
  have m := z.second.first.closing (Rep.K 0) b
  have h := (Rep.Signed_pos l).cons ((Rep.Signed_pos m).cons z.second.second)
  have p := lower andIn (andSub Prod.fst)
    (a.pair (z.second.first.pair ((Rep.Signed_neg l).cons h)))
    (fun x => word_child (termWord x.1) [termWord x.1,termWord x.2.1] 11 (by simp))
  have q := lower andIn (andSub (fun x => x.2.1))
    (b.pair (z.second.first.pair ((Rep.Signed_neg m).cons h)))
    (fun x => word_child (termWord x.2.1) [termWord x.1,termWord x.2.1] 11 (by simp))
  refine p.thenBoth q ?_
  intro k fromSource lhs rhs
  have A := l.via id fromSource
  have B := m.via id fromSource
  exact (A.Tree_andT B (A.Tree_andF B lhs rhs)).change (fun x => rfl)

abbrev Binder := Nat × E × List E × Br
def allIn (x : Binder) : Data := (.all x.1 x.2.1,x.2.2)
def allSub (x : Binder) : Data :=
  let a := E.close (resolve x.2.2.1) 1 x.2.1
  let w := E.p x.1 (bound x.2.2.2)
  let m := E.plug w 0 a
  (x.2.1,w::x.2.2.1,pos m::neg m::x.2.2.2)

def allCase : Task (fun x => code (allIn x)) (fun x => rel (allIn x))
    (fun x => out (allIn x)) := by
  let z := Rep.ofInput allIn
  have s := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; change inspectWord (termWord (.all x.1 x.2.1)) 1 = _; simp [termWord,inspectNode]; rfl)
  have a := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; change inspectWord (termWord (.all x.1 x.2.1)) 2 = _; simp [termWord,inspectNode]; rfl)
  have l := z.second.first.closing (Rep.K 1) a
  have n := z.second.second.RichGentzen_bound
  have w := s.E_p n
  have t := w.E_plug (Rep.K 0) l
  have h := (Rep.Signed_pos t).cons ((Rep.Signed_neg t).cons z.second.second)
  have p := lower allIn allSub (a.pair ((w.cons z.second.first).pair h))
    (fun x => word_child (termWord x.2.1) [x.1,termWord x.2.1] 12 (by simp))
  refine p.endWith ?_
  intro k fromSource sub
  have S := s.via id fromSource
  have L := l.via id fromSource
  exact (S.Tree_fresh L (n.via id fromSource)
    (S.Tree_allT L (w.via id fromSource) sub)).change (fun x => by
      simp only [out,allSub,allIn,id_eq,resolve_more]; rfl)

def trivialCase : Task (fun x : Data => code x) rel (fun _ => Tree.bot) := Rep.Tree_bot.finish

local macro "decodeOuter" : tactic =>
  `(tactic| simp only [readTag,clock_code,pair_code,
    show ∀ e : E, code e = termWord e from fun _ => rfl,termWord,nodeCode])

def read : Rep (fun x : Data => code x) out := by
  let b := trivialCase.box
  let bs := [b,b,b,b,b,b,b,b,eqCase.box,apCase.box,negCase.box,andCase.box,allCase.box]
  refine combine weight out (Rep.ofInput (id : Data → Data)).first.out
    (branch (dispatch (readTag (left (.proj 0))) bs) ?_)
  rintro ⟨e,l,C⟩
  cases e
  case p f g =>
    exact dispatch_hit (i:=0) (by decodeOuter) rfl (trivialCase.holds (.p f g,l,C))
  case slot f =>
    exact dispatch_hit (i:=1) (by decodeOuter) rfl (trivialCase.holds (.slot f,l,C))
  case zero =>
    exact dispatch_hit (i:=2) (by decodeOuter) rfl (trivialCase.holds (.zero,l,C))
  case succ f =>
    exact dispatch_hit (i:=3) (by decodeOuter) rfl (trivialCase.holds (.succ f,l,C))
  case add f g =>
    exact dispatch_hit (i:=4) (by decodeOuter) rfl (trivialCase.holds (.add f g,l,C))
  case mul f g =>
    exact dispatch_hit (i:=5) (by decodeOuter) rfl (trivialCase.holds (.mul f g,l,C))
  case abs f g =>
    exact dispatch_hit (i:=6) (by decodeOuter) rfl (trivialCase.holds (.abs f g,l,C))
  case bot =>
    exact dispatch_hit (i:=7) (by decodeOuter) rfl (trivialCase.holds (.bot,l,C))
  case eq f g =>
    exact dispatch_hit (i:=8) (by decodeOuter) rfl (eqCase.holds (f,g,l,C))
  case ap f g =>
    exact dispatch_hit (i:=9) (by decodeOuter) rfl (apCase.holds (f,g,l,C))
  case neg f =>
    exact dispatch_hit (i:=10) (by decodeOuter) rfl (negCase.holds (f,l,C))
  case conj f g =>
    exact dispatch_hit (i:=11) (by decodeOuter) rfl (andCase.holds (f,g,l,C))
  case all f g =>
    exact dispatch_hit (i:=12) (by decodeOuter) rfl (allCase.holds (f,g,l,C))

end Identity

def Rep.StockCanonicalSpec_identity {a : X → E} {c : X → Br} (p : Rep u a) (s : Rep u c) :
    Rep u (fun x => StockCanonicalSpec.identity (a x) (c x)) := by
  have e := Identity.read.via (fun x => (a x,[],c x)) (p.pair (Rep.nil.pair s)).out
  exact e.change (fun x => rfl)

#print axioms Rep.StockCanonicalSpec_identity

end StockSponsor.Static
