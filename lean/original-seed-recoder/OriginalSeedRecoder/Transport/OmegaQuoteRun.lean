import OriginalSeedRecoder.Transport.OmegaHeight
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

@[omega_quote] theorem at1Zero (x : M) : at1 (Z : PR 1) x = Z := by
  unfold at1; change eval ((.zero : PR 0).comp Fin.elim0) _ = _
  rw [Equations.comp,Equations.zero]

@[omega_quote] theorem at1Arg (x : M) : at1 (.proj 0) x = x := by
  unfold at1; rw [Equations.proj]; rfl

@[omega_quote] theorem at1Unary (f : PR 1) (t : PR 1) (x : M) :
    at1 (at1 f t) x = at1 f (at1 t x) := by
  change eval (f.comp _) _ = _
  rw [Equations.comp]
  congr 1; funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i

@[omega_quote] theorem at1Binary (f : PR 2) (s t : PR 1) (x : M) :
    at1 (at2 f s t) x = at2 f (at1 s x) (at1 t x) := by
  change eval (f.comp _) _ = _
  rw [Equations.comp]
  congr 1; funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i

@[omega_quote] theorem at1Ternary (f : PR 3) (s t u : PR 1) (x : M) :
    at1 (at3 f s t u) x = at3 f (at1 s x) (at1 t x) (at1 u x) := by
  change eval (f.comp _) _ = _
  rw [Equations.comp]
  congr 1; funext i; exact Fin.cases rfl (fun j => Fin.cases rfl
    (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i

@[omega_quote] theorem at1Lit (n : Nat) (x : M) : at1 (lit n : PR 1) x = lit n := by
  induction n
  · exact at1Zero x
  · rename_i n ih
    rw [lit,S,at1Unary,ih];rfl

@[omega_quote] theorem quoteS (a : PR 1) (u : M) :
    at1 (S a) u = S (at1 a u) := by
  simp only [S,at1Unary]

@[omega_quote] theorem quoteO (u : M) :
    at1 O u = O := by
  simp only [O,quoteS,at1Zero]

@[omega_quote] theorem quoteP (a : PR 1) (u : M) :
    at1 (P a) u = P (at1 a u) := by
  simp only [P,at1Unary]

@[omega_quote] theorem quoteF (a : PR 1) (u : M) :
    at1 (F a) u = F (at1 a u) := by
  simp only [F,at1Unary]

@[omega_quote] theorem quoteG (a : PR 1) (u : M) :
    at1 (G a) u = G (at1 a u) := by
  simp only [G,at1Unary]

@[omega_quote] theorem quotecond (a b c : PR 1) (u : M) :
    at1 (cond a b c) u = cond (at1 a u) (at1 b u) (at1 c u) := by
  simp only [cond,at1Ternary]

@[omega_quote] theorem quoteplusM (a b : PR 1) (u : M) :
    at1 (plusM a b) u = plusM (at1 a u) (at1 b u) := by
  simp only [plusM,at1Binary]

@[omega_quote] theorem quotesubM (a b : PR 1) (u : M) :
    at1 (subM a b) u = subM (at1 a u) (at1 b u) := by
  simp only [subM,at1Binary]

@[omega_quote] theorem quotetri (a : PR 1) (u : M) :
    at1 (tri a) u = tri (at1 a u) := by
  simp only [tri,at1Unary]

@[omega_quote] theorem quotepairN (a b : PR 1) (u : M) :
    at1 (pairN a b) u = pairN (at1 a u) (at1 b u) := by
  simp only [pairN,quoteplusM,quotetri]

@[omega_quote] theorem quoteconsN (a b : PR 1) (u : M) :
    at1 (consN a b) u = consN (at1 a u) (at1 b u) := by
  simp only [consN,quoteS,quotepairN]

@[omega_quote] theorem quotehead (a : PR 1) (u : M) :
    at1 (head a) u = head (at1 a u) := by
  simp only [head,quoteF,quoteP]

@[omega_quote] theorem quotetail (a : PR 1) (u : M) :
    at1 (tail a) u = tail (at1 a u) := by
  simp only [tail,quoteG,quoteP]

@[omega_quote] theorem quotetree (a b c : PR 1) (u : M) :
    at1 (tree a b c) u = tree (at1 a u) (at1 b u) (at1 c u) := by
  simp only [tree,quoteconsN,quotepairN]

@[omega_quote] theorem quotelo (a : PR 1) (u : M) :
    at1 (lo a) u = lo (at1 a u) := by
  simp only [lo,quoteF,quotetail]

@[omega_quote] theorem quotehi (a : PR 1) (u : M) :
    at1 (hi a) u = hi (at1 a u) := by
  simp only [hi,quoteG,quotetail]

@[omega_quote] theorem quoteeqv (x y a b : PR 1) (u : M) :
    at1 (eqv x y a b) u = eqv (at1 x u) (at1 y u) (at1 a u) (at1 b u) := by
  simp only [eqv,quotecond,quotesubM,quoteplusM]

@[omega_quote] theorem quoteless (x y a b : PR 1) (u : M) :
    at1 (less x y a b) u = less (at1 x u) (at1 y u) (at1 a u) (at1 b u) := by
  simp only [less,quotecond,quotesubM]


@[omega_quote] theorem qSym (x : M) : at1 sym x = x := Tracks.arg x

@[omega_quote] theorem qRun (q : PR 1) (a b : PR 1) (v : M) :
    at1 (run q a b) v = run q (at1 a v) (at1 b v) := by
  simp only [run,at1Binary]

@[omega_quote] theorem qRec (q : Recursor) (a b : PR 1) (v : M) :
    at1 (q.go a b) v = q.go (at1 a v) (at1 b v) := by
  simp only [Recursor.go,at1Binary]

@[omega_quote] theorem qtagAt (n : Nat) (a : PR 1) (v : M) :
    at1 (tagAt n a) v = tagAt n (at1 a v) := by
  simp only [tagAt,quotepairN,at1Lit]

@[omega_quote] theorem qrigid (a : PR 1) (v : M) :
    at1 (rigid a) v = rigid (at1 a v) := by
  simp only [rigid,quotetree,qtagAt,at1Zero]

@[omega_quote] theorem qtagged (a b c : PR 1) (v : M) :
    at1 (tagged a b c) v = tagged (at1 a v) (at1 b v) (at1 c v) := by
  simp only [tagged,quotetree,qtagAt,quotepairN,at1Zero]

@[omega_quote] theorem quni (a : PR 1) (v : M) :
    at1 (uni a) v = uni (at1 a v) := by
  simp only [uni,quotetree,qtagAt,quoteO,at1Zero]

@[omega_quote] theorem qarrow (a b : PR 1) (v : M) :
    at1 (arrow a b) v = arrow (at1 a v) (at1 b v) := by
  simp only [arrow,quotetree,qtagAt,at1Zero]

@[omega_quote] theorem qflip (a : PR 1) (v : M) :
    at1 (flip a) v = flip (at1 a v) := by
  simp only [Exec.flip,quotecond,quoteO,at1Zero]

@[omega_quote] theorem qExec_getAt (a b : PR 1) (v : M) :
    at1 (Exec.getAt a b) v = Exec.getAt (at1 a v) (at1 b v) := by
  simp only [Exec.getAt,quotehead,qRun]

@[omega_quote] theorem qliftAt (a b : PR 1) (v : M) :
    at1 (liftAt a b) v = liftAt (at1 a v) (at1 b v) := by
  simp only [liftAt,quotepairN,quoteS,quoteF,quoteG,quoteconsN]

@[omega_quote] theorem qgapAt (a : PR 1) (v : M) :
    at1 (gapAt a) v = gapAt (at1 a v) := by
  simp only [gapAt,qRun,at1Lit]

@[omega_quote] theorem qExec_shift (a : PR 1) (v : M) :
    at1 (Exec.shift a) v = Exec.shift (at1 a v) := by
  simp only [Exec.shift,quotepairN,at1Zero]

@[omega_quote] theorem qpin (a b : PR 1) (v : M) :
    at1 (pin a b) v = pin (at1 a v) (at1 b v) := by
  simp only [Exec.pin,quotecond,qExec_shift,qliftAt,quoteP]

@[omega_quote] theorem qlinkAt (a b c d : PR 1) (v : M) :
    at1 (linkAt a b c d) v = linkAt (at1 a v) (at1 b v) (at1 c v) (at1 d v) := by
  simp only [linkAt,quoteF,quoteG,qExec_getAt,quoteS,quotecond,quoteeqv,at1Zero,quoteless,quoteplusM,quotesubM]

@[omega_quote] theorem qtest (a b : PR 1) (v : M) :
    at1 (test a b) v = test (at1 a v) (at1 b v) := by
  simp only [BoolCode.test,quoteeqv,quoteO,at1Zero]

@[omega_quote] theorem qno (a : PR 1) (v : M) :
    at1 (no a) v = no (at1 a v) := by
  simp only [no,quoteeqv,quoteO,at1Zero]

@[omega_quote] theorem qboth (a b : PR 1) (v : M) :
    at1 (both a b) v = both (at1 a v) (at1 b v) := by
  simp only [both,quoteeqv,quoteO,at1Zero]

@[omega_quote] theorem qeither (a b : PR 1) (v : M) :
    at1 (either a b) v = either (at1 a v) (at1 b v) := by
  simp only [either,quoteeqv,quoteO]

@[omega_quote] theorem qlt (a b : PR 1) (v : M) :
    at1 (lt a b) v = lt (at1 a v) (at1 b v) := by
  simp only [lt,qtest,quoteS,quotesubM,at1Zero]

@[omega_quote] theorem qle (a b : PR 1) (v : M) :
    at1 (le a b) v = le (at1 a v) (at1 b v) := by
  simp only [le,qtest,quotesubM,at1Zero]

@[omega_quote] theorem qsupN (a b : PR 1) (v : M) :
    at1 (supN a b) v = supN (at1 a v) (at1 b v) := by
  simp only [supN,quoteless]

@[omega_quote] theorem qheight (a : PR 1) (v : M) :
    at1 (height a) v = height (at1 a v) := by
  simp only [height,qRec,at1Zero]


#print axioms qlinkAt
#print axioms qheight
end Aperture.PRA.Finite.Expr
