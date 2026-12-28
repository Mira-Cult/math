import GuardedSequent.CutProof.InternalCheck
/-!
A deterministic, syntax-directed machine for normalizing the rich
calculus. The functions stored in closure records are total Lean
functions. All recursion of the search-free evaluator is by fuel.
-/
namespace RichGentzen.Direct
open Signed Internal
abbrev CutTree := Internal.CutTree

inductive R where
  -- Canonical positive answers
  | line (d : Line)
  | atom (x y : E)
  | denied (n : R)
  | pair (p q : R)
  | family (f : E → R)
  -- Positive producers and suspension; either polarity for id
  | hyp (a : E)
  | emit (s : Nat) (a t : E)
  | suspend (p : CutTree) (r : Ren) (h : Signed → R) (m : Signed)
  | flip (n : R)
  | proj (b : Bool) (p : R)
  | inst (t : E) (p : R)
  | unary (f : Line → Line) (p : R)
  | binary (f : Line → Line → Line) (p q : R)
  -- Negative continuations
  | stop
  | contra (x : E)
  | unflip (p : R)
  | oppose (v : R)
  | select (b : Bool) (n : R)
  | ask (t : E) (n : R)
  | put (f : Line → Line) (n : R)
  | both (f : Line → Line → Line) (q n : R)

abbrev Table := Signed → R

def neutral : Table
  | pos a | neg a => .hyp a

def put (h : Table) (m : Signed) (p : R) : Table := fun d => if d = m then p else h d

def set (r : Ren) (s n : Nat) (t : E) : Ren :=
  fun i j => if i = s ∧ j = n then t else r i j

def arithmetic (r : Ren) (h : Table) : Line → R
  | .hyp x y => h (pos (.eq x y))
  | .refl x => .line (.refl (paint r x))
  | .sym d => .unary Line.sym (arithmetic r h d)
  | .trans d e => .binary Line.trans (arithmetic r h d) (arithmetic r h e)
  | .succ d => .unary Line.succ (arithmetic r h d)
  | .add d e => .binary Line.add (arithmetic r h d) (arithmetic r h e)
  | .mul d e => .binary Line.mul (arithmetic r h d) (arithmetic r h e)
  | .inj x y d => .unary (Line.inj (paint r x) (paint r y)) (arithmetic r h d)
  | .addZ x => .line (.addZ (paint r x))
  | .addS x y => .line (.addS (paint r x) (paint r y))
  | .mulZ x => .line (.mulZ (paint r x))
  | .mulS x y => .line (.mulS (paint r x) (paint r y))

inductive Cmd where
  | app (p n : R)
  | exec (p : CutTree) (r : Ren) (h : Table)
  | send (v n : R)

inductive Next where
  | halt (t : Tree)
  | go (b : Cmd)
  | one (f : Tree → Tree) (C : Br) (b : Cmd)
  | two (f : Tree → Tree → Tree) (C : Br) (b : Cmd) (D : Br) (c : Cmd)
  | error

def runRule (r : Ren) (h : Table) : CutTree → Cmd
  | .bot => .app (h (pos .bot)) .stop
  | .clash x y => .app (h (pos (.ap x y))) (h (neg (.ap x y)))
  | .clashE d => .app (arithmetic r h d) (h (neg (.eq d.ends.1 d.ends.2)))
  | .impossible x d => .app (arithmetic r h d) (.contra (paint r x))
  | .notT a p => .exec p r (put h (neg a) (.unflip (h (pos (.neg a)))))
  | .notF a p => .exec p r (put h (pos a) (.flip (h (neg (.neg a)))))
  | .andT a b p =>
    let v := h (pos (.conj a b))
    .exec p r (put (put h (pos b) (.proj false v)) (pos a) (.proj true v))
  | .andF a b p q => .app (.pair (.suspend p r h (neg a)) (.suspend q r h (neg b)))
      (h (neg (.conj a b)))
  | .allT i a t p => .exec p r (put h (pos (E.plug t 0 a)) (.inst (paint r t) (h (pos (.all i a)))))
  | .fresh i a n p =>
    .app (.family (fun t => .suspend p (set r i n t) h (neg (E.plug (.p i n) 0 a))))
      (h (neg (.all i a)))
  | .betaT i a t p => .exec p r (put h (pos (E.plug t 0 a)) (h (pos (.ap (.abs i a) t))))
  | .betaF i a t p => .exec p r (put h (neg (E.plug t 0 a)) (h (neg (.ap (.abs i a) t))))
  | .thin _ p => .exec p r h
  | .cut a p q => .exec q r (put h (pos a) (.suspend p r h (neg a)))

def positive (C : Br) (n : R) : E → Next
  | .bot => .halt .bot
  | .neg a => .one (.notT a) (neg a::C) (.app (.denied (.hyp a)) n)
  | .conj a b => .one (.andT a b) (pos a::pos b::C) (.app (.pair (.hyp a) (.hyp b)) n)
  | .all s a => .go (.app (.family (fun t => .emit s a t)) n)
  | .ap (.abs i a) t => .one (.betaT i a t) (pos (E.plug t 0 a)::C) (.app (.hyp (E.plug t 0 a)) n)
  | .ap x y => .go (.app (.atom x y) n)
  | .eq x y => .go (.app (.line (.hyp x y)) n)
  | _ => .error

def negative (C : Br) (v : R) : E → Next
  | .neg a => match v with
    | .denied n => .one (.notF a) (pos a::C) (.app (.hyp a) n)
    | _ => .error
  | .conj a b => match v with
    | .pair p q => .two (.andF a b) (neg a::C) (.app p (.hyp a)) (neg b::C) (.app q (.hyp b))
    | _ => .error
  | .all s a => match v with
    | .family f =>
      let i := bound C
      .one (.fresh s a i) (neg (E.plug (.p s i) 0 a)::C)
        (.app (f (.p s i)) (.hyp (E.plug (.p s i) 0 a)))
    | _ => .error
  | .ap (.abs i a) t => .one (.betaF i a t) (neg (E.plug t 0 a)::C) (.app v (.hyp (E.plug t 0 a)))
  | .ap x y => .halt (.clash x y)
  | .eq _ _ => match v with
    | .line d => .halt (.clashE d)
    | _ => .error
  | _ => .error

def accept (C : Br) (v : R) : R → Next
  | .hyp a => negative C v a
  | .contra x => match v with
    | .line d => .halt (.impossible x d)
    | _ => .error
  | .unflip p => .go (.app p (.oppose v))
  | .oppose w => match v with
    | .denied n => .go (.app w n)
    | _ => .error
  | .select b n => match v with
    | .pair p q => .go (.app (if b then p else q) n)
    | _ => .error
  | .ask t n => match v with
    | .family f => .go (.app (f t) n)
    | _ => .error
  | .put f n => match v with
    | .line d => .go (.app (.line (f d)) n)
    | _ => .error
  | .both f q n => match v with
    | .line d => .go (.app q (.put (f d) n))
    | _ => .error
  | _ => .error

def step (C : Br) : Cmd → Next
  | .exec p r h => .go (runRule r h p)
  | .send v n => accept C v n
  | .app p n => match p with
    | .hyp a => positive C n a
    | .emit s a t => .one (.allT s a t) (pos (E.plug t 0 a)::C) (.app (.hyp (E.plug t 0 a)) n)
    | .suspend p r h m => .go (.exec p r (put h m n))
    | .flip u => .go (.app (.denied n) u)
    | .proj b q => .go (.app q (.select b n))
    | .inst t q => .go (.app q (.ask t n))
    | .unary f q => .go (.app q (.put f n))
    | .binary f q w => .go (.app q (.both f w n))
    | _ => .go (.send p n)

def run : Nat → Br → Cmd → Option Tree
  | 0, _, _ => none
  | m+1, C, c =>
    match step C c with
    | .halt t => some t
    | .go b => run m C b
    | .one f D b => (run m D b).map f
    | .two f D b Q d =>
      match run m D b, run m Q d with
      | some p, some q => some (f p q)
      | _, _ => none
    | .error => none

def normalizeFor (n : Nat) (C : Br) (p : CutTree) : Option Tree :=
  run n C (.exec p E.p neutral)
end RichGentzen.Direct
