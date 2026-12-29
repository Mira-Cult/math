import FiniteOrderAnalysis.Internal.ApertureBasalSummary

/-! Total numerical constructors for the machine. Untrusted pool lengths and arbitrary caches are not assumed to come from a previous well-formed run. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

def guarded (h : Nat) (m : Graded.Link) (r : Bool) (f : Q B) :=
  makeGuard (numeral B h) (key B m) (bit B r) f

def marked (c : Basal.Hue vmax) (z : Nat) (u : Q B) :=
  let a := stamp c (numeral B z) u
  make 3 a a

def arrow (n z : Nat) (r : Bool) (f : Q B) :=
  make 5 (encode (numeral B n) (encode (numeral B n) (encode (numeral B z) (encode (bit B r) f))))

def paired (n z : Nat) (r : Bool) (f : Q B) :=
  make 6 (encode (numeral B n) (encode (numeral B z) (encode (bit B r) f)))

def number (n : Q B) (b : Bool) := make 7 (encode n (bit B b))
def iter (n f : Q B) := make 8 (encode n f)
def clos (n l : Q B) := make 4 (encode n l)
def gate (f : Q B) := make 2 f
def dot (B : Base) := make 0 0 (push 0 (encode 0 (make 1 (0 : Q B))))
def nil (B : Base) := encode (0 : Q B) 0
def pool (l y : Q B) := ∃ i, i<first l ∧ item (second l) i=y

def putAct (M : Henkin (vmax+2)) (op : Basal.Act) (k : Q (model M)) : Q (model M) :=
  match op with
  | .launch => put 0 0 k
  | .build n l => put 1 (encode (val M n) (val M l)) k
  | .second n l => put 2 (encode (val M n) (val M l)) k
  | .call f => put 3 (val M f) k
  | .opening => put 4 0 k
  | .unseal => put 5 0 k
  | .transport h m r => put 6 (encode (numeral _ h) (encode (key _ m) (bit _ r))) k
  | .wire w z r => put 7 (encode (numeral _ w) (encode (numeral _ z) (bit _ r))) k
  | .loop n f => put 8 (encode (val M n) (val M f)) k
  | .observe => put 9 0 k
  | .ask f => put 10 (val M f) k

def ops (M : Henkin (vmax+2)) (U : NumTm → NumTm → Prop) : Basal.Ops vmax where
  atom c f i u := read c (val M f) (val M i) (val M u)
  inPool l x := pool (val M l) (val M x)
  run := U
  push op k := raw (putAct M op (val M k))
  endM u := tag (val M u)=numeral _ 1
  gate u f := tag (val M u)=numeral _ 2 ∧ args (val M u)=val M f

def data (M : Henkin (vmax+2)) (d : Nat) : Basal.Data vmax where
  guard h m r f := raw (guarded h m r (val M f))
  tag c z u := raw (marked c z (val M u))
  arr n z r f := raw (arrow n z r (val M f))
  paired n z r f := raw (paired n z r (val M f))
  num n b := raw (number (val M n) b)
  iter n f := raw (iter (val M n) (val M f))
  clos n l := raw (clos (val M n) (val M l))
  cons x l := raw (prepend (val M x) (val M l))
  moved l := raw (movePool d (val M l))
  nil := raw (nil (model M))
  dot := raw (dot (model M))
  gate f := raw (gate (val M f))

theorem init (M : Henkin (vmax+2)) (d : Nat) (U : NumTm → NumTm → Prop) :
    S (encode (val M (data M d).dot) (val M ((ops M U).push .launch (data M d).nil))) =
      start (model M) := by
  change S (encode (val M (raw (dot (model M))))
    (val M (raw (put 0 0 (val M (raw (nil (model M)))))))) =
    S (numeral (model M) (Graded.Code.state Graded.start))
  simp only [val_raw,Graded.start,Graded.Code.state,Graded.Code.stack,List.map_cons,List.map_nil,
    Graded.Code.box,Graded.Code.frame,Graded.Code.summary,Graded.Code.instr,num_pair,num_s,num_zero,
    dot,make,nil,put,push,KB.pack,tri_zero,encode,add_zero]

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine
