import FiniteOrderAnalysis.Internal.ApertureWideMachine
import FiniteOrderAnalysis.Internal.ApertureHeightRegisterLaws
import FiniteOrderAnalysis.Internal.ApertureTelescopeLocal

/-! Same value representation as the fixed-width machine. Wire heights,
addresses and link words are now all first-order inputs. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.Colours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Telescopic

def guarded (h m : Q B) (r : Bool) (f : Q B) :=
  makeGuard h m (bit B r) f

def marked (c : Height.Hue vmax) (z u : Q B) :=
  let a := stamp c z u
  make 3 a a

def arrow (n z : Q B) (r : Bool) (f : Q B) :=
  make 5 (encode n (encode n (encode z (encode (bit B r) f))))

def paired (n z : Q B) (r : Bool) (f : Q B) :=
  make 6 (encode n (encode z (encode (bit B r) f)))

def putAct (M : Henkin (vmax+4)) (op : Telescopic.Act) (k : Q (Colours.model M)) : Q (Colours.model M) :=
  match op with
  | .launch => put 0 0 k
  | .build n l => put 1 (encode (Colours.val M n) (Colours.val M l)) k
  | .second n l => put 2 (encode (Colours.val M n) (Colours.val M l)) k
  | .call f => put 3 (Colours.val M f) k
  | .opening => put 4 0 k
  | .unseal => put 5 0 k
  | .transport h m r => put 6 (encode (Colours.val M h) (encode (Colours.val M m) (bit _ r))) k
  | .wire w z r => put 7 (encode (Colours.val M w) (encode (Colours.val M z) (bit _ r))) k
  | .loop n f => put 8 (encode (Colours.val M n) (Colours.val M f)) k
  | .observe => put 9 0 k
  | .ask f => put 10 (Colours.val M f) k

def ops (M : Henkin (vmax+4)) (U : NumTm → NumTm → Prop) : Telescopic.Ops vmax where
  atom c f i u := Colours.Machine.read c (Colours.val M f) (Colours.val M i) (Colours.val M u)
  inPool l x := pool (Colours.val M l) (Colours.val M x)
  run := U
  push op k := raw (putAct M op (Colours.val M k))
  endM u := Colours.Machine.tag (Colours.val M u)=numeral _ 1
  gate u f := Colours.Machine.tag (Colours.val M u)=numeral _ 2 ∧ args (Colours.val M u)=Colours.val M f

def data (M : Henkin (vmax+4)) (d : NumTm) : Telescopic.Data vmax where
  guard h m r f := raw (guarded (Colours.val M h) (Colours.val M m) r (Colours.val M f))
  tag c z u := raw (marked c (Colours.val M z) (Colours.val M u))
  arr n z r f := raw (arrow (Colours.val M n) (Colours.val M z) r (Colours.val M f))
  paired n z r f := raw (paired (Colours.val M n) (Colours.val M z) r (Colours.val M f))
  num n b := raw (number (Colours.val M n) b)
  iter n f := raw (iter (Colours.val M n) (Colours.val M f))
  clos n l := raw (clos (Colours.val M n) (Colours.val M l))
  cons x l := raw (prepend (Colours.val M x) (Colours.val M l))
  moved l := raw (movePool (Colours.val M d) (Colours.val M l))
  nil := raw (nil (Colours.model M))
  dot := raw (dot (Colours.model M))
  gate f := raw (gate (Colours.val M f))

theorem init (M : Henkin (vmax+4)) (d : NumTm) (U : NumTm → NumTm → Prop) :
    S (encode (Colours.val M (data M d).dot) (Colours.val M ((ops M U).push .launch (data M d).nil))) =
      S (numeral (Colours.model M) Graded.Code.initial) := by
  change S (encode (Colours.val M (raw (dot (Colours.model M))))
    (Colours.val M (raw (put 0 0 (Colours.val M (raw (nil (Colours.model M)))))))) =
    S (numeral (Colours.model M) (Graded.Code.state Graded.start))
  simp only [Colours.val_raw,Graded.start,Graded.Code.state,Graded.Code.stack,List.map_cons,List.map_nil,
    Graded.Code.box,Graded.Code.frame,Graded.Code.summary,Graded.Code.instr,num_pair,num_s,num_zero,
    dot,make,nil,put,push,KB.pack,tri_zero,encode,add_zero]

end
end Aperture.Names.Mixed.Numerics.Width.Machine
