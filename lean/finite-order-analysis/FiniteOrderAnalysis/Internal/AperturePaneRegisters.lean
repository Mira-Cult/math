import FiniteOrderAnalysis.Internal.AperturePaneMachine
import FiniteOrderAnalysis.Internal.ApertureBasalRegisterLaws
import FiniteOrderAnalysis.Internal.ApertureGlassLocal

/-! Same value representation as the fixed-width machine. Wire heights,
addresses and link words are now all first-order inputs. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.BasalColours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Glazed

def guarded (h m : Q B) (r : Bool) (f : Q B) :=
  makeGuard h m (bit B r) f

def marked (c : Basal.Hue vmax) (z u : Q B) :=
  let a := stamp c z u
  make 3 a a

def arrow (n z : Q B) (r : Bool) (f : Q B) :=
  make 5 (encode n (encode n (encode z (encode (bit B r) f))))

def paired (n z : Q B) (r : Bool) (f : Q B) :=
  make 6 (encode n (encode z (encode (bit B r) f)))

def putAct (M : Henkin (vmax+3)) (op : Glazed.Act) (k : Q (BasalColours.model M)) : Q (BasalColours.model M) :=
  match op with
  | .launch => put 0 0 k
  | .build n l => put 1 (encode (BasalColours.val M n) (BasalColours.val M l)) k
  | .second n l => put 2 (encode (BasalColours.val M n) (BasalColours.val M l)) k
  | .call f => put 3 (BasalColours.val M f) k
  | .opening => put 4 0 k
  | .unseal => put 5 0 k
  | .transport h m r => put 6 (encode (BasalColours.val M h) (encode (BasalColours.val M m) (bit _ r))) k
  | .wire w z r => put 7 (encode (BasalColours.val M w) (encode (BasalColours.val M z) (bit _ r))) k
  | .loop n f => put 8 (encode (BasalColours.val M n) (BasalColours.val M f)) k
  | .observe => put 9 0 k
  | .ask f => put 10 (BasalColours.val M f) k

def ops (M : Henkin (vmax+3)) (U : NumTm → NumTm → Prop) : Glazed.Ops vmax where
  atom c f i u := BasalColours.Machine.read c (BasalColours.val M f) (BasalColours.val M i) (BasalColours.val M u)
  inPool l x := pool (BasalColours.val M l) (BasalColours.val M x)
  run := U
  push op k := raw (putAct M op (BasalColours.val M k))
  endM u := BasalColours.Machine.tag (BasalColours.val M u)=numeral _ 1
  gate u f := BasalColours.Machine.tag (BasalColours.val M u)=numeral _ 2 ∧ args (BasalColours.val M u)=BasalColours.val M f

def data (M : Henkin (vmax+3)) (d : NumTm) : Glazed.Data vmax where
  guard h m r f := raw (guarded (BasalColours.val M h) (BasalColours.val M m) r (BasalColours.val M f))
  tag c z u := raw (marked c (BasalColours.val M z) (BasalColours.val M u))
  arr n z r f := raw (arrow (BasalColours.val M n) (BasalColours.val M z) r (BasalColours.val M f))
  paired n z r f := raw (paired (BasalColours.val M n) (BasalColours.val M z) r (BasalColours.val M f))
  num n b := raw (number (BasalColours.val M n) b)
  iter n f := raw (iter (BasalColours.val M n) (BasalColours.val M f))
  clos n l := raw (clos (BasalColours.val M n) (BasalColours.val M l))
  cons x l := raw (prepend (BasalColours.val M x) (BasalColours.val M l))
  moved l := raw (movePool (BasalColours.val M d) (BasalColours.val M l))
  nil := raw (nil (BasalColours.model M))
  dot := raw (dot (BasalColours.model M))
  gate f := raw (gate (BasalColours.val M f))

theorem init (M : Henkin (vmax+3)) (d : NumTm) (U : NumTm → NumTm → Prop) :
    S (encode (BasalColours.val M (data M d).dot) (BasalColours.val M ((ops M U).push .launch (data M d).nil))) =
      S (numeral (BasalColours.model M) Graded.Code.initial) := by
  change S (encode (BasalColours.val M (raw (dot (BasalColours.model M))))
    (BasalColours.val M (raw (put 0 0 (BasalColours.val M (raw (nil (BasalColours.model M)))))))) =
    S (numeral (BasalColours.model M) (Graded.Code.state Graded.start))
  simp only [BasalColours.val_raw,Graded.start,Graded.Code.state,Graded.Code.stack,List.map_cons,List.map_nil,
    Graded.Code.box,Graded.Code.frame,Graded.Code.summary,Graded.Code.instr,num_pair,num_s,num_zero,
    dot,make,nil,put,push,KB.pack,tri_zero,encode,add_zero]

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
