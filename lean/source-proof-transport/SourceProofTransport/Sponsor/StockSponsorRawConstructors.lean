import SourceProofTransport.Sponsor.StockSponsorTranslate
/-!
**Search terms** · numerical theorem emittance | actual authored formula words |
variable zero | source formula constructor codes | finite sort dispatch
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
open Aperture.Tier.RigidLazyCompiler
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun srcTag tagRun)

def Rep.NumTm_var {a : X → Nat}
    (ha : Rep u a) : Rep u (fun x => NumTm.var (a x)) :=
  ⟨(args1 0 ha.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.NumTm_zero : Rep u (fun _ => NumTm.zero) :=
  ⟨(args0 1).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.NumTm_succ {a : X → NumTm}
    (ha : Rep u a) : Rep u (fun x => NumTm.succ (a x)) :=
  ⟨(args1 2 ha.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.NumTm_add {a : X → NumTm} {b : X → NumTm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => NumTm.add (a x) (b x)) :=
  ⟨(args2 3 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.NumTm_mul {a : X → NumTm} {b : X → NumTm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => NumTm.mul (a x) (b x)) :=
  ⟨(args2 4 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Tm_num {a : X → NumTm}
    (ha : Rep u a) : Rep u (fun x => Tm.num (a x)) :=
  ⟨(args1 0 ha.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Tm_setVar {a : X → SortTy} {b : X → Nat}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Tm.setVar (a x) (b x)) :=
  ⟨(args2 1 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_bot : Rep u (fun _ => Fm.bot) :=
  ⟨(args0 0).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_eq {a : X → SortTy} {b : X → Tm} {c : X → Tm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Fm.eq (a x) (b x) (c x)) :=
  ⟨(args3 1 ha.out hb.out hc.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_mem {a : X → SortTy} {b : X → Tm} {c : X → Tm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Fm.mem (a x) (b x) (c x)) :=
  ⟨(args3 2 ha.out hb.out hc.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_neg {a : X → Fm}
    (ha : Rep u a) : Rep u (fun x => Fm.neg (a x)) :=
  ⟨(args1 3 ha.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_imp {a : X → Fm} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Fm.imp (a x) (b x)) :=
  ⟨(args2 4 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_and {a : X → Fm} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Fm.and (a x) (b x)) :=
  ⟨(args2 5 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_or {a : X → Fm} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Fm.or (a x) (b x)) :=
  ⟨(args2 6 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_all {a : X → SortTy} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Fm.all (a x) (b x)) :=
  ⟨(args2 7 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def Rep.Fm_ex {a : X → SortTy} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Fm.ex (a x) (b x)) :=
  ⟨(args2 8 ha.out hb.out).change (by intro x; rw [← source_node]; rfl)⟩

def below : SortTy → SortTy
  | .nat => .nat
  | .set t => t

def Rep.Static_below {s : X → SortTy} (p : Rep u s) :
    Rep u (fun x => below (s x)) :=
  ⟨(p.out.minus (Static.K 1)).change (by intro x; cases s x <;> rfl)⟩

def Rep.Tm_var0 {s : X → SortTy} (p : Rep u s) :
    Rep u (fun x => Tm.var0 (s x)) :=
  (p.ifSort Rep.sortNat ((Rep.K 0).NumTm_var.Tm_num)
    (p.Static_below.Tm_setVar (Rep.K 0))).change (by intro x; cases s x <;> rfl)

def Rep.Fm_iff {a : X → Fm} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Fm.iff (a x) (b x)) := by
  simp only [Fm.iff]
  assemble_words

#print axioms Rep.Tm_var0
end StockSponsor.Static
