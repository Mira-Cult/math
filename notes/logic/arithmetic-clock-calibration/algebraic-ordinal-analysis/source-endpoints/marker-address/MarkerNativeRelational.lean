import MarkerNativeMacro
namespace NativeLongAsk
open FinitePlan FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def tyCode (a : Ty) : Nat := treeCode (encTy a)
def kindCode (k : Kind) : Nat := treeCode (encKind k)
def tyTag : Ty→Nat | .var _=>0 | .arr ..=>1 | .all ..=>2 | .lam ..=>3 | .app ..=>4
theorem tyTag_exact (a : Ty) : rawTag (tyCode a)=tyTag a := by
  cases a with
  | var i=>simp only [tyCode,encTy,encNat,treeCode_fork_tag,treeCode_atom_tag,tyTag]; exact unaryForkTag _ 0
  | arr a b=>simp only [tyCode,encTy,treeCode_fork_tag,treeCode_atom_tag,tyTag]; exact binaryForkTag _ _ 1
  | all k b=>simp only [tyCode,encTy,treeCode_fork_tag,treeCode_atom_tag,tyTag]; exact binaryForkTag _ _ 2
  | lam k b=>simp only [tyCode,encTy,treeCode_fork_tag,treeCode_atom_tag,tyTag]; exact binaryForkTag _ _ 3
  | app f a=>simp only [tyCode,encTy,treeCode_fork_tag,treeCode_atom_tag,tyTag]; exact binaryForkTag _ _ 4

end NativeLongAsk

namespace NativeLongAsk
open FinitePlan FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
def rawVar (i : Nat) : Nat := test forkPR (2*i) 0
def rawBin (a b k : Nat) := test forkPR a (test forkPR b (2*k))
@[simp] theorem rawVar_ne_zero (i : Nat) : rawVar i≠0 := by
  have e:=(forkPR_children (2*i) 0).1
  rw [parityPR_correct] at e
  intro h
  unfold rawVar at h
  rw [h] at e
  contradiction
@[simp] theorem rawBin_ne_zero (a b k : Nat) : rawBin a b k≠0 := by
  have e:=(forkPR_children a (test forkPR b (2*k))).1
  rw [parityPR_correct] at e
  intro h
  unfold rawBin at h
  rw [h] at e
  contradiction
@[simp] theorem tyCode_var (i : Nat) : tyCode (.var i)=rawVar i := by
  simp only [tyCode,encTy,encNat,treeCode_fork_tag,treeCode_atom_tag,rawVar,Nat.mul_zero]
@[simp] theorem tyCode_arr (a b : Ty) : tyCode (.arr a b)=rawBin (tyCode a) (tyCode b) 1 := by
  simp only [tyCode,encTy,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem tyCode_all (k : Kind) (b : Ty) : tyCode (.all k b)=rawBin (kindCode k) (tyCode b) 2 := by
  simp only [tyCode,kindCode,encTy,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem tyCode_lam (k : Kind) (b : Ty) : tyCode (.lam k b)=rawBin (kindCode k) (tyCode b) 3 := by
  simp only [tyCode,kindCode,encTy,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem tyCode_app (a b : Ty) : tyCode (.app a b)=rawBin (tyCode a) (tyCode b) 4 := by
  simp only [tyCode,encTy,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem rawVar_index (i : Nat) : leftNat (rawVar i)/2=i := by
  rw [rawVar,leftNat,(forkPR_children (2*i) 0).2.1]; omega
@[simp] theorem rawBin_left (a b k : Nat) : leftNat (rawBin a b k)=a := (forkPR_children _ _).2.1
@[simp] theorem rawBin_right (a b k : Nat) : rightNat (rawBin a b k)=b := by
  unfold rightNat rawBin
  rw [(forkPR_children a _).2.2]
  exact (forkPR_children _ _).2.1

theorem tyCode_pos (a : Ty) : tyCode a>0 := by
  cases a <;> simp only [tyCode,encTy,treeCode] <;> omega

def shiftCut (d δ i : Nat) : Nat := if i<d then i else i+δ
theorem upRen_shiftCut (d δ : Nat) : upRen (shiftCut d δ)=shiftCut (d+1) δ := by
  funext i
  cases i with
  | zero=>simp [upRen,shiftCut]
  | succ i=>simp [upRen,shiftCut]; split <;> omega


end NativeLongAsk

namespace NativeLongAsk
namespace Ty

theorem upRen_comp (r s : Nat → Nat) :
  (fun i => upRen s (upRen r i)) = upRen (fun i => s (r i)) := by
  funext i; cases i <;> rfl

theorem ren_comp (t : Ty) (r s : Nat → Nat) :
    (t.ren r).ren s = t.ren (fun i => s (r i)) := by
  induction t generalizing r s <;> simp [ren, *, upRen_comp]

theorem sub_ren (t : Ty) (r : Nat → Nat) (s : Nat → Ty) :
    (t.ren r).sub s = t.sub (fun i => s (r i)) := by
  induction t generalizing r s with
  | var i => rfl
  | arr a b ih jh => simp [ren,sub,ih,jh]
  | all k b ih =>
    simp only [ren,sub,ih]
    congr
    funext i; cases i <;> rfl
  | lam k b ih =>
    simp only [ren,sub,ih]
    congr
    funext i; cases i <;> rfl
  | app f a ih jh => simp [ren,sub,ih,jh]

theorem ren_sub (t : Ty) (f : Nat → Ty) (r : Nat → Nat) :
    (t.sub f).ren r = t.sub (fun i => (f i).ren r) := by
  induction t generalizing f r with
  | var i => rfl
  | arr a b ih jh => simp [ren,sub,ih,jh]
  | all k b ih =>
    simp only [ren,sub,ih]
    congr
    funext i; cases i with
    | zero => rfl
    | succ i => simp [upSub,ren_comp,upRen]
  | lam k b ih =>
    simp only [ren,sub,ih]
    congr
    funext i; cases i with
    | zero => rfl
    | succ i => simp [upSub,ren_comp,upRen]
  | app f a ih jh => simp [ren,sub,ih,jh]

theorem sub_lift (t : Ty) (f : Nat → Ty) :
    (t.ren (·+1)).sub (upSub f) = (t.sub f).ren (·+1) := by
  rw [sub_ren,ren_sub]
  rfl

theorem sub_comp (t : Ty) (f g : Nat → Ty) :
    (t.sub f).sub g = t.sub (fun i => (f i).sub g) := by
  induction t generalizing f g with
  | var i => rfl
  | arr a b ih jh => simp [sub,ih,jh]
  | all k b ih =>
    simp only [sub,ih]
    congr
    funext i; cases i with
    | zero => rfl
    | succ i => simp [upSub,sub_lift]
  | lam k b ih =>
    simp only [sub,ih]
    congr
    funext i; cases i with
    | zero => rfl
    | succ i => simp [upSub,sub_lift]
  | app f a ih jh => simp [sub,ih,jh]

theorem ren_id (t : Ty) : t.ren id = t := by
  induction t <;> simp [ren, * ,show upRen id = id from by funext i; cases i <;> rfl]
theorem sub_id (t : Ty) : t.sub Ty.var = t := by
  induction t <;> simp [sub, *,show upSub Ty.var = Ty.var from by funext i; cases i <;> rfl]

theorem plug_lift (t a : Ty) : (t.ren (·+1)).plug a = t := by
  rw [plug,sub_ren]
  exact sub_id t

theorem ren_plug (b a : Ty) (r : Nat → Nat) :
    (b.plug a).ren r = (b.ren (upRen r)).plug (a.ren r) := by
  rw [plug,ren_sub,plug,sub_ren]
  congr
  funext i; cases i <;> rfl

theorem sub_plug (b a : Ty) (f : Nat → Ty) :
    (b.plug a).sub f = (b.sub (upSub f)).plug (a.sub f) := by
  rw [plug,sub_comp,plug,sub_comp]
  congr
  funext i; cases i with
  | zero => rfl
  | succ i =>
    change f i = (ren (·+1) (f i)).plug (a.sub f)
    exact (plug_lift _ _).symm

def ClosedAt (d : Nat) : Ty → Prop
  | .var i => i < d
  | .arr a b | .app a b => ClosedAt d a ∧ ClosedAt d b
  | .all _ b | .lam _ b => ClosedAt (d+1) b
theorem renClosed {t : Ty} {d : Nat} {f : Nat → Nat}
    (h : ClosedAt d t) (e : ∀ i, i < d → f i = i) : t.ren f = t := by
  induction t generalizing d f with
  | var i => exact congrArg Ty.var (e i h)
  | arr a b ih jh => simp [ren,ih h.1 e,jh h.2 e]
  | app a b ih jh => simp [ren,ih h.1 e,jh h.2 e]
  | all k b ih =>
    apply congrArg (Ty.all k)
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [upRen,e i (by omega)]
  | lam k b ih =>
    apply congrArg (Ty.lam k)
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [upRen,e i (by omega)]
theorem subClosed {t : Ty} {d : Nat} {f : Nat → Ty}
    (h : ClosedAt d t) (e : ∀ i, i < d → f i = .var i) : t.sub f = t := by
  induction t generalizing d f with
  | var i => exact e i h
  | arr a b ih jh => simp [sub,ih h.1 e,jh h.2 e]
  | app a b ih jh => simp [sub,ih h.1 e,jh h.2 e]
  | all k b ih =>
    apply congrArg (Ty.all k)
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [upSub,e i (by omega),ren]
  | lam k b ih =>
    apply congrArg (Ty.lam k)
    apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ i => simp [upSub,e i (by omega),ren]
theorem cnClosed : ClosedAt 0 CN := by simp [CN,ClosedAt]
theorem unitClosed : ClosedAt 0 Unit := by simp [Unit,ClosedAt]

end Ty
end NativeLongAsk

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code NativeLongAsk
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

/-- Small arithmetic expression grammar for the fixed local
    annotated source worklist checker. No expression evaluates
    substitution or recursively interprets source syntax. -/
inductive LX where
 | num (n : Nat)
 | field (i : Nat)
 | left (p : LX)
 | right (p : LX)
 | rawRight (p : LX)
 | tag (p : LX)
 | half (p : LX)
 | plus (p q : LX)
 | pred (p : LX)
 | fork (p q : LX)
 | shift (d δ i : LX)
 deriving Inhabited

def LX.eval (w : Nat) : LX→Nat
 | .num n=>n
 | .field i=>wordLookup w i
 | .left p=>leftNat (p.eval w)
 | .right p=>rightNat (p.eval w)
 | .rawRight p=>rawR (p.eval w)
 | .tag p=>rawTag (p.eval w)
 | .half p=>p.eval w/2
 | .plus p q=>p.eval w+q.eval w
 | .pred p=>p.eval w-1
 | .fork p q=>test forkPR (p.eval w) (q.eval w)
 | .shift d δ i=>shiftCut (d.eval w) (δ.eval w) (i.eval w)

def LX.compile : LX→PR 1
 | .num n=>numeralPR n
 | .field i=>fieldPR (.proj 0) i
 | .left p=>leftOfPR p.compile
 | .right p=>rightOfPR p.compile
 | .rawRight p=>one rightPR p.compile
 | .tag p=>tagPR p.compile
 | .half p=>one halfPR p.compile
 | .plus p q=>add p.compile q.compile
 | .pred p=>sub p.compile (numeralPR 1)
 | .fork p q=>two forkPR p.compile q.compile
 | .shift d δ i=>ltIf i.compile d.compile i.compile (add i.compile δ.compile)

theorem LX.compile_exact (x : LX) (w : Nat) : unary x.compile w=x.eval w := by
  change x.compile.eval (cons w Fin.elim0)=x.eval w
  induction x with
  | num n=>simp [LX.compile,LX.eval,runNumeral]
  | field i=>rw [LX.compile,LX.eval,fieldPR_correct]; rfl
  | left p ih=>simp [LX.compile,LX.eval,runLeftOf,ih]
  | right p ih=>simp [LX.compile,LX.eval,runRightOf,ih]
  | rawRight p ih=>rw [LX.compile,LX.eval,runOne,ih]; rfl
  | tag p ih=>simp [LX.compile,LX.eval,tagPR_correct,ih]
  | half p ih=>rw [LX.compile,LX.eval,runOne,ih]; exact halfPR_correct _
  | plus p q ih jh=>simp [LX.compile,LX.eval,runAdd,ih,jh]
  | pred p ih=>simp [LX.compile,LX.eval,runSub,runNumeral,ih]
  | fork p q ih jh=>simp [LX.compile,LX.eval,runTwo,ih,jh]
  | shift d δ i dh sh ih=>simp [LX.compile,LX.eval,runLt,runAdd,dh,sh,ih,shiftCut]

inductive LG where
 | eq (a b : LX)
 | ne (a b : LX)
 | lt (a b : LX)
 | ge (a b : LX)
 deriving Inhabited

def LG.eval (w : Nat) : LG→Bool
 | .eq a b=>decide (a.eval w=b.eval w)
 | .ne a b=>decide (a.eval w≠b.eval w)
 | .lt a b=>decide (a.eval w<b.eval w)
 | .ge a b=>decide (b.eval w≤a.eval w)
def LG.compile : LG→PR 1
 | .eq a b=>eqBit a.compile b.compile
 | .ne a b=>eqIf a.compile b.compile .zero (numeralPR 1)
 | .lt a b=>ltIf a.compile b.compile (numeralPR 1) .zero
 | .ge a b=>ltIf a.compile b.compile .zero (numeralPR 1)

theorem LG.compile_exact (g : LG) (w : Nat) : unary g.compile w=bCode (g.eval w) := by
  have he (x : LX) : x.compile.eval (cons w Fin.elim0)=x.eval w := LX.compile_exact x w
  have hz : (PR.zero : PR 1).eval (cons w Fin.elim0)=0 := rfl
  cases g <;> simp [LG.compile,LG.eval,unary,eqBit,runEq,runLt,runNumeral,he,bCode,hz] <;> split <;> simp_all <;> omega

structure LCase where
  guards : List LG
  children : List (List LX)
  deriving Inhabited

def LCase.test (r : LCase) (w : Nat) : Bool := r.guards.all (LG.eval w)
def LCase.out (r : LCase) (w : Nat) : List Nat := r.children.map (fun es=>Aperture.KB.pack (es.map (LX.eval w)))
def localEval (rs : List LCase) (w : Nat) : Option (List Nat) :=
  match rs with
  | []=>none
  | r::rs=>if r.test w then some (r.out w) else localEval rs w

def guardsPR (gs : List LG) : PR 1 := allPR (gs.map LG.compile)
theorem guardsPR_true (gs : List LG) (w : Nat) : unary (guardsPR gs) w=1 ↔ gs.all (LG.eval w)=true := by
  have he (g : LG) : g.compile.eval (cons w Fin.elim0)=bCode (g.eval w) := LG.compile_exact g w
  have hb (b : Bool) : bCode b=1 ↔ b=true := by cases b <;> decide
  simp [guardsPR,unary,allPR_true,he,hb,List.all_eq_true]

def pushRaw (cs : List Nat) (tail : Nat) : Nat := cs.foldr (fun c t=>Aperture.Batch.encode c t+1) tail

def pushPR (cs : List (List LX)) : PR 2 :=
  match cs with
  | []=>.proj 1
  | es::cs=>inc (pair (packPR (es.map (fun e=>one e.compile (.proj 0)))) (pushPR cs))

theorem pushPR_exact (cs : List (List LX)) (w tail : Nat) :
    test (pushPR cs) w tail=pushRaw (cs.map (fun es=>Aperture.KB.pack (es.map (LX.eval w)))) tail := by
  induction cs with
  | nil=>rfl
  | cons es rs ih=>
    have hv (e : LX) : (one e.compile (.proj (0:Fin 2))).eval (cons w (cons tail Fin.elim0))=e.eval w := by
      rw [runOne]; exact LX.compile_exact e w
    have hm : (packPR (es.map (fun e=>one e.compile (.proj 0)))).eval (cons w (cons tail Fin.elim0))=
        Aperture.KB.pack (es.map (LX.eval w)) := by rw [packPR_run,List.map_map]; simp [Function.comp_def,hv]
    rw [pushPR,test,runInc,runPair,hm]
    change Aperture.Batch.encode (Aperture.KB.pack (es.map (LX.eval w))) (test (pushPR rs) w tail)+1=_
    rw [ih]
    rfl

def localPR (rs : List LCase) : PR 2 :=
  match rs with
  | []=>.zero
  | r::rs=>eqIf (one (guardsPR r.guards) (.proj 0)) (numeralPR 1) (inc (pushPR r.children)) (localPR rs)

theorem localPR_exact (rs : List LCase) (w tail : Nat) :
    test (localPR rs) w tail=match localEval rs w with | none=>0 | some cs=>pushRaw cs tail+1 := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rw [localPR,test,runEq,runOne,runNumeral,runInc]
    change (if unary (guardsPR r.guards) w=1 then test (pushPR r.children) w tail+1 else test (localPR rs) w tail)=_
    rw [pushPR_exact,ih]
    by_cases h:r.test w=true
    · have hh:= (guardsPR_true r.guards w).mpr h
      simp [hh,localEval,h,LCase.out]
    · have hh : unary (guardsPR r.guards) w≠1:=fun bad=>h ((guardsPR_true r.guards w).mp bad)
      simp [hh,localEval,h,LCase.out]

#print axioms LX.compile_exact
#print axioms localPR_exact
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

/-- Single-type substitution at a de Bruijn binder depth. This
    eliminates the arbitrary function environment from the
    numeric local receipt checker. -/
def tyCutEnv (s : Ty) (d i : Nat) : Ty :=
  if i<d then .var i else if i=d then s.ren (·+d) else .var (i-1)

theorem tyCutEnv_zero (s : Ty) : tyCutEnv s 0=(fun | 0=>s | n+1=>.var n) := by
  funext i; cases i with
  | zero => simp [tyCutEnv]; exact Ty.ren_id s
  | succ i => simp [tyCutEnv]

theorem tyCutEnv_up (s : Ty) (d : Nat) : Ty.upSub (tyCutEnv s d)=tyCutEnv s (d+1) := by
  funext i
  cases i with
  | zero => simp [Ty.upSub,tyCutEnv]
  | succ i =>
    unfold Ty.upSub tyCutEnv
    by_cases h:i<d
    · have h':i+1<d+1:=by omega
      simp [h,h',Ty.ren]
    · have h':¬i+1<d+1:=by omega
      by_cases e:i=d
      · subst i
        simp [Ty.ren_comp, Nat.add_assoc]
      · have e':i+1≠d+1:=by omega
        have he : i-1+1=i:=by omega
        simp [h,h',e,e',Ty.ren,he]

/-- Independent term and type renaming commute on actual syntax. -/
theorem termRen_comp (t : Term) (r s : Nat→Nat) :
    (t.ren r).ren s=t.ren (fun i=>s (r i)) := by
  induction t generalizing r s <;> simp [Term.ren, *, Ty.upRen_comp]

theorem termTyRen_comp (t : Term) (r s : Nat→Nat) :
    (t.tyRen r).tyRen s=t.tyRen (fun i=>s (r i)) := by
  induction t generalizing r s <;> simp [Term.tyRen, *, Ty.upRen_comp,Ty.ren_comp]

theorem termRen_tyRen (t : Term) (r s : Nat→Nat) :
    (t.ren r).tyRen s=(t.tyRen s).ren r := by
  induction t generalizing r s <;> simp [Term.ren,Term.tyRen, *]

theorem termRen_id (t : Term) : t.ren id=t := by
  induction t <;> simp [Term.ren, *, show upRen id=id by funext i; cases i <;> rfl]

theorem termTyRen_id (t : Term) : t.tyRen id=t := by
  induction t <;> simp [Term.tyRen, *, Ty.ren_id,show upRen id=id by funext i; cases i <;> rfl]

/-- The source term substitution under d enclosing term binders
    and k enclosing higher-kind binders has this exact finite
    description. The two shifts commute, so a relational checker
    may compare them simultaneously without materializing an
    intermediate giant syntax tree. -/
def termCutEnv (s : Term) (d k i : Nat) : Term :=
  if i<d then .var i else if i=d then (s.ren (·+d)).tyRen (·+k) else .var (i-1)

theorem termCutEnv_zero (s : Term) : termCutEnv s 0 0=(fun | 0=>s | n+1=>.var n) := by
  funext i; cases i with
  | zero => simp only [termCutEnv, Nat.lt_irrefl, ite_false, ite_true]; change (s.ren id).tyRen id=s; rw [termRen_id,termTyRen_id]
  | succ i => simp [termCutEnv]

theorem termCutEnv_up (s : Term) (d k : Nat) : Term.upSub (termCutEnv s d k)=termCutEnv s (d+1) k := by
  funext i
  cases i with
  | zero=>simp [Term.upSub,termCutEnv]
  | succ i=>
    unfold Term.upSub termCutEnv
    by_cases h:i<d
    · have h':i+1<d+1:=by omega
      simp [h,h',Term.ren]
    · have h':¬i+1<d+1:=by omega
      by_cases e:i=d
      · subst i
        simp only [Nat.lt_irrefl,ite_false,ite_true]
        rw [← termRen_tyRen,termRen_comp]
        simp [Nat.add_assoc]
      · have e':i+1≠d+1:=by omega
        have he : i-1+1=i:=by omega
        simp [h,h',e,e',Term.ren,he]

theorem termCutEnv_typeUp (s : Term) (d k : Nat) :
    (fun i=>(termCutEnv s d k i).tyRen (·+1))=termCutEnv s d (k+1) := by
  funext i
  unfold termCutEnv
  by_cases h:i<d
  · simp [h,Term.tyRen]
  · by_cases e:i=d
    · simp [h,e,termTyRen_comp,Nat.add_assoc]
    · simp [h,e,Term.tyRen]

#print axioms tyCutEnv_up
#print axioms termCutEnv_up
#print axioms termCutEnv_typeUp
end NativeLongAsk

namespace NativeLongAsk
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

/-- Structural equality checks against the already supplied target
    syntax. No intermediate shifted/substituted AST is generated. -/
def checkTyShift (d δ : Nat) : Ty → Ty → Bool
 | .var i,.var j=>decide (shiftCut d δ i=j)
 | .arr a b,.arr a' b'=>checkTyShift d δ a a' && checkTyShift d δ b b'
 | .all k b,.all k' b'=>decide (k=k') && checkTyShift (d+1) δ b b'
 | .lam k b,.lam k' b'=>decide (k=k') && checkTyShift (d+1) δ b b'
 | .app a b,.app a' b'=>checkTyShift d δ a a' && checkTyShift d δ b b'
 | _,_=>false

theorem checkTyShift_exact (a target : Ty) (d δ : Nat) : checkTyShift d δ a target=true ↔ a.ren (shiftCut d δ)=target := by
  induction a generalizing target d with
  | var i=>cases target <;> simp [checkTyShift,Ty.ren]
  | arr a b ih jh=>cases target <;> simp [checkTyShift,Ty.ren,ih,jh]
  | all k b ih=>cases target <;> simp [checkTyShift,Ty.ren,upRen_shiftCut,ih]
  | lam k b ih=>cases target <;> simp [checkTyShift,Ty.ren,upRen_shiftCut,ih]
  | app a b ih jh=>cases target <;> simp [checkTyShift,Ty.ren,ih,jh]

def checkTySub (s : Ty) (d : Nat) : Ty → Ty → Bool
 | .var i,b=>if i<d then decide (Ty.var i=b) else if i=d then checkTyShift 0 d s b else decide (Ty.var (i-1)=b)
 | .arr a b,.arr a' b'=>checkTySub s d a a' && checkTySub s d b b'
 | .all k b,.all k' b'=>decide (k=k') && checkTySub s (d+1) b b'
 | .lam k b,.lam k' b'=>decide (k=k') && checkTySub s (d+1) b b'
 | .app a b,.app a' b'=>checkTySub s d a a' && checkTySub s d b b'
 | _,_=>false

theorem shiftCut_zero (δ : Nat) : shiftCut 0 δ=(·+δ) := by funext i; simp [shiftCut]

theorem checkTySub_exact (s a target : Ty) (d : Nat) : checkTySub s d a target=true ↔ a.sub (tyCutEnv s d)=target := by
  induction a generalizing target d with
  | var i=>by_cases h:i<d <;> by_cases e:i=d <;> simp [checkTySub,Ty.sub,tyCutEnv,h,e,checkTyShift_exact,shiftCut_zero]
  | arr a b ih jh=>cases target <;> simp [checkTySub,Ty.sub,ih,jh]
  | all k b ih=>cases target <;> simp [checkTySub,Ty.sub,tyCutEnv_up,ih]
  | lam k b ih=>cases target <;> simp [checkTySub,Ty.sub,tyCutEnv_up,ih]
  | app a b ih jh=>cases target <;> simp [checkTySub,Ty.sub,ih,jh]

/-- Simultaneous term/type renaming checks captured replacement
    syntax directly against its literal target subterm. -/
def checkTermShift (d δ e ε : Nat) : Term → Term → Bool
 | .var i,.var j=>decide (shiftCut d δ i=j)
 | .lam a b,.lam a' b'=>checkTyShift e ε a a' && checkTermShift (d+1) δ e ε b b'
 | .app f a,.app f' a'=>checkTermShift d δ e ε f f' && checkTermShift d δ e ε a a'
 | .gen k b,.gen k' b'=>decide (k=k') && checkTermShift d δ (e+1) ε b b'
 | .spec f a,.spec f' a'=>checkTermShift d δ e ε f f' && checkTyShift e ε a a'
 | .ask f,.ask f'=>checkTermShift d δ e ε f f'
 | _,_=>false

theorem checkTermShift_exact (a b : Term) (d δ e ε : Nat) :
    checkTermShift d δ e ε a b=true ↔ (a.ren (shiftCut d δ)).tyRen (shiftCut e ε)=b := by
  induction a generalizing b d e with
  | var i=>cases b <;> simp [checkTermShift,Term.ren,Term.tyRen]
  | lam a t ih=>cases b <;> simp [checkTermShift,Term.ren,Term.tyRen,checkTyShift_exact,upRen_shiftCut,ih]
  | app f a ih jh=>cases b <;> simp [checkTermShift,Term.ren,Term.tyRen,ih,jh]
  | gen k t ih=>cases b <;> simp [checkTermShift,Term.ren,Term.tyRen,upRen_shiftCut,ih]
  | spec f a ih=>cases b <;> simp [checkTermShift,Term.ren,Term.tyRen,checkTyShift_exact,ih]
  | ask f ih=>cases b <;> simp [checkTermShift,Term.ren,Term.tyRen,ih]

def checkTermSub (s : Term) (d k : Nat) : Term → Term → Bool
 | .var i,b=>if i<d then decide (Term.var i=b) else if i=d then checkTermShift 0 d 0 k s b else decide (Term.var (i-1)=b)
 | .lam a b,.lam a' b'=>decide (a=a') && checkTermSub s (d+1) k b b'
 | .app f a,.app f' a'=>checkTermSub s d k f f' && checkTermSub s d k a a'
 | .gen j b,.gen j' b'=>decide (j=j') && checkTermSub s d (k+1) b b'
 | .spec f a,.spec f' a'=>checkTermSub s d k f f' && decide (a=a')
 | .ask f,.ask f'=>checkTermSub s d k f f'
 | _,_=>false

theorem checkTermSub_exact (s a b : Term) (d k : Nat) :
    checkTermSub s d k a b=true ↔ a.sub (termCutEnv s d k)=b := by
  induction a generalizing b d k with
  | var i=>by_cases h:i<d <;> by_cases e:i=d <;> simp [checkTermSub,Term.sub,termCutEnv,h,e,checkTermShift_exact,shiftCut_zero]
  | lam a t ih=>cases b <;> simp [checkTermSub,Term.sub,termCutEnv_up,ih]
  | app f a ih jh=>cases b <;> simp [checkTermSub,Term.sub,ih,jh]
  | gen j t ih=>cases b <;> simp [checkTermSub,Term.sub,termCutEnv_typeUp,ih]
  | spec f a ih=>cases b <;> simp [checkTermSub,Term.sub,ih]
  | ask f ih=>cases b <;> simp [checkTermSub,Term.sub,ih]

def checkTermTySub (s : Ty) (d : Nat) : Term → Term → Bool
 | .var i,.var j=>decide (i=j)
 | .lam a b,.lam a' b'=>checkTySub s d a a' && checkTermTySub s d b b'
 | .app f a,.app f' a'=>checkTermTySub s d f f' && checkTermTySub s d a a'
 | .gen k b,.gen k' b'=>decide (k=k') && checkTermTySub s (d+1) b b'
 | .spec f a,.spec f' a'=>checkTermTySub s d f f' && checkTySub s d a a'
 | .ask f,.ask f'=>checkTermTySub s d f f'
 | _,_=>false

theorem checkTermTySub_exact (s : Ty) (a b : Term) (d : Nat) : checkTermTySub s d a b=true ↔ a.tySub (tyCutEnv s d)=b := by
  induction a generalizing b d with
  | var i=>cases b <;> simp [checkTermTySub,Term.tySub]
  | lam a t ih=>cases b <;> simp [checkTermTySub,Term.tySub,checkTySub_exact,ih]
  | app f a ih jh=>cases b <;> simp [checkTermTySub,Term.tySub,ih,jh]
  | gen k t ih=>cases b <;> simp [checkTermTySub,Term.tySub,tyCutEnv_up,ih]
  | spec f a ih=>cases b <;> simp [checkTermTySub,Term.tySub,checkTySub_exact,ih]
  | ask f ih=>cases b <;> simp [checkTermTySub,Term.tySub,ih]

theorem checkPlug_exact (s a b : Term) : checkTermSub s 0 0 a b=true ↔ a.plug s=b := by
  rw [checkTermSub_exact,termCutEnv_zero,Term.plug]
  rfl
theorem checkTyPlug_exact (s : Ty) (a b : Term) : checkTermTySub s 0 a b=true ↔ a.tyPlug s=b := by
  rw [checkTermTySub_exact,tyCutEnv_zero,Term.tyPlug]
  rfl

#print axioms checkPlug_exact
#print axioms checkTyPlug_exact
end NativeLongAsk

namespace NativeLongAsk
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def checkIter : Nat → Term → Bool
 | 0,.var i=>decide (i=0)
 | n+1,.app (.var i) b=>decide (i=1) && checkIter n b
 | _,_=>false

theorem checkIter_exact (n : Nat) (t : Term) : checkIter n t=true ↔ iterateBody n=t := by
  induction n generalizing t with
  | zero=>cases t <;> simp [checkIter,iterateBody] <;> omega
  | succ n ih=>
    cases t <;> simp [checkIter,iterateBody]
    case app f a=>cases f <;> simp [checkIter,iterateBody,ih] <;> omega

def checkNumeral (n : Nat) (t : Term) : Bool :=
  match t with
  | .gen k (.lam a (.lam b t))=>decide (k=Kind.star) && decide (a=Ty.arr (.var 0) (.var 0)) && decide (b=Ty.var 0) && checkIter n t
  | _=>false

theorem checkNumeral_exact (n : Nat) (t : Term) : checkNumeral n t=true ↔ numeral n=t := by
  cases t <;> simp [checkNumeral,numeral]
  case gen k b=>
    cases b <;> simp [checkNumeral,numeral]
    case lam a b=>
      cases b <;> simp [checkNumeral,numeral]
      case lam b t=>
        simp [checkNumeral,numeral,checkIter_exact]
        constructor
        · intro h; exact ⟨h.1.1.1.symm,h.1.1.2.symm,h.1.2.symm,h.2⟩
        · intro h; exact ⟨⟨⟨h.1.symm,h.2.1.symm⟩,h.2.2.1.symm⟩,h.2.2.2⟩

/-- Exact old StepCode checked against its supplied target rather
    than computed with substitution. Every contextual wrapper
    retains the untouched sibling and same reply label. -/
def checkRelStep : StepCode → Term → Term → Option Nat → Bool
 | .beta,.app (.lam _ b) a,u,o=>isValue a && decide (o=none) && checkTermSub a 0 0 b u
 | .typeBeta,.spec (.gen _ b) a,u,o=>decide (o=none) && checkTermTySub a 0 b u
 | .reply n,.ask f,.app f' b,o=>isValue f && decide (f=f') && decide (o=some n) && checkNumeral n b
 | .appL c,.app f a,.app f' a',o=>decide (a=a') && checkRelStep c f f' o
 | .appR c,.app f a,.app f' a',o=>isValue f && decide (f=f') && checkRelStep c a a' o
 | .spec c,.spec f a,.spec f' a',o=>decide (a=a') && checkRelStep c f f' o
 | .ask c,.ask f,.ask f',o=>checkRelStep c f f' o
 | _,_,_,_=>false

theorem resultBeta (a : Ty) (b x : Term) : stepResult (.app (.lam a b) x) .beta=
    (if isValue x then some (none,b.plug x) else none) := by
  by_cases h:isValue x=true <;> simp [stepResult,verifyStep,h]
theorem resultTypeBeta (k : Kind) (b : Term) (a : Ty) : stepResult (.spec (.gen k b) a) .typeBeta=some (none,b.tyPlug a) := by simp [stepResult,verifyStep]
theorem resultReply (n : Nat) (f : Term) : stepResult (.ask f) (.reply n)=
    (if isValue f then some (some n,.app f (numeral n)) else none) := by
  by_cases h:isValue f=true <;> simp [stepResult,verifyStep,h]
theorem resultAppL (c : StepCode) (f a : Term) : stepResult (.app f a) (.appL c)=
    (stepResult f c).map (fun (o,u)=>(o,.app u a)) := by
  unfold stepResult; simp only [verifyStep]; cases verifyStep f c <;> rfl
theorem resultAppR (c : StepCode) (f a : Term) : stepResult (.app f a) (.appR c)=
    (if isValue f then (stepResult a c).map (fun (o,u)=>(o,.app f u)) else none) := by
  unfold stepResult; by_cases h:isValue f=true <;> simp [verifyStep,h]
  cases verifyStep a c <;> rfl
theorem resultSpec (c : StepCode) (f : Term) (a : Ty) : stepResult (.spec f a) (.spec c)=
    (stepResult f c).map (fun (o,u)=>(o,.spec u a)) := by
  unfold stepResult; simp only [verifyStep]; cases verifyStep f c <;> rfl
theorem resultAsk (c : StepCode) (f : Term) : stepResult (.ask f) (.ask c)=
    (stepResult f c).map (fun (o,u)=>(o,.ask u)) := by
  unfold stepResult; simp only [verifyStep]; cases verifyStep f c <;> rfl

/-- The exact original stepResult and new relational source
    checker coincide, including all source contextual wrappers. -/
theorem checkRelStep_exact (c : StepCode) (t u : Term) (o : Option Nat) :
    checkRelStep c t u o=true ↔ stepResult t c=some (o,u) := by
  induction c generalizing t u o with
  | beta=>
    cases t with
    | app f a=>cases f with
      | lam a' b=>rw [resultBeta]; by_cases h:isValue a=true <;> simp [checkRelStep,h,checkPlug_exact] <;> grind
      | _=>simp [checkRelStep,stepResult,verifyStep]
    | _=>simp [checkRelStep,stepResult,verifyStep]
  | typeBeta=>
    cases t with
    | spec f a=>cases f with
      | gen k b=>rw [resultTypeBeta]; simp [checkRelStep,checkTyPlug_exact] <;> grind
      | _=>simp [checkRelStep,stepResult,verifyStep]
    | _=>simp [checkRelStep,stepResult,verifyStep]
  | reply n=>
    cases t with
    | ask f=>rw [resultReply]; cases u <;> by_cases h:isValue f=true <;> simp [checkRelStep,h,checkNumeral_exact] <;> grind
    | _=>simp [checkRelStep,stepResult,verifyStep]
  | appL c ih=>
    cases t with
    | app f a=>rw [resultAppL]; cases u <;> cases e:stepResult f c <;> simp [checkRelStep,ih,e] <;> grind
    | _=>simp [checkRelStep,stepResult,verifyStep]
  | appR c ih=>
    cases t with
    | app f a=>rw [resultAppR]; cases u <;> by_cases h:isValue f=true <;> cases e:stepResult a c <;> simp [checkRelStep,ih,e,h] <;> grind
    | _=>simp [checkRelStep,stepResult,verifyStep]
  | spec c ih=>
    cases t with
    | spec f a=>rw [resultSpec]; cases u <;> cases e:stepResult f c <;> simp [checkRelStep,ih,e] <;> grind
    | _=>simp [checkRelStep,stepResult,verifyStep]
  | ask c ih=>
    cases t with
    | ask f=>rw [resultAsk]; cases u <;> cases e:stepResult f c <;> simp [checkRelStep,ih,e] <;> grind
    | _=>simp [checkRelStep,stepResult,verifyStep]

theorem sourceReceiptRelExact (r : SourceReceipt) : checkRelStep r.code r.before r.after r.label=r.ok := by
  apply Bool.eq_iff_iff.mpr
  rw [checkRelStep_exact,SourceReceipt.ok,decide_eq_true_eq]

#print axioms sourceReceiptRelExact
end NativeLongAsk

namespace NativeLongAsk
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

inductive RelTask where
 | tyShift (a b : Ty) (d delta : Nat)
 | tySub (s a b : Ty) (d : Nat)
 | tmShift (a b : Term) (d delta e eps : Nat)
 | tmSub (s a b : Term) (d k : Nat)
 | tmTySub (s : Ty) (a b : Term) (d : Nat)
 | iter (n : Nat) (t : Term)
 | church (n : Nat) (t : Term)
 | step (c : StepCode) (t u : Term) (o : Option Nat)
 deriving DecidableEq, Repr

def RelTask.eval : RelTask → Bool
 | .tyShift a b d δ=>checkTyShift d δ a b
 | .tySub s a b d=>checkTySub s d a b
 | .tmShift a b d δ e ε=>checkTermShift d δ e ε a b
 | .tmSub s a b d k=>checkTermSub s d k a b
 | .tmTySub s a b d=>checkTermTySub s d a b
 | .iter n t=>checkIter n t
 | .church n t=>checkNumeral n t
 | .step c t u o=>checkRelStep c t u o

def guards (b : Bool) (xs : List RelTask) : Option (List RelTask) := if b then some xs else none

def RelTask.expand : RelTask → Option (List RelTask)
 | .tyShift (.var i) (.var j) d δ=>guards (decide (shiftCut d δ i=j)) []
 | .tyShift (.arr a b) (.arr a' b') d δ=>some [.tyShift a a' d δ,.tyShift b b' d δ]
 | .tyShift (.all k b) (.all k' b') d δ=>guards (decide (k=k')) [.tyShift b b' (d+1) δ]
 | .tyShift (.lam k b) (.lam k' b') d δ=>guards (decide (k=k')) [.tyShift b b' (d+1) δ]
 | .tyShift (.app a b) (.app a' b') d δ=>some [.tyShift a a' d δ,.tyShift b b' d δ]
 | .tySub s (.var i) b d=>if i<d then guards (decide (Ty.var i=b)) [] else if i=d then some [.tyShift s b 0 d] else guards (decide (Ty.var (i-1)=b)) []
 | .tySub s (.arr a b) (.arr a' b') d=>some [.tySub s a a' d,.tySub s b b' d]
 | .tySub s (.all k b) (.all k' b') d=>guards (decide (k=k')) [.tySub s b b' (d+1)]
 | .tySub s (.lam k b) (.lam k' b') d=>guards (decide (k=k')) [.tySub s b b' (d+1)]
 | .tySub s (.app a b) (.app a' b') d=>some [.tySub s a a' d,.tySub s b b' d]
 | .tmShift (.var i) (.var j) d δ _ _=>guards (decide (shiftCut d δ i=j)) []
 | .tmShift (.lam a b) (.lam a' b') d δ e ε=>some [.tyShift a a' e ε,.tmShift b b' (d+1) δ e ε]
 | .tmShift (.app f a) (.app f' a') d δ e ε=>some [.tmShift f f' d δ e ε,.tmShift a a' d δ e ε]
 | .tmShift (.gen k b) (.gen k' b') d δ e ε=>guards (decide (k=k')) [.tmShift b b' d δ (e+1) ε]
 | .tmShift (.spec f a) (.spec f' a') d δ e ε=>some [.tmShift f f' d δ e ε,.tyShift a a' e ε]
 | .tmShift (.ask f) (.ask f') d δ e ε=>some [.tmShift f f' d δ e ε]
 | .tmSub s (.var i) b d k=>if i<d then guards (decide (Term.var i=b)) [] else if i=d then some [.tmShift s b 0 d 0 k] else guards (decide (Term.var (i-1)=b)) []
 | .tmSub s (.lam a b) (.lam a' b') d k=>guards (decide (a=a')) [.tmSub s b b' (d+1) k]
 | .tmSub s (.app f a) (.app f' a') d k=>some [.tmSub s f f' d k,.tmSub s a a' d k]
 | .tmSub s (.gen j b) (.gen j' b') d k=>guards (decide (j=j')) [.tmSub s b b' d (k+1)]
 | .tmSub s (.spec f a) (.spec f' a') d k=>guards (decide (a=a')) [.tmSub s f f' d k]
 | .tmSub s (.ask f) (.ask f') d k=>some [.tmSub s f f' d k]
 | .tmTySub _s (.var i) (.var j) _=>guards (decide (i=j)) []
 | .tmTySub s (.lam a b) (.lam a' b') d=>some [.tySub s a a' d,.tmTySub s b b' d]
 | .tmTySub s (.app f a) (.app f' a') d=>some [.tmTySub s f f' d,.tmTySub s a a' d]
 | .tmTySub s (.gen k b) (.gen k' b') d=>guards (decide (k=k')) [.tmTySub s b b' (d+1)]
 | .tmTySub s (.spec f a) (.spec f' a') d=>some [.tmTySub s f f' d,.tySub s a a' d]
 | .tmTySub s (.ask f) (.ask f') d=>some [.tmTySub s f f' d]
 | .iter 0 (.var i)=>guards (decide (i=0)) []
 | .iter (n+1) (.app (.var i) b)=>guards (decide (i=1)) [.iter n b]
 | .church n (.gen k (.lam a (.lam b t)))=>guards (decide (k=Kind.star) && decide (a=Ty.arr (.var 0) (.var 0)) && decide (b=Ty.var 0)) [.iter n t]
 | .step .beta (.app (.lam _ b) a) u o=>guards (isValue a && decide (o=none)) [.tmSub a b u 0 0]
 | .step .typeBeta (.spec (.gen _ b) a) u o=>guards (decide (o=none)) [.tmTySub a b u 0]
 | .step (.reply n) (.ask f) (.app f' b) o=>guards (isValue f && decide (f=f') && decide (o=some n)) [.church n b]
 | .step (.appL c) (.app f a) (.app f' a') o=>guards (decide (a=a')) [.step c f f' o]
 | .step (.appR c) (.app f a) (.app f' a') o=>guards (isValue f && decide (f=f')) [.step c a a' o]
 | .step (.spec c) (.spec f a) (.spec f' a') o=>guards (decide (a=a')) [.step c f f' o]
 | .step (.ask c) (.ask f) (.ask f') o=>some [.step c f f' o]
 | _=>none

def workValue : Option (List RelTask)→Bool
 | none=>false
 | some xs=>xs.all RelTask.eval

@[simp] theorem workValue_none : workValue none=false := rfl
@[simp] theorem workValue_some (xs : List RelTask) : workValue (some xs)=xs.all RelTask.eval := rfl

theorem guards_value (b : Bool) (xs : List RelTask) : workValue (guards b xs)=(b && xs.all RelTask.eval) := by cases b <;> rfl

theorem expand_exact (q : RelTask) : workValue q.expand=q.eval := by
  cases q with
  | tyShift a b d δ=>cases a <;> cases b <;> simp [RelTask.expand,RelTask.eval,guards_value,checkTyShift]
  | tySub s a b d=>cases a <;> cases b <;> simp [RelTask.expand,RelTask.eval,guards_value,checkTySub] <;> split <;> simp_all [guards_value,RelTask.eval] <;> split <;> simp_all [guards_value,RelTask.eval]
  | tmShift a b d δ e ε=>cases a <;> cases b <;> simp [RelTask.expand,RelTask.eval,guards_value,checkTermShift]
  | tmSub s a b d k=>cases a <;> cases b <;> simp [RelTask.expand,RelTask.eval,guards_value,checkTermSub,Bool.and_comm] <;> split <;> simp_all [guards_value,RelTask.eval] <;> split <;> simp_all [guards_value,RelTask.eval]
  | tmTySub s a b d=>cases a <;> cases b <;> simp [RelTask.expand,RelTask.eval,guards_value,checkTermTySub]
  | iter n t=>
    cases n with
    | zero=>cases t <;> simp [RelTask.expand,RelTask.eval,guards_value,checkIter]
    | succ n=>cases t with
      | app f a=>cases f <;> simp [RelTask.expand,RelTask.eval,guards_value,checkIter]
      | _=>simp [RelTask.expand,RelTask.eval,guards_value,checkIter]
  | church n t=>
    cases t with
    | gen k b=>cases b with
      | lam a b=>cases b <;> simp [RelTask.expand,RelTask.eval,guards_value,checkNumeral]
      | _=>simp [RelTask.expand,RelTask.eval,guards_value,checkNumeral]
    | _=>simp [RelTask.expand,RelTask.eval,guards_value,checkNumeral]
  | step c t u o=>
    cases c with
    | beta=>cases t with
      | app f a=>cases f <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
      | _=>simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
    | typeBeta=>cases t with
      | spec f a=>cases f <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
      | _=>simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
    | reply n=>cases t <;> cases u <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
    | appL c=>cases t <;> cases u <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
    | appR c=>cases t <;> cases u <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
    | spec c=>cases t <;> cases u <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]
    | ask c=>cases t <;> cases u <;> simp [RelTask.expand,RelTask.eval,guards_value,checkRelStep]

/-- A worklist step is a local finite syntactic expansion; its
    correctness invariant is purely Boolean. A rejected local
    obligation cannot be masked by an unrelated pending task. -/
def workStep : Option (List RelTask)→Option (List RelTask)
 | none=>none
 | some []=>some []
 | some (q::qs)=>q.expand.map (·++qs)

theorem workStep_exact (s : Option (List RelTask)) : workValue (workStep s)=workValue s := by
  cases s with
  | none=>rfl
  | some s=>cases s with
    | nil=>rfl
    | cons q qs=>
      have h:=expand_exact q
      cases e:q.expand <;> simp_all [workStep,workValue,List.all_append]

#print axioms expand_exact
#print axioms workStep_exact
end NativeLongAsk

namespace NativeLongAsk
open FinitePlan FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

@[simp] theorem termCode_var (i : Nat) : termCode (.var i)=rawVar i := by simp [termCode,encTerm,encNat,treeCode_fork_tag,treeCode_atom_tag,rawVar]
@[simp] theorem termCode_lam (a : Ty) (b : Term) : termCode (.lam a b)=rawBin (tyCode a) (termCode b) 1 := by simp [termCode,tyCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem termCode_app (f a : Term) : termCode (.app f a)=rawBin (termCode f) (termCode a) 2 := by simp [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem termCode_gen (k : Kind) (b : Term) : termCode (.gen k b)=rawBin (kindCode k) (termCode b) 3 := by simp [termCode,kindCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem termCode_spec (f : Term) (a : Ty) : termCode (.spec f a)=rawBin (termCode f) (tyCode a) 4 := by simp [termCode,tyCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,rawBin]
@[simp] theorem termCode_ask (f : Term) : termCode (.ask f)=test forkPR (termCode f) 10 := by simp [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem lp_fork (a b : Nat) : leftNat (test forkPR a b)=a := (forkPR_children a b).2.1
@[simp] theorem tag_rawVar (i : Nat) : rawTag (rawVar i)=0 := unaryForkTag _ 0
@[simp] theorem tag_rawBin (a b t : Nat) : rawTag (rawBin a b t)=t := binaryForkTag _ _ _
@[simp] theorem tag_askFork (a : Nat) : rawTag (test forkPR a 10)=5 := unaryForkTag a 5

theorem termCode_inj {a b : Term} (h : termCode a=termCode b) : a=b := by
  have h':=congrArg (fun x=>decTerm (treeDecode x)) h
  simpa only [termCode,tree_roundtrip,rtTerm,Option.some.injEq] using h'
@[simp] theorem termCode_eq_iff {a b : Term} : termCode a=termCode b ↔ a=b := ⟨termCode_inj,congrArg termCode⟩
theorem tyCode_inj {a b : Ty} (h : tyCode a=tyCode b) : a=b := by
  have h':=congrArg (fun x=>decTy (treeDecode x)) h
  simpa only [tyCode,tree_roundtrip,rtTy,Option.some.injEq] using h'
@[simp] theorem tyCode_eq_iff {a b : Ty} : tyCode a=tyCode b ↔ a=b := ⟨tyCode_inj,congrArg tyCode⟩
theorem kindCode_inj {a b : Kind} (h : kindCode a=kindCode b) : a=b := by
  have h':=congrArg (fun x=>decKind (treeDecode x)) h
  simpa only [kindCode,tree_roundtrip,rtKind,Option.some.injEq] using h'
@[simp] theorem kindCode_eq_iff {a b : Kind} : kindCode a=kindCode b ↔ a=b := ⟨kindCode_inj,congrArg kindCode⟩

def stCode (c : StepCode) := treeCode (encStep c)
def lbCode (o : Option Nat) := treeCode (encLabel o)
@[simp] theorem stCode_beta : stCode .beta=0 := rfl
@[simp] theorem stCode_typeBeta : stCode .typeBeta=2 := rfl
@[simp] theorem stCode_reply (i : Nat) : stCode (.reply i)=test forkPR (2*i) 4 := by simp [stCode,encStep,encNat,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem stCode_appL (c : StepCode) : stCode (.appL c)=test forkPR (stCode c) 6 := by simp [stCode,encStep,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem stCode_appR (c : StepCode) : stCode (.appR c)=test forkPR (stCode c) 8 := by simp [stCode,encStep,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem stCode_spec (c : StepCode) : stCode (.spec c)=test forkPR (stCode c) 10 := by simp [stCode,encStep,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem stCode_ask (c : StepCode) : stCode (.ask c)=test forkPR (stCode c) 12 := by simp [stCode,encStep,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem lbCode_none : lbCode none=0 := rfl
@[simp] theorem lbCode_some (i : Nat) : lbCode (some i)=test forkPR (2*i) 2 := by simp [lbCode,encLabel,encNat,treeCode_fork_tag,treeCode_atom_tag]
@[simp] theorem fork_ne_zero (a b : Nat) : test forkPR a b≠0 := by have h:=(forkPR_children a b).1; rw [parityPR_correct] at h; omega
@[simp] theorem fork_ne_two (a b : Nat) : test forkPR a b≠2 := by have h:=(forkPR_children a b).1; rw [parityPR_correct] at h; omega
@[simp] theorem tag_replyFork (a : Nat) : rawTag (test forkPR a 4)=2 := unaryForkTag _ 2
@[simp] theorem tag_appLFork (a : Nat) : rawTag (test forkPR a 6)=3 := unaryForkTag _ 3
@[simp] theorem tag_appRFork (a : Nat) : rawTag (test forkPR a 8)=4 := unaryForkTag _ 4
@[simp] theorem tag_askStepFork (a : Nat) : rawTag (test forkPR a 12)=6 := unaryForkTag _ 6

theorem lbCode_inj {a b : Option Nat} (h : lbCode a=lbCode b) : a=b := by
  have h':=congrArg (fun x=>decLabel (treeDecode x)) h
  simpa only [lbCode,tree_roundtrip,rtLabel,Option.some.injEq] using h'
@[simp] theorem lbCode_eq_iff {a b : Option Nat} : lbCode a=lbCode b ↔ a=b := ⟨lbCode_inj,congrArg lbCode⟩

-- Use these child equations in local rule proofs without
-- expanding whole encoded terms inside equality tests.
@[simp] theorem termVarIdx (i : Nat) : leftNat (termCode (.var i))/2=i := by rw [termCode_var,rawVar_index]
@[simp] theorem termVarLeft (i : Nat) : leftNat (termCode (.var i))=2*i := by simp [termCode_var,rawVar]
@[simp] theorem termLamL (a : Ty) (b : Term) : leftNat (termCode (.lam a b))=tyCode a := by rw [termCode_lam,rawBin_left]
@[simp] theorem termLamR (a : Ty) (b : Term) : rightNat (termCode (.lam a b))=termCode b := by rw [termCode_lam,rawBin_right]
@[simp] theorem termAppL (f a : Term) : leftNat (termCode (.app f a))=termCode f := by rw [termCode_app,rawBin_left]
@[simp] theorem termAppR (f a : Term) : rightNat (termCode (.app f a))=termCode a := by rw [termCode_app,rawBin_right]
@[simp] theorem termGenL (k : Kind) (b : Term) : leftNat (termCode (.gen k b))=kindCode k := by rw [termCode_gen,rawBin_left]
@[simp] theorem termGenR (k : Kind) (b : Term) : rightNat (termCode (.gen k b))=termCode b := by rw [termCode_gen,rawBin_right]
@[simp] theorem termSpecL (f : Term) (a : Ty) : leftNat (termCode (.spec f a))=termCode f := by rw [termCode_spec,rawBin_left]
@[simp] theorem termSpecR (f : Term) (a : Ty) : rightNat (termCode (.spec f a))=tyCode a := by rw [termCode_spec,rawBin_right]
@[simp] theorem termAskL (f : Term) : leftNat (termCode (.ask f))=termCode f := by rw [termCode_ask,lp_fork]
@[simp] theorem tyVarIdx (i : Nat) : leftNat (tyCode (.var i))/2=i := by rw [tyCode_var,rawVar_index]
@[simp] theorem tyArrL (a b : Ty) : leftNat (tyCode (.arr a b))=tyCode a := by rw [tyCode_arr,rawBin_left]
@[simp] theorem tyArrR (a b : Ty) : rightNat (tyCode (.arr a b))=tyCode b := by rw [tyCode_arr,rawBin_right]
@[simp] theorem tyAllL (k : Kind) (b : Ty) : leftNat (tyCode (.all k b))=kindCode k := by rw [tyCode_all,rawBin_left]
@[simp] theorem tyAllR (k : Kind) (b : Ty) : rightNat (tyCode (.all k b))=tyCode b := by rw [tyCode_all,rawBin_right]
@[simp] theorem tyLamL (k : Kind) (b : Ty) : leftNat (tyCode (.lam k b))=kindCode k := by rw [tyCode_lam,rawBin_left]
@[simp] theorem tyLamR (k : Kind) (b : Ty) : rightNat (tyCode (.lam k b))=tyCode b := by rw [tyCode_lam,rawBin_right]
@[simp] theorem tyAppL (a b : Ty) : leftNat (tyCode (.app a b))=tyCode a := by rw [tyCode_app,rawBin_left]
@[simp] theorem tyAppR (a b : Ty) : rightNat (tyCode (.app a b))=tyCode b := by rw [tyCode_app,rawBin_right]
attribute [-simp] termCode_var termCode_lam termCode_app termCode_gen termCode_spec termCode_ask
-- Imported type code constructors are also kept opaque while
-- equality checks use the actual injectivity theorem.
attribute [-simp] tyCode_var tyCode_arr tyCode_all tyCode_lam tyCode_app

#print axioms termCode_inj
#print axioms tyCode_inj
#print axioms lbCode_inj
end NativeLongAsk

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code NativeLongAsk
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

abbrev L := LX
abbrev G := LG
def v (i : Nat) : L := .field i
def n (i : Nat) : L := .num i
def zeroL : L := n 0
def nextL (x : L) : L := .plus x (n 1)
def aL := v 1
def bL := v 2
def sL := v 3
def dL := v 4
def deltaL := v 5
def eL := v 6
def epsL := v 7
def tagEq (x : L) (t : Nat) : G := .eq (.tag x) (n t)
def opEq (t : Nat) : G := .eq (v 0) (n t)
def atVar (x i : L) : List G := [tagEq x 0,.eq (.half (.left x)) i]
def matching (op t : Nat) : List G := [opEq op,tagEq aL t,tagEq bL t]
def mk (tag : Nat) (a b s d δ e ε : L) : List L := [n tag,a,b,s,d,δ,e,ε]
def tySh (a b d δ : L) := mk 0 a b zeroL d δ zeroL zeroL
def tySu (s a b d : L) := mk 1 a b s d zeroL zeroL zeroL
def tmSh (a b d δ e ε : L) := mk 2 a b zeroL d δ e ε
def tmSu (s a b d k : L) := mk 3 a b s d zeroL k zeroL
def tmTySu (s a b d : L) := mk 4 a b s d zeroL zeroL zeroL
def iterT (k t : L) := mk 5 t zeroL k zeroL zeroL zeroL zeroL
def churchT (k t : L) := mk 6 t zeroL k zeroL zeroL zeroL zeroL
def stepT (c a b o : L) := mk 7 a b c o zeroL zeroL zeroL
def RC (gs : List G) (cs : List (List L)) : LCase := ⟨gs,cs⟩

def tyShiftCases : List LCase :=
 [RC ([opEq 0,tagEq aL 0]++atVar bL (.shift dL deltaL (.half (.left aL)))) [],
  RC (matching 0 1) [tySh (.left aL) (.left bL) dL deltaL,tySh (.right aL) (.right bL) dL deltaL],
  RC (matching 0 2++[.eq (.left aL) (.left bL)]) [tySh (.right aL) (.right bL) (nextL dL) deltaL],
  RC (matching 0 3++[.eq (.left aL) (.left bL)]) [tySh (.right aL) (.right bL) (nextL dL) deltaL],
  RC (matching 0 4) [tySh (.left aL) (.left bL) dL deltaL,tySh (.right aL) (.right bL) dL deltaL]]

def tySubCases : List LCase :=
 let i:=.half (.left aL)
 [RC ([opEq 1,tagEq aL 0,.lt i dL]++atVar bL i) [],
  RC [opEq 1,tagEq aL 0,.eq i dL] [tySh sL bL zeroL dL],
  RC ([opEq 1,tagEq aL 0,.lt dL i]++atVar bL (.pred i)) [],
  RC (matching 1 1) [tySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL],
  RC (matching 1 2++[.eq (.left aL) (.left bL)]) [tySu sL (.right aL) (.right bL) (nextL dL)],
  RC (matching 1 3++[.eq (.left aL) (.left bL)]) [tySu sL (.right aL) (.right bL) (nextL dL)],
  RC (matching 1 4) [tySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL]]

def tmShiftCases : List LCase :=
 [RC ([opEq 2,tagEq aL 0]++atVar bL (.shift dL deltaL (.half (.left aL)))) [],
  RC (matching 2 1) [tySh (.left aL) (.left bL) eL epsL,tmSh (.right aL) (.right bL) (nextL dL) deltaL eL epsL],
  RC (matching 2 2) [tmSh (.left aL) (.left bL) dL deltaL eL epsL,tmSh (.right aL) (.right bL) dL deltaL eL epsL],
  RC (matching 2 3++[.eq (.left aL) (.left bL)]) [tmSh (.right aL) (.right bL) dL deltaL (nextL eL) epsL],
  RC (matching 2 4) [tmSh (.left aL) (.left bL) dL deltaL eL epsL,tySh (.right aL) (.right bL) eL epsL],
  RC (matching 2 5) [tmSh (.left aL) (.left bL) dL deltaL eL epsL]]

def tmSubCases : List LCase :=
 let i:=.half (.left aL)
 [RC ([opEq 3,tagEq aL 0,.lt i dL]++atVar bL i) [],
  RC [opEq 3,tagEq aL 0,.eq i dL] [tmSh sL bL zeroL dL zeroL eL],
  RC ([opEq 3,tagEq aL 0,.lt dL i]++atVar bL (.pred i)) [],
  RC (matching 3 1++[.eq (.left aL) (.left bL)]) [tmSu sL (.right aL) (.right bL) (nextL dL) eL],
  RC (matching 3 2) [tmSu sL (.left aL) (.left bL) dL eL,tmSu sL (.right aL) (.right bL) dL eL],
  RC (matching 3 3++[.eq (.left aL) (.left bL)]) [tmSu sL (.right aL) (.right bL) dL (nextL eL)],
  RC (matching 3 4++[.eq (.right aL) (.right bL)]) [tmSu sL (.left aL) (.left bL) dL eL],
  RC (matching 3 5) [tmSu sL (.left aL) (.left bL) dL eL]]

def tmTySubCases : List LCase :=
 [RC (matching 4 0++[.eq (.left aL) (.left bL)]) [],
  RC (matching 4 1) [tySu sL (.left aL) (.left bL) dL,tmTySu sL (.right aL) (.right bL) dL],
  RC (matching 4 2) [tmTySu sL (.left aL) (.left bL) dL,tmTySu sL (.right aL) (.right bL) dL],
  RC (matching 4 3++[.eq (.left aL) (.left bL)]) [tmTySu sL (.right aL) (.right bL) (nextL dL)],
  RC (matching 4 4) [tmTySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL],
  RC (matching 4 5) [tmTySu sL (.left aL) (.left bL) dL]]

def churchCases : List LCase :=
 [RC ([opEq 5,.eq sL zeroL]++atVar aL zeroL) [],
  RC ([opEq 5,.ne sL zeroL,tagEq aL 2]++atVar (.left aL) (n 1)) [iterT (.pred sL) (.right aL)],
  RC [opEq 6,tagEq aL 3,.eq (.left aL) (n (kindCode .star)),tagEq (.right aL) 1,
      .eq (.left (.right aL)) (n (tyCode (.arr (.var 0) (.var 0)))),tagEq (.right (.right aL)) 1,
      .eq (.left (.right (.right aL))) (n (tyCode (.var 0)))] [iterT sL (.right (.right (.right aL)))]]

def stepCases : List LCase :=
 let f:=.left aL; let arg:=.right aL; let f':=.left bL; let arg':=.right bL
 let cd:=.left sL; let rt:=.tag sL
 let wrapper (k : Nat) := [opEq 7,.ne sL zeroL,.ne sL (n 2),.eq rt (n k)]
 let value (t : L) (rest : List G) (cs : List (List L)) := [RC (rest++[tagEq t 1]) cs,RC (rest++[tagEq t 3]) cs]
 (value arg [opEq 7,.eq sL zeroL,tagEq aL 2,tagEq f 1,.eq dL zeroL] [tmSu arg (.right f) bL zeroL zeroL]) ++
 [RC [opEq 7,.eq sL (n 2),tagEq aL 4,tagEq f 3,.eq dL zeroL] [tmTySu arg (.right f) bL zeroL]] ++
 (value f (wrapper 2++[tagEq aL 5,tagEq bL 2,.eq f f',.eq dL (.fork cd (n 2))]) [churchT (.half cd) arg']) ++
 [RC (wrapper 3++[tagEq aL 2,tagEq bL 2,.eq arg arg']) [stepT cd f f' dL]] ++
 (value f (wrapper 4++[tagEq aL 2,tagEq bL 2,.eq f f']) [stepT cd arg arg' dL]) ++
 [RC (wrapper 5++[tagEq aL 4,tagEq bL 4,.eq arg arg']) [stepT cd f f' dL],
  RC (wrapper 6++[tagEq aL 5,tagEq bL 5]) [stepT cd f f' dL]]

def relCases : List LCase := tyShiftCases++tySubCases++tmShiftCases++tmSubCases++tmTySubCases++churchCases++stepCases

/-- Task serialization uses the actual old term/type/step/label
    encodings unchanged. The worklist words are internal to the
    checker, not replacement externally visible receipt digits. -/
def RelTask.fields : NativeLongAsk.RelTask → List Nat
 | .tyShift a b d δ=>[0,tyCode a,tyCode b,0,d,δ,0,0]
 | .tySub s a b d=>[1,tyCode a,tyCode b,tyCode s,d,0,0,0]
 | .tmShift a b d δ e ε=>[2,termCode a,termCode b,0,d,δ,e,ε]
 | .tmSub s a b d k=>[3,termCode a,termCode b,termCode s,d,0,k,0]
 | .tmTySub s a b d=>[4,termCode a,termCode b,tyCode s,d,0,0,0]
 | .iter k t=>[5,termCode t,0,k,0,0,0,0]
 | .church k t=>[6,termCode t,0,k,0,0,0,0]
 | .step c a b o=>[7,termCode a,termCode b,stCode c,lbCode o,0,0,0]
def relTaskCode (q : NativeLongAsk.RelTask) : Nat := Aperture.KB.pack (RelTask.fields q)

def relGroup (g : Nat) : List LCase :=
  match g with
  | 0=>tyShiftCases | 1=>tySubCases | 2=>tmShiftCases | 3=>tmSubCases
  | 4=>tmTySubCases | 5=>churchCases | 6=>churchCases | 7=>stepCases | _=>[]
def relLocalEval (w : Nat) : Option (List Nat) := localEval (relGroup (wordLookup w 0)) w

def relDispatch : List Nat → PR 2
 | []=>.zero
 | g::gs=>eqIf (fieldPR (.proj 0) 0) (numeralPR g) (localPR (relGroup g)) (relDispatch gs)
def relLocalPR : PR 2 := relDispatch [0,1,2,3,4,5,6,7]

theorem relDispatch_exact (gs : List Nat) (w tail : Nat) : test (relDispatch gs) w tail=
    if wordLookup w 0 ∈ gs then
      match relLocalEval w with | none=>0 | some cs=>pushRaw cs tail+1
    else 0 := by
  induction gs with
  | nil=>simp [relDispatch,test,PR.eval]
  | cons g gs ih=>
    rw [relDispatch,test,runEq,fieldPR_correct,runNumeral]
    change (if wordLookup w 0=g then test (localPR (relGroup g)) w tail else test (relDispatch gs) w tail)=_
    rw [ih]
    by_cases h:wordLookup w 0=g
    · simp [h,localPR_exact,relLocalEval] <;> rfl
    · simp [h]

theorem relLocalPR_exact (w tail : Nat) (h : wordLookup w 0<8) : test relLocalPR w tail=
    match relLocalEval w with | none=>0 | some cs=>pushRaw cs tail+1 := by
  rw [relLocalPR,relDispatch_exact]
  have hm:wordLookup w 0∈[0,1,2,3,4,5,6,7]:=by simp; omega
  simp [hm]

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def tyNodes : Ty→Nat
 | .var _=>1
 | .arr a b | .app a b=>1+tyNodes a+tyNodes b
 | .all _ b | .lam _ b=>1+tyNodes b

def tmNodes : Term→Nat
 | .var _=>1
 | .lam a b=>1+tyNodes a+tmNodes b
 | .app f a=>1+tmNodes f+tmNodes a
 | .gen _ b | .ask b=>1+tmNodes b
 | .spec f a=>1+tmNodes f+tyNodes a

def stepMass : StepCode→Nat
 | .beta | .typeBeta=>1
 | .reply n=>n+1
 | .appL c | .appR c | .spec c | .ask c=>stepMass c+1

def RelTask.weight : RelTask→Nat
 | .tyShift a ..=>tyNodes a
 | .tySub s a ..=>(tyNodes s+2)*tyNodes a
 | .tmShift a ..=>tmNodes a
 | .tmSub s a ..=>(tmNodes s+2)*tmNodes a
 | .tmTySub s a ..=>(tyNodes s+2)*tmNodes a
 | .iter n _=>n+1
 | .church n _=>n+2
 | .step c t ..=>stepMass c*((tmNodes t+3)*(tmNodes t+3))
def pendingWeight (xs : List RelTask) : Nat := (xs.map RelTask.weight).sum

theorem tyNodes_pos (a : Ty) : 0<tyNodes a := by cases a <;> simp [tyNodes] <;> omega
theorem tmNodes_pos (t : Term) : 0<tmNodes t := by cases t <;> simp [tmNodes] <;> omega
theorem stepMass_pos (c : StepCode) : 0<stepMass c := by cases c <;> simp [stepMass] <;> omega

theorem weight_pos (q : RelTask) : 0<q.weight := by
  cases q <;> simp [RelTask.weight,tyNodes_pos,tmNodes_pos,stepMass_pos,Nat.mul_pos] <;> omega

theorem guards_some {b : Bool} {xs ys : List RelTask} (h : guards b xs=some ys) : ys=xs := by
  cases b <;> simp [guards] at h <;> simp [h]

theorem squareBound {a b m : Nat} (ha:a≤m) (hb:b≤m) : (a+2)*b < (m+3)*(m+3) := by
  calc
    (a+2)*b ≤ (m+2)*m := Nat.mul_le_mul (Nat.add_le_add_right ha 2) hb
    _ ≤ (m+2)*(m+3) := Nat.mul_le_mul_left _ (by omega)
    _ < (m+3)*(m+3) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem stepChildBound {c c' : StepCode} {t t' : Term} (hc:stepMass c'<stepMass c)
    (ht:tmNodes t'≤tmNodes t) :
    stepMass c'*((tmNodes t'+3)*(tmNodes t'+3)) < stepMass c*((tmNodes t+3)*(tmNodes t+3)) := by
  have hh : tmNodes t'+3≤tmNodes t+3:=by omega
  calc
    _ ≤ stepMass c'*((tmNodes t+3)*(tmNodes t+3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)
    _ < _ := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos (by omega) (by omega))

theorem replyBound (n : Nat) (f : Term) : n+2<(n+1)*((tmNodes (.ask f)+3)*(tmNodes (.ask f)+3)) := by
  have h : 2≤tmNodes (.ask f)+3:=by omega
  calc
    n+2 < (n+1)*4 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul h h)

/-- Every local expansion strictly reduces pending structural
    work, counting all copied substitution argument traversals. -/
theorem expand_weight (q : RelTask) (ys : List RelTask) (h : q.expand=some ys) : pendingWeight ys<q.weight := by
  cases q with
  | tyShift a b d δ=>
    cases a <;> cases b <;> simp [RelTask.expand] at h
    all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tyNodes] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tyNodes] <;> omega
  | tySub s a b d=>
    cases a with
    | var i=>
      by_cases l:i<d <;> by_cases e:i=d <;> simp [RelTask.expand,l,e] at h
      all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tyNodes] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tyNodes] <;> omega
    | _=>
      cases b <;> simp [RelTask.expand] at h
      all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tyNodes,Nat.mul_add] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tyNodes,Nat.mul_add] <;> omega
  | tmShift a b d δ e ε=>
    cases a <;> cases b <;> simp [RelTask.expand] at h
    all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tmNodes,tyNodes] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tmNodes,tyNodes] <;> omega
  | tmSub s a b d k=>
    cases a with
    | var i=>
      by_cases l:i<d <;> by_cases e:i=d <;> simp [RelTask.expand,l,e] at h
      all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tmNodes] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tmNodes] <;> omega
    | _=>
      cases b <;> simp [RelTask.expand] at h
      all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tmNodes,Nat.mul_add] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tmNodes,Nat.mul_add] <;> omega
  | tmTySub s a b d=>
    cases a <;> cases b <;> simp [RelTask.expand] at h
    all_goals first | subst ys; simp [pendingWeight,RelTask.weight,tmNodes,Nat.mul_add] <;> omega | rw [guards_some h]; simp [pendingWeight,RelTask.weight,tmNodes,Nat.mul_add] <;> omega
  | iter n t=>
    cases n with
    | zero=>
      cases t <;> simp [RelTask.expand] at h
      rw [guards_some h]; simp [pendingWeight,RelTask.weight]
    | succ n=>
      cases t with
      | app f a=>
        cases f <;> simp [RelTask.expand] at h
        rw [guards_some h]; simp [pendingWeight,RelTask.weight] <;> omega
      | _=>simp [RelTask.expand] at h
  | church n t=>
    cases t with
    | gen k b=>
      cases b with
      | lam a b=>
        cases b <;> simp [RelTask.expand] at h
        rw [guards_some h]; simp [pendingWeight,RelTask.weight] <;> omega
      | _=>simp [RelTask.expand] at h
    | _=>simp [RelTask.expand] at h
  | step c t u o=>
    cases c with
    | beta=>
      cases t with
      | app f a=>
        cases f <;> simp [RelTask.expand] at h
        rw [guards_some h]; simp [pendingWeight,RelTask.weight,stepMass]
        apply squareBound <;> simp [tmNodes] <;> omega
      | _=>simp [RelTask.expand] at h
    | typeBeta=>
      cases t with
      | spec f a=>
        cases f <;> simp [RelTask.expand] at h
        rw [guards_some h]; simp [pendingWeight,RelTask.weight,stepMass]
        apply squareBound <;> simp [tmNodes] <;> omega
      | _=>simp [RelTask.expand] at h
    | reply n=>
      cases t with
      | ask f=>
        cases u <;> simp [RelTask.expand] at h
        rw [guards_some h]; simpa [pendingWeight,RelTask.weight,stepMass] using replyBound n f
      | _=>simp [RelTask.expand] at h
    | appL c=>
      cases t <;> cases u <;> simp [RelTask.expand] at h
      rw [guards_some h]; simp [pendingWeight,RelTask.weight]
      apply stepChildBound <;> simp [stepMass,tmNodes] <;> omega
    | appR c=>
      cases t <;> cases u <;> simp [RelTask.expand] at h
      rw [guards_some h]; simp [pendingWeight,RelTask.weight]
      apply stepChildBound <;> simp [stepMass,tmNodes] <;> omega
    | spec c=>
      cases t <;> cases u <;> simp [RelTask.expand] at h
      rw [guards_some h]; simp [pendingWeight,RelTask.weight]
      apply stepChildBound <;> simp [stepMass,tmNodes] <;> omega
    | ask c=>
      cases t <;> cases u <;> simp [RelTask.expand] at h
      subst ys; simp [pendingWeight,RelTask.weight]
      apply stepChildBound <;> simp [stepMass,tmNodes] <;> omega

#print axioms expand_weight
end NativeLongAsk

namespace NativeLongAsk
open FinitePlan FinitePlan.Numeric NativeLazyReceipt.Semantic
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem pending_append (xs ys : List RelTask) : pendingWeight (xs++ys)=pendingWeight xs+pendingWeight ys := by simp [pendingWeight,List.sum_append]
theorem pending_cons (x : RelTask) (xs : List RelTask) : pendingWeight (x::xs)=x.weight+pendingWeight xs := rfl

def runWork : Nat→Option (List RelTask)→Option (List RelTask)
 | 0,s=>s
 | n+1,s=>runWork n (workStep s)

theorem runWork_exact (n : Nat) (s : Option (List RelTask)) : workValue (runWork n s)=workValue s := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>rw [runWork,ih,workStep_exact]

theorem runWork_none (n : Nat) : runWork n none=none := by induction n <;> simp [runWork,workStep, *]
theorem runWork_empty (n : Nat) : runWork n (some [])=some [] := by induction n <;> simp [runWork,workStep, *]

theorem runWork_finish (n : Nat) (s : List RelTask) (h:pendingWeight s≤n) :
    runWork n (some s)=none ∨ runWork n (some s)=some [] := by
  induction n generalizing s with
  | zero=>
    cases s with
    | nil=>right; rfl
    | cons q qs=>have hp:=weight_pos q; rw [pending_cons] at h; omega
  | succ n ih=>
    cases s with
    | nil=>right; exact runWork_empty _
    | cons q qs=>
      rw [runWork,workStep]
      cases e:q.expand with
      | none=>left; simp [runWork_none]
      | some ys=>
        have hw:=expand_weight q ys e
        have hb:pendingWeight (ys++qs)≤n:=by rw [pending_append]; rw [pending_cons] at h; omega
        exact ih _ hb

theorem runWork_accept (n : Nat) (s : List RelTask) (h:pendingWeight s≤n) :
    (runWork n (some s)=some []) ↔ workValue (some s)=true := by
  have he:=runWork_exact n (some s)
  rcases runWork_finish n s h with bad|good
  · rw [bad] at he; simp [bad,← he]
  · rw [good] at he; simp [good,← he]

/-- Additive syntax-tree mass, including numeric atoms, bounds
    both actual syntax-node counts and reply payloads. -/
def treeMass : Tree→Nat
 | .atom n=>n+1
 | .fork a b=>1+treeMass a+treeMass b

theorem triangle_ge (n : Nat) : n≤triangle n := by induction n with
 | zero=>exact Nat.le_refl _
 | succ n ih=>simp [triangle] <;> omega

theorem treeMass_bound (t : Tree) : treeMass t≤2*treeCode t+1 := by
  induction t with
  | atom n=>simp [treeMass,treeCode]; omega
  | fork a b ih jh=>
    have h:=triangle_ge (treeCode a+treeCode b)
    simp [treeMass,treeCode]; omega

theorem typeNodes_mass (a : Ty) : tyNodes a≤treeMass (encTy a) := by
  induction a <;> simp [tyNodes,encTy,treeMass] <;> omega

theorem termNodes_mass (t : Term) : tmNodes t≤treeMass (encTerm t) := by
  induction t with
  | var i=>simp [tmNodes,encTerm,encNat,treeMass]
  | lam a b ih=>have ha:=typeNodes_mass a; simp [tmNodes,encTerm,treeMass]; omega
  | app f a ih jh=>simp [tmNodes,encTerm,treeMass]; omega
  | gen k b ih=>simp [tmNodes,encTerm,treeMass]; omega
  | spec f a ih=>have ha:=typeNodes_mass a; simp [tmNodes,encTerm,treeMass]; omega
  | ask f ih=>simp [tmNodes,encTerm,treeMass]; omega

theorem stepMass_code (c : StepCode) : stepMass c≤treeMass (encStep c) := by
  induction c <;> simp [stepMass,encStep,encNat,treeMass] <;> omega

/-- The exact unchanged original SourceReceipt code provides a
    fixed polynomial natural step-count bound for the internal
    deterministic relational worklist. -/
def relBudget (N : Nat) := (2*N+4)*(2*N+4)*(2*N+4)

theorem rootBudget (r : SourceReceipt) :
    pendingWeight [.step r.code r.before r.after r.label]≤relBudget (sourceCode r) := by
  have ht:=termNodes_mass r.before
  have hc:=stepMass_code r.code
  have hm:=treeMass_bound (encSource r)
  have ht' : tmNodes r.before≤2*sourceCode r+1 := by
    cases r; simp only [encSource,treeMass,sourceCode] at *; omega
  have hc' : stepMass r.code≤2*sourceCode r+1 := by
    cases r; simp only [encSource,treeMass,sourceCode] at *; omega
  simp only [pendingWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,RelTask.weight,relBudget]
  have h1 : stepMass r.code≤2*sourceCode r+4:=by omega
  have h2 : tmNodes r.before+3≤2*sourceCode r+4:=by omega
  calc
    _ ≤ (2*sourceCode r+4)*((2*sourceCode r+4)*(2*sourceCode r+4)) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
    _ = _ := by ac_rfl

theorem relationalBudgetExact (r : SourceReceipt) :
    (runWork (relBudget (sourceCode r)) (some [.step r.code r.before r.after r.label])=some []) ↔ r.ok=true := by
  rw [runWork_accept _ _ (rootBudget r)]
  simpa [workValue,RelTask.eval] using Iff.of_eq (congrArg (·=true) (sourceReceiptRelExact r))

#print axioms runWork_accept
#print axioms rootBudget
#print axioms relationalBudgetExact
end NativeLongAsk

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code NativeLongAsk
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

/-- Exact old receipt checker uses an internal stack word, 0 for
    fail and 1 for empty. These are not external KB digits. -/
def stackCode : Option (List RelTask)→Nat
 | none=>0
 | some qs=>1+Aperture.KB.pack (qs.map relTaskCode)

def relWorkStepPR : PR 1 :=
  let st : PR 1:=.proj 0
  let word:=sub st (numeralPR 1)
  eqIf st .zero .zero (eqIf st (numeralPR 1) (numeralPR 1)
    (two relLocalPR (hd word) (one tails word)))

theorem hdPack (x : Nat) (xs : List Nat) : unary (hd (.proj 0)) (Aperture.KB.pack (x::xs))=x := by
  rw [unary,runHd]
  simp [PR.eval,cons,Aperture.KB.pack,Aperture.Batch.decoded]

theorem pushRaw_pack (cs tail : List Nat) : pushRaw cs (Aperture.KB.pack tail)=Aperture.KB.pack (cs++tail) := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [pushRaw,Aperture.KB.pack] at *; rw [← ih]

theorem task_tag_bound (q : RelTask) : wordLookup (relTaskCode q) 0<8 := by
  cases q <;> simp [relTaskCode,RelTask.fields,wordLookup,Aperture.KB.unpack_pack]

theorem relWorkStepPR_run (state : Nat) : unary relWorkStepPR state=
    if state=0 then 0 else if state=1 then 1 else
      test relLocalPR (Aperture.Batch.decode (state-2)).1 (Aperture.Batch.decode (state-2)).2 := by
  unfold unary relWorkStepPR
  simp only [runEq,runNumeral,runTwo,runSub,runHd,runOne,tails,runTl]
  have h0 : (PR.proj (0:Fin 1)).eval (cons state Fin.elim0)=state:=rfl
  simp only [h0]
  have hz : (PR.zero : PR 1).eval (cons state Fin.elim0)=0:=rfl
  simp only [hz]
  unfold unary
  simp only [runTl]
  change (if state=0 then 0 else if state=1 then 1 else
    test relLocalPR (Aperture.Batch.decode (state-1-1)).1 (Aperture.Batch.decode (state-1-1)).2)=_
  rw [show state-1-1=state-2 by omega]

/-- The only remaining local hypothesis is the exact arithmetic
    rule correspondence for genuine encoded relational tasks.
    It is not an equality postulated about arbitrary source
    semantic closures. The result relates the real literal PR
    worklist transition to the actual typed worklist step. -/
theorem relWorkStepPR_exact (agree : ∀q : RelTask,
    relLocalEval (relTaskCode q)=q.expand.map (List.map relTaskCode))
    (s : Option (List RelTask)) : unary relWorkStepPR (stackCode s)=stackCode (workStep s) := by
  cases s with
  | none=>simp [relWorkStepPR_run,stackCode,workStep]
  | some s=>cases s with
    | nil=>simp [relWorkStepPR_run,stackCode,workStep,Aperture.KB.pack]
    | cons q qs=>
      let word:=Aperture.KB.pack ((q::qs).map relTaskCode)
      have hp:word≠0:=by simp [word,Aperture.KB.pack]
      change unary relWorkStepPR (1+word)=stackCode (workStep (some (q::qs)))
      rw [relWorkStepPR_run,ite_eq_right (by omega),ite_eq_right (by omega)]
      have hd : Aperture.Batch.decode (1+word-2)=(relTaskCode q,Aperture.KB.pack (qs.map relTaskCode)):=by
        have hw : 1+word-2=Aperture.Batch.encode (relTaskCode q) (Aperture.KB.pack (qs.map relTaskCode)) := by
          simp only [word,List.map_cons,Aperture.KB.pack]; omega
        rw [hw,Aperture.Batch.decoded]
      rw [hd,relLocalPR_exact _ _ (task_tag_bound q),agree q]
      cases e:q.expand with
      | none=>simp [workStep,e,stackCode]
      | some cs=>simp [workStep,e,stackCode,pushRaw_pack,List.map_append,Nat.add_comm]

/-- Relational bounded iterator retains the exact old source
    receipt's Boolean semantics. Local rule correspondence is
    supplied by actual syntax-code lemmas, not an evaluator
    oracle. -/
theorem runWork_comm (n : Nat) (s : Option (List RelTask)) :
    runWork n (workStep s)=workStep (runWork n s) := by induction n generalizing s <;> simp [runWork, *]

theorem relIterPR_exact (agree : ∀q : RelTask,
    relLocalEval (relTaskCode q)=q.expand.map (List.map relTaskCode))
    (n : Nat) (s : Option (List RelTask)) : test (iterate relWorkStepPR) n (stackCode s)=stackCode (runWork n s) := by
  rw [runIterate]
  induction n with
  | zero=>rfl
  | succ n ih=>rw [loop,ih,relWorkStepPR_exact agree,runWork,runWork_comm]

def initRelPR : PR 1 :=
  let v : PR 1:=.proj 0
  let p:=one rightPR v
  let p2:=one rightPR p
  let p3:=one rightPR p2
  let task:=packPR [numeralPR 7,one leftPR v,one leftPR p,one leftPR p3,one leftPR p2,.zero,.zero,.zero]
  inc (packPR [task])

theorem sourceReceiptFields (r : SourceReceipt) :
    rawL (sourceCode r)=termCode r.before ∧
    rawL (rawR (sourceCode r))=termCode r.after ∧
    rawL (rawR (rawR (sourceCode r)))=lbCode r.label ∧
    rawL (rawR (rawR (rawR (sourceCode r))))=stCode r.code := by
  cases r; simp [sourceCode,encSource,treeCode_fork_tag,rawL_fork,rawR_fork,termCode,lbCode,stCode]

theorem initRelPR_exact (r : SourceReceipt) : unary initRelPR (sourceCode r)=stackCode (some [.step r.code r.before r.after r.label]) := by
  unfold unary initRelPR
  rw [runInc,packPR_run]
  simp only [List.map_cons,List.map_nil,packPR_run,runNumeral,runOne]
  have h0 : (PR.proj (0:Fin 1)).eval (cons (sourceCode r) Fin.elim0)=sourceCode r:=rfl
  have hz : (PR.zero : PR 1).eval (cons (sourceCode r) Fin.elim0)=0:=rfl
  simp only [h0,hz]
  change Aperture.KB.pack [Aperture.KB.pack [7,rawL (sourceCode r),rawL (rawR (sourceCode r)),rawL (rawR (rawR (rawR (sourceCode r)))),rawL (rawR (rawR (sourceCode r))),0,0,0]]+1=_
  obtain ⟨h1,h2,h3,h4⟩:=sourceReceiptFields r
  rw [h1,h2,h3,h4]
  simp [stackCode,relTaskCode,RelTask.fields,Nat.add_comm]

def relMulPR : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
theorem relMulCorrect (x y : Nat) : test relMulPR x y=x*y := by
  induction x with
  | zero=>simp [test,relMulPR,PR.eval,cons]; rfl
  | succ x ih=>
    change (add (.proj (0:Fin 3)) (.proj 2)).eval (cons (test relMulPR x y) (cons x (cons y Fin.elim0)))=_
    rw [runAdd]
    change test relMulPR x y+y=_
    rw [ih,Nat.succ_mul]

def budgetRelPR : PR 1 :=
  let m:=add (add (.proj 0) (.proj 0)) (numeralPR 4)
  two relMulPR (two relMulPR m m) m

theorem budgetRelPR_exact (N : Nat) : unary budgetRelPR N=relBudget N := by
  rw [unary,budgetRelPR,runTwo,runTwo,relMulCorrect,relMulCorrect,runAdd,runAdd,runNumeral]
  change (N+N+4)*(N+N+4)*(N+N+4)=relBudget N
  rw [relBudget,show N+N+4=2*N+4 by omega]

def sourceRelPR : PR 1 := eqBit (two (iterate relWorkStepPR) budgetRelPR initRelPR) (numeralPR 1)

theorem stackCode_empty (s : Option (List RelTask)) : stackCode s=1 ↔ s=some [] := by
  cases s with
  | none=>simp [stackCode]
  | some s=>cases s <;> simp [stackCode,Aperture.KB.pack]

/-- Exact original SourceExact endpoint: same receipt natural
    code and same old Boolean result on every genuine source
    receipt, without changing the old numerical history order. -/
theorem sourceRelPR_exact (agree : ∀q : RelTask,
    relLocalEval (relTaskCode q)=q.expand.map (List.map relTaskCode)) : SourceExact sourceRelPR := by
  intro r
  rw [sourceRelPR,unary,eqBit,runEq,runTwo,runNumeral]
  change (if test (iterate relWorkStepPR) (unary budgetRelPR (sourceCode r)) (unary initRelPR (sourceCode r))=1 then 1 else 0)=bCode r.ok
  rw [budgetRelPR_exact,initRelPR_exact,relIterPR_exact agree]
  by_cases h:r.ok=true
  · have run:runWork (relBudget (sourceCode r)) (some [.step r.code r.before r.after r.label])=some []:=(relationalBudgetExact r).mpr h
    simp [h,run,stackCode,Aperture.KB.pack,bCode]
  · have run:runWork (relBudget (sourceCode r)) (some [.step r.code r.before r.after r.label])≠some []:=fun e=>h ((relationalBudgetExact r).mp e)
    have hn:stackCode (runWork (relBudget (sourceCode r)) (some [.step r.code r.before r.after r.label]))≠1:=fun e=>run ((stackCode_empty _).mp e)
    simp [hn,h,bCode]

#print axioms sourceRelPR_exact
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

def expandCodes (q : NativeLongAsk.RelTask) : Option (List Nat) := q.expand.map (List.map relTaskCode)

theorem ifEqFlip {A : Type} (i j : Nat) (x y : A) :
    (if i=j then x else y)=(if j=i then x else y) := by
  by_cases h:i=j
  · simp [h]
  · have hn:j≠i:=Ne.symm h; simp [h,hn]

macro "simpTy" : tactic => `(tactic| simp [relLocalEval,relGroup,relTaskCode,RelTask.fields,wordLookup,Aperture.KB.unpack_pack,
      tyShiftCases,tySubCases,RC,matching,atVar,opEq,tagEq,aL,bL,sL,dL,deltaL,eL,epsL,tySh,tySu,mk,v,n,zeroL,nextL,localEval,
      LCase.test,LCase.out,LG.eval,LX.eval,tyTag_exact,tyTag,expandCodes,NativeLongAsk.RelTask.expand,guards])

/-- Numeric local type tasks agree with their actual typed source
    expansion. The primitive receipt codes are unchanged. -/
theorem tyShift_agree (a b : Ty) (d δ : Nat) :
    relLocalEval (relTaskCode (.tyShift a b d δ))=expandCodes (.tyShift a b d δ) := by
  cases a <;> cases b <;> simpTy
  exact ifEqFlip _ _ _ _

theorem tySub_agree (s a b : Ty) (d : Nat) :
    relLocalEval (relTaskCode (.tySub s a b d))=expandCodes (.tySub s a b d) := by
  cases a with
  | var i=>
    rcases Nat.lt_trichotomy i d with h|h|h
    · have ne:i≠d:=by omega
      have notlt:¬d<i:=by omega
      cases b <;> simpTy <;> simp [h,ne,notlt,relTaskCode,RelTask.fields]
      exact ifEqFlip _ _ _ _
    · subst i
      cases b <;> simpTy
    · have ne:i≠d:=by omega
      have notlt:¬i<d:=by omega
      cases b <;> simpTy <;> simp [h,ne,notlt,relTaskCode,RelTask.fields]
      exact ifEqFlip _ _ _ _
  | _=>cases b <;> simpTy

#print axioms tyShift_agree
#print axioms tySub_agree
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

macro "simpTerm" : tactic => `(tactic| simp [relLocalEval,relGroup,relTaskCode,RelTask.fields,wordLookup,Aperture.KB.unpack_pack,
      tmShiftCases,tmSubCases,tmTySubCases,RC,matching,atVar,opEq,tagEq,aL,bL,sL,dL,deltaL,eL,epsL,
      tySh,tySu,tmSh,tmSu,tmTySu,mk,v,n,zeroL,nextL,localEval,LCase.test,LCase.out,LG.eval,LX.eval,
      rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards])

theorem tmShift_agree (a b : Term) (d δ e ε : Nat) :
    relLocalEval (relTaskCode (.tmShift a b d δ e ε))=expandCodes (.tmShift a b d δ e ε) := by
  cases a <;> cases b <;> simpTerm
  exact ifEqFlip _ _ _ _

theorem tmSub_agree (s a b : Term) (d k : Nat) :
    relLocalEval (relTaskCode (.tmSub s a b d k))=expandCodes (.tmSub s a b d k) := by
  cases a with
  | var i=>
    rcases Nat.lt_trichotomy i d with h|h|h
    · have ne:i≠d:=by omega
      have notlt:¬d<i:=by omega
      cases b <;> simpTerm <;> simp [h,ne,notlt,relTaskCode,RelTask.fields]
      exact ifEqFlip _ _ _ _
    · subst i
      cases b <;> simpTerm
    · have ne:i≠d:=by omega
      have notlt:¬i<d:=by omega
      cases b <;> simpTerm <;> simp [h,ne,notlt,relTaskCode,RelTask.fields]
      exact ifEqFlip _ _ _ _
  | _=>cases b <;> simpTerm

theorem tmTySub_agree (s : Ty) (a b : Term) (d : Nat) :
    relLocalEval (relTaskCode (.tmTySub s a b d))=expandCodes (.tmTySub s a b d) := by
  cases a <;> cases b <;> simpTerm <;> try omega
  rename_i i j
  have h : leftNat (rawVar i)=leftNat (rawVar j) ↔ i=j := by simp [rawVar] <;> omega
  simp [h]

#print axioms tmShift_agree
#print axioms tmSub_agree
#print axioms tmTySub_agree
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

@[simp] theorem forkNat_inj_iff {a b c d : Nat} : test forkPR a b=test forkPR c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have e:=congrArg leftNat h
    have f:=congrArg rawR h
    simpa [lp_fork,rawR_fork] using And.intro e f
  · rintro ⟨rfl,rfl⟩; rfl

macro "simpLocal" : tactic => `(tactic| simp [relLocalEval,relGroup,relTaskCode,RelTask.fields,wordLookup,Aperture.KB.unpack_pack,
  churchCases,stepCases,RC,matching,atVar,opEq,tagEq,aL,bL,sL,dL,deltaL,eL,epsL,
  tySh,tySu,tmSh,tmSu,tmTySu,iterT,churchT,stepT,mk,v,n,zeroL,nextL,localEval,LCase.test,LCase.out,LG.eval,LX.eval,
  rawTag_exact,tyTag_exact,termTag,tyTag,expandCodes,NativeLongAsk.RelTask.expand,guards,isValue])

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false

/-- Normalize the fixed Church group on opaque numerical fields once.
    This prevents the proof kernel reducing unrelated constructor tags
    separately in every genuine source constructor case. -/
theorem iterFormula (a k : Nat) :
  relLocalEval (Aperture.KB.pack [5,a,0,k,0,0,0,0]) =
  (if k=0 ∧ rawTag a=0 ∧ leftNat a / 2=0 then some []
   else if k≠0 ∧ rawTag a=2 ∧ rawTag (leftNat a)=0 ∧ leftNat (leftNat a)/2=1 then
       some [Aperture.KB.pack [5,rightNat a,0,k-1,0,0,0,0]]
   else none) := by
  simp [relLocalEval,relGroup,wordLookup,Aperture.KB.unpack_pack,
    churchCases,RC,atVar,opEq,tagEq,aL,bL,sL,dL,deltaL,eL,epsL,
    iterT,mk,v,n,zeroL,nextL,localEval,LCase.test,LCase.out,LG.eval,LX.eval,
    and_assoc]

theorem churchFormula (a k : Nat) :
  relLocalEval (Aperture.KB.pack [6,a,0,k,0,0,0,0]) =
   (if rawTag a=3 ∧ leftNat a=kindCode .star ∧ rawTag (rightNat a)=1 ∧
       leftNat (rightNat a)=tyCode (.arr (.var 0) (.var 0)) ∧
       rawTag (rightNat (rightNat a))=1 ∧
       leftNat (rightNat (rightNat a))=tyCode (.var 0) then
       some [Aperture.KB.pack [5,rightNat (rightNat (rightNat a)),0,k,0,0,0,0]]
    else none) := by
  simp [relLocalEval,relGroup,wordLookup,Aperture.KB.unpack_pack,
    churchCases,RC,atVar,opEq,tagEq,aL,bL,sL,dL,deltaL,eL,epsL,
    iterT,mk,v,n,zeroL,nextL,localEval,LCase.test,LCase.out,LG.eval,LX.eval,
    and_assoc]

#print axioms iterFormula
#print axioms churchFormula
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 100000
set_option linter.unusedSimpArgs false
theorem iter_agree (k : Nat) (t : Term) : relLocalEval (relTaskCode (.iter k t))=expandCodes (.iter k t) := by
  rw [relTaskCode,RelTask.fields,iterFormula]
  cases k with
  | zero=>cases t <;> simp [rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards]
  | succ k=>cases t with
    | app f a=>cases f <;> simp [rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields]
    | _=>simp [rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards]
#print axioms iter_agree
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 100000
set_option linter.unusedSimpArgs false
theorem church_agree (k : Nat) (t : Term) : relLocalEval (relTaskCode (.church k t))=expandCodes (.church k t) := by
  rw [relTaskCode,RelTask.fields,churchFormula]
  cases t with
  | gen j b=>cases b with
    | lam a b=>cases b <;> simp [rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,and_assoc] <;> simp only [← tyCode_var, ← tyCode_arr, tyCode_eq_iff]
    | _=>simp [rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards]
  | _=>simp [rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards]
#print axioms church_agree
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 250000
set_option maxRecDepth 2200
set_option linter.unusedSimpArgs false

def stepFields (a b c o : Nat) : Option (List Nat) :=
 let f:=leftNat a; let x:=rightNat a
 let g:=leftNat b; let y:=rightNat b
 let cd:=leftNat c; let ct:=rawTag c
 let beta := (c=0 ∧ rawTag a=2 ∧ rawTag f=1 ∧ o=0)
 let typeBeta := (c=2 ∧ rawTag a=4 ∧ rawTag f=3 ∧ o=0)
 let wrap (j:Nat) := c≠0 ∧ c≠2 ∧ ct=j
 let reply := wrap 2 ∧ rawTag a=5 ∧ rawTag b=2 ∧ f=g ∧ o=test forkPR cd 2
 let appL := wrap 3 ∧ rawTag a=2 ∧ rawTag b=2 ∧ x=y
 let appR := wrap 4 ∧ rawTag a=2 ∧ rawTag b=2 ∧ f=g
 let spec := wrap 5 ∧ rawTag a=4 ∧ rawTag b=4 ∧ x=y
 let ask := wrap 6 ∧ rawTag a=5 ∧ rawTag b=5
 if beta ∧ rawTag x=1 then some [Aperture.KB.pack [3,rightNat f,b,x,0,0,0,0]] else
 if beta ∧ rawTag x=3 then some [Aperture.KB.pack [3,rightNat f,b,x,0,0,0,0]] else
 if typeBeta then some [Aperture.KB.pack [4,rightNat f,b,x,0,0,0,0]] else
 if reply ∧ rawTag f=1 then some [Aperture.KB.pack [6,y,0,cd/2,0,0,0,0]] else
 if reply ∧ rawTag f=3 then some [Aperture.KB.pack [6,y,0,cd/2,0,0,0,0]] else
 if appL then some [Aperture.KB.pack [7,f,g,cd,o,0,0,0]] else
 if appR ∧ rawTag f=1 then some [Aperture.KB.pack [7,x,y,cd,o,0,0,0]] else
 if appR ∧ rawTag f=3 then some [Aperture.KB.pack [7,x,y,cd,o,0,0,0]] else
 if spec then some [Aperture.KB.pack [7,f,g,cd,o,0,0,0]] else
 if ask then some [Aperture.KB.pack [7,f,g,cd,o,0,0,0]] else none

theorem stepFormula (a b c o : Nat) :
    relLocalEval (Aperture.KB.pack [7,a,b,c,o,0,0,0]) = stepFields a b c o := by
  simp [relLocalEval,relGroup,wordLookup,Aperture.KB.unpack_pack,
    stepCases,RC,atVar,opEq,tagEq,aL,bL,sL,dL,deltaL,eL,epsL,
    tmSu,tmTySu,churchT,stepT,mk,v,n,zeroL,nextL,localEval,LCase.test,LCase.out,LG.eval,LX.eval,
    stepFields,and_assoc]

#print axioms stepFormula
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem betaAgrees (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step .beta t u o))=expandCodes (.step .beta t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | app f a=>cases f with
    | lam ty b=>cases a <;> cases o <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc] <;> try grind
    | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms betaAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem typeBetaAgrees (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step .typeBeta t u o))=expandCodes (.step .typeBeta t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | spec f a=>cases f with
    | gen k b=>cases o <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
    | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms typeBetaAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
private theorem twoMulEq (a b : Nat) : 2*a=2*b ↔ a=b := by omega
private theorem zeroNeFork (a b : Nat) : 0≠test forkPR a b := Ne.symm (fork_ne_zero a b)
theorem replyAgrees (n : Nat) (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step (.reply n) t u o))=expandCodes (.step (.reply n) t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | ask f=>cases u with
    | app f' a=>cases f <;> cases o <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc] <;> simp only [← termCode_lam, ← termCode_gen, termCode_eq_iff,twoMulEq,zeroNeFork] <;> simp
    | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms replyAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem appLAgrees (c : StepCode) (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step (.appL c) t u o))=expandCodes (.step (.appL c) t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | app f a=>cases u <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc] <;> simp only [← termCode_lam, ← termCode_gen, ← termCode_var, ← termCode_app, ← termCode_spec, ← termCode_ask, termCode_eq_iff, ← tyCode_var, ← tyCode_arr, ← tyCode_all, ← tyCode_lam, ← tyCode_app, tyCode_eq_iff] <;> try grind
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms appLAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem appRAgrees (c : StepCode) (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step (.appR c) t u o))=expandCodes (.step (.appR c) t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | app f a=>cases u with
    | app f' a'=>cases f <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc] <;> simp only [← termCode_lam, ← termCode_gen, ← termCode_var, ← termCode_app, ← termCode_spec, ← termCode_ask, termCode_eq_iff, ← tyCode_var, ← tyCode_arr, ← tyCode_all, ← tyCode_lam, ← tyCode_app, tyCode_eq_iff] <;> try grind
    | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms appRAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem specAgrees (c : StepCode) (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step (.spec c) t u o))=expandCodes (.step (.spec c) t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | spec f a=>cases u <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc] <;> simp only [← termCode_lam, ← termCode_gen, ← termCode_var, ← termCode_app, ← termCode_spec, ← termCode_ask, termCode_eq_iff, ← tyCode_var, ← tyCode_arr, ← tyCode_all, ← tyCode_lam, ← tyCode_app, tyCode_eq_iff] <;> try grind
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms specAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem askAgrees (c : StepCode) (t u : Term) (o : Option Nat) : relLocalEval (relTaskCode (.step (.ask c) t u o))=expandCodes (.step (.ask c) t u o) := by
  rw [relTaskCode,RelTask.fields,stepFormula]
  cases t with
  | ask f=>cases u <;> simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc] <;> simp only [← termCode_lam, ← termCode_gen, ← termCode_var, ← termCode_app, ← termCode_spec, ← termCode_ask, termCode_eq_iff, ← tyCode_var, ← tyCode_arr, ← tyCode_all, ← tyCode_lam, ← tyCode_app, tyCode_eq_iff] <;> try grind
  | _=>simp [stepFields,rawTag_exact,termTag,expandCodes,NativeLongAsk.RelTask.expand,guards,relTaskCode,RelTask.fields,isValue,and_assoc]
#print axioms askAgrees
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code
theorem step_agree (c : StepCode) (t u : Term) (o : Option Nat) :
    relLocalEval (relTaskCode (.step c t u o))=expandCodes (.step c t u o) := by
  cases c with
  | beta=>exact betaAgrees t u o
  | typeBeta=>exact typeBetaAgrees t u o
  | reply n=>exact replyAgrees n t u o
  | appL c=>exact appLAgrees c t u o
  | appR c=>exact appRAgrees c t u o
  | spec c=>exact specAgrees c t u o
  | ask c=>exact askAgrees c t u o

theorem relLocal_agree (q : RelTask) : relLocalEval (relTaskCode q)=q.expand.map (List.map relTaskCode) := by
  cases q with
  | tyShift a b d δ=>exact tyShift_agree a b d δ
  | tySub s a b d=>exact tySub_agree s a b d
  | tmShift a b d δ e ε=>exact tmShift_agree a b d δ e ε
  | tmSub s a b d k=>exact tmSub_agree s a b d k
  | tmTySub s a b d=>exact tmTySub_agree s a b d
  | iter k t=>exact iter_agree k t
  | church k t=>exact church_agree k t
  | step c t u o=>exact step_agree c t u o

#print axioms relLocal_agree
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code NativeLazyReceipt NativeLazyReceipt.Semantic

/-- The actual original whole source receipt program, on genuine
    source receipts. All rule correspondence premises discharged. -/
theorem actualSourceExact : SourceExact sourceRelPR :=
  sourceRelPR_exact relLocal_agree

theorem actualMacroExact : MacroExact (macroPR quietPR sourceRelPR) :=
  macroPR_exact _ _ quietPR_exact actualSourceExact


#print axioms actualSourceExact
#print axioms actualMacroExact
end NativeLongAsk.FinitePlan.Numeric

