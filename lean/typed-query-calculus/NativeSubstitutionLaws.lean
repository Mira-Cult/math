import NativeLongAskSyntax

/-! De Bruijn substitution and renaming laws for the intrinsic typed query syntax. These are reused by numerical receipts and executable proof compilers. -/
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

