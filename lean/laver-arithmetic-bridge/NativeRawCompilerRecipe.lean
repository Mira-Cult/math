import NativeChurchBuilders
import AddressedCPSCompiler


/-! Proof-free raw syntax operations underlying the typed native CPS
compiler. Every erasure theorem concerns the actual term constructors,
not typechecking or semantic normalization. -/
namespace NativeQuery.NativeRawChurchBuilders
open NativeLongAsk (Term Ty CN levelKind)
open NativeLongAsk.Ty
open NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders NativeQuery.NativeTypeWeakening
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.AddressedTypeTranslation

def weaken (t : Term) := t.ren (·+1)
def tyWeaken (t : Term) := t.tyRen (·+1)
def v (i : Nat) : Term := .var i

def etaRaw (a : Ty) (t : Term) : Term :=
  .lam CN (.lam (C a) (.app (.app (v 0) (weaken (weaken t))) (v 1)))

def bindRaw (a b : Ty) (m f : Term) : Term :=
  .lam CN (.lam (C b) (.app (.app (weaken (weaken m)) (v 1))
    (.lam a (.lam CN (.app (.app (.app (weaken (weaken (weaken (weaken f)))) (v 1)) (v 0)) (v 2))))))

def iterRaw (a : Ty) (n f z : Term) : Term := .app (.app (.spec n a) f) z

def succRaw (n : Term) : Term :=
  .gen .star (.lam fX (.lam X (.app (v 1) (iterRaw X (weaken (weaken (tyWeaken n))) (v 1) (v 0)))))

def mkPairRaw (a b : Ty) (x y : Term) : Term :=
  .gen .star (.lam (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) X))
    (.app (.app (v 0) (weaken (tyWeaken x))) (weaken (tyWeaken y))))

def fstRaw (a b : Ty) (p : Term) : Term := .app (.spec p a) (.lam a (.lam b (v 1)))
def sndRaw (a b : Ty) (p : Term) : Term := .app (.spec p b) (.lam a (.lam b (v 0)))

def recRaw (a : Ty) (z h n : Term) : Term :=
  let P := PairType CN (M a)
  let ix := fstRaw CN (M a) (v 0)
  let m := sndRaw CN (M a) (v 0)
  let step := mkPairRaw CN (M a) (succRaw ix)
    (bindRaw a a m (.lam a (bindRaw (.arr a (M a)) a
      (.app (weaken (weaken h)) (weaken ix)) (.lam (.arr a (M a)) (.app (v 0) (v 1))))))
  sndRaw CN (M a) (iterRaw P n (.lam P step) (mkPairRaw CN (M a) (NativeLongAsk.numeral 0) (etaRaw a z)))

variable {g : Nat} {κ : List Nat} {Γ : List Ty} {a b : Ty}

theorem etaErases (t : Tm g κ Γ a) (ha : RawLongTy (g+2) (context g κ) a 0) :
    (eta t ha).term=etaRaw a t.term := rfl
theorem bindErases (m : Tm g κ Γ (M a)) (f : Tm g κ Γ (.arr a (M b)))
    (ha : RawLongTy (g+2) (context g κ) a 0)
    (hb : RawLongTy (g+2) (context g κ) b 0) :
    (bind m f ha hb).term=bindRaw a b m.term f.term := rfl
theorem iterErases (n : Tm g κ Γ CN) (ha : RawLongTy (g+2) (context g κ) a 0)
    (f : Tm g κ Γ (.arr a a)) (z : Tm g κ Γ a) :
    (NativeQuery.NativeChurchBuilders.iterate n ha f z).term=iterRaw a n.term f.term z.term := rfl
theorem succErases (n : Tm g κ Γ CN) : (succNum n).term=succRaw n.term := rfl
theorem pairErases (x : Tm g κ Γ a) (y : Tm g κ Γ b)
    (ha : RawLongTy (g+2) (context g κ) a 0) (hb : RawLongTy (g+2) (context g κ) b 0) :
    (mkPair x y ha hb).term=mkPairRaw a b x.term y.term := rfl
theorem castErases {a b : Ty} (e : a=b) (t : Tm g κ Γ a)
    (h : Tm g κ Γ a=Tm g κ Γ b) :
    (h.mp t).term=t.term := by
  cases e
  rfl
theorem fstErases (p : Tm g κ Γ (PairType a b))
    (ha : RawLongTy (g+2) (context g κ) a 0) (hb : RawLongTy (g+2) (context g κ) b 0) :
    (fst p ha hb).term=fstRaw a b p.term := by
  unfold fst fstRaw
  -- A type conversion proof changes the index, never the term.
  simp only [id_eq,Tm.app,Tm.lam,Tm.var]
  rw [castErases (pairPlug a b _) _ _]
  rfl
theorem sndErases (p : Tm g κ Γ (PairType a b))
    (ha : RawLongTy (g+2) (context g κ) a 0) (hb : RawLongTy (g+2) (context g κ) b 0) :
    (snd p ha hb).term=sndRaw a b p.term := by
  unfold snd sndRaw
  simp only [id_eq,Tm.app,Tm.lam,Tm.var]
  rw [castErases (pairPlug a b _) _ _]
  rfl

theorem iterBodyErases (n : Nat) :
    (iterBody g κ Γ n).term=NativeLongAsk.iterateBody n := by
  induction n with
  | zero=>rfl
  | succ n ih=> exact congrArg (Term.app (.var 1)) ih
theorem numeralErases (n : Nat) :
    ((NativeChurchBuilders.numeral (g:=g) (κ:=κ) (Γ:=Γ) n)).term=NativeLongAsk.numeral n := by
  unfold NativeChurchBuilders.numeral NativeLongAsk.numeral
  simp only [Tm.gen,Tm.lam,iterBodyErases]
  rfl

theorem recErases (z : Tm g κ Γ a) (h : Tm g κ Γ (.arr CN (M (.arr a (M a)))))
    (n : Tm g κ Γ CN) (ha : RawLongTy (g+2) (context g κ) a 0) :
    (recN z h n ha).term=recRaw a z.term h.term n.term := by
  unfold recN recRaw
  simp only [sndErases,iterErases,Tm.lam,pairErases,succErases,fstErases,bindErases,
    Tm.app,Tm.var,Tm.weak,Tm.rename,numeralErases,etaErases]
  rfl

#print axioms numeralErases
#print axioms recErases
#print axioms etaErases
#print axioms bindErases
#print axioms succErases
#print axioms pairErases
#print axioms fstErases
#print axioms sndErases
end NativeQuery.NativeRawChurchBuilders


/-! A proof-free finite AST of the raw CPS construction. Type operands
are already translated, and all equality casts are absent. This
separates numerical term assembly from proof and typing reconstruction. -/
namespace NativeQuery.NativeCPSRecipe
open NativeQuery.NativeRawChurchBuilders NativeQuery.NativeTypedBuilders
open NativeQuery.NativeChurchBuilders NativeQuery.AddressedTypeTranslation
open NativeQuery.AddressedCPSCompiler
open NativeLongAsk (Term Ty CN levelKind)
open Aperture.Pure.Oracle (E IsValue)
open Aperture.Tier.Native.Ask (Check)

inductive Recipe where
  | ret (i : Nat) (a : Ty)
  | lam (a b : Ty) (body : Recipe)
  | zero
  | succ (i : Nat)
  | call (i j : Nat)
  | bind (a b : Ty) (m f : Recipe)
  | recN (a : Ty) (i j l : Nat)
  | gen (keep : Bool) (j : Nat) (a : Ty) (body : Recipe)
  | spec (a arg : Ty) (body : Recipe)

structure RawOutput where
  computation : Term
  value : Term

def ofRaw (a : Ty) (t : Term) : RawOutput := ⟨etaRaw a t,t⟩

def run : Recipe→RawOutput
  | .ret i a=>ofRaw a (v i)
  | .lam a b body=>ofRaw (.arr a (M b)) (.lam a (run body).computation)
  | .zero=>ofRaw CN (NativeLongAsk.numeral 0)
  | .succ i=>⟨etaRaw CN (succRaw (v i)),v 0⟩
  | .call i j=>⟨.app (v i) (v j),v 0⟩
  | .bind a b m f=>⟨bindRaw a b (run m).computation (.lam a (run f).computation),v 0⟩
  | .recN a i j l=>⟨recRaw a (v i) (v j) (v l),v 0⟩
  | .gen keep j a body=>ofRaw a (if keep then .gen (levelKind j) (run body).value else (run body).value)
  | .spec a arg body=>ofRaw a (.spec (run body).value arg)

def reify {g : Nat} {Γ : List ATy} {t : E} {a : ATy}
    (d : Check g Γ t a) (κ : List Nat) : Recipe :=
  match d with
  | .ret (i := i) _ => .ret i (translate g κ a)
  | .lam (a:=a) (b:=b) d=>.lam (translate g κ a) (translate g κ b) (reify d κ)
  | .zero=>.zero
  | .succ (i:=i) _=>.succ i
  | .call (i:=i) (j:=j) _ _=>.call i j
  | .bind (a:=a) (c:=c) d e=>.bind (translate g κ a) (translate g κ c) (reify d κ) (reify e κ)
  | .recN (a:=a) (i:=i) (j:=j) (l:=l) _ _ _=>.recN (translate g κ a) i j l
  | .gen (j:=j) (a:=a) _ d=>
    .gen (decide (j≤g)) j (translate g κ (.all j a)) (reify d (if j≤g then j::κ else κ))
  | .spec (j:=j) (a:=a) x _ _ d=>
    .spec (translate g κ (Aperture.Tier.inst j 0 x a)) (argument g κ j x) (reify d κ)
termination_by structural d

theorem castCtxErases {g : Nat} {κ : List Nat} {Γ Δ : List Ty} {a b : Ty}
    (e : Γ=Δ) (f : a=b) (x : Tm g κ Γ a)
    (h : Tm g κ Γ a=Tm g κ Δ b) : (cast h x).term=x.term := by
  cases e; cases f; rfl

theorem reifyExact {g : Nat} {Γ : List ATy} {t : E} {a : ATy}
    (d : Check g Γ t a) (κ : List Nat) :
    (run (reify d κ)).computation=(compile d κ).computation.term ∧
    (∀ h : IsValue t, (run (reify d κ)).value=((compile d κ).value h).term) := by
  induction d generalizing κ with
  | ret h => exact ⟨rfl,fun _=>rfl⟩
  | zero => exact ⟨rfl,fun _=>rfl⟩
  | succ h => exact ⟨rfl,fun e=>False.elim e⟩
  | call hf hx=>exact ⟨rfl,fun e=>False.elim e⟩
  | lam d ih=>
    have e:=(ih κ).1
    simp only [reify,run,compile,ofValue,ofRaw,Tm.lam,e,translate]
    exact ⟨rfl,fun _=>trivial⟩
  | bind d e hd he=>
    simp only [reify,run,compile,bindErases,Tm.lam,(hd κ).1,(he κ).1]
    exact ⟨trivial,fun h=>False.elim h⟩
  | @recN Γ i j l a hz hh hn=>
    refine ⟨?_,fun h=>False.elim h⟩
    change recRaw (translate g κ a) (v i) (v j) (v l) =
      (NativeChurchBuilders.recN (slot (κ:=κ) i hz) (slot (κ:=κ) j hh)
        (slot (κ:=κ) l hn) (translateKind g a κ)).term
    exact (recErases (slot (κ:=κ) i hz) (slot (κ:=κ) j hh)
      (slot (κ:=κ) l hn) (translateKind g a κ)).symm
  | gen hv d ih =>
    rename_i Γ j m a
    by_cases e : j≤g
    · simp [reify,run,compile,e,ofRaw,ofValue,etaErases,(ih (j::κ)).2 hv]
      have tEq : translate g κ (.all j a)=.all (levelKind j) (translate g (j::κ) a) := by simp [translate,e]
      rw [castCtxErases rfl tEq.symm]
      simp only [Tm.gen]
      rw [castCtxErases (trCtxBump g κ j Γ) rfl]
      exact ⟨rfl,fun _=>rfl⟩
    · simp [reify,run,compile,e,ofRaw,ofValue,etaErases,(ih κ).2 hv]
      have tEq : translate g κ (.all j a)=translate g κ a := by simp [translate,e]
      rw [castCtxErases (trCtxHigh g κ j Γ e) tEq.symm]
      exact ⟨rfl,fun _=>rfl⟩
  | spec x hj hv d ih =>
    rename_i Γ m j a
    simp [reify,run,compile,ofRaw,ofValue,etaErases,(ih κ).2 hv,Tm.conv,Tm.spec]
    have tEq : translate g κ (.all j a)=.all (levelKind j) (translate g (j::κ) a) := by simp [translate,hj]
    rw [castCtxErases rfl tEq]
    exact ⟨rfl,fun _=>rfl⟩

#print axioms reifyExact
end NativeQuery.NativeCPSRecipe

