import PRALogic.CertificateCoding
import ArithmeticCoding.ProgramDecode
import ArithmeticCoding.PairingOrder

/-! An executable exact inverse of the literal certificate syntax. Fuel
is bounded by the numerical code; canonical reserialization rejects all
malformed inputs. Parsing does not invoke proof search. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates
open Bridge Batch
open Aperture.Graded.PrimitiveDescent.Index (collect collect_exact encode_gt_right)

def arrayRead : (n : Nat) → Nat → (Fin n → Nat)
  | 0,_ => Fin.elim0
  | k+1,c => Fin.cases (decodeFast c).1 (arrayRead k (decodeFast c).2)

theorem arrayRead_exact {n : Nat} (v : Fin n → Nat) : arrayRead n (arrayCode v) = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [arrayCode, arrayRead, decodeFast_eq, decoded, ih]
    funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem arrayCode_bound {n : Nat} (v : Fin n → Nat) (i : Fin n) : v i ≤ arrayCode v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [arrayCode]
    exact Fin.cases (encode_leLeft _ _) (fun j => Nat.le_trans (ih (fun j => v j.succ) j) (encode_leRight _ _)) i

def listReadFuel : Nat → Nat → Option (List Nat)
  | 0,_ => none
  | _+1,0 => some []
  | f+1,c+1 => do
    let p := decodeFast c
    let as ← listReadFuel f p.2
    pure (p.1::as)

theorem listReadFuel_exact (a : List Nat) (f : Nat) (h : listCode a < f) : listReadFuel f (listCode a) = some a := by
  induction a generalizing f with
  | nil => cases f with
    | zero => omega
    | succ f => rfl
  | cons a as ih =>
    cases f with
    | zero => omega
    | succ f =>
      have h1 := encode_leRight a (listCode as)
      have h2 : listCode as < f := by unfold listCode at h; omega
      simp only [listCode,listReadFuel,decodeFast_eq,decoded,ih _ h2,Option.pure_def]
      rfl

def listRead (c : Nat) : Option (List Nat) := do
  let a ← listReadFuel (c+1) c
  if listCode a = c then some a else none

theorem listRead_exact (a : List Nat) : listRead (listCode a) = some a := by
  unfold listRead
  rw [listReadFuel_exact _ _ (by omega)]
  simp

def prReadFuel : Nat → (k : Nat) → Nat → Option (PR k)
  | 0,_,_ => none
  | f+1,k,c =>
    match decodeFast c with
    | (0,_) => some .zero
    | (1,_) => if h : k=1 then some (h.symm ▸ PR.succ) else none
    | (2,i) => if h : i<k then some (.proj ⟨i,h⟩) else none
    | (3,p) => do
      let (m,q) := decodeFast p
      let (a,b) := decodeFast q
      let g ← prReadFuel f m a
      let v ← collect m (fun i => prReadFuel f k (arrayRead m b i))
      pure (.comp g v)
    | (4,p) => match k with
      | 0 => none
      | k+1 => do
        let (a,b) := decodeFast p
        let base ← prReadFuel f k a
        let step ← prReadFuel f (k+2) b
        pure (.recN base step)
    | _ => none

theorem prReadFuel_exact {k : Nat} (p : PR k) (fuel : Nat) (h : prCode p < fuel) : prReadFuel fuel k (prCode p) = some p := by
  induction p generalizing fuel with
  | zero => cases fuel with | zero => omega | succ f => simp [prReadFuel,prCode,decodeFast_eq,decoded]
  | succ => cases fuel with | zero => omega | succ f => simp [prReadFuel,prCode,decodeFast_eq,decoded]
  | proj i => cases fuel with | zero => omega | succ f => simp [prReadFuel,prCode,decodeFast_eq,decoded,i.isLt]
  | @comp k m g v ihg ihv =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      let a := prCode g
      let b := arrayCode (fun i => prCode (v i))
      have hb : b ≤ encode a b := encode_leRight _ _
      have ha : a ≤ encode a b := encode_leLeft _ _
      have hq : encode a b ≤ encode m (encode a b) := encode_leRight _ _
      have hp : encode m (encode a b) < encode 3 (encode m (encode a b)) := encode_gt_right (by decide)
      change encode 3 (encode m (encode a b)) < fuel+1 at h
      have hg : prCode g < fuel := by change a < fuel; omega
      have hv : ∀ i, prCode (v i) < fuel := by
        intro i
        have hh : prCode (v i) ≤ b := arrayCode_bound (fun j => prCode (v j)) i
        omega
      simp only [prCode,prReadFuel,decodeFast_eq,decoded]
      rw [decodeFast_eq,decoded,arrayRead_exact]
      rw [ihg _ hg,collect_exact _ v (fun i => ihv i _ (hv i))]
      rfl
  | recN b r ihb ihr =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hb := encode_leLeft (prCode b) (prCode r)
      have hr := encode_leRight (prCode b) (prCode r)
      have hp : encode (prCode b) (prCode r) < encode 4 (encode (prCode b) (prCode r)) := encode_gt_right (by decide)
      change encode 4 (encode (prCode b) (prCode r)) < fuel+1 at h
      simp only [prCode,prReadFuel,decodeFast_eq,decoded]
      rw [ihb _ (by omega),ihr _ (by omega)]
      rfl

def prRead (k c : Nat) : Option (PR k) := do
  let p ← prReadFuel (c+1) k c
  if prCode p = c then some p else none

theorem prRead_exact {k : Nat} (p : PR k) : prRead k (prCode p) = some p := by
  unfold prRead
  rw [prReadFuel_exact _ _ (by omega)]
  simp

def tmReadFuel : Nat → Nat → Option Tm
  | 0,_ => none
  | f+1,c => match decodeFast c with
    | (0,i) => some (.var i)
    | (1,p) => do
      let (k,q) := decodeFast p
      let (a,b) := decodeFast q
      let g ← prRead k a
      let v ← collect k (fun i => tmReadFuel f (arrayRead k b i))
      pure (.op g v)
    | _ => none

theorem tmReadFuel_exact (t : Tm) (fuel : Nat) (h : t.code < fuel) : tmReadFuel fuel t.code = some t := by
  induction t generalizing fuel with
  | var i => cases fuel with | zero => omega | succ f => simp [tmReadFuel,Tm.code,decodeFast_eq,decoded]
  | @op k g v ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      let a := prCode g
      let b := arrayCode (fun i => (v i).code)
      have hb : b ≤ encode a b := encode_leRight _ _
      have hq : encode a b ≤ encode k (encode a b) := encode_leRight _ _
      have hp : encode k (encode a b) < encode 1 (encode k (encode a b)) := encode_gt_right (by decide)
      change encode 1 (encode k (encode a b)) < fuel+1 at h
      have hv : ∀ i, (v i).code < fuel := by
        intro i
        have hh : (v i).code ≤ b := arrayCode_bound (fun j => (v j).code) i
        omega
      simp only [Tm.code,tmReadFuel,decodeFast_eq,decoded]
      rw [decodeFast_eq,decoded,arrayRead_exact]
      rw [prRead_exact,collect_exact _ v (fun i => ih i _ (hv i))]
      rfl

def tmRead (c : Nat) : Option Tm := do
  let t ← tmReadFuel (c+1) c
  if t.code=c then some t else none

theorem tmRead_exact (t : Tm) : tmRead t.code = some t := by
  unfold tmRead; rw [tmReadFuel_exact _ _ (by omega)]; simp

def fmReadFuel : Nat → Nat → Option Fm
  | 0,_ => none
  | f+1,c => match decodeFast c with
    | (0,p) => do
      let (a,b) := decodeFast p
      let t ← tmRead a
      let u ← tmRead b
      pure (.eq t u)
    | (1,_) => some .bot
    | (2,p) => do
      let (a,b) := decodeFast p
      let q ← fmReadFuel f a
      let r ← fmReadFuel f b
      pure (.imp q r)
    | _ => none

theorem fmReadFuel_exact (p : Fm) (fuel : Nat) (h : p.code < fuel) : fmReadFuel fuel p.code = some p := by
  induction p generalizing fuel with
  | eq t u =>
    cases fuel with
    | zero => omega
    | succ f => simp [fmReadFuel,Fm.code,decodeFast_eq,decoded,tmRead_exact]
  | bot => cases fuel with | zero => omega | succ f => simp [fmReadFuel,Fm.code,decodeFast_eq,decoded]
  | imp a b ihl ihr =>
    cases fuel with
    | zero => omega
    | succ f =>
      change encode 2 (encode a.code b.code) < f+1 at h
      have h1 := encode_leLeft a.code b.code
      have h2 := encode_leRight a.code b.code
      have h3 : encode a.code b.code < encode 2 (encode a.code b.code) := encode_gt_right (by decide)
      simp only [Fm.code,fmReadFuel,decodeFast_eq,decoded]
      rw [ihl _ (by omega),ihr _ (by omega)]
      rfl

def fmRead (c : Nat) : Option Fm := do
  let p ← fmReadFuel (c+1) c
  if p.code=c then some p else none

theorem fmRead_exact (p : Fm) : fmRead p.code = some p := by
  unfold fmRead; rw [fmReadFuel_exact _ _ (by omega)]; simp

def formulasRead : List Nat → Option (List Fm)
  | [] => some []
  | p::ps => do
    let f ← fmRead p
    let fs ← formulasRead ps
    pure (f::fs)

def contextRead (c : Nat) : Option (List Fm) := do
  let xs ← listRead c
  formulasRead xs

theorem contextRead_exact (Γ : List Fm) : contextRead (contextCode Γ) = some Γ := by
  unfold contextRead contextCode
  rw [listRead_exact]
  show formulasRead (Γ.map Fm.code) = some Γ
  induction Γ with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,formulasRead,fmRead_exact,ih]; rfl

#print axioms prRead_exact
#print axioms tmRead_exact
#print axioms fmRead_exact
#print axioms contextRead_exact
end Aperture.PRA.Object.Certificates
