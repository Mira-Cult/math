import PRALogic.CertificateDecode

/-! Literal numerical proof parsing and checking for the same published
PRA certificate serialization. All malformed inputs are rejected through
canonical reserialization. The decoder is an ordinary executable fuel
recursion; no assertion of a PR ABI is made here. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates
open Bridge Batch
open Aperture.Graded.PrimitiveDescent.Index (collect collect_exact encode_gt_right)

def tmVectorRead (k c : Nat) : Option (Fin k → Tm) := collect k (fun i => tmRead (arrayRead k c i))
def prVectorRead (k m c : Nat) : Option (Fin m → PR k) := collect m (fun i => prRead k (arrayRead m c i))

theorem tmVectorRead_exact {k : Nat} (v : Fin k → Tm) : tmVectorRead k (tmVectorCode v) = some v := by
  unfold tmVectorRead tmVectorCode
  rw [arrayRead_exact]
  exact collect_exact _ _ (fun i => tmRead_exact _)

theorem prVectorRead_exact {k m : Nat} (v : Fin m → PR k) : prVectorRead k m (prVectorCode v) = some v := by
  unfold prVectorRead prVectorCode
  rw [arrayRead_exact]
  exact collect_exact _ _ (fun i => prRead_exact _)

def Rule.readKey : List Nat → Option Rule
  | [0,c,p] => do return .hyp (← contextRead c) (← fmRead p)
  | [1,c,d,p] => do return .weaken (← contextRead c) (← contextRead d) (← fmRead p)
  | [2,c,t] => do return .refl (← contextRead c) (← tmRead t)
  | [3,c,t,u] => do return .symm (← contextRead c) (← tmRead t) (← tmRead u)
  | [4,c,t,u,v] => do return .trans (← contextRead c) (← tmRead t) (← tmRead u) (← tmRead v)
  | [5,c,k,f,v,w] => do return .cong (← contextRead c) (← prRead k f) (← tmVectorRead k v) (← tmVectorRead k w)
  | [6,c,t] => do return .nz (← contextRead c) (← tmRead t)
  | [7,c,t,u] => do return .inj (← contextRead c) (← tmRead t) (← tmRead u)
  | [8,c,k,v] => do return .zero (← contextRead c) (← tmVectorRead k v)
  | [9,c,k,i,v] => if h : i<k then do return .proj (← contextRead c) ⟨i,h⟩ (← tmVectorRead k v) else none
  | [10,c,k,m,f,g,v] => do return .comp (← contextRead c) (← prRead m f) (← prVectorRead k m g) (← tmVectorRead k v)
  | [11,c,k,b,r,v] => do return .recZ (← contextRead c) (← prRead k b) (← prRead (k+2) r) (← tmVectorRead k v)
  | [12,c,k,b,r,t,v] => do return .recS (← contextRead c) (← prRead k b) (← prRead (k+2) r) (← tmRead t) (← tmVectorRead k v)
  | [13,c,p] => do return .falseE (← contextRead c) (← fmRead p)
  | [14,c,p,q] => do return .impI (← contextRead c) (← fmRead p) (← fmRead q)
  | [15,c,p,q] => do return .impE (← contextRead c) (← fmRead p) (← fmRead q)
  | [16,c,p] => do return .classical (← contextRead c) (← fmRead p)
  | [17,c,p,t,k] => do return .induction (← contextRead c) (← fmRead p) (← tmRead t) k
  | _ => none

set_option linter.unusedSimpArgs false in
theorem Rule.readKey_exact (r : Rule) : Rule.readKey r.key = some r := by
  cases r <;> simp [Rule.key,Rule.readKey,contextRead_exact,fmRead_exact,tmRead_exact,prRead_exact,tmVectorRead_exact,prVectorRead_exact]

def Rule.read (c : Nat) : Option Rule := do
  let xs ← listRead c
  let q ← Rule.readKey xs
  if q.code=c then some q else none

theorem Rule.read_exact (r : Rule) : Rule.read r.code = some r := by
  unfold Rule.read Rule.code
  rw [listRead_exact]
  simp [Rule.readKey_exact]

theorem Rule.code_pos (r : Rule) : 0 < r.code := by
  cases r <;> simp [Rule.code,Rule.key,listCode]

def judgmentRead (c : Nat) : Option Judgment := do
  let (a,b) := decodeFast c
  let Γ ← contextRead a
  let p ← fmRead b
  let j : Judgment := ⟨Γ,p⟩
  if JudgCode j=c then some j else none

theorem judgmentRead_exact (j : Judgment) : judgmentRead (JudgCode j)=some j := by
  cases j with
  | mk Γ p => simp [judgmentRead,JudgCode,decodeFast_eq,decoded,contextRead_exact,fmRead_exact]

def proofReadFuel : Nat → Nat → Option Proof
  | 0,_ => none
  | f+1,c => do
    let (a,b) := decodeFast c
    let r ← Rule.read a
    let cs ← collect r.premises.length (fun i => proofReadFuel f (arrayRead r.premises.length b i))
    pure (.node r cs)

theorem proofReadFuel_exact (p : Proof) (fuel : Nat) (h : p.code < fuel) : proofReadFuel fuel p.code = some p := by
  induction p generalizing fuel with
  | node r cs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      let b := arrayCode (fun i => (cs i).code)
      have hr : b < encode r.code b := encode_gt_right (Rule.code_pos r)
      change encode r.code b < fuel+1 at h
      have hc : ∀ i, (cs i).code < fuel := by
        intro i
        have hb : (cs i).code ≤ b := arrayCode_bound (fun j => (cs j).code) i
        omega
      simp only [Proof.code,proofReadFuel,decodeFast_eq,decoded,Rule.read_exact]
      change (do
        let cs' ← collect r.premises.length (fun i => proofReadFuel fuel (arrayRead r.premises.length b i))
        pure (Proof.node r cs')) = some (.node r cs)
      rw [show arrayRead r.premises.length b = fun i => (cs i).code from arrayRead_exact _,collect_exact _ cs (fun i => ih i _ (hc i))]
      rfl

def proofRead (c : Nat) : Option Proof := do
  let p ← proofReadFuel (c+1) c
  if p.code=c then some p else none

theorem proofRead_exact (p : Proof) : proofRead p.code = some p := by
  unfold proofRead; rw [proofReadFuel_exact _ _ (by omega)]; simp

/-- Canonical filter readback, reused for each raw decoder. -/
theorem canonicalFilter {A : Type} (f : A → Nat) (x : Option A) (n : Nat) (a : A)
    (h : (do let p ← x; if f p=n then some p else none) = some a) : f a=n := by
  cases x with
  | none => contradiction
  | some p =>
    change (if f p=n then some p else none)=some a at h
    split at h
    · rename_i hp
      cases Option.some.inj h
      exact hp
    · contradiction

theorem fmRead_canonical {c : Nat} {p : Fm} (h : fmRead c=some p) : p.code=c :=
  canonicalFilter Fm.code _ _ _ h

theorem proofRead_canonical {c : Nat} {p : Proof} (h : proofRead c=some p) : p.code=c :=
  canonicalFilter Proof.code _ _ _ h

theorem judgmentRead_canonical {c : Nat} {j : Judgment} (h : judgmentRead c=some j) : JudgCode j=c := by
  unfold judgmentRead at h
  generalize he : decodeFast c = z at h
  rcases z with ⟨a,b⟩
  cases hg : contextRead a with
  | none => simp [hg] at h
  | some Γ =>
    cases hp : fmRead b with
    | none => simp [hg,hp] at h
    | some p =>
      simp only [hg,hp] at h
      exact canonicalFilter JudgCode (some (⟨Γ,p⟩ : Judgment)) c j h

def rawCheck (c : Nat) : Bool :=
  let (p,j) := decodeFast c
  match proofRead p,judgmentRead j with
  | some p,some j => check p j
  | _,_ => false

theorem rawCheck_exact (c : Nat) : rawCheck c = true ↔
    ∃ p j, encode p.code (JudgCode j) = c ∧ Accepted p j := by
  constructor
  · intro h
    unfold rawCheck at h
    generalize he : decodeFast c = z at h
    rcases z with ⟨a,b⟩
    cases hp : proofRead a with
    | none => simp [hp] at h
    | some p =>
      cases hj : judgmentRead b with
      | none => simp [hp,hj] at h
      | some j =>
        have hc : check p j=true := by simpa [hp,hj] using h
        refine ⟨p,j,?_,(check_exact p j).mp hc⟩
        rw [proofRead_canonical hp,judgmentRead_canonical hj]
        have e := decodeFast_inverse c
        rw [he] at e
        exact e
  · rintro ⟨p,j,rfl,h⟩
    simp only [rawCheck,decodeFast_eq,decoded,proofRead_exact,judgmentRead_exact]
    exact (check_exact p j).mpr h

#print axioms Rule.read_exact
#print axioms judgmentRead_exact
#print axioms judgmentRead_canonical
#print axioms proofRead_exact
#print axioms proofRead_canonical
#print axioms rawCheck_exact
end Aperture.PRA.Object.Certificates
