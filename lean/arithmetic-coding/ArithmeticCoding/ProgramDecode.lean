import ArithmeticCoding.FastProgramIndex

/-! An executable arity-sensitive inverse of the literal PR syntax
serialization. Invalid constructor tags, wrong arities, and
noncanonical payloads are rejected. This parses a finite PR term; it
does not assume a primitive-recursive universal evaluator. -/
namespace Aperture.Graded.PrimitiveDescent.Index
open Aperture.Bridge Aperture.Batch Aperture.KB

def collect {A : Type} : (m : Nat) → (Fin m → Option A) → Option (Fin m → A)
  | 0, _ => some Fin.elim0
  | m+1, f => do
    let a ← f 0
    let v ← collect m (fun i => f i.succ)
    pure (Fin.cases a v)

theorem collect_exact {A : Type} {m : Nat} (f : Fin m → Option A) (v : Fin m → A)
    (h : ∀ i, f i = some (v i)) : collect m f = some v := by
  induction m with
  | zero =>
    change some Fin.elim0=some v
    apply congrArg some
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    unfold collect
    rw [h 0,ih _ (fun i => v i.succ) (fun i => h i.succ)]
    change some (Fin.cases (v 0) (fun i => v i.succ))=some v
    apply congrArg some
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The fuel is consumed by proper serialized syntax subterms. A final
reserialization check enforces literal canonicality even on malformed
natural numbers. -/
def parseFuel : Nat → (k : Nat) → Nat → Option (PR k)
  | 0, _, _ => none
  | fuel+1, k, c =>
    match decodeFast c with
    | (tag,p) =>
      match tag with
      | 0 => some .zero
      | 1 => if h : k=1 then some (h.symm ▸ PR.succ) else none
      | 2 => if h : p<k then some (.proj ⟨p,h⟩) else none
      | 3 =>
        match decodeFast p with
        | (m,q) =>
          match decodeFast q with
          | (a,b) => do
            let f ← parseFuel fuel m a
            let xs := unpackFast b
            let v ← collect m (fun i => parseFuel fuel k (xs[i.val]?.getD 0))
            pure (.comp f v)
      | 4 =>
        match k,decodeFast p with
        | 0,_ => none
        | k+1,(a,b) => do
          let base ← parseFuel fuel k a
          let r ← parseFuel fuel (k+2) b
          pure (.recN base r)
      | _ => none

theorem tri_ge (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [tri]; omega

theorem encode_le_left (a b : Nat) : a≤encode a b := by
  unfold encode
  have h := tri_ge (a+b)
  omega

theorem encode_le_right (a b : Nat) : b≤encode a b := by
  unfold encode
  omega

theorem encode_gt_right {a b : Nat} (h : a>0) : b<encode a b := by
  unfold encode
  have t := tri_ge (a+b)
  omega

theorem pack_le_member (xs : List Nat) (a : Nat) (h : a∈xs) : a≤pack xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [pack]
    rcases List.mem_cons.mp h with rfl|h
    · have h := encode_le_left a (pack xs); omega
    · have e := ih h
      have h := encode_le_right b (pack xs)
      omega

theorem serial_comp_left {n m : Nat} (f : PR m) (xs : Fin m→PR n) :
    serial f < serial (PR.comp f xs) := by
  simp only [serial]
  have h₁ := encode_le_left (serial f) (pack (List.ofFn (fun i => serial (xs i))))
  have h₂ := encode_le_right m (encode (serial f) (pack (List.ofFn (fun i => serial (xs i)))))
  have h₃ := encode_gt_right (a:=3) (b:=encode m (encode (serial f) (pack (List.ofFn (fun i => serial (xs i)))))) (by decide)
  omega

theorem serial_comp_right {n m : Nat} (f : PR m) (xs : Fin m→PR n) (i : Fin m) :
    serial (xs i) < serial (PR.comp f xs) := by
  simp only [serial]
  have h₁ := pack_le_member (List.ofFn (fun i => serial (xs i))) (serial (xs i)) (by
    exact List.mem_ofFn.mpr ⟨i,rfl⟩)
  have h₂ := encode_le_right (serial f) (pack (List.ofFn (fun i => serial (xs i))))
  have h₃ := encode_le_right m (encode (serial f) (pack (List.ofFn (fun i => serial (xs i)))))
  have h₄ := encode_gt_right (a:=3) (b:=encode m (encode (serial f) (pack (List.ofFn (fun i => serial (xs i)))))) (by decide)
  omega

theorem serial_rec_left {n : Nat} (b : PR n) (r : PR (n+2)) :
    serial b < serial (PR.recN b r) := by
  simp only [serial]
  have h₁ := encode_le_left (serial b) (serial r)
  have h₂ := encode_gt_right (a:=4) (b:=encode (serial b) (serial r)) (by decide)
  omega

theorem serial_rec_right {n : Nat} (b : PR n) (r : PR (n+2)) :
    serial r < serial (PR.recN b r) := by
  simp only [serial]
  have h₁ := encode_le_right (serial b) (serial r)
  have h₂ := encode_gt_right (a:=4) (b:=encode (serial b) (serial r)) (by decide)
  omega

theorem parseFuel_complete {k : Nat} (p : PR k) :
    ∀ fuel, serial p < fuel → parseFuel fuel k (serial p) = some p := by
  induction p with
  | zero => intro fuel h; cases fuel with | zero => omega | succ f => simp [parseFuel,serial,decodeFast_eq,decoded]
  | succ => intro fuel h; cases fuel with | zero => omega | succ f => simp [parseFuel,serial,decodeFast_eq,decoded]
  | proj i =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ f => simp [parseFuel,serial,decodeFast_eq,decoded,i.isLt]
  | comp f xs ihf ihxs =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ k =>
      have hf := serial_comp_left f xs
      have hs : ∀ i, serial (xs i)<k := fun i => by have e := serial_comp_right f xs i; omega
      have hp := ihf k (by omega)
      rw [serial,parseFuel]
      rw [decodeFast_eq,decoded]
      dsimp only
      rw [decodeFast_eq,decoded]
      dsimp only
      rw [decodeFast_eq,decoded,unpackFast_eq,unpack_pack]
      rw [hp,collect_exact _ xs]
      · rfl
      · intro i
        rw [List.getElem?_eq_getElem (by simp),Option.getD_some,List.getElem_ofFn]
        exact ihxs i k (hs i)
  | recN b r ihb ihr =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ k =>
      have h₁ := serial_rec_left b r
      have h₂ := serial_rec_right b r
      have hb := ihb k (by omega)
      have hr := ihr k (by omega)
      simp only [parseFuel,serial,decodeFast_eq,decoded,hb,hr,Option.pure_def]
      rfl

def decodePR (k c : Nat) : Option (PR k) := do
  let p ← parseFuel (c+1) k c
  if serialFast p=c then some p else none

theorem decode_serial {k : Nat} (p : PR k) : decodePR k (serial p)=some p := by
  unfold decodePR
  rw [parseFuel_complete p _ (by omega)]
  simp [serialFast_eq]

theorem decode_canonical {k c : Nat} {p : PR k} (h : decodePR k c=some p) :
    serial p=c := by
  unfold decodePR at h
  cases hp : parseFuel (c+1) k c with
  | none => simp [hp] at h
  | some q =>
    by_cases hs : serial q=c
    · simp [hp,hs,serialFast_eq] at h
      subst p
      exact hs
    · simp [hp,hs,serialFast_eq] at h

/-- Ordinary executable universal evaluation of the parsed finite PR
syntax, with 0 on malformed input. The evaluator itself is not asserted
primitive recursive. -/
def checkPR (k c : Nat) : Bool := (decodePR k c).isSome

def evalPR (k c : Nat) (v : Fin k→Nat) : Nat :=
  match decodePR k c with
  | none => 0
  | some p => p.eval v

theorem check_serial {k : Nat} (p : PR k) : checkPR k (serial p)=true := by
  simp [checkPR,decode_serial]

theorem eval_serial {k : Nat} (p : PR k) (v : Fin k→Nat) :
    evalPR k (serial p) v=p.eval v := by
  simp [evalPR,decode_serial]

#print axioms parseFuel_complete
#print axioms decode_serial
#print axioms decode_canonical
#print axioms eval_serial
end Aperture.Graded.PrimitiveDescent.Index
