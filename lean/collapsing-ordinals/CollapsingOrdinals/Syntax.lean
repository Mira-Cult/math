import CollapsingOrdinals.SingleBH
/-! Literal two-constructor syntax independent of trace labels. -/
namespace SingleBH.Surface
inductive Term (Label : Type) where
  | natural (n : Nat)
  | psi (a : Label) (xs : List (Term Label))
  deriving Repr

namespace Term
variable {Label : Type}

def encode : Term Label → StagedBH.Term Label
  | .natural n => .omega 0 n
  | .psi a xs => .psi 0 a (encodeList xs)
where
  encodeList : List (Term Label) → List (StagedBH.Term Label)
    | [] => []
    | x::xs => encode x :: encodeList xs

def decode : StagedBH.Term Label → Term Label
  | .omega _ n => .natural n
  | .psi _ a xs => .psi a (decodeList xs)
where
  decodeList : List (StagedBH.Term Label) → List (Term Label)
    | [] => []
    | x::xs => decode x :: decodeList xs

@[simp] theorem encodeList_eq (xs : List (Term Label)) : encode.encodeList xs = xs.map encode := by
  induction xs <;> simp_all [encode.encodeList]
@[simp] theorem decodeList_eq (xs : List (StagedBH.Term Label)) : decode.decodeList xs = xs.map decode := by
  induction xs <;> simp_all [decode.decodeList]
@[simp] theorem encodePsi (a : Label) (xs : List (Term Label)) : encode (.psi a xs) = .psi 0 a (xs.map encode) := by simp [encode]
@[simp] theorem decodePsi (s : Nat) (a : Label) (xs : List (StagedBH.Term Label)) : decode (.psi s a xs) = .psi a (xs.map decode) := by simp [decode]

private theorem mapSelf {A : Type} (f : A → A) (xs : List A) (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons]; rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem decodeEncode (a : Term Label) : decode (encode a) = a := by
  have aux : ∀ n (a : Term Label), (encode a).size ≤ n → decode (encode a) = a := by
    intro n
    induction n with
    | zero => intro a h; have hp := StagedBH.Term.sizePos (encode a); omega
    | succ n ih =>
      intro a h
      cases a with
      | natural i => rfl
      | psi l xs =>
        simp only [encodePsi,decodePsi,List.map_map]
        congr 1
        apply mapSelf
        intro x hx
        have sm := StagedBH.Term.supportSmaller (StagedBH.Term.psi 0 l (xs.map encode)) (encode x) (List.mem_map_of_mem hx)
        rw [encodePsi] at h
        exact ih x (by omega)
  exact aux _ a (Nat.le_refl _)

theorem encodeDecode (K : SingleBH.Config Label) {g : Nat} {a : StagedBH.Term Label} (h : K.valid g a = true) : encode (decode a) = a := by
  have aux : ∀ n a, a.size ≤ n → K.valid g a = true → encode (decode a) = a := by
    intro n
    induction n with
    | zero => intro a ha _; have hp := StagedBH.Term.sizePos a; omega
    | succ n ih =>
      intro a hsize hv
      have st := K.validStage hv
      cases a with
      | omega s i => simp only [StagedBH.Term.stage] at st; subst s; rfl
      | psi s t xs =>
        simp only [StagedBH.Term.stage] at st; subst s
        simp only [decodePsi,encodePsi,List.map_map]
        congr 1
        apply mapSelf
        intro x hx
        have sm := StagedBH.Term.supportSmaller (.psi 0 t xs) x hx
        exact ih x (by omega) (K.validSupport hv hx)
  exact aux _ a (Nat.le_refl _) h

end Term

variable {Label : Type} (K : SingleBH.Config Label)

def valid (g : Nat) (a : Term Label) : Bool := K.valid g (a.encode)
def compare (a b : Term Label) : Ordering := K.compare a.encode b.encode
def level (a : Term Label) : Nat := K.level a.encode

theorem validDecode {g : Nat} {a : StagedBH.Term Label} (h : K.valid g a = true) : valid K g (Term.decode a) = true := by
  simp [valid,Term.encodeDecode K h,h]

theorem compareDecode {g h : Nat} {a b : StagedBH.Term Label} (ha : K.valid g a = true) (hb : K.valid h b = true) :
    compare K (Term.decode a) (Term.decode b) = K.compare a b := by
  simp [compare,Term.encodeDecode K ha,Term.encodeDecode K hb]

#print axioms Term.decodeEncode
#print axioms Term.encodeDecode
#print axioms validDecode
#print axioms compareDecode
end SingleBH.Surface
