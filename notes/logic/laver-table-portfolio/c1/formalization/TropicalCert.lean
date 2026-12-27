import Lean
namespace TropicalCert
abbrev Mon := List Int
abbrev Poly := List Mon
def monAdd : Mon → Mon → Mon
  | [],b => b
  | a,[] => a
  | a::as,b::bs => (a+b)::monAdd as bs
def monEval : Mon → List Int → Int
  | [],_ => 0
  | _,[] => 0
  | a::as,x::xs => a*x + monEval as xs
theorem monEval_add (a b : Mon) (xs : List Int) :
    monEval (monAdd a b) xs = monEval a xs + monEval b xs := by
  induction a generalizing b xs with
  | nil => simp [monAdd,monEval]
  | cons a as ih =>
    cases b with
    | nil => simp [monAdd,monEval]
    | cons b bs =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [monAdd,monEval,ih,Int.add_mul]
        omega

def om (a b : Option Int) : Option Int :=
  match a,b with
  | none,b => b
  | a,none => a
  | some x,some y => some (max x y)
def oa (a b : Option Int) : Option Int :=
  match a,b with
  | some x,some y => some (x+y)
  | _,_ => none

theorem om_assoc (a b c : Option Int) : om (om a b) c=om a (om b c) := by
  cases a <;> cases b <;> cases c <;> simp [om] <;> omega
theorem oa_dist (a b c : Option Int) : oa (om a b) c=om (oa a c) (oa b c) := by
  cases a <;> cases b <;> cases c <;> simp [oa,om] <;> omega
theorem oa_dist_right (a b c : Option Int) : oa a (om b c)=om (oa a b) (oa a c) := by
  cases a <;> cases b <;> cases c <;> simp [oa,om] <;> omega

def polyEval (xs : List Int) : Poly → Option Int
  | [] => none
  | m::ms => om (some (monEval m xs)) (polyEval xs ms)

def cross (a b : Poly) : Poly := a.flatMap fun m => b.map (monAdd m)

theorem polyEval_append (xs : List Int) (a b : Poly) :
    polyEval xs (a++b) = om (polyEval xs a) (polyEval xs b) := by
  induction a with
  | nil => rfl
  | cons m ms ih =>
    change om (some (monEval m xs)) (polyEval xs (ms++b)) =
      om (om (some (monEval m xs)) (polyEval xs ms)) (polyEval xs b)
    rw [ih,om_assoc]

theorem polyEval_map (xs : List Int) (m : Mon) (b : Poly) :
    polyEval xs (b.map (monAdd m)) =
      oa (some (monEval m xs)) (polyEval xs b) := by
  induction b with
  | nil => rfl
  | cons n ns ih =>
    change om (some (monEval (monAdd m n) xs)) (polyEval xs (ns.map (monAdd m))) =
      oa (some (monEval m xs)) (om (some (monEval n xs)) (polyEval xs ns))
    rw [monEval_add,ih,oa_dist_right]
    rfl

theorem polyEval_cross (xs : List Int) (a b : Poly) :
    polyEval xs (cross a b)=oa (polyEval xs a) (polyEval xs b) := by
  induction a with
  | nil => rfl
  | cons m ms ih =>
    change polyEval xs (b.map (monAdd m) ++ cross ms b) =
      oa (om (some (monEval m xs)) (polyEval xs ms)) (polyEval xs b)
    rw [polyEval_append,polyEval_map,ih,oa_dist]

theorem polyEval_some (xs : List Int) (a : Poly) (h : a≠[]) :
    ∃ v, polyEval xs a=some v := by
  cases a with
  | nil => contradiction
  | cons m ms =>
    unfold polyEval
    cases he : polyEval xs ms <;> simp [om]

theorem polyEval_bound (xs : List Int) {a : Poly} {v : Int}
    (h : polyEval xs a=some v) (m : Mon) (hm : m∈a) : monEval m xs≤v := by
  induction a generalizing v with
  | nil => contradiction
  | cons n ns ih =>
    simp only [polyEval] at h
    cases he : polyEval xs ns with
    | none =>
      simp [om,he] at h
      rcases List.mem_cons.mp hm with e | hm
      · subst n
        omega
      · have hn : ns≠[] := fun hz => by simp [hz] at hm
        obtain ⟨k,hk⟩ := polyEval_some xs ns hn
        rw [he] at hk
        contradiction
    | some k =>
      simp [om,he] at h
      rcases List.mem_cons.mp hm with e | hm
      · subst n
        omega
      · have hv := ih he hm
        omega

theorem polyEval_witness (xs : List Int) {a : Poly} {v : Int} (h : polyEval xs a=some v) :
    ∃ m, m∈a ∧ monEval m xs=v := by
  induction a generalizing v with
  | nil => contradiction
  | cons n ns ih =>
    simp only [polyEval] at h
    cases he : polyEval xs ns with
    | none =>
      simp [om,he] at h
      exact ⟨n,by simp,h⟩
    | some k =>
      simp [om,he] at h
      by_cases hc : monEval n xs≤k
      · obtain ⟨m,hm,hev⟩ := ih he
        exact ⟨m,List.mem_cons_of_mem _ hm,by omega⟩
      · exact ⟨n,by simp,by omega⟩

-- Radix-5 self-delimiting monomial codes. The final sentinel 1
-- distinguishes list length; no collisions on digits 0 through 4.
def goodMon : Mon → Bool
  | [] => true
  | x::xs => decide (0≤x ∧ x<5) && goodMon xs

def code : Mon → Nat
  | [] => 1
  | x::xs => x.toNat + 5*code xs
theorem code_pos (a : Mon) : 0<code a := by
  induction a with
  | nil => decide
  | cons x xs ih => simp [code]; omega

theorem code_injective {a b : Mon} (ha : goodMon a=true) (hb : goodMon b=true)
    (h : code a=code b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have hp := code_pos ys
      simp [code] at h
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have hp := code_pos xs
      simp [code] at h
      omega
    | cons y ys =>
      have hax : (0≤x ∧ x<5) ∧ goodMon xs=true := by simpa [goodMon] using ha
      have hby : (0≤y ∧ y<5) ∧ goodMon ys=true := by simpa [goodMon] using hb
      have hcode : x.toNat + 5*code xs=y.toNat+5*code ys := h
      have hxt : x.toNat<5 := by omega
      have hyt : y.toNat<5 := by omega
      have hxy : x=y := by omega
      have ht : code xs=code ys := by omega
      rw [hxy,ih hax.2 hby.2 ht]

def supportBits : Poly → Nat
  | [] => 0
  | a::as => (1 <<< code a) ||| supportBits as

theorem bit_membership (i : Nat) (a : Poly) :
    (supportBits a).testBit i=true ↔ ∃ m, m∈a ∧ code m=i := by
  induction a with
  | nil => simp [supportBits]
  | cons m ms ih =>
    simp [supportBits,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons]

def supportEq (a b : Poly) : Bool :=
  a.all goodMon && b.all goodMon && (supportBits a == supportBits b)

theorem support_sound {a b : Poly} (h : supportEq a b=true) (xs : List Int) :
    polyEval xs a=polyEval xs b := by
  have hh : (∀ m, m∈a → goodMon m=true) ∧
      (∀ m, m∈b → goodMon m=true) ∧ supportBits a=supportBits b := by
    simpa [supportEq,List.all_eq_true,Bool.and_assoc] using h
  have hf : ∀ (p q : Poly), (∀ m, m∈p → goodMon m=true) →
      (∀ m, m∈q → goodMon m=true) → supportBits p=supportBits q →
      ∀ m, m∈p → m∈q := by
    intro p q hp hq he m hm
    have ht : (supportBits p).testBit (code m)=true :=
      (bit_membership _ _).mpr ⟨m,hm,rfl⟩
    rw [he] at ht
    obtain ⟨n,hn,hnc⟩ := (bit_membership _ _).mp ht
    have hmn := code_injective (hq n hn) (hp m hm) hnc
    rwa [hmn] at hn
  have hs : (∀ m, m∈a → m∈b) ∧ (∀ m, m∈b → m∈a) :=
    ⟨hf a b hh.1 hh.2.1 hh.2.2,hf b a hh.2.1 hh.1 hh.2.2.symm⟩
  cases ea : polyEval xs a with
  | none =>
    cases b with
    | nil => rfl
    | cons m ms =>
      have hm := hs.2 m (by simp)
      have hn : a≠[] := fun hz => by simp [hz] at hm
      obtain ⟨v,hv⟩ := polyEval_some xs a hn
      rw [ea] at hv
      contradiction
  | some va =>
    obtain ⟨m,hm,he⟩ := polyEval_witness xs ea
    have hn : b≠[] := fun hz => by
      have hh := hs.1 m hm
      simp [hz] at hh
    obtain ⟨vb,eb⟩ := polyEval_some xs b hn
    have hab := polyEval_bound xs eb m (hs.1 m hm)
    obtain ⟨n,hn,he'⟩ := polyEval_witness xs eb
    have hba := polyEval_bound xs ea n (hs.2 n hn)
    rw [eb]
    congr 1
    omega

structure Rat where
  num : Poly
  den : Poly
def valid (r : Rat) : Prop := r.num≠[] ∧ r.den≠[]
def evaluate (xs : List Int) (r : Rat) : Int :=
  (polyEval xs r.num).getD 0 - (polyEval xs r.den).getD 0

def radd (a b : Rat) : Rat := ⟨cross a.num b.num,cross a.den b.den⟩
def rneg (a : Rat) : Rat := ⟨a.den,a.num⟩
def rsub (a b : Rat) : Rat := radd a (rneg b)
def rmax (a b : Rat) : Rat :=
  ⟨cross a.num b.den ++ cross b.num a.den,cross a.den b.den⟩
def rmin (a b : Rat) : Rat := rneg (rmax (rneg a) (rneg b))
def rzero : Rat := ⟨[[]],[[]]⟩

theorem eval_add (xs : List Int) {a b : Rat} (ha : valid a) (hb : valid b) :
    evaluate xs (radd a b)=evaluate xs a+evaluate xs b := by
  obtain ⟨an,han⟩ := polyEval_some xs a.num ha.1
  obtain ⟨ad,had⟩ := polyEval_some xs a.den ha.2
  obtain ⟨bn,hbn⟩ := polyEval_some xs b.num hb.1
  obtain ⟨bd,hbd⟩ := polyEval_some xs b.den hb.2
  simp [evaluate,radd,polyEval_cross,han,had,hbn,hbd,oa]
  omega
theorem eval_neg (xs : List Int) (a : Rat) :
    evaluate xs (rneg a) = -(evaluate xs a) := by simp [evaluate,rneg]; omega

theorem eval_sub (xs : List Int) {a b : Rat} (ha : valid a) (hb : valid b) :
    evaluate xs (rsub a b)=evaluate xs a-evaluate xs b := by
  unfold rsub
  rw [eval_add xs ha ⟨hb.2,hb.1⟩,eval_neg]
  omega

theorem eval_max (xs : List Int) {a b : Rat} (ha : valid a) (hb : valid b) :
    evaluate xs (rmax a b)=max (evaluate xs a) (evaluate xs b) := by
  obtain ⟨an,han⟩ := polyEval_some xs a.num ha.1
  obtain ⟨ad,had⟩ := polyEval_some xs a.den ha.2
  obtain ⟨bn,hbn⟩ := polyEval_some xs b.num hb.1
  obtain ⟨bd,hbd⟩ := polyEval_some xs b.den hb.2
  simp [evaluate,rmax,polyEval_cross,polyEval_append,han,had,hbn,hbd,oa,om]
  omega
theorem eval_min (xs : List Int) {a b : Rat} (ha : valid a) (hb : valid b) :
    evaluate xs (rmin a b)=min (evaluate xs a) (evaluate xs b) := by
  unfold rmin
  rw [eval_neg,eval_max xs ⟨ha.2,ha.1⟩ ⟨hb.2,hb.1⟩,eval_neg,eval_neg]
  omega
theorem rzero_eval (xs : List Int) : evaluate xs rzero=0 := rfl

def cert (a b : Rat) : Bool := supportEq (cross a.num b.den) (cross b.num a.den)
theorem cert_sound (xs : List Int) {a b : Rat} (ha : valid a) (hb : valid b) (h : cert a b=true) :
    evaluate xs a=evaluate xs b := by
  obtain ⟨an,han⟩ := polyEval_some xs a.num ha.1
  obtain ⟨ad,had⟩ := polyEval_some xs a.den ha.2
  obtain ⟨bn,hbn⟩ := polyEval_some xs b.num hb.1
  obtain ⟨bd,hbd⟩ := polyEval_some xs b.den hb.2
  have he := support_sound h xs
  rw [polyEval_cross,polyEval_cross,han,had,hbn,hbd] at he
  simp only [oa,Option.some.injEq] at he
  simp only [evaluate,han,had,hbn,hbd,Option.getD_some]
  omega

#print axioms cert_sound

def factorCert (a b : Rat) (g : Poly) : Bool :=
  supportEq a.num (cross b.num g) && supportEq a.den (cross b.den g)

theorem factor_sound (xs : List Int) {a b : Rat} {g : Poly}
    (hb : valid b) (hg : g≠[]) (h : factorCert a b g=true) :
    evaluate xs a=evaluate xs b := by
  have hs : supportEq a.num (cross b.num g)=true ∧
      supportEq a.den (cross b.den g)=true := by simpa [factorCert] using h
  have hn := support_sound hs.1 xs
  have hd := support_sound hs.2 xs
  obtain ⟨bn,hbn⟩ := polyEval_some xs b.num hb.1
  obtain ⟨bd,hbd⟩ := polyEval_some xs b.den hb.2
  obtain ⟨v,hv⟩ := polyEval_some xs g hg
  rw [polyEval_cross,hbn,hv] at hn
  rw [polyEval_cross,hbd,hv] at hd
  simp [evaluate,hn,hd,hbn,hbd,oa]
  omega

#print axioms factor_sound
end TropicalCert

