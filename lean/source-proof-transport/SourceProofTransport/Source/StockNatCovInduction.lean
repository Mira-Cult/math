import SourceProofTransport.Source.StockNatCovBinders

/-! Ordinal-free, literal formula induction for the actual covariance
preparer. The certificate contains only atomic readiness and typed
local guards, never a complete covariance result or a proof of Ind. -/
namespace StockNatCovInduction
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget StockGroundSource
open StockNatMatrixCov StockNatCovBinders
open StockNatCovGeometry (Valid)
open StockLinkedNumberTotal (memAt)

structure Ports (H : Frame) (f : Fm) (C : Br) (i j : Nat) : Prop where
  a : C[i]? = some (pos (form H.namesL f))
  b : C[j]? = some (neg (form H.namesR f))

theorem Ports.left {H f C i j} (h : Ports H f C i j) :
    atPort C i (pos (form H.namesL f)) = true := decide_eq_true h.a
theorem Ports.right {H f C i j} (h : Ports H f C i j) :
    atPort C j (neg (form H.namesR f)) = true := decide_eq_true h.b

def l (H : Frame) (a : Fm) := form H.namesL a
def r (H : Frame) (a : Fm) := form H.namesR a
def andRoof (H : Frame) (a b : Fm) (C : Br) := pos (l H a)::pos (l H b)::C
def impRoof (H : Frame) (a b : Fm) (C : Br) :=
  pos (r H a)::pos (.neg (r H b))::pos (.conj (r H a) (.neg (r H b)))::
    neg (.conj (l H a) (.neg (l H b)))::C
def orRoof (H : Frame) (a b : Fm) (C : Br) :=
  pos (.neg (r H a))::pos (.neg (r H b))::pos (.conj (.neg (r H a)) (.neg (r H b)))::
    neg (.conj (.neg (l H a)) (.neg (l H b)))::C
def allL (H : Frame) (s : SortTy) (a : Fm) := form (enter H.namesL s) a
def allR (H : Frame) (s : SortTy) (a : Fm) := form (enter H.namesR s) a
def ae (H : Frame) (s : SortTy) (a : Fm) (C : Br) := allCut s (allL H s a) (allR H s a) C
def ee (H : Frame) (s : SortTy) (a : Fm) (C : Br) := exCut s (allL H s a) (allR H s a) C
def aName (s : SortTy) (C : Br) := E.p s.level (bound C)
def eName (H : Frame) (s : SortTy) (a : Fm) (C : Br) :=
  E.p s.level (bound (neg (.all s.level (.neg (.conj (.guard s (.slot 0)) (allL H s a))))::C))

def Anchor (k : Nat) (H : Frame) (s : SortTy) (w : E) : Prop :=
  s.level < k ∧ OK k [] (.guard s w) .fm ∧
  (∀ t i, ClosedAt 0 (H.namesL t i)) ∧ (∀ t i, ClosedAt 0 (H.namesR t i))

inductive Cap (k : Nat) : Frame → Fm → Br → Prop where
  | bot {H C} : Cap k H .bot C
  | eqNat {H a b C} :
    (∃ p, natEquality H a b C = some p ∧ Valid k C p) → Cap k H (.eqN a b) C
  | memNat {H a j C} :
    (∃ p, natMember H a j C = some p ∧ Valid k C p) → Cap k H (.memN a j) C
  | eqStill {H s x y C} :
    (∀ a b, s = SortTy.nat → x = Tm.num a → y = Tm.num b → False) →
    l H (.eq s x y) = r H (.eq s x y) → OK k [] (l H (.eq s x y)) .fm → Cap k H (.eq s x y) C
  | memStill {H s x y C} :
    (∀ a j, s = SortTy.nat → x = Tm.num a → y = Tm.setVar SortTy.nat j → False) →
    l H (.mem s x y) = r H (.mem s x y) → OK k [] (l H (.mem s x y)) .fm → Cap k H (.mem s x y) C
  | neg {H a C} : Cap k H.rev a (pos (r H a)::neg (l H a)::C) → Cap k H (.neg a) C
  | conj {H a b C} :
    Cap k H a (neg (r H a)::andRoof H a b C) →
    Cap k H b (neg (r H b)::andRoof H a b C) → Cap k H (.and a b) C
  | imp {H a b C} :
    Cap k H.rev a (neg (l H a)::impRoof H a b C) →
    Cap k H b (neg (r H b)::pos (l H b)::neg (.neg (l H b))::impRoof H a b C) → Cap k H (.imp a b) C
  | disj {H a b C} :
    Cap k H a (neg (r H a)::pos (l H a)::neg (.neg (l H a))::orRoof H a b C) →
    Cap k H b (neg (r H b)::pos (l H b)::neg (.neg (l H b))::orRoof H a b C) → Cap k H (.or a b) C
  | all {H s a C} : Anchor k H s (aName s C) →
    Cap k (H.enter s (aName s C) (ae H s a C) 5) a (ae H s a C) → Cap k H (.all s a) C
  | ex {H s a C} : Anchor k H s (eName H s a C) →
    Cap k (H.enter s (eName H s a C) (ee H s a C) 4) a (ee H s a C) → Cap k H (.ex s a) C

theorem allPorts {k : Nat} {H : Frame} {s : SortTy} {f : Fm} {C : Br}
    (h : Anchor k H s (aName s C)) :
    Ports (H.enter s (aName s C) (ae H s f C) 5) f (ae H s f C) 0 4 := by
  have el := formOpen H.namesL h.2.2.1 s (aName s C) trivial f
  have er := formOpen H.namesR h.2.2.2 s (aName s C) trivial f
  rw [← pushEq] at el er
  constructor
  · change some (pos (E.plug (aName s C) 0 (allL H s f))) = some (pos _)
    exact congrArg (fun a => some (pos a)) el
  · change some (neg (E.plug (aName s C) 0 (allR H s f))) = some (neg _)
    exact congrArg (fun a => some (neg a)) er

theorem exPorts {k : Nat} {H : Frame} {s : SortTy} {f : Fm} {C : Br}
    (h : Anchor k H s (eName H s f C)) :
    Ports (H.enter s (eName H s f C) (ee H s f C) 4) f (ee H s f C) 5 0 := by
  have el := formOpen H.namesL h.2.2.1 s (eName H s f C) trivial f
  have er := formOpen H.namesR h.2.2.2 s (eName H s f C) trivial f
  rw [← pushEq] at el er
  constructor
  · change some (pos (E.plug (eName H s f C) 0 (allL H s f))) = some (pos _)
    exact congrArg (fun a => some (pos a)) el
  · change some (neg (E.plug (eName H s f C) 0 (allR H s f))) = some (neg _)
    exact congrArg (fun a => some (neg a)) er

theorem prepared {k : Nat} {H : Frame} {f : Fm} {C : Br} (h : Cap k H f C) :
    ∀ {i j : Nat}, Ports H f C i j → ∃ p, prepare H f C i j = some p ∧ Valid k C p := by
  induction h with
  | bot =>
    intro i j z
    refine ⟨ready .bot,?_,.ready (decide_eq_true (memAt z.a))⟩
    simp [prepare.eq_1,z.left,z.right]
  | eqNat h =>
    intro i j z
    obtain ⟨p,e,hp⟩ := h
    simp only [Fm.eqN] at z ⊢
    exact ⟨p,by simp [prepare.eq_2,z.left,z.right,e],hp⟩
  | memNat h =>
    intro i j z
    obtain ⟨p,e,hp⟩ := h
    simp only [Fm.memN] at z ⊢
    exact ⟨p,by simp [prepare.eq_3,z.left,z.right,e],hp⟩
  | eqStill apart equal ty =>
    intro i j z
    have minus := memAt z.b
    simp only [l,r] at equal
    rw [← equal] at minus
    refine ⟨_,?_,StockNatCovGeometry.identity ty (memAt z.a) minus⟩
    rw [prepare.eq_4 _ _ _ _ _ _ _ apart,z.left,z.right]
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false,ite_eq_left equal] <;> rfl
  | memStill apart equal ty =>
    intro i j z
    have minus := memAt z.b
    simp only [l,r] at equal
    rw [← equal] at minus
    refine ⟨_,?_,StockNatCovGeometry.identity ty (memAt z.a) minus⟩
    rw [prepare.eq_5 _ _ _ _ _ _ _ apart,z.left,z.right]
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false,ite_eq_left equal] <;> rfl
  | neg hh ih =>
    intro i j z
    obtain ⟨p,eq,hp⟩ := ih (i := 0) (j := 1) ⟨rfl,rfl⟩
    refine ⟨_,?_,StockNatCovGeometry.preparedNeg (memAt z.a) (memAt z.b) hp⟩
    simp only [l,r] at eq
    simp [prepare.eq_6,z.left,z.right,eq,bind,Option.bind]
  | conj ha hb il ir =>
    intro i j z
    obtain ⟨p,ep,hp⟩ := il (i := 1) (j := 0) ⟨rfl,rfl⟩
    obtain ⟨q,eq,hq⟩ := ir (i := 2) (j := 0) ⟨rfl,rfl⟩
    refine ⟨_,?_,StockNatCovGeometry.preparedAnd (memAt z.a) (memAt z.b) hp hq⟩
    simp only [andRoof,l,r] at ep eq
    simp [prepare.eq_7,z.left,z.right,ep,eq,bind,Option.bind]
  | imp ha hb il ir =>
    intro i j z
    obtain ⟨p,ep,hp⟩ := il (i := 1) (j := 0) ⟨rfl,rfl⟩
    obtain ⟨q,eq,hq⟩ := ir (i := 1) (j := 0) ⟨rfl,rfl⟩
    refine ⟨_,?_,StockNatCovGeometry.preparedImp (memAt z.a) (memAt z.b) hp hq⟩
    simp only [impRoof,l,r] at ep eq
    simp [prepare.eq_8,z.left,z.right,ep,eq,bind,Option.bind]
  | disj ha hb il ir =>
    intro i j z
    obtain ⟨p,ep,hp⟩ := il (i := 1) (j := 0) ⟨rfl,rfl⟩
    obtain ⟨q,eq,hq⟩ := ir (i := 1) (j := 0) ⟨rfl,rfl⟩
    refine ⟨_,?_,StockNatCovGeometry.preparedOr (memAt z.a) (memAt z.b) hp hq⟩
    simp only [orRoof,l,r] at ep eq
    simp [prepare.eq_9,z.left,z.right,ep,eq,bind,Option.bind]
  | all typed ch ih =>
    intro i j z
    obtain ⟨p,eq,hp⟩ := ih (allPorts typed)
    refine ⟨_,?_,allShape typed.1 (memAt z.a) (memAt z.b) typed.2.1 hp⟩
    simp only [ae,allCut,aName,allL,allR] at eq
    simp [prepare.eq_10,z.left,z.right,eq,bind,Option.bind]
  | ex typed ch ih =>
    intro i j z
    obtain ⟨p,eq,hp⟩ := ih (exPorts typed)
    refine ⟨_,?_,exShape typed.1 (memAt z.a) (memAt z.b) typed.2.1 hp⟩
    simp only [ee,exCut,eName,allL,allR,List.cons_append,List.nil_append] at eq
    simp [prepare.eq_11,z.left,z.right,eq,bind,Option.bind]

theorem serves {k : Nat} {H : Frame} {f : Fm} {C : Br} {i j : Nat}
    (hk : 1 < k) (wf : well k C = true) (h : Cap k H f C) (ports : Ports H f C i j) :
    ∃ p t, prepare H f C i j = some p ∧ solve k C p = some t ∧ t.audit k C = true := by
  obtain ⟨p,eq,cert⟩ := prepared h ports
  obtain ⟨t,ans,aud⟩ := StockNatPlanShape.full hk wf cert
  exact ⟨p,t,eq,ans,aud⟩

end StockNatCovInduction
