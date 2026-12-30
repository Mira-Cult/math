import SourceProofTransport.Source.StockTermFillCost

/-! Exact weighted control fold for the actual signed descriptor move.
No prepared proof or lower answer is needed by profile. -/
namespace StockTermMoveQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermFillCost
open StockLegacyNumericQuote (trees lines)

def holes : Sketch → Nat
  | .ready _ => 0
  | .hole _ => 1
  | .andF _ _ p q => holes p+holes q
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => holes p

structure Meter where
  shells : Nat
  holes : Nat
  lines : Nat
  deriving DecidableEq

def Meter.add (a b : Meter) : Meter := ⟨a.shells+b.shells,a.holes+b.holes,a.lines+b.lines⟩

def meter (p : Sketch) : Meter := ⟨skTrees p,holes p,skLines p⟩

def Constant (k : Continue) (c : Meter) : Prop := ∀ C p, k C = some p → meter p = c

/-- Only the consumed descriptor is visited. q and later roofs can
grow, but not the descriptor branch count at this rank. -/
def profile : Desc → Meter
  | .read .. => ⟨10,1,0⟩
  | .diagonal .. => ⟨19,2,0⟩
  | .sym p => profile p
  | .trans p q => (profile p).add (profile q)
  | _ => ⟨0,0,0⟩

theorem Meter.assoc (a b c : Meter) : a.add (b.add c) = (a.add b).add c := by
  cases a; cases b; cases c; simp [add,Nat.add_assoc]

theorem Meter.comm (a b : Meter) : a.add b = b.add a := by
  cases a; cases b; simp [add,Nat.add_comm]

theorem methodMeter (x a y b : E) {next : Continue} {m : Meter} (Q : Constant next m) :
    Constant (fun C => useMethod x a y b C next) (Meter.add ⟨4,0,0⟩ m) := by
  intro C p h
  unfold useMethod at h
  simp only [bind,Option.bind] at h
  split at h
  · contradiction
  · rename_i q e
    have c := Q _ q e
    have exact := Option.some.inj h
    subst p
    cases c
    simp [meter,Meter.add,impT',skTrees,skLines,holes,trees,lines] <;> omega

theorem iffMeter (z : E) (t : SortTy) (x a y b : E) (q : Desc) (M : Mode) (rev : Bool)
    {next : Continue} {m : Meter} (Q : Constant next m) :
    Constant (fun C => openIff z t x a y b q M rev C next) (Meter.add ⟨8,1,0⟩ m) := by
  intro C p h
  cases r : rev
  all_goals
    simp only [openIff,r,Bool.false_eq_true,ite_true,ite_false,bind,Option.bind] at h
    split at h
    · contradiction
    · rename_i j e
      have c : meter j = Meter.add ⟨4,0,0⟩ m := by
        first | exact methodMeter x a y b Q _ _ e | exact methodMeter y b x a Q _ _ e
      have exact := Option.some.inj h
      subst p
      have ht := congrArg Meter.shells c
      have hh := congrArg Meter.holes c
      have hl := congrArg Meter.lines c
      simp only [meter,Meter.add] at ht hh hl
      simp [meter,Meter.add,impT',skTrees,skLines,holes,ht,hh,hl] <;> omega

theorem openingMeter (t : SortTy) (x y a b : E) (q : Desc) (rev : Bool)
    {next : Continue} {m : Meter} (Q : Constant next m) :
    Constant (fun C => opening t x y a b q rev C next) (Meter.add ⟨10,1,0⟩ m) := by
  intro C p h
  unfold opening at h
  simp only [bind,Option.bind] at h
  split at h
  · contradiction
  · rename_i j e
    have c := iffMeter _ t x a y b (q.raise 2) .relation rev Q _ j e
    have exact := Option.some.inj h
    subst p
    have ht := congrArg Meter.shells c
    have hh := congrArg Meter.holes c
    have hl := congrArg Meter.lines c
    simp only [meter,Meter.add] at ht hh hl
    simp [meter,Meter.add,skTrees,skLines,holes,ht,hh,hl] <;> omega

theorem pointMeter (t : SortTy) (x y b : E) (q : Desc) (rev : Bool)
    {next : Continue} {m : Meter} (Q : Constant next m) :
    Constant (fun C => point t x y b q rev C next) (Meter.add ⟨9,1,0⟩ m) := by
  intro C p h
  unfold point at h
  simp only [bind,Option.bind] at h
  split at h
  · contradiction
  · rename_i j e
    have c := iffMeter _ t x b y b (q.raise 1) .good rev Q _ j e
    have exact := Option.some.inj h
    subst p
    have ht := congrArg Meter.shells c
    have hh := congrArg Meter.holes c
    have hl := congrArg Meter.lines c
    simp only [meter,Meter.add] at ht hh hl
    simp [meter,Meter.add,skTrees,skLines,holes,ht,hh,hl] <;> omega

theorem moveMeter (t : SortTy) (d : Desc) :
    ∀ (off : Nat) (a b : E) (q : Desc) (rev : Bool) {next : Continue} {m : Meter},
      Constant next m → Constant (fun C => move t d off a b q rev C next) ((profile d).add m) := by
  induction d with
  | read x y pos' =>
    intro off a b q rev next m Q C p h
    simp only [move] at h
    split at h
    · exact openingMeter t x y a b q rev Q C p h
    · contradiction
  | natSelf x n =>
    intro off a b q rev next m Q C p h
    simp [move] at h
  | natTermSelf w =>
    intro off a b q rev next m Q C p h
    simp [move] at h
  | natLink x y e n r =>
    intro off a b q rev next m Q C p h
    simp [move] at h
  | diagonal x y g f =>
    intro off a b q rev next m Q C p h
    simp only [move] at h
    split at h
    · let qq := Desc.trans (.sym q) q
      cases rev
      · have tail : Constant (fun D => point t x y b (qq.raise (D.length-C.length)) false D next)
            (Meter.add ⟨9,1,0⟩ m) :=
          fun D j yes => pointMeter t x y b (qq.raise (D.length-C.length)) false Q D j yes
        have e := openingMeter t x x a b q false tail C p h
        rw [Meter.assoc] at e
        exact e
      · have tail : Constant (fun D => opening t x x a b (q.raise (D.length-C.length)) true D next)
            (Meter.add ⟨10,1,0⟩ m) :=
          fun D j yes => openingMeter t x x a b (q.raise (D.length-C.length)) true Q D j yes
        have e := pointMeter t x y b qq true tail C p h
        rw [Meter.assoc] at e
        exact e
    · contradiction
  | sym d ih =>
    intro off a b q rev next m Q C p h
    exact ih off b a (.sym q) (!rev) Q C p (by simpa only [move] using h)
  | trans d e il ir =>
    intro off a b q rev next m Q C p h
    let qq := Desc.trans (.sym q) q
    simp only [move] at h
    cases rev
    · have tail : Constant (fun D => move t e (off+(D.length-C.length)) b b
          (qq.raise (D.length-C.length)) false D next) ((profile e).add m) :=
        fun D j yes => ir _ b b _ false Q D j yes
      have yes := il off a b q false tail C p h
      rw [Meter.assoc] at yes
      exact yes
    · have tail : Constant (fun D => move t d (off+(D.length-C.length)) a b
          (q.raise (D.length-C.length)) true D next) ((profile d).add m) :=
        fun D j yes => il _ a b _ true Q D j yes
      have yes := ir off b b qq true tail C p h
      rw [Meter.assoc,Meter.comm (profile e) (profile d)] at yes
      exact yes

#print axioms moveMeter

end StockTermMoveQuote
