import SourceProofTransport.Source.StockNatExposurePass

/-! Decidable, pure, bounded lexical header preparation for the generated
Nat Read/Sym/Trans subgrammar. It never invokes Number/Tree checking. -/
namespace StockNatExposurePrepare
open Z3Source RichGentzen RichGentzen.Signed StockSealedRelationTermSelf
open StockNatExposurePass StockBucketOrderedFill StockBucketTinyProof

structure Out (k : Nat) (C : Br) (d : Desc) (i : Nat) where
  x : E
  y : E
  tyX : OK k [] x (.obj 0)
  tyY : OK k [] y (.obj 0)
  ends : d.ends = some (x,y)
  checked : Pass k C d i x y

def build (k : Nat) (C : Br) (d : Desc) (off : Nat) : Option (Out k C d off) :=
  match d with
  | .read x y i =>
    if hit : C[off+i]? = some (pos (.equality .nat x y)) then
      if tx : x.kind k [] = some (.obj 0) then
        if ty : y.kind k [] = some (.obj 0) then
          let sx := OK.ofCheck tx
          let sy := OK.ofCheck ty
          some ⟨x,y,sx,sy,rfl,Pass.read hit sx sy⟩
        else none
      else none
    else none
  | .sym d =>
    (build k C d off).map fun p =>
      ⟨p.y,p.x,p.tyY,p.tyX,by simp [Desc.ends,p.ends],p.checked.sym⟩
  | .trans d e => do
    let p ← build k C d off
    let q ← build k (p.checked.before++C) e (off+p.checked.before.length)
    if eq : p.y = q.x then
      let w : Pass k (p.checked.before++C) e (off+p.checked.before.length) p.y q.y :=
        Eq.mp (congrArg (fun z => Pass k (p.checked.before++C) e (off+p.checked.before.length) z q.y) eq.symm) q.checked
      pure ⟨p.x,q.y,p.tyX,q.tyY,by simp [Desc.ends,p.ends,q.ends,eq],p.checked.trans w⟩
    else none
  | _ => none
termination_by structural d

def RootHeader (k : Nat) (r : Request) : Prop :=
  r.sort = .nat ∧
  well k r.roof = true ∧
  ∀ x y : E, r.d.ends = some (x,y) →
    ∃ g, goal .nat r.mode x y = some g ∧ r.roof[r.negativePort]? = some (neg g)

/-- Construct checked subordinate material after source-authorized
headers have been reserved: no user- or runtime-supplied Tree premise. -/
theorem compileSome {k : Nat} {r : Request} (fit : 1 < k) (localHeader : RootHeader k r)
    (out : Out k r.roof r.d 0) :
    TypedRequest k r ∧ ∃ p, NatPremises k r p := by
  obtain ⟨g,hg,at'⟩ := localHeader.2.2 out.x out.y out.ends
  exact preparePass fit localHeader.1 out.ends hg localHeader.2.1 at' out.checked out.tyX out.tyY


/-- A cheap header acceptance gate. This does not build or inspect the
material result Tree and explicitly retains literal oriented ports. -/
def header (k : Nat) (r : Request) : Bool :=
  decide (r.sort = .nat) && well k r.roof &&
    match r.d.ends with
    | none => false
    | some (x,y) => match goal .nat r.mode x y with
      | none => false
      | some g => atPort r.roof r.negativePort (neg g)

def licensed (k : Nat) (r : Request) : Bool :=
  header k r && (build k r.roof r.d 0).isSome

theorem headerSound {k : Nat} {r : Request} (h : header k r = true) : RootHeader k r := by
  unfold header at h
  rcases Bool.and_eq_true_iff.mp h with ⟨tags,hit⟩
  rcases Bool.and_eq_true_iff.mp tags with ⟨sort,wf⟩
  refine ⟨of_decide_eq_true sort,wf,?_⟩
  intro x y ends
  rw [ends] at hit
  cases goalEq : goal .nat r.mode x y with
  | none => simp [goalEq] at hit
  | some g =>
    refine ⟨g,rfl,?_⟩
    change (match goal .nat r.mode x y with
      | none => false | some g => atPort r.roof r.negativePort (neg g)) = true at hit
    rw [goalEq] at hit
    exact of_decide_eq_true hit

theorem licensedSome {k : Nat} {r : Request} (fit : 1 < k) (accept : licensed k r = true) :
    TypedRequest k r ∧ ∃ p, NatPremises k r p := by
  obtain ⟨tag,h⟩ := Bool.and_eq_true_iff.mp accept
  exact compileSome fit (headerSound tag) ((build k r.roof r.d 0).get h)

end StockNatExposurePrepare
