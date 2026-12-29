import SourceProofTransport.Source.StockScopedDescChildren
import SourceProofTransport.Source.StockDiagonalSetRefuteShape
import SourceProofTransport.Source.StockNatExposurePass

/-! All actual fresh sorts use the same signed source aperture. The four
first diagonal jobs seed the closed finite rank-decreasing read family. -/
namespace StockExtClosedGrammar
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockBucketOrderedFill
open StockDiagonalOpeningPoint StockDiagonalOpenIff StockDiagonalMoveTwo
open StockScopedDescMove StockScopedDescChildren

theorem pointCode {k : Nat} {t : SortTy} {x y b : E} {q : Desc} {C : Br}
    (h : Scoped k t C 0 q b b) :
    Code k (aperture (.guard t b) t x b y b (q.raise 1) .good (afterPoint t x y b C)) := by
  let j := aperture (.guard t b) t x b y b (q.raise 1) .good (afterPoint t x y b C)
  let D := afterPoint t x y b C
  have first : Scoped k t D 0 (q.raise 1) b b :=
    raiseScopes h [pos (.arr (.guard t b) (E.iff (.ap x b) (.ap y b)))]
  have second : Scoped k t j.roof 0 j.d b b :=
    raiseScopes first [neg (.guard t b),neg (.conj (.guard t b) (.neg (E.iff (.ap x b) (.ap y b))))]
  have goalGood : goal t .good b b = some (.guard t b) := by cases t <;> simp [goal,E.guard]
  exact ⟨b,b,.guard t b,second,goalGood,rfl⟩

theorem prefixFirst (t : SortTy) (x y a b : E) (rev : Bool) (C : Br) :
    ∃ P, afterFirst t x y a b rev C = P++C := by
  refine ⟨afterFirst t x y a b rev [],?_⟩
  cases rev <;> rfl

theorem jobsCode {k : Nat} {t : SortTy} {x y a b : E} {q : Desc} {C : Br}
    (h : Scoped k t C 0 q a b) (rev : Bool) :
    ∀ r ∈ jobs t x y a b q rev C, r.sort = t ∧ Code k r := by
  have self : Scoped k t C 0 (there q) b b := .trans (.sym h) h
  cases rev
  · let D := afterFirst t x y a b false C
    have rh : Scoped k t D 0 ((there q).raise (D.length-C.length)) b b :=
      scopeAfter self (prefixFirst t x y a b false C)
    intro r at'
    rcases List.mem_cons.mp at' with e | z
    · subst r; exact ⟨rfl,openingCode h⟩
    · have e := List.mem_singleton.mp z
      subst r
      exact ⟨rfl,pointCode rh⟩
  · let D := afterFirst t x y a b true C
    have rh : Scoped k t D 0 (q.raise (D.length-C.length)) a b :=
      scopeAfter h (prefixFirst t x y a b true C)
    intro r at'
    rcases List.mem_cons.mp at' with e | z
    · subst r; exact ⟨rfl,pointCode self⟩
    · have e := List.mem_singleton.mp z
      subst r
      exact ⟨rfl,openingCode rh⟩

open StockDiagonalSetRefuteShape in
theorem initial (k : Nat) (s : SortTy) (C : Br) (fit : s.level < k)
    (wf : well k (StockExtPrepareOne.single s C).roof = true) :
    ∃ sk, prepare k (StockExtPrepareOne.single s C) = some sk ∧
      Shape k (.set s : SortTy).level (StockExtPrepareOne.single s C).roof sk (four s C) ∧
      ∀ r ∈ four s C, r.sort = s ∧ Code k r ∧ well k r.roof = true := by
  obtain ⟨sk,eq,shape⟩ := exactFour s C fit
  have aOK : OK k [] (a s C) (.obj s.level) := .p fit
  have bOK : OK k [] (b s C) (.obj s.level) := .p fit
  have hl : Scoped k s (L s C) 0 (q s C) (a s C) (b s C) := .read aOK bOK rfl
  have hr : Scoped k s (R s C) 0 (q s C) (a s C) (b s C) := .read aOK bOK rfl
  refine ⟨sk,eq,shape,?_⟩
  intro r m
  have below := (List.mem_append.mp m).elim (jobsCode hl false r) (jobsCode hr true r)
  exact ⟨below.1,below.2,StockShapeWell.each shape wf r m⟩

theorem natScope {k : Nat} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (h : Scoped k .nat C off d x y) :
    ∀ {D : Br} {i : Nat}, Between C D off i → Nonempty (StockNatExposurePass.Pass k D d i x y) := by
  induction h with
  | read tx ty at' =>
    intro D i h
    exact ⟨.read (h.keep at') tx ty⟩
  | sym _ ih =>
    intro D i h
    obtain ⟨p⟩ := ih h
    exact ⟨p.sym⟩
  | trans _ _ il ir =>
    intro D i h
    obtain ⟨p⟩ := il h
    have e : Between C (p.before++D) off (i+p.before.length) := by
      have q := h.extend (F := p.before++D) ⟨p.before,rfl⟩
      simpa only [List.length_append,Nat.add_sub_cancel] using q
    obtain ⟨q⟩ := ir e
    exact ⟨p.trans q⟩

theorem exactGround {k : Nat} {r : Request} (h : 1 < k) (wf : well k r.roof = true)
    (p : Code k r) (sort : r.sort = .nat) :
    TypedRequest k r ∧ ∃ t, StockBucketTinyProof.NatPremises k r t := by
  obtain ⟨x,y,G,S,goal',loc⟩ := p
  have A : Scoped k .nat r.roof 0 r.d x y := sort ▸ S
  have B : goal .nat r.mode x y = some G := sort ▸ goal'
  obtain ⟨d⟩ := natScope A (Between.refl _ _)
  exact StockNatExposurePass.preparePass h sort (ends A) B wf loc d (typed A).1 (typed A).2

end StockExtClosedGrammar
