import OrderFormation
set_option autoImplicit false
namespace NativeLongAsk.OrderFormation
open NativeLongAsk
/-- Test syntax pool membership directly, without constructing the
doubly-exponential list of all syntax trees. This does not remove or
reorder repeated occurrences in the actual rule pool. -/
def typeMemberFast (g b : Nat) : Nat → Ty → Bool
  | 0,.var i=>decide (i≤b)
  | 0,_=>false
  | _n+1,.var i=>decide (i≤b)
  | n+1,.arr a z=>typeMemberFast g b n a && typeMemberFast g b n z
  | n+1,.all k a=>allowed g k && typeMemberFast g b n a
  | n+1,.lam k a=>allowed g k && typeMemberFast g b n a
  | n+1,.app a z=>typeMemberFast g b n a && typeMemberFast g b n z

theorem typeMemberFastMono (g b n : Nat) (t : Ty) :
    typeMemberFast g b n t=true → typeMemberFast g b (n+1) t=true := by
  induction n generalizing t with
  | zero=>cases t <;> simp [typeMemberFast]
  | succ n ih =>
    cases t <;> simp only [typeMemberFast,Bool.and_eq_true] <;>
      intro h <;> first | exact h | exact ⟨ih _ h.1,ih _ h.2⟩ | exact ⟨h.1,ih _ h.2⟩

theorem typeMemberFastExact (g b n : Nat) (t : Ty) :
    typeMemberFast g b n t=true ↔ t∈types g b n := by
  induction n generalizing t with
  | zero=>cases t <;> simp [typeMemberFast,types,Nat.lt_succ_iff]
  | succ n ih =>
    have old : t∈types g b n → typeMemberFast g b (n+1) t=true :=
      fun h=>typeMemberFastMono g b n t ((ih t).mpr h)
    cases t <;> simp only [types,List.mem_append,List.mem_flatMap,List.mem_map] <;>
      simp [typeMemberFast,←ih,allowed] at * 
    · cases n <;> simp [typeMemberFast]
    · exact old
    · constructor
      · rintro ⟨⟨x,h,e⟩,ha⟩; exact Or.inr ⟨⟨x,h,e.symm⟩,ha⟩
      · rintro (h|⟨⟨x,h,e⟩,ha⟩)
        · exact old h
        · exact ⟨⟨x,h,e.symm⟩,ha⟩
    · constructor
      · rintro ⟨⟨x,h,e⟩,ha⟩; exact Or.inr ⟨⟨x,h,e.symm⟩,ha⟩
      · rintro (h|⟨⟨x,h,e⟩,ha⟩)
        · exact old h
        · exact ⟨⟨x,h,e.symm⟩,ha⟩
    · exact old

def fitsFast (g b : Nat) (s : Signature) : Bool :=
  signatureOK g s && s.context.length ≤ b && s.kinds.length ≤ b &&
    s.context.all (typeMemberFast g b b) && typeMemberFast g b b s.result

theorem typeMemberFastBool (g b n : Nat) (t : Ty) :
    typeMemberFast g b n t=(types g b n).contains t := by
  apply Bool.eq_iff_iff.mpr
  rw [typeMemberFastExact]
  exact (List.contains_iff_mem).symm

theorem fitsFastExact (g b : Nat) (s : Signature) :
    fitsFast g b s=fits g b s := by
  unfold fitsFast fits
  have h : typeMemberFast g b b = fun a => (types g b b).contains a := funext (typeMemberFastBool g b b)
  rw [h]

def alternativesFast (g b : Nat) (s : Signature) : List (Rule g s) :=
  if fitsFast g b s then
    (rawAlternatives g b s).filterMap fun r =>
      if h : ruleCheck g s r=true then some ⟨r,h⟩ else none
  else []
theorem alternativesFastExact (g b : Nat) (s : Signature) :
    alternativesFast g b s=alternatives g b s := by
  unfold alternativesFast alternatives
  rw [fitsFastExact]

private theorem sumMapConstant {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _=>c)).sum=xs.length*c := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.succ_mul,Nat.add_comm]

theorem poolLengthSucc (g b n : Nat) :
    (types g b (n+1)).length =
      2*(types g b n).length^2+(2*g+3)*(types g b n).length := by
  simp [types,List.length_flatMap,List.length_map,List.length_range,Function.comp_def,sumMapConstant]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul]
  let L:=(types g b n).length
  change L + (L*L + ((g*L+L) + ((g*L+L) + L*L))) = 2*(L*L) + (2*g*L+3*L)
  rw [Nat.mul_assoc 2 g L, Nat.two_mul, Nat.two_mul]
  omega

def poolSize (g b : Nat) : Nat → Nat
  | 0=>b+1
  | n+1=>2*(poolSize g b n)^2+(2*g+3)*poolSize g b n

theorem poolSizeExact (g b n : Nat) :
    poolSize g b n=(types g b n).length := by
  induction n with
  | zero=>simp [poolSize,types]
  | succ n ih=>rw [poolSize,ih,poolLengthSucc]


private theorem getRect {α β γ : Type} (xs : List α) (ys : List β) (f : α→β→γ) (i : Nat) :
    (xs.flatMap fun x=>ys.map (f x))[i]? =
      (xs[i / ys.length]?).bind (fun x=>(ys[i % ys.length]?).map (f x)) := by
  induction xs generalizing i with
  | nil=>simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      have e : (xs.flatMap fun x : α=>([] : List β).map (f x))=[] := by simp
      rw [List.flatMap_cons,List.map_nil,List.nil_append,e]
      simp only [List.getElem?_nil,List.length_nil,Option.map_none]
      cases (x::xs)[i / 0]? <;> rfl
    | cons y ys =>
      let l := (y::ys).length
      have hl:0<l:=by simp [l]
      by_cases h:i<l
      · rw [List.flatMap_cons,List.getElem?_append_left (by simpa [l] using h)]
        rw [List.getElem?_map]
        change (y::ys)[i]?.map (f x) = ((x::xs)[i/l]?).bind _
        rw [Nat.div_eq_of_lt h]
        change _ = ((y::ys)[i%l]?).map (f x)
        rw [Nat.mod_eq_of_lt h]
      · rw [List.flatMap_cons,List.getElem?_append_right (by simpa [l] using Nat.le_of_not_gt h),List.length_map,ih]
        have e : i-l+l=i:=Nat.sub_add_cancel (Nat.le_of_not_gt h)
        have ed : i/l=(i-l)/l+1:= (congrArg (· / l) e.symm).trans (Nat.add_div_right _ hl)
        have em : i%l=(i-l)%l:= (congrArg (· % l) e.symm).trans (Nat.add_mod_right _ _)
        change (xs[(i-l)/l]?).bind (fun a=>(y::ys)[(i-l)%l]?.map (f a)) =
          ((x::xs)[i/l]?).bind (fun a=>(y::ys)[i%l]?.map (f a))
        rw [ed,em]
        rfl

def poolAt (g b : Nat) : Nat→Nat→Option Ty
  | 0,i=>if i≤b then some (.var i) else none
  | n+1,i=>
    let l:=poolSize g b n
    let a:=i-l
    let c:=a-l*l
    let d:=c-(g+1)*l
    let e:=d-(g+1)*l
    if i<l then poolAt g b n i
    else if a<l*l then do
      let x←poolAt g b n (a/l)
      let y←poolAt g b n (a%l)
      return .arr x y
    else if c<(g+1)*l then do
      let x←poolAt g b n (c%l)
      return .all (levelKind (c/l)) x
    else if d<(g+1)*l then do
      let x←poolAt g b n (d%l)
      return .lam (levelKind (d/l)) x
    else if e<l*l then do
      let x←poolAt g b n (e/l)
      let y←poolAt g b n (e%l)
      return .app x y
    else none

private theorem getAppend {α : Type} (xs ys : List α) (i : Nat) :
    (xs++ys)[i]? = if i<xs.length then xs[i]? else ys[i-xs.length]? := by
  split
  next h=>exact List.getElem?_append_left h
  next h=>exact List.getElem?_append_right (Nat.le_of_not_gt h)

private theorem rectLength {α β γ : Type} (xs : List α) (ys : List β) (f : α→β→γ) :
    (xs.flatMap fun x=>ys.map (f x)).length=xs.length*ys.length := by
  simp [List.length_flatMap,List.length_map,sumMapConstant]

theorem poolSizePositive (g b n : Nat) : 0<poolSize g b n := by
  induction n with
  | zero=>simp [poolSize]
  | succ n ih=>
    rw [poolSize]
    exact Nat.add_pos_right _ (Nat.mul_pos (by omega) ih)

theorem poolAtExact (g b n i : Nat) :
    poolAt g b n i=(types g b n)[i]? := by
  induction n generalizing i with
  | zero=>
    simp only [poolAt,types,List.getElem?_map]
    split
    next h=>rw [List.getElem?_range (by omega : i<b+1)];rfl
    next h=>rw [List.getElem?_eq_none (by simp;omega : (List.range (b+1)).length≤i)];rfl
  | succ n ih =>
    let l := poolSize g b n
    have hl:0<l:=poolSizePositive g b n
    have he:(types g b n).length=l:=(poolSizeExact g b n).symm
    simp only [poolAt,types,List.append_assoc,getAppend,rectLength,List.length_map,List.length_range,he]
    split
    next h=>exact ih i
    next h=>
      split
      next h' =>
        rw [getRect,he,←ih,←ih]
        cases poolAt g b n ((i-l)/l) <;> cases poolAt g b n ((i-l)%l) <;> rfl
      next h'=>
        split
        next h'' =>
          rw [getRect,he,List.getElem?_map,List.getElem?_range ((Nat.div_lt_iff_lt_mul hl).mpr h''),←ih]
          cases poolAt g b n ((i-l-l*l)%l) <;> rfl
        next h'' =>
          split
          next h''' =>
            rw [getRect,he,List.getElem?_map,List.getElem?_range ((Nat.div_lt_iff_lt_mul hl).mpr h'''),←ih]
            cases poolAt g b n ((i-l-l*l-(g+1)*l)%l) <;> rfl
          next h''' =>
            rw [getRect,he]
            split
            next he' =>
              rw [←ih,←ih]
              cases poolAt g b n ((i-l-l*l-(g+1)*l-(g+1)*l)/l) <;>
                cases poolAt g b n ((i-l-l*l-(g+1)*l-(g+1)*l)%l) <;> rfl
            next he' =>
              rw [List.getElem?_eq_none (by rw [he];exact Nat.le_of_not_gt (fun e=>he' ((Nat.div_lt_iff_lt_mul hl).mp e)))]
              rfl


def rawFront (s : Signature) : List Shape :=
  (List.range s.context.length).map Shape.var ++
  (match s.result with | .arr a c => [.lam a c] | _ => [])
def rawMiddle (s : Signature) : List Shape :=
  match s.result with | .all k c => [.gen k c] | _ => []

def rawAt (g b : Nat) (s : Signature) (i : Nat) : Option Shape :=
  let l:=poolSize g b b
  let a:=i-(rawFront s).length
  let c:=a-l
  let d:=c-(rawMiddle s).length
  let e:=d-(g+1)*(l*l)
  if i<(rawFront s).length then (rawFront s)[i]?
  else if a<l then (poolAt g b b a).map Shape.app
  else if c<(rawMiddle s).length then (rawMiddle s)[c]?
  else if d<(g+1)*(l*l) then do
    let p←poolAt g b b ((d%(l*l))/l)
    let q←poolAt g b b ((d%(l*l))%l)
    return .spec (levelKind (d/(l*l))) p q
  else (poolAt g b b e).map Shape.conv

private theorem specMapEq (ks : List Kind) (p : List Ty) :
    (ks.flatMap fun k=>p.flatMap fun c=>p.map fun a=>.spec k c a) =
      (ks.flatMap fun k=>(p.flatMap fun c=>p.map fun a=>(c,a)).map
        (fun v=>Shape.spec k v.1 v.2)) := by
  simp [List.map_flatMap,List.map_map,Function.comp_def]

theorem rawAtExact (g b : Nat) (s : Signature) (i : Nat) :
    rawAt g b s i=(rawAlternatives g b s)[i]? := by
  let l:=poolSize g b b
  have hl:0<l:=poolSizePositive g b b
  have he:(types g b b).length=l:=(poolSizeExact g b b).symm
  have hll:0<l*l:=Nat.mul_pos hl hl
  have er : rawAlternatives g b s=
      rawFront s ++ (types g b b).map Shape.app ++ rawMiddle s ++
      ((List.range (g+1)).map levelKind).flatMap
        (fun k=>((types g b b).flatMap fun c=>(types g b b).map fun a=>(c,a)).map
          (fun v=>Shape.spec k v.1 v.2)) ++ (types g b b).map Shape.conv := by
    unfold rawAlternatives rawFront rawMiddle
    dsimp only
    rw [specMapEq]
    rfl
  rw [er]
  simp only [rawAt,List.append_assoc,getAppend,List.length_map,rectLength,List.length_range,he]
  split
  next h=>rfl
  next h =>
    split
    next h' =>rw [List.getElem?_map,poolAtExact]
    next h' =>
      split
      next h''=>rfl
      next h''=>
        split
        next h'''=>
          rw [getRect,rectLength,he,List.getElem?_map,List.getElem?_range ((Nat.div_lt_iff_lt_mul hll).mpr h'''),
            getRect,he,←poolAtExact,←poolAtExact]
          cases poolAt g b b (((i-(rawFront s).length-l-(rawMiddle s).length)%(l*l))/l) <;>
            cases poolAt g b b (((i-(rawFront s).length-l-(rawMiddle s).length)%(l*l))%l) <;> rfl
        next h''' =>rw [List.getElem?_map,poolAtExact]


def rawSlice (g b : Nat) (s : Signature) (start : Nat) : Nat→List Shape
  | 0=>[]
  | n+1=>
    match rawAt g b s start with
    | none=>[]
    | some r=>r::rawSlice g b s (start+1) n

theorem rawSliceExact (g b : Nat) (s : Signature) (start count : Nat) :
    rawSlice g b s start count=((rawAlternatives g b s).drop start).take count := by
  induction count generalizing start with
  | zero=>simp [rawSlice]
  | succ n ih =>
    rw [rawSlice,rawAtExact]
    have h : (rawAlternatives g b s)[start]?=((rawAlternatives g b s).drop start)[0]? := by
      simp [List.getElem?_drop]
    rw [h]
    have hd : (rawAlternatives g b s).drop (start+1)=((rawAlternatives g b s).drop start).drop 1 := by
      rw [List.drop_drop]
    cases e : (rawAlternatives g b s).drop start with
    | nil=>rfl
    | cons r rs =>
      simp [ih,hd,e]

/-- At most count raw entries are inspected, and every retained rule
is exactly checked by the original rule checker. This is a bounded
slice of raw alternatives, not a claimed complete stage. -/
def checkedRawSlice (g b : Nat) (s : Signature) (start count : Nat) : List (Rule g s) :=
  if fitsFast g b s then (rawSlice g b s start count).filterMap fun r=>
    if h:ruleCheck g s r=true then some ⟨r,h⟩ else none
  else []

theorem checkedRawSliceExact (g b : Nat) (s : Signature) (start count : Nat) :
    checkedRawSlice g b s start count =
      if fits g b s then (((rawAlternatives g b s).drop start).take count).filterMap
        (fun r=>if h:ruleCheck g s r=true then some ⟨r,h⟩ else none)
      else [] := by
  rw [checkedRawSlice,rawSliceExact,fitsFastExact]

#print axioms rawSliceExact
#print axioms checkedRawSliceExact
#print axioms rawAtExact
#print axioms poolAtExact
#print axioms getRect
#print axioms poolSizeExact
#print axioms alternativesFastExact
#print axioms poolLengthSucc
#print axioms typeMemberFastExact
#print axioms fitsFastExact
end NativeLongAsk.OrderFormation
