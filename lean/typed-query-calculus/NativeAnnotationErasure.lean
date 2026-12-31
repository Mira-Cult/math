import NativeStreamTrace

/-! Forget type *annotations*, not type abstraction/application
nodes. Thus actual selected private type-beta steps are retained.
The resulting shape is independent of all type renaming and
substitution. Equality of shapes transports exact selected steps
and chronological traces, including their reply labels. -/
namespace NativeQuery.NativeAnnotationErasure
open NativeLongAsk NativeLazyReceipt

inductive Shape where
  | var (i : Nat)
  | lam (b : Shape)
  | app (f x : Shape)
  | gen (b : Shape)
  | spec (f : Shape)
  | ask (f : Shape)
  deriving DecidableEq, Repr

def shape : Term → Shape
  | .var i => .var i
  | .lam _ b => .lam (shape b)
  | .app f x => .app (shape f) (shape x)
  | .gen _ b => .gen (shape b)
  | .spec f _ => .spec (shape f)
  | .ask f => .ask (shape f)

def Shape.ren (r : Nat → Nat) : Shape → Shape
  | .var i => .var (r i)
  | .lam b => .lam (b.ren (upRen r))
  | .app f x => .app (f.ren r) (x.ren r)
  | .gen b => .gen (b.ren r)
  | .spec f => .spec (f.ren r)
  | .ask f => .ask (f.ren r)

def Shape.upSub (s : Nat → Shape) : Nat → Shape
  | 0 => .var 0
  | i+1 => (s i).ren (·+1)

def Shape.sub (s : Nat → Shape) : Shape → Shape
  | .var i => s i
  | .lam b => .lam (b.sub (Shape.upSub s))
  | .app f x => .app (f.sub s) (x.sub s)
  | .gen b => .gen (b.sub s)
  | .spec f => .spec (f.sub s)
  | .ask f => .ask (f.sub s)

theorem shapeRen (t : Term) (r : Nat → Nat) :
    shape (t.ren r) = (shape t).ren r := by
  induction t generalizing r <;> simp [Term.ren,shape,Shape.ren, *]

theorem shapeTyRen (t : Term) (r : Nat → Nat) :
    shape (t.tyRen r) = shape t := by
  induction t generalizing r <;> simp [Term.tyRen,shape, *]

theorem shapeTySub (t : Term) (s : Nat → Ty) :
    shape (t.tySub s) = shape t := by
  induction t generalizing s <;> simp [Term.tySub,shape, *]

theorem shapeSub (t : Term) (s : Nat → Term) :
    shape (t.sub s) = (shape t).sub (shape ∘ s) := by
  induction t generalizing s with
  | var => rfl
  | lam a b ih =>
    simp only [Term.sub,shape,Shape.sub,ih]
    congr
    funext i
    cases i with
    | zero => rfl
    | succ i => exact shapeRen _ _
  | app f x ihf ihx => simp [Term.sub,shape,Shape.sub,ihf,ihx]
  | gen k b ih =>
    simp only [Term.sub,shape,Shape.sub,ih]
    apply congrArg Shape.gen
    apply congrArg (fun z => (shape b).sub z)
    funext i
    exact shapeTyRen _ _
  | spec f a ih => simp [Term.sub,shape,Shape.sub,ih]
  | ask f ih => simp [Term.sub,shape,Shape.sub,ih]

theorem shapePlug {a b a' b' : Term} (ha : shape a = shape a') (hb : shape b = shape b') :
    shape (b.plug a) = shape (b'.plug a') := by
  rw [Term.plug,Term.plug,shapeSub,shapeSub,hb]
  apply congrArg (fun z => (shape b').sub z)
  funext i; cases i with
  | zero => exact ha
  | succ i => rfl

theorem shapeTyPlug (b : Term) (a : Ty) :
    shape (b.tyPlug a) = shape b := shapeTySub _ _

theorem shapeValue {t u : Term} (h : shape t = shape u) (hv : Value t) :
    Value u := by
  cases hv <;> cases u <;> simp_all [shape]
  · exact .lam _ _
  · exact .gen _ _

theorem shapeSelected {t o u} (h : Selected t o u) :
    ∀ v : Term, shape v = shape t → ∃ w : Term, Selected v o w ∧ shape w = shape u := by
  induction h with
  | beta hx =>
    rename_i a b x
    intro v e
    cases v <;> simp [shape] at e
    case app f y =>
      obtain ⟨ef,ey⟩ := e
      cases f <;> simp [shape] at ef
      case lam a' b' =>
        exact ⟨_,.beta (shapeValue ey.symm hx),shapePlug ey ef⟩
  | typeBeta k b a =>
    intro v e
    cases v <;> simp [shape] at e
    case spec f a' =>
      cases f <;> simp [shape] at e
      case gen k' b' =>
        exact ⟨_,.typeBeta _ _ _,by rw [shapeTyPlug,shapeTyPlug,e]⟩
  | reply n hf =>
    intro v e
    cases v <;> simp [shape] at e
    case ask f' => exact ⟨_,.reply n (shapeValue e.symm hf),by simp [shape,e]⟩
  | appL h ih =>
    intro v e
    cases v <;> simp [shape] at e
    case app f' x' =>
      obtain ⟨ef,ex⟩ := e
      obtain ⟨w,hw,ew⟩ := ih _ ef
      exact ⟨_,.appL hw,by simp [shape,ew,ex]⟩
  | appR hf h ih =>
    intro v e
    cases v <;> simp [shape] at e
    case app f' x' =>
      obtain ⟨ef,ex⟩ := e
      obtain ⟨w,hw,ew⟩ := ih _ ex
      exact ⟨_,.appR (shapeValue ef.symm hf) hw,by simp [shape,ew,ef]⟩
  | spec h ih =>
    intro v e
    cases v <;> simp [shape] at e
    case spec f' a' =>
      obtain ⟨w,hw,ew⟩ := ih _ e
      exact ⟨_,.spec hw,by simp [shape,ew]⟩
  | ask h ih =>
    intro v e
    cases v <;> simp [shape] at e
    case ask f' =>
      obtain ⟨w,hw,ew⟩ := ih _ e
      exact ⟨_,.ask hw,by simp [shape,ew]⟩

theorem shapeTrace {r i j t u}
    (h : NativeQuery.NativeStreamTrace.Trace r i t j u) :
    ∀ v, shape v = shape t → ∃ w, NativeQuery.NativeStreamTrace.Trace r i v j w ∧ shape w = shape u := by
  induction h with
  | refl i t => intro v e; exact ⟨v,.refl _ _,e⟩
  | silent h t ih =>
    intro v e
    obtain ⟨z,hz,ez⟩ := shapeSelected h v e
    obtain ⟨w,hw,ew⟩ := ih z ez
    exact ⟨w,.silent hz hw,ew⟩
  | ask h t ih =>
    intro v e
    obtain ⟨z,hz,ez⟩ := shapeSelected h v e
    obtain ⟨w,hw,ew⟩ := ih z ez
    exact ⟨w,.ask hz hw,ew⟩

#print axioms shapeSub
#print axioms shapeSelected
#print axioms shapeTrace
end NativeQuery.NativeAnnotationErasure
