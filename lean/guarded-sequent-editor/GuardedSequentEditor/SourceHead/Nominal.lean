import GuardedSequentEditor.SourceHead.Shell

set_option autoImplicit true
set_option warningAsError true
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith nominal Binder)
/-- All authored nominal images have the correct original sort, even
under a many-layer telescope of the same sort. -/
theorem nominalP (xs : List Binder) (s : SortTy) (i : Nat) :
    ∃ j, nominal xs s i = E.p s.level j := by
  have step (bs : List Binder) (ν : Names)
      (hh : ∀ s i, ∃ j, ν s i = E.p s.level j) :
      ∀ s i, ∃ j, (bs.foldl (fun μ b => StockNominalShells.push μ b.sort
        (.p b.sort.level b.nominal)) ν) s i = E.p s.level j := by
    induction bs generalizing ν with
    | nil => exact hh
    | cons b bs ih =>
      apply ih
      intro t j
      by_cases same : t = b.sort
      · subst t
        cases j with
        | zero => exact ⟨b.nominal,by simp [StockNominalShells.push]⟩
        | succ j => simpa [StockNominalShells.push] using hh b.sort j
      · simpa [StockNominalShells.push,same] using hh t j
  exact step xs names (fun s i => ⟨i,rfl⟩) s i

def parameterPaint (bs : List Binder) : Internal.Ren :=
  fun s i => nominal bs (SortTy.ofLevel s) i

theorem parameterPaint_up (bs : List Binder) (w : E) (d : Nat) :
    paint (parameterPaint bs) (w.up d) = (paint (parameterPaint bs) w).up d := by
  induction w generalizing d with
  | p s i =>
    obtain ⟨j,atP⟩ := nominalP bs (SortTy.ofLevel s) i
    simp [parameterPaint,paint,E.up,atP]
  | slot =>
    simp only [paint,E.up]
    split <;> rfl
  | zero | bot => rfl
  | succ w ih | neg w ih | abs _ w ih | all _ w ih => simp only [paint,E.up,ih]
  | add u v ih jh | mul u v ih jh | eq u v ih jh | ap u v ih jh | conj u v ih jh =>
    simp only [paint,E.up,ih,jh]

theorem paintNumber (bs : List Binder) (x : E) :
    paint (parameterPaint bs) (.number x) = .number (paint (parameterPaint bs) x) := by
  simp only [E.number,E.invariant,E.induct,E.arr,E.iff,E.up2,paint,parameterPaint_up]

theorem paintEquality (bs : List Binder) (s : SortTy) (x y : E) :
    paint (parameterPaint bs) (.equality s x y) =
      .equality s (paint (parameterPaint bs) x) (paint (parameterPaint bs) y) := by
  induction s generalizing x y with
  | nat => simp only [E.equality,paint,paintNumber]
  | set s ih => simp only [E.equality,E.iff,E.arr,E.up2,paint,ih,parameterPaint_up]

theorem paintGuard (bs : List Binder) (s : SortTy) (x : E) :
    paint (parameterPaint bs) (.guard s x) = .guard s (paint (parameterPaint bs) x) := by
  cases s <;> simp only [E.guard,paintEquality,paintNumber]

def paintAt (bs : List Binder) (ν : Names) : Names :=
  fun s i => paint (parameterPaint bs) (ν s i)

theorem paintEnter (bs : List Binder) (ν : Names) (s : SortTy) :
    paintAt bs (enter ν s) = enter (paintAt bs ν) s := by
  funext t i
  by_cases e : t = s
  · subst t
    cases i <;> simp [paintAt,enter,paint,parameterPaint_up]
  · simp [paintAt,enter,e,parameterPaint_up]

theorem paintNum (bs : List Binder) (ν : Names) (a : NumTm) :
    paint (parameterPaint bs) (num ν a) = num (paintAt bs ν) a := by
  induction a <;> simp_all [paintAt,RichGentzen.num,paint]

theorem paintObj (bs : List Binder) (ν : Names) (a : Tm) :
    paint (parameterPaint bs) (obj ν a) = obj (paintAt bs ν) a := by
  cases a with
  | num a => exact paintNum bs ν a
  | setVar => rfl

theorem paintForm (bs : List Binder) (ν : Names) (a : Fm) :
    paint (parameterPaint bs) (form ν a) = form (paintAt bs ν) a := by
  induction a generalizing ν with
  | bot => rfl
  | eq s x y => simp only [form,paintEquality,paintObj]
  | mem s x y => simp only [form,paint,paintObj]
  | neg a ih => simp only [form,paint,ih]
  | imp a b ih jh => simp only [form,E.arr,paint,ih,jh]
  | and a b ih jh => simp only [form,paint,ih,jh]
  | or a b ih jh => simp only [form,E.disj,paint,ih,jh]
  | all s a ih => simp only [form,E.arr,paint,paintGuard,ih,paintEnter]
  | ex s a ih => simp only [form,E.ex,paint,paintGuard,ih,paintEnter]

theorem nominalForm (bs : List Binder) (a : Fm) :
    paint (parameterPaint bs) (form names a) = form (nominal bs) a := by
  have namesEq : paintAt bs names = nominal bs := by
    funext s i
    simp only [paintAt,names,paint,parameterPaint,fromLevel]
  exact (paintForm bs names a).trans (congrArg (fun ν => form ν a) namesEq)

theorem nominalPivot {c : Ctx} {a : Fm} {k : Nat} (bs : List Binder) (hk : 1 < k)
    (len : c.length = k) (wf : a.wf c = true) :
    (form (nominal bs) a).kind k [] = some .fm := by
  have canon : OK k [] (form names a) .fm := ((free_fits len).form hk len wf).wf
  have tp : Internal.Typed k (parameterPaint bs) := by
    intro s i bound
    obtain ⟨j,e⟩ := nominalP bs (SortTy.ofLevel s) i
    simpa [parameterPaint,e,SortTy.level_ofLevel] using (OK.p (Γ:=[]) (j:=j) bound)
  exact ((nominalForm bs a) ▸ repaint canon tp).check

def frameMass (F : Frame) : Nat :=
  F.foldr (fun r n => r.role.localPath.length+n+1) 0

theorem shorter {F : Frame} {q : Row} (h : q ∈ F) :
    q.role.localPath.length < frameMass F := by
  induction F with
  | nil => simp at h
  | cons x t ih =>
    simp only [List.mem_cons] at h
    change q.role.localPath.length < x.role.localPath.length + frameMass t + 1
    rcases h with rfl|h
    · omega
    · have := ih h
      omega

def edgeRole (p : Site) (F : Frame) (arm : Nat) : Role :=
  ⟨p ++ [arm],List.replicate (frameMass F) arm⟩

theorem edgeRole_fresh {F : Frame} {q : Row} (h : q ∈ F) (p : Site) (i : Nat) :
    edgeRole p F i ≠ q.role := by
  intro e
  have len := congrArg (fun z : Role => z.localPath.length) e
  have lt := shorter h
  simp only [edgeRole,List.length_replicate] at len
  omega

theorem edgeRole_distinct (p : Site) (F : Frame) :
    edgeRole p F 0 ≠ edgeRole p F 1 := by
  intro e
  have loc := congrArg Role.source e
  simp [edgeRole] at loc

/-- Source-only Cut adapter. The pivot is checked in the authored nominal
scope from syntax. Arm stamps need no provider or fabricated proof. -/
def revealAuthCut {root : Root} {k : Nat} {G P D : Frame} (u : Handle root k (G++P++D))
    (a : Fm) (L R : Pf) (tag : u.source.cursor.proof = .cut a L R)
    (I : CutInput u.source.cursor.ctx a L R u.source.header) (hk : 1 < k)
    (gEq : bracket G = sideG u.source.cursor)
    (pEq : bracket P = sideL u.source.cursor I.ant)
    (dEq : bracket D = sideR u.source.cursor I.suc) :
    Shell root k (G++P++D) :=
  revealCut u a L R tag I (edgeRole u.source.path (G++P++D) 0) (edgeRole u.source.path (G++P++D) 1)
    (nominalPivot u.source.cursor.binders hk u.height I.pivot) gEq pEq dEq

def revealAuthAnd {root : Root} {k : Nat} {P D : Frame} {focus : Role} {A B : E}
    (u : Handle root k (P++⟨focus,neg (E.conj A B)⟩::D))
    (L R : Pf) (tag : u.source.cursor.proof = .andR L R)
    (I : AndInput u.source.cursor.ctx L R u.source.header)
    (aEq : A = form (nominal u.source.cursor.binders) I.lhs)
    (bEq : B = form (nominal u.source.cursor.binders) I.rhs)
    (pEq : bracket P = sideG u.source.cursor ++ sideL u.source.cursor I.ant)
    (dEq : bracket D = sideR u.source.cursor I.suc) :
    Shell root k (P++⟨focus,neg (E.conj A B)⟩::D) :=
  revealAnd u L R tag I (edgeRole u.source.path (P++⟨focus,neg (E.conj A B)⟩::D) 0)
    (edgeRole u.source.path (P++⟨focus,neg (E.conj A B)⟩::D) 1) aEq bEq pEq dEq

end StockLazyShellLocal
