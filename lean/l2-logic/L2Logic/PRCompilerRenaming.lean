import PALogic.PRPositiveComposition
import L2Logic.NumberRenaming
/-! Exact compiler-level renaming when a permutation rearranges the
low parameter block but leaves all high fresh arithmetic witnesses
fixed. This avoids expanding large recursive PR formulas merely to
check alpha-renamed source frames. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation
open PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
open PALogic.Spec.TraceEncoding
open L2Logic.NumberRenaming (term)

def renameForm (f : Nat→Nat) : Form→Form
  | .eq a b => .eq (term f a) (term f b)
  | .lt a b => .lt (term f a) (term f b)
  | .imp p q => .imp (renameForm f p) (renameForm f q)
  | .neg p => .neg (renameForm f p)
  | .all x p => .all (f x) (renameForm f p)

theorem ofPARename (f : Nat→Nat) (p : Form) :
    L2Logic.NumberRenaming.form f (L2Logic.L2.ofPA p) = L2Logic.L2.ofPA (renameForm f p) := by
  induction p <;> simp_all [renameForm,L2Logic.NumberRenaming.form,L2Logic.L2.ofPA]

private theorem maxVarUpper (vs : List Nat) (n : Nat) (h : ∀ v∈vs,v≤n) : maxVar vs≤n := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih => exact Nat.max_le.mpr ⟨h v (by simp),ih (fun u hu=>h u (by simp [hu]))⟩

private theorem maxMem (xs : List Nat) (h : 0<maxVar xs) : maxVar xs∈xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change 0<max a (maxVar xs) at h
    change max a (maxVar xs)∈a::xs
    by_cases j : maxVar xs≤a
    · simp [Nat.max_eq_left j]
    · rw [Nat.max_eq_right (by omega)]
      exact List.mem_cons_of_mem _ (ih (by omega))

private theorem renameBound {m : Nat} (ts : Fin m→Term) (o : Term) (k : Nat) (f : Nat→Nat)
    (lo : ∀ x<k,f x<k) (hi : ∀ x,k≤x→f x=x) (hk : 0<k)
    (hx : k<bound ts o) :
    bound (fun i=>term f (ts i)) (term f o)=bound ts o := by
  let A:=11::o.vars++(List.ofFn ts).flatMap Term.vars
  let B:=11::(term f o).vars++(List.ofFn (fun i=>term f (ts i))).flatMap Term.vars
  have memHigh (v : Nat) (h : k≤v) (xs : List Nat) : v∈xs.map f ↔ v∈xs := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨x,hx,e⟩
      have ge : k≤x := by
        by_cases g : k≤x
        · exact g
        · have l := lo x (by omega)
          omega
      rw [hi x ge] at e
      simpa [e] using hx
    · intro hv
      exact ⟨v,hv,hi v h⟩
  have high : ∀ v,k≤v→(v∈A↔v∈B) := by
    intro v hv
    have fo : v∈(List.ofFn ts).flatMap Term.vars↔∃ i,v∈(ts i).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨ts i,⟨i,rfl⟩,h⟩⟩
    have fn : v∈(List.ofFn (fun i=>term f (ts i))).flatMap Term.vars↔∃ i,v∈(term f (ts i)).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨_,⟨i,rfl⟩,h⟩⟩
    simp only [A,B,List.mem_cons,List.mem_append,fo,fn,L2Logic.NumberRenaming.termVars,memHigh v hv]
  have ax : k≤maxVar A := by change k<maxVar A+1 at hx; omega
  have bx : maxVar A≤maxVar B := le_maxVar ((high _ ax).mp (maxMem A (by omega)))
  have ab : maxVar B≤maxVar A := maxVarUpper B _ (by
    intro v h
    by_cases hv:k≤v
    · exact le_maxVar ((high v hv).mpr h)
    · omega)
  change maxVar B+1=maxVar A+1
  rw [Nat.le_antisymm ab bx]

private theorem quantifyRename (lo m k : Nat) (p : Form) (f : Nat→Nat)
    (hi : ∀ x,k≤x→f x=x) (h : k≤lo) :
    renameForm f (quantify lo m p)=quantify lo m (renameForm f p) := by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>
    simp [quantify,Form.ex,renameForm,hi lo h,ih (lo+1) (by omega)]
private theorem conjListRename (ps : List Form) (f : Nat→Nat) :
    renameForm f (conjList ps)=conjList (ps.map (renameForm f)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>cases ps <;> simp_all [conjList,Form.and,renameForm]

theorem compileRenameAbove {m : Nat} (p : PR m) (hp : PositiveComp p)
    (ts : Fin m→Term) (o : Term) (k : Nat) (f : Nat→Nat)
    (low : ∀ x<k,f x<k) (high : ∀ x,k≤x→f x=x) (hk : 0<k) (h11 : f 11=11)
    (hx : k<bound ts o) :
    renameForm f (compile p ts o)=compile p (fun i=>term f (ts i)) (term f o) := by
  induction p generalizing o with
  | zero=>rfl
  | succ=>rfl
  | proj _=>rfl
  | @comp n m b gs ih jh=>
    obtain ⟨hm,hb,hg⟩ := hp
    let lo:=bound ts o
    have loeq:=renameBound ts o k f low high hk hx
    let zs : Fin m→Term := fun i=>.var (lo+i.val)
    have same (i : Nat) : f (lo+i)=lo+i := high _ (by change k<lo at hx; omega)
    have hz : (fun i : Fin m=>term f (zs i))=zs := by
      funext i; simp [zs,term,same]
    have hiF : k<bound zs o := by
      have z := boundArg zs o (⟨0,hm⟩ : Fin m) lo (by simp [zs,Term.vars])
      change k<lo at hx
      omega
    have hiG (i : Fin m) : k<bound ts (zs i) := by
      have z := boundOut ts (zs i) (lo+i.val) (by simp [zs,Term.vars])
      change k<lo at hx
      omega
    simp only [compile,compSyntax,loeq]
    rw [quantifyRename _ _ k _ _ high (by change k<lo at hx; omega)]
    simp only [Form.and,renameForm,conjListRename,List.map_ofFn]
    rw [ih hb zs o hiF,hz]
    congr 3
    apply congrArg conjList
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    change renameForm f (compile (gs i) ts (zs i)) = _
    rw [jh i (hg i) ts (zs i) (hiG i)]
    simp [zs,term,same] <;> rfl
  | @recN n b r ih jh=>
    obtain ⟨hb,hr⟩ := hp
    let lo:=bound ts o
    have loeq:=renameBound ts o k f low high hk hx
    have same (i : Nat) : f (bound ts o+i)=bound ts o+i := high _ (by change k<lo at hx; change k≤lo+i;omega)
    let args : Fin (n+2)→Term := Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) (fun i=>ts i.succ))
    let args' : Fin (n+2)→Term := Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) (fun i=>term f (ts i.succ)))
    have stepEq : (fun i=>term f (args i))=args' := by
      funext i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun _=>rfl) j) i
      · change term f (.var (lo+3)) = .var (lo+3)
        simp [term,lo,same]
      · change term f (.var (lo+2)) = .var (lo+2)
        simp [term,lo,same]
    have hiB : k<bound (fun i : Fin n=>ts i.succ) (.var (lo+3)) := by
      have z := boundOut (fun i : Fin n=>ts i.succ) (.var (lo+3)) (lo+3) (by simp [Term.vars])
      change k<lo at hx
      omega
    have hiR : k<bound args (.var (lo+4)) := by
      have z := boundOut args (.var (lo+4)) (lo+4) (by simp [Term.vars])
      change k<lo at hx
      omega
    simp only [compile,recSyntax,loeq]
    simp [Form.ex,Form.and,Form.bAll,Form.bEx,renameForm,term,Term.num,same,betaForm,h11,
      show f (bound ts o)=bound ts o from same 0]
    constructor
    · have e := ih hb (fun i : Fin n=>ts i.succ) (.var (lo+3)) hiB
      simpa [term,lo,same] using e
    · change renameForm f (compile r args (.var (bound ts o+4))) = _
      rw [jh hr args (.var (lo+4)) hiR,stepEq]
      simp [term,lo,same] <;> rfl

#print axioms compileRenameAbove
end PALogic.PRRepresentation
