import L2Logic.PRCompilerRenaming
/-! Exact alpha-renaming of the numeric binder block by a uniform
upward shift. Low parameter variables may be moved within the lower
block; the fixed beta quotient name is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation
open PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
open PALogic.Spec.TraceEncoding
open L2Logic.NumberRenaming (term)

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

private theorem renameBoundShift {m : Nat} (ts : Fin m→Term) (o : Term) (k d : Nat) (f : Nat→Nat)
    (lo : ∀ x<k,f x<k+d) (hi : ∀ x,k≤x→f x=x+d) (hk : 0<k) (h11 : f 11=11)
    (hx : k<bound ts o) :
    bound (fun i=>term f (ts i)) (term f o)=bound ts o+d := by
  let A:=11::o.vars++(List.ofFn ts).flatMap Term.vars
  let B:=11::(term f o).vars++(List.ofFn (fun i=>term f (ts i))).flatMap Term.vars
  have memHigh (v : Nat) (h : k≤v) (xs : List Nat) : v+d∈xs.map f ↔ v∈xs := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨x,hx,e⟩
      have ge : k≤x := by
        by_cases g : k≤x
        · exact g
        · have l := lo x (by omega)
          omega
      rw [hi x ge] at e
      have eq : x=v := by omega
      simpa [eq] using hx
    · intro hv
      exact ⟨v,hv,hi v h⟩
  have floor (v : Nat) (h : k≤v) : v=11 ↔ v+d=11 := by
    constructor
    · intro e
      subst v
      have z := hi 11 h
      omega
    · intro e
      have z := hi 11 (by omega)
      omega
  have high : ∀ v,k≤v→(v∈A↔v+d∈B) := by
    intro v hv
    have fo : v∈(List.ofFn ts).flatMap Term.vars↔∃ i,v∈(ts i).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨ts i,⟨i,rfl⟩,h⟩⟩
    have fn : v+d∈(List.ofFn (fun i=>term f (ts i))).flatMap Term.vars↔∃ i,v+d∈(term f (ts i)).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨_,⟨i,rfl⟩,h⟩⟩
    simp only [A,B,List.mem_cons,List.mem_append,fo,fn,L2Logic.NumberRenaming.termVars,memHigh v hv,←floor v hv]
  have ax : k≤maxVar A := by change k<maxVar A+1 at hx; omega
  have bx : maxVar A+d≤maxVar B := le_maxVar ((high _ ax).mp (maxMem A (by omega)))
  have ab : maxVar B≤maxVar A+d := maxVarUpper B _ (by
    intro v h
    by_cases hv:k+d≤v
    · have h' : v-d+d∈B := by rwa [show v-d+d=v from by omega]
      have hh : v-d≤maxVar A := le_maxVar ((high _ (by omega : k≤v-d)).mpr h')
      omega
    · omega)
  change maxVar B+1=maxVar A+1+d
  omega

private theorem quantifyShift (lo m k d : Nat) (p : Form) (f : Nat→Nat)
    (hi : ∀ x,k≤x→f x=x+d) (h : k≤lo) :
    renameForm f (quantify lo m p)=quantify (lo+d) m (renameForm f p) := by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>
    simp [quantify,Form.ex,renameForm,hi lo h,ih (lo+1) (by omega),
      show lo+1+d=lo+d+1 from by omega]
private theorem conjListRename (ps : List Form) (f : Nat→Nat) :
    renameForm f (conjList ps)=conjList (ps.map (renameForm f)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>cases ps <;> simp_all [conjList,Form.and,renameForm]

/-- The initial fresh bound is supplied independently; nested compiler
calls preserve the required shift by their actual generated witnesses. -/
theorem compileRenameShift {m : Nat} (p : PR m) (hp : PositiveComp p)
    (ts : Fin m→Term) (o : Term) (k d : Nat) (f : Nat→Nat)
    (low : ∀ x<k,f x<k+d) (high : ∀ x,k≤x→f x=x+d) (hk : 0<k) (h11 : f 11=11)
    (hx : k≤bound ts o)
    (boundEq : bound (fun i=>term f (ts i)) (term f o)=bound ts o+d) :
    renameForm f (compile p ts o)=compile p (fun i=>term f (ts i)) (term f o) := by
  induction p generalizing o with
  | zero=>rfl
  | succ=>rfl
  | proj _=>rfl
  | @comp n m b gs ih jh=>
    obtain ⟨hm,hb,hg⟩ := hp
    let lo:=bound ts o
    let zs : Fin m→Term := fun i=>.var (lo+i.val)
    let zs' : Fin m→Term := fun i=>.var (lo+d+i.val)
    have same (i : Nat) : f (lo+i)=lo+d+i := by
      rw [high _ (by change k≤lo at hx; omega)]
      omega
    have hz : (fun i : Fin m=>term f (zs i))=zs' := by
      funext i; simp [zs,zs',term,same]
    have hiF : k<bound zs o := by
      have z := boundArg zs o (⟨0,hm⟩ : Fin m) lo (by simp [zs,Term.vars])
      change k≤lo at hx
      omega
    have hiG (i : Fin m) : k<bound ts (zs i) := by
      have z := boundOut ts (zs i) (lo+i.val) (by simp [zs,Term.vars])
      change k≤lo at hx
      omega
    simp only [compile,compSyntax,boundEq]
    rw [quantifyShift _ _ k d _ _ high hx]
    simp only [Form.and,renameForm,conjListRename,List.map_ofFn]
    rw [ih hb zs o (Nat.le_of_lt hiF) (renameBoundShift zs o k d f low high hk h11 hiF),hz]
    congr 3
    apply congrArg conjList
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    change renameForm f (compile (gs i) ts (zs i)) = _
    rw [jh i (hg i) ts (zs i) (Nat.le_of_lt (hiG i)) (renameBoundShift ts (zs i) k d f low high hk h11 (hiG i))]
    simp [zs,zs',term,same] <;> rfl
  | @recN n b r ih jh=>
    obtain ⟨hb,hr⟩ := hp
    let lo:=bound ts o
    have same (i : Nat) : f (bound ts o+i)=bound ts o+d+i := by
      rw [high _ (by omega)]
      omega
    let args : Fin (n+2)→Term := Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) (fun i=>ts i.succ))
    let args' : Fin (n+2)→Term := Fin.cases (.var (lo+d+3)) (Fin.cases (.var (lo+d+2)) (fun i=>term f (ts i.succ)))
    have stepEq : (fun i=>term f (args i))=args' := by
      funext i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun _=>rfl) j) i
      · change term f (.var (lo+3)) = .var (lo+d+3)
        simp [term,lo,same]
      · change term f (.var (lo+2)) = .var (lo+d+2)
        simp [term,lo,same]
    have hiB : k<bound (fun i : Fin n=>ts i.succ) (.var (lo+3)) := by
      have z := boundOut (fun i : Fin n=>ts i.succ) (.var (lo+3)) (lo+3) (by simp [Term.vars])
      change k≤lo at hx
      omega
    have hiR : k<bound args (.var (lo+4)) := by
      have z := boundOut args (.var (lo+4)) (lo+4) (by simp [Term.vars])
      change k≤lo at hx
      omega
    simp only [compile,recSyntax,boundEq]
    simp [Form.ex,Form.and,Form.bAll,Form.bEx,renameForm,term,Term.num,same,betaForm,h11,
      show f (bound ts o)=bound ts o+d from by simpa using same 0]
    constructor
    · have e := ih hb (fun i : Fin n=>ts i.succ) (.var (lo+3)) (Nat.le_of_lt hiB)
        (renameBoundShift (fun i : Fin n=>ts i.succ) (.var (lo+3)) k d f low high hk h11 hiB)
      simpa [term,lo,same] using e
    · change renameForm f (compile r args (.var (bound ts o+4))) = _
      rw [jh hr args (.var (lo+4)) (Nat.le_of_lt hiR)
        (renameBoundShift args (.var (lo+4)) k d f low high hk h11 hiR),stepEq]
      simp [term,lo,same] <;> rfl

#print axioms compileRenameShift
end PALogic.PRRepresentation
