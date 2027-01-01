import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderActions
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

def Read (Γ Δ : List Ty) := (i : Nat) → (A : Ty) → Δ[i]? = some A → Checked Γ A

def argsRead {Γ : List Ty} (Δ : List Ty) (read : Read Γ Δ) : Args Γ Δ :=
 match Δ with
 | [] => .nil
 | A::as => .cons (read 0 A rfl) (argsRead as (fun i a h=>read (i+1) a h))

def poolRead {Γ : List Ty} (es : List Entry) (read : Read Γ (poolTypes es)) : PoolArgs Γ es :=
 match es with
 | [] => .nil
 | .dead::es => .dead (poolRead es read)
 | .port::es => .port (read 0 _ rfl) (read 1 _ rfl)
    (poolRead es (fun i a h=>read (i+2) a h))
 | .val a::es => .val (read 0 _ rfl)
    (poolRead es (fun i a h=>read (i+1) a h))

def readSelf (Γ : List Ty) (pf : ∀ a∈Γ,a.parameterFree) : Read Γ Γ :=
 fun i a h=> var i h (pf a (List.mem_of_getElem? h))

def readPrefix {Γ Δ E : List Ty} (read : Read Γ (Δ++E)) : Read Γ Δ :=
 fun i a h => read i a (by
   have hi : i<Δ.length := by
     by_cases e : i<Δ.length
     · exact e
     · have e : Δ.length≤i := Nat.le_of_not_gt e
       simp [List.getElem?_eq_none e] at h
   rw [List.getElem?_append_left hi]
   exact h)

def readSuffix {Γ Δ E : List Ty} (read : Read Γ (Δ++E)) : Read Γ E :=
 fun i a h => read (Δ.length+i) a (by rw [List.getElem?_append_right (by omega)]; simpa using h)

theorem poolPF (es : List Entry) (z : Nat)
    (h : ∀ a, Entry.val a ∈ es → a.fits z) :
    ∀ A∈poolTypes es,A.parameterFree := by
 induction es with
 | nil => simp [poolTypes]
 | cons e es ih =>
   intro A ha
   have hh := ih (fun a h' => h a (List.mem_cons_of_mem _ h'))
   cases e with
   | dead => exact hh A ha
   | port =>
     simp only [poolTypes,entryTypes,List.cons_append,List.nil_append,List.mem_cons] at ha
     rcases ha with rfl|rfl|ha
     · exact valueTypePF .out z (by rfl)
     · exact valueTypePF Form.request z (by rfl)
     · exact hh _ ha
   | val a =>
     simp only [poolTypes,entryTypes,List.cons_append,List.nil_append,List.mem_cons] at ha
     rcases ha with rfl|ha
     · exact valueTypePF a z (h a List.mem_cons_self)
     · exact hh _ ha

theorem defaultTypesPF (z : Nat) : ∀ a∈defaultTypes z,a.parameterFree := by
 intro a h
 obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
 trivial

theorem poolFits {q : Plan} {m d : Nat} (h : q.valid m d) :
    ∀ a, Entry.val a∈q.pool → a.fits q.depth := by
 simp only [Plan.valid,Bool.and_eq_true,and_assoc,List.all_eq_true] at h
 intro a ha
 have hv := h.2.2.2.2.2 _ ha
 exact (Form.checked.mp ((Bool.and_eq_true _ _).mp hv).1).1

theorem contextPF {q : Plan} {m d : Nat} (h : q.valid m d) :
    ∀ a∈context q,a.parameterFree := by
 intro a ha
 rcases List.mem_append.mp ha with ha|ha
 · exact poolPF _ _ (poolFits h) _ ha
 · exact defaultTypesPF _ _ ha

def canonicalPool {q : Plan} {m d : Nat} (h : q.valid m d) :
    PoolArgs (context q) q.pool :=
 poolRead q.pool (readPrefix (readSelf (context q) (contextPF h)))

def defaults {Γ : List Ty} {z : Nat} (r : Read Γ (defaultTypes z)) :
    (i : Fin z) → Checked Γ (.var i.val) :=
 fun i=>r i.val _ (by simp [defaultTypes,i.isLt])

def canonicalDefaults {q : Plan} {m d : Nat} (h : q.valid m d) :
    (i : Fin q.depth) → Checked (context q) (.var i.val) :=
 defaults (readSuffix (readSelf (context q) (contextPF h)))

theorem poolTypesRaise (es : List Entry) (z : Nat)
    (h : ∀ a, Entry.val a ∈ es → a.fits z) :
    poolTypes (es.map Entry.raise)=(poolTypes es).map (Ty.rename Nat.succ) := by
 induction es with
 | nil => rfl
 | cons e es ih =>
   have hh := ih (fun a h' => h a (List.mem_cons_of_mem _ h'))
   cases e with
   | dead => exact hh
   | port =>
     have eo : (valueType .out).rename Nat.succ=valueType .out := rfl
     have er : (valueType Form.request).rename Nat.succ=valueType Form.request :=
       renameClosed _ 0 (valueTypeClosed Form.request 0 (by decide)) _ (by omega)
     simp [poolTypes,entryTypes,Entry.raise,hh,eo,er,O]
   | val a =>
     simp [poolTypes,entryTypes,Entry.raise,hh,raiseValueType a z (h a List.mem_cons_self)]

theorem raisedFits (A : Form) (z : Nat) (h : A.fits z) : A.raise.fits (z+1) := by
 induction A generalizing z with
 | out => rfl
 | slot i => exact decide_eq_true (Nat.succ_lt_succ (of_decide_eq_true h))
 | arr a b ia ib =>
   obtain ⟨ha,hb⟩:=(Bool.and_eq_true _ _).mp h
   exact (Bool.and_eq_true _ _).mpr ⟨ia _ ha,ib _ hb⟩
 | closed | fold => exact h

theorem raisedPoolFits {es : List Entry} {z : Nat}
    (h : ∀ a, Entry.val a∈es → a.fits z) :
    ∀ a, Entry.val a∈es.map Entry.raise → a.fits (z+1) := by
 intro a ha
 obtain ⟨e,he,heq⟩:=List.mem_map.mp ha
 cases e <;> simp [Entry.raise] at heq
 case val b =>
   subst a
   exact raisedFits b z (h b he)

def padPool {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) (z : Nat)
    (h : ∀ a, Entry.val a∈es → a.fits z) : PoolArgs Γ es :=
 match p with
 | .nil => .nil
 | .dead ps => .dead (padPool ps z (fun a ha=>h a (List.mem_cons_of_mem _ ha)))
 | .port x f ps =>
   .port (app (appendEnv (pad .out z (by rfl)) _) x)
         (app (appendEnv (pad Form.request z (by rfl)) _) f)
         (padPool ps z (fun a ha=>h a (List.mem_cons_of_mem _ ha)))
 | @PoolArgs.val _ a _ x ps =>
   .val (app (appendEnv (pad a z (h a List.mem_cons_self)) _) x)
        (padPool ps z (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

/-- Stored-fold masks are applied after raising, dropping every
non-fold semantic argument while leaving the physical positions. -/
def freezePool {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ (es.map Entry.raise)) :
    PoolArgs Γ (es.map Entry.freeze) :=
 match es with
 | [] => .nil
 | .dead::es => match p with | .dead ps => .dead (freezePool ps)
 | .port::es => match p with | .port _ _ ps => .dead (freezePool ps)
 | .val (.fold a)::es => match p with | .val x ps => .val x (freezePool ps)
 | .val (.out)::es => match p with | .val _ ps => .dead (freezePool ps)
 | .val (.slot _)::es => match p with | .val _ ps => .dead (freezePool ps)
 | .val (.arr _ _)::es => match p with | .val _ ps => .dead (freezePool ps)
 | .val (.closed _)::es => match p with | .val _ ps => .dead (freezePool ps)

#print axioms canonicalPool
#print axioms canonicalDefaults
#print axioms poolTypesRaise
#print axioms padPool
#print axioms freezePool
end Aperture.Graded.Port.DirectReader
