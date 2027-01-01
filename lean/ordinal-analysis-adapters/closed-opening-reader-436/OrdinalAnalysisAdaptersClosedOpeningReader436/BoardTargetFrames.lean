import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardFrameSimulation
import ParameterFreeReaders.Execution
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree

def appendStack : Stack→Stack→Stack
 | .done,k => k
 | .arg t e s,k => .arg t e (appendStack s k)
 | .fn v s,k => .fn v (appendStack s k)
 | .opening s,k => .opening (appendStack s k)
 | .recN z f e s,k => .recN z f e (appendStack s k)
 | .recZ n f e s,k => .recZ n f e (appendStack s k)
 | .recS n z s,k => .recS n z (appendStack s k)
 | .recAt i n z f s,k => .recAt i n z f (appendStack s k)
 | .recNext i n f s,k => .recNext i n f (appendStack s k)
 | .primL c t e s,k => .primL c t e (appendStack s k)
 | .primR c a s,k => .primR c a (appendStack s k)

def appendConfig (c : Config) (k : Stack) : Config :=
 match c with
 | .eval t e s => .eval t e (appendStack s k)
 | .ret v s => .ret v (appendStack s k)
 | .call f v s => .call f v (appendStack s k)
 | .loop i n z f s => .loop i n z f (appendStack s k)

theorem appendStep {op c d} (h : Step op d c) (k : Stack) :
    Step op (appendConfig d k) (appendConfig c k) := by
  cases h <;> try constructor <;> assumption

def doneConfig : Config→Prop
 | .ret _ .done => True
 | _ => False

theorem privateAppend (op : Op) (c : Config) (k : Stack) (h : ¬ doneConfig c) :
    privateNext op (appendConfig c k)=(privateNext op c).map (fun v=>appendConfig v k) := by
 cases c with
 | eval t e s =>
   cases t <;> try rfl
   simp [privateNext,appendConfig,Option.map_map,Function.comp_def]
 | ret v s =>
   cases s with
   | done => exact False.elim (h trivial)
   | arg | fn | primL | primR | opening | recN | recZ | recS | recAt | recNext =>
     cases v <;> rfl
 | call f v s => cases f <;> rfl
 | loop i n z f s => cases n <;> rfl

inductive Head where
 | done (v : Value)
 | draw (e : List Value) (k : Stack)
 | next (c : Config)
 | stuck

def head (op : Op) : Config→Head
 | .ret v .done => .done v
 | .eval .draw e k => .draw e k
 | c => match privateNext op c with | none => .stuck | some t => .next t

theorem headNext (op : Op) (c d : Config) (h : head op c=.next d) : Step op d c := by
  unfold head at h
  split at h
  · contradiction
  · contradiction
  · rename_i c hc hd
    split at h
    · contradiction
    · rename_i t e
      cases h
      exact (private_label e).1

theorem headDraw (op : Op) (c : Config) (e : List Value) (k : Stack)
    (h : head op c=.draw e k) : c=.eval .draw e k := by
  unfold head at h
  split at h
  · contradiction
  · cases h; rfl
  · split at h <;> contradiction

theorem headDone (op : Op) (c : Config) (v : Value) (h : head op c=.done v) :
    c=.ret v .done := by
  unfold head at h
  split at h
  · cases h; rfl
  · contradiction
  · split at h <;> contradiction

theorem notDone (c : Config) (hn : ∀ v,c≠.ret v .done) : ¬ doneConfig c := by
 cases c with
 | ret v k => cases k <;> first | exact fun _=>hn v rfl | exact id
 | _ => exact id

theorem headGeneral (op : Op) (c : Config) (hd : ¬ doneConfig c)
    (he : ∀ e k,c≠.eval .draw e k) :
    head op c=match privateNext op c with | none=>.stuck | some t=>.next t := by
 cases c with
 | eval t e k => cases t <;> first | rfl | exact False.elim (he _ _ rfl)
 | ret v k => cases k <;> first | rfl | exact False.elim (hd trivial)
 | _ => rfl

theorem appendNotDone (c : Config) (k : Stack) (h : ¬ doneConfig c) :
    ¬ doneConfig (appendConfig c k) := by
 cases c with
 | ret v s =>
   cases s <;> first | exact False.elim (h trivial) | exact id
 | _ => exact id

theorem appendNotDraw (c : Config) (k : Stack)
    (h : ∀ e s,c≠.eval .draw e s) :
    ∀ e s,appendConfig c k≠.eval .draw e s := by
 intro e s he
 cases c with
 | eval t es sk =>
   cases t <;> simp [appendConfig] at he
   exact h _ _ rfl
 | _ => simp [appendConfig] at he

theorem headNextInfo (op : Op) (c d : Config) (h : head op c=.next d) :
    ¬ doneConfig c ∧ (∀ e k,c≠.eval .draw e k) ∧ privateNext op c=some d := by
 unfold head at h
 split at h
 · contradiction
 · contradiction
 · rename_i c nd ne
   split at h
   · contradiction
   · rename_i t et
     cases h
     exact ⟨notDone _ nd,ne,et⟩

theorem headAppendNext {op c d} (h : head op c=.next d) (k : Stack) :
    head op (appendConfig c k)=.next (appendConfig d k) := by
 obtain ⟨hd,he,hp⟩:=headNextInfo op c d h
 rw [headGeneral _ _ (appendNotDone c k hd) (appendNotDraw c k he),
     privateAppend op c k hd,hp]
 rfl

theorem headStuck (op : Op) (c : Config) (h : head op c=.stuck) :
    ¬ doneConfig c ∧ (∀ e k,c≠.eval .draw e k) ∧ privateNext op c=none := by
 unfold head at h
 split at h
 · contradiction
 · contradiction
 · rename_i c nd ne
   split at h
   · rename_i hn
     exact ⟨notDone _ nd,ne,hn⟩
   · contradiction

theorem stuckAppend {op c} (h : head op c=.stuck) (k : Stack) :
    head op (appendConfig c k)=.stuck := by
 obtain ⟨hd,he,hn⟩:=headStuck op c h
 rw [headGeneral _ _ (appendNotDone c k hd) (appendNotDraw c k he),
     privateAppend op c k hd,hn]
 rfl

/-- Actual CBV query tree, with private microsteps suppressed and
normal return values retained. Stuck is a blocked leaf. -/
noncomputable def readerTree (op : Op) (c : Config) (h : Acc (Step op) c) : ReturnTree Value :=
 Acc.rec (motive:=fun _ _=>ReturnTree Value) (fun c _ recs=>
   match e : head op c with
   | .done v => .leaf (some v)
   | .draw es k => .node (fun n=>recs (.ret (.num n) k) (headDraw op c es k e ▸ Step.draw))
   | .next d => recs d (headNext op c d e)
   | .stuck => .leaf none) h

theorem readerUnfold {op c} (h : Acc (Step op) c) :
    readerTree op c h =
    match e : head op c with
    | .done v => .leaf (some v)
    | .draw es k => .node (fun n=>readerTree op (.ret (.num n) k) (h.inv (headDraw op c es k e ▸ Step.draw)))
    | .next d => readerTree op d (h.inv (headNext op c d e))
    | .stuck => .leaf none := by cases h; rfl

theorem readerTreeDone {op v} (h : Acc (Step op) (.ret v .done)) :
    readerTree op (.ret v .done) h=.leaf (some v) := by rw [readerUnfold]; rfl

theorem readerTreeDraw {op e k} (h : Acc (Step op) (.eval .draw e k)) :
    readerTree op (.eval .draw e k) h=.node (fun n=>readerTree op (.ret (.num n) k) (h.inv .draw)) := by
 rw [readerUnfold]; rfl

theorem readerTreeNext {op c d} (h : Acc (Step op) c) (e : head op c=.next d) :
    readerTree op c h=readerTree op d (h.inv (headNext op c d e)) := by
 rw [readerUnfold]
 split
 · rename_i v he; rw [e] at he; contradiction
 · rename_i es k he; rw [e] at he; contradiction
 · rename_i d' he
   have eq := e.symm.trans he
   cases eq; rfl
 · rename_i he; rw [e] at he; contradiction

theorem readerTreeStuck {op c} (h : Acc (Step op) c) (e : head op c=.stuck) :
    readerTree op c h=.leaf none := by
 rw [readerUnfold]
 split
 · rename_i v he; rw [e] at he; contradiction
 · rename_i es k he; rw [e] at he; contradiction
 · rename_i d he; rw [e] at he; contradiction
 · rfl

noncomputable def readerContinuation (op : Op) (k : Stack) (v : Value) : ReturnTree Value := by
 classical
 exact if h : Acc (Step op) (.ret v k) then readerTree op (.ret v k) h else .leaf none

theorem readerGraft {op c} (h : Acc (Step op) c) (k : Stack)
    (hk : Acc (Step op) (appendConfig c k)) :
    readerTree op (appendConfig c k) hk =
      (readerTree op c h).graft (readerContinuation op k) := by
 induction h with
 | intro c hh ih =>
   cases e : head op c with
   | done v =>
     have hc:=headDone op c v e
     subst c
     rw [readerTreeDone]
     change Acc (Step op) (.ret v k) at hk
     change readerTree op (.ret v k) hk=readerContinuation op k v
     unfold readerContinuation
     rw [dite_eq_left hk]
   | draw es s =>
     have hc:=headDraw op c es s e
     subst c
     rw [readerTreeDraw]
     change Acc (Step op) (.eval .draw es (appendStack s k)) at hk
     change readerTree op (.eval .draw es (appendStack s k)) hk = _
     rw [readerTreeDraw]
     apply congrArg ReturnTree.node
     funext n
     exact ih _ (.draw (n:=n)) (hk.inv .draw)
   | next d =>
     have e' := headAppendNext e k
     rw [readerTreeNext _ e',readerTreeNext _ e]
     exact ih _ (headNext op c d e) (hk.inv (headNext op _ _ e'))
   | stuck =>
     rw [readerTreeStuck _ (stuckAppend e k),readerTreeStuck _ e]
     rfl

#print axioms appendStep
#print axioms privateAppend
#print axioms readerGraft
end Aperture.Graded.Port.DirectReader
