import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroGoodModel
import OriginalSeedRecoder.Transport.ZeroBox
import OriginalSeedRecoder.Transport.ZeroPeel

/-! The action chosen by a closed certificate. Equality casts have
already been removed. Certificates are produced directly; no search
through derivations or histories is performed. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (put eqv eqvLit)
open Kont (secondCert unsealCert wireCert moveCert)
variable {γ d root x k y j t g u e s p l m c : M}

def buildResult (d t g e s o a b i q l r : M) :=
  eqv o (lit 0) (ready t (fetch e i) s)
    (eqv o (lit 1) (ready t (protectedCert d (funCert q a b l e)) s)
      (eqv o (lit 2) (ready t (protectedCert d (nameCert q a l e)) s)
        (eqv o (lit 3) (building (arrow a b) g l e (secondCert a b i g r e s))
          (eqv o (lit 4) (building (uni a) g l e (unsealCert a i (wireCert t s)))
            (building (uni a) g l e (unsealCert a i (moveCert t s)))))))

def buildNext (d t g u e s : M) :=
  let v := clean u
  let h := head v
  buildResult d t g e s (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (lo v) (hi v)

declare_model_quote qBuildNext for buildNext [a, b, c, d, e, f] unfolding [buildNext, buildResult]

theorem Entries.widths (e : Entries actual W γ d l m g c) :
    Pool.Tracks (fun _ _ _ => True) l m g := by
  have a := e.lengths
  exact ⟨a.first.trans a.privateWidth.symm,a.second.trans a.publicWidth.symm,
    a.first,a.second,fun _ _ => trivial⟩

theorem onMarked (root x y : M) {o a b i q r h z : M}
    (v : Typed actual d Z g p t (tree (mark o a b i q r) h z))
    (nc : o ≠ lit 6)
    (wb : BodyOK W γ p) (env : Entries actual W γ d l m g e)
    (kn : Kont actual runTime γ d k j t s) :
    Adv γ d root x (put 1 (pairN p l) k) y (put 1 (pairN (F p) m) j)
      (buildResult d t g e s o a b i q h z) := by
  rcases (typeAt ..).mp v with
    ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · obtain ⟨sel,slot⟩ := row0.mp v
    have run := (sel.pickRule env.widths env.lengths.first slot γ root x k y j).1
    simp (config := {decide := true}) only [buildResult,eqvLit,↓reduceIte]
    exact advances run (Good.ready root (env.lookup slot) kn)
  · obtain ⟨f,sel,rfl,n,av,bv,ah,bh⟩ := row1.mp v
    have cl := Holds.closA env (wb.bindChild sel) n av bv ah bh f
    simp (config := {decide := true}) only [buildResult,eqvLit,↓reduceIte]
    exact advances (sel.bindRule γ root x k y j l m) (Good.ready root cl.install kn)
  · obtain ⟨f,sel,rfl,n,mob,av,ah⟩ := row2.mp v
    have cl := Holds.closU env (wb.bindChild sel) n mob av ah f
    simp (config := {decide := true}) only [buildResult,eqvLit,↓reduceIte]
    exact advances (sel.bindRule γ root x k y j l m) (Good.ready root cl.install kn)
  · obtain ⟨f,f',sel,rfl,num⟩ := row3.mp v
    obtain ⟨wu,wv⟩ := wb.feedChildren sel
    have continuation := Kont.second num f' env wv kn
    rw [sel.feedInfo.2.2.2.1] at continuation
    simp (config := {decide := true}) only [buildResult,eqvLit,↓reduceIte]
    exact advances (sel.feedRule γ root x k y j l m) (Good.build x y root f wu env continuation)
  · obtain ⟨f,sel,n,wr⟩ := row4.mp v
    obtain ⟨wu,wv⟩ := wb.sealChildren sel
    have continuation := Kont.unseal n (Kont.wire (H:=runTime) wr wv kn)
    rw [sel.sealInfo.2.2.2.1] at continuation
    simp (config := {decide := true}) only [buildResult,eqvLit,↓reduceIte]
    exact advances (sel.sealRule γ root x k y j l m) (Good.build x y root f wu env continuation)
  · obtain ⟨f,sel,n,mv⟩ := row5.mp v
    have continuation := Kont.unseal n (Kont.transport (leR d) mv kn)
    have step := sel.replayRule γ root x k y j l m
    rw [Exec.Select.reentry,Exec.Select.reentry,Exec.gapOne] at step
    simp (config := {decide := true}) only [buildResult,eqvLit,↓reduceIte]
    exact advances step (Good.build x y root f (wb.replayChild sel) env continuation)
  · exact False.elim (nc rfl)
  · exact False.elim (env.noBot i (row7.mp v))

theorem onBuild (root x y : M) (v : Typed actual d Z g p t u) (wb : BodyOK W γ p)
    (env : Entries actual W γ d l m g e) (kn : Kont actual runTime γ d k j t s) :
    Adv γ d root x (put 1 (pairN p l) k) y (put 1 (pairN (F p) m) j)
      (buildNext d t g u e s) := by
  obtain ⟨f,nc⟩ := cleanTyped env v
  have h : clean u ≠ Z := by intro a;rw [a] at f;exact noEmpty _ _ _ _ _ _ f
  have z := onMarked root x y
    (a:=aOf (head (clean u))) (b:=bOf (head (clean u))) (i:=iOf (head (clean u)))
    (q:=qOf (head (clean u))) (r:=rOf (head (clean u))) (h:=lo (clean u)) (z:=hi (clean u))
    (by rw [showMark,tree_decode h];exact f) nc wb env kn
  exact z

#print axioms onBuild
end Aperture.PRA.Finite.Expr.Data
