import ParameterFreeReadersRank.VeblenWitness.TreeRank

namespace Aperture.Tree
open Ordinal

theorem ordinalRankMono {t u : Tree Nat} (h : t ≼ u) : ordinalRank t≤ordinalRank u := by
  induction t generalizing u with
  | leaf=>rw [ordinalRankLeaf]; exact zero_le
  | node f ih=>
    cases u with
    | leaf=>exact False.elim h
    | node g=>
      rw [ordinalRankNode,ordinalRankNode]
      apply Ordinal.iSup_le
      intro a
      obtain ⟨b,hb⟩:=h a
      have hh := Order.succ_le_succ (ih a hb)
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one] at hh
      exact hh.trans (Ordinal.le_iSup (fun i=>ordinalRank (g i)+1) b)
end Aperture.Tree
