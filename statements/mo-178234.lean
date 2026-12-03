import Mathlib

/-!
https://mathoverflow.net/questions/178234 asks where the graphs K₅, K₃,₃
and the Petersen graph occur in a maximal-order-type well-order extending
the finite graph minor relation. None has a determined position. In fact
every finite graph containing an edge can have arbitrarily large finite
positions among extensions of that same maximal order type. Graphs are
finite undirected simple graphs up to isomorphism. A minor model consists
of disjoint nonempty connected branch sets joined along every required
edge. Position means the ordinal type of the strict initial segment.
The MathOverflow question had no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_178234

abbrev Labeled := Σ n : ℕ, SimpleGraph (Fin n)

def graphIso : Setoid Labeled where
  r g h := Nonempty (g.2 ≃g h.2)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩,
    fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

abbrev Graph := Quotient graphIso
def graph (g : Labeled) : Graph := Quotient.mk graphIso g

def Model (g h : Labeled) : Prop :=
  ∃ b : Fin g.1 → Set (Fin h.1), (∀ i, (b i).Nonempty ∧ (h.2.induce (b i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (b i) (b j)) ∧
    ∀ i j, g.2.Adj i j → ∃ u ∈ b i, ∃ v ∈ b j, h.2.Adj u v

def Minor (G H : Graph) : Prop :=
  ∃ g h, graph g = G ∧ graph h = H ∧ Model g h

def HasEdge (G : Graph) : Prop := ∃ g, graph g = G ∧ ∃ i j, g.2.Adj i j

structure Extension where
  rel : Graph → Graph → Prop
  well : IsWellOrder Graph rel
  respects : ∀ G H, Minor G H → G ≠ H → rel G H

def length (r : Extension) : Ordinal := @Ordinal.type _ r.rel r.well
def place (r : Extension) (G : Graph) : Ordinal := @Ordinal.typein _ r.rel r.well G

theorem main : ∀ r : Extension, (∀ t : Extension, length t ≤ length r) →
    ∀ G : Graph, HasEdge G → ∀ n : ℕ, ∃ t : Extension,
      length t = length r ∧ (n : Ordinal) ≤ place t G ∧ place t G < Ordinal.omega0 := by
  sorry

end OMA.S_mo_178234
