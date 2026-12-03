import Mathlib

/-! https://mathoverflow.net/questions/125549 asks whether every spinor-positive
isometry of an orthogonal sum of hyperbolic planes and E₈ lattices is a product
of reflections in integral vectors of square minus two. Coordinates are in
hyperbolic pairs and in simple-root bases of E₈, whose tree has arms of lengths
one, two and four. The lattice consists of the integral coordinate vectors.
An orthogonal map is specified by a reflection decomposition in its real span,
and each positive-square reflection contributes minus one to the spinor sign.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella -/
namespace OMA.S_mo_125549

abbrev V (h e : ℕ) (R : Type) := ((Fin h → R) × (Fin h → R)) × (Fin e → Fin 8 → R)

def E8edges : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]

noncomputable def form {h e : ℕ} (x y : V h e ℝ) : ℝ :=
  (∑ i, (x.1.1 i*y.1.2 i+x.1.2 i*y.1.1 i)) +
  ∑ j, (2*(∑ i, x.2 j i*y.2 j i)-
    (E8edges.map (fun p ↦ x.2 j p.1*y.2 j p.2+x.2 j p.2*y.2 j p.1)).sum)

def embed {h e : ℕ} (x : V h e ℤ) : V h e ℝ :=
  ((fun i ↦ x.1.1 i, fun i ↦ x.1.2 i), fun j i ↦ x.2 j i)

def lattice (h e : ℕ) := Set.range (@embed h e)

noncomputable def reflect {h e : ℕ} (w x : V h e ℝ) : V h e ℝ :=
  x - (2*form x w / form w w) • w

noncomputable def action {h e : ℕ} (ws : List (V h e ℝ)) (x : V h e ℝ) : V h e ℝ :=
  ws.foldr reflect x

theorem main : ∀ (h e : ℕ) (ws : List (V h e ℝ)),
    (∀ w ∈ ws, form w w ≠ 0) →
    (ws.map (fun w ↦ if 0 < form w w then (-1:ℤ) else 1)).prod = 1 →
    action ws '' lattice h e = lattice h e →
    ∃ roots : List (V h e ℝ), (∀ w ∈ roots, w ∈ lattice h e ∧ form w w = -2) ∧
      action roots = action ws := by sorry

end OMA.S_mo_125549

