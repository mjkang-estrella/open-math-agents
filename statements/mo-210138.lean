import Mathlib

/-!
For https://mathoverflow.net/questions/210138 answer the edited question
about a stationary distribution for differences of last-passage times
on a common diagonal of the square lattice. Take the first quadrant
from the origin, with independent geometric weights of tail parameters
a and b on the horizontal and vertical axes, and ab in the interior.
Here a geometric tail parameter r means mass (1-r)r^k at k≥0.

At level n the two arrays record the east and north increments from
the n vertices on the preceding diagonal. At a square with incoming
increments h,v, the northeast passage time minus the southwest time is
w+max(h,v), by the up-right last-passage recursion. Subtracting v and h
gives the two new increments. Fresh axis weights fill the endpoints.
Starting with empty arrays, layer is exactly the probability law
obtained by this diagonal propagation. The theorem identifies its full
joint product law at every level. Consequently each difference of two
passage times on a common diagonal is a sum of independent differences
of geometric variables, one for each lattice step between the endpoints.

Marton Balazs described the exponential stationary-boundary model on
MathOverflow. Here the parallel geometric model gives a discrete proof.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_210138
open Set MeasureTheory ProbabilityTheory

abbrev Param := Set.Ioo (0 : ℝ) 1
def bulkParam (a b : Param) : Param := ⟨a.val*b.val,mul_pos a.2.1 b.2.1,
  (mul_lt_mul_of_pos_right a.2.2 b.2.1).trans_eq (one_mul _) |>.trans b.2.2⟩

noncomputable abbrev geom (a : Param) := geometricMeasure
  (⟨1-a.val,sub_nonneg.mpr a.2.2.le,sub_le_self _ a.2.1.le⟩ : unitInterval)

abbrev Arr (n : ℕ) := Fin n → ℕ
abbrev State (n : ℕ) := Arr n × Arr n
abbrev Input (n : ℕ) := (State n × Arr n) × (ℕ × ℕ)

noncomputable abbrev draws (a : Param) (n : ℕ) : Measure (Arr n) := Measure.pi (fun _ => geom a)

def grow {n : ℕ} (x : Input n) : State (n+1) :=
  let h := x.1.1.1
  let v := x.1.1.2
  let top := fun i => x.1.2 i+max (h i) (v i)
  (Fin.lastCases x.2.1 (fun i => top i-v i), Fin.cons x.2.2 (fun i => top i-h i))

noncomputable def layer (a b : Param) : (n : ℕ) → Measure (State n)
  | 0 => Measure.dirac (0,0)
  | n+1 => (((layer a b n).prod (draws (bulkParam a b) n)).prod ((geom a).prod (geom b))).map grow

def difference {k n : ℕ} (e : Fin k → Fin n) (x : State n) : ℤ :=
  ∑ i, ((x.1 (e i) : ℤ)-(x.2 (e i) : ℤ))

theorem main : ∀ (a b : Param) (n : ℕ), layer a b n = (draws a n).prod (draws b n) ∧
    ∀ (k : ℕ) (e : Fin k ↪ Fin n), (layer a b n).map (difference e) =
      ((draws a k).prod (draws b k)).map (difference id) := by
  sorry

end OMA.S_mo_210138

