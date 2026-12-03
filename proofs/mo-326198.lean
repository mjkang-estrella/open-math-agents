import OMAStatements.S_mo_326198

open OMA.S_mo_326198 MulOpposite

theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  let φ := toEnveloping R L
  let ι : L →ₗ[R] TensorAlgebra R L := TensorAlgebra.ι R
  let B := envelopingBracket R L
  have bracket (x y : L) : B x y = φ (ι x) * φ (ι y) - φ (ι y) * φ (ι x) := by
    change UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ = _
    rw [LieHom.map_lie, Ring.lie_def]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change B x x = 0
    rw [bracket, sub_self]
  · intro x y u v t
    change B x y * φ (t * (ι u * ι v - ι v * ι u)) =
      φ ((ι x * ι y - ι y * ι x) * t) * B u v
    simp only [map_mul, map_sub, bracket]
    rw [mul_assoc]
  · intro x y z
    change (B x y * φ (ι z) - φ (ι z) * B x y) +
      (B y z * φ (ι x) - φ (ι x) * B y z) +
      (B z x * φ (ι y) - φ (ι y) * B z x) = 0
    simp only [bracket]
    noncomm_ring
