import OMAStatements.S_mo_470520
import Mathlib

open Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  let X := Bool × Bool
  let m : Bool × Bool → ℕ := fun p ↦ if p = (false, false) then 0 else 1
  let f : X → ℝ := fun p ↦ m p
  have hm : ∀ p q : Bool × Bool, p ≤ q → m p ≤ m q := by decide +revert
  have hmon : Monotone f := by
    intro p q hp
    change (m p : ℝ) ≤ (m q : ℝ)
    exact_mod_cast hm p q hp
  have hb (p : Bool × Bool) : m p ≤ 1 := by
    dsimp [m]
    split <;> omega
  have htop : f ⊤ = 1 := by
    change ((m (true, true) : ℕ) : ℝ) = 1
    norm_num [m]
  obtain ⟨μ, hμ, hsum, hCDF⟩ := h X f hmon (fun _ ↦ Nat.cast_nonneg _) (fun p ↦ by
    change (m p : ℝ) ≤ 1
    exact_mod_cast hb p) htop
  have h0 := hCDF (false, false)
  have h1 := hCDF (true, false)
  have h2 := hCDF (false, true)
  have hu : (univ : Finset (Bool × Bool)) =
      {(false, false), (true, false), (false, true), (true, true)} := by decide
  have hF0 : univ.filter (fun p : Bool × Bool ↦ p ≤ (false, false)) = {(false, false)} := by decide
  have hF1 : univ.filter (fun p : Bool × Bool ↦ p ≤ (true, false)) =
      {(false, false), (true, false)} := by decide
  have hF2 : univ.filter (fun p : Bool × Bool ↦ p ≤ (false, true)) =
      {(false, false), (false, true)} := by decide
  change (f (false, false)) = ∑ p ∈ univ.filter (fun p : Bool × Bool ↦ p ≤ (false, false)), μ p at h0
  change (f (true, false)) = ∑ p ∈ univ.filter (fun p : Bool × Bool ↦ p ≤ (true, false)), μ p at h1
  change (f (false, true)) = ∑ p ∈ univ.filter (fun p : Bool × Bool ↦ p ≤ (false, true)), μ p at h2
  rw [hF0] at h0
  rw [hF1] at h1
  rw [hF2] at h2
  change (∑ p ∈ (univ : Finset (Bool × Bool)), μ p) = 1 at hsum
  rw [hu] at hsum
  norm_num [f, m, Finset.sum_insert] at h0 h1 h2 hsum
  linarith [hμ (true, true)]
