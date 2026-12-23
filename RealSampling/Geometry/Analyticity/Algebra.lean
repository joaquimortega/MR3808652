/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# A Bezout identity in a radical ideal of polynomials

The algebraic step of the analyticity theorem (`blueprint/M07_Geometry.md`): a nonzero radical
ideal of `R[X]` contains a polynomial `Q` which is coprime with `Q'` over the fraction field of `R`.
-/

open Polynomial
open scoped nonZeroDivisors

@[expose] public section

namespace RealSampling

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A polynomial of minimal degree in a radical ideal of `R[X]` is squarefree over the fraction
field of `R`. -/
theorem squarefree_map_of_minimal_natDegree {I : Ideal R[X]} (hI : I.IsRadical) {Q : R[X]}
    (hQI : Q ∈ I) (hQ0 : Q ≠ 0) (hmin : ∀ P ∈ I, P ≠ 0 → Q.natDegree ≤ P.natDegree) :
    Squarefree (Q.map (algebraMap R (FractionRing R))) := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R
      (FractionRing R)
  have hq0 : Q.map (algebraMap R (FractionRing R)) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hQ0
  intro x ⟨s, hs⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hq0] at hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [hq0] at hs
  by_contra hx
  have hxdeg : 0 < x.natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hx ?_
    rw [eq_C_of_natDegree_eq_zero h] at hx0 ⊢
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 (C_ne_zero.1 hx0))
  obtain ⟨b, hb, hG⟩ := IsLocalization.integerNormalization_spec R⁰ x
  obtain ⟨c, hc, hS⟩ := IsLocalization.integerNormalization_spec R⁰ s
  set G := IsLocalization.integerNormalization R⁰ x
  set S := IsLocalization.integerNormalization R⁰ s
  rw [← algebraMap_smul (FractionRing R) b x, smul_eq_C_mul] at hG
  rw [← algebraMap_smul (FractionRing R) c s, smul_eq_C_mul] at hS
  have hb0 : algebraMap R (FractionRing R) b ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hb)
  have hc0 : algebraMap R (FractionRing R) c ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hc)
  have hkey : G * G * S = C (b * b * c) * Q := by
    apply Polynomial.map_injective _ hinj
    simp only [Polynomial.map_mul, map_C, map_mul, hG, hS, hs]
    ring
  have hGS : G * S ∈ I := by
    refine hI ⟨2, ?_⟩
    have : (G * S) ^ 2 = S * C (b * b * c) * Q := by
      rw [mul_assoc S, ← hkey]; ring
    rw [this]
    exact I.mul_mem_left _ hQI
  have hGdeg : G.natDegree = x.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hG, natDegree_C_mul hb0]
  have hSdeg : S.natDegree = s.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hS, natDegree_C_mul hc0]
  have hG0 : G ≠ 0 := by
    rintro h
    rw [h, natDegree_zero] at hGdeg
    omega
  have hS0 : S ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hS
    exact mul_ne_zero (C_ne_zero.2 hc0) hs0 hS.symm
  have hQdeg : Q.natDegree = x.natDegree + x.natDegree + s.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hs, natDegree_mul (mul_ne_zero hx0 hx0) hs0,
      natDegree_mul hx0 hx0]
  have := hmin _ hGS (mul_ne_zero hG0 hS0)
  rw [natDegree_mul hG0 hS0] at this
  omega

/-- A nonzero radical ideal of `R[X]`, in characteristic zero, contains a polynomial `Q` that
satisfies a Bezout identity `A Q + B Q' = D` with `D ∈ R` nonzero. -/
theorem exists_mem_bezout [CharZero R] {I : Ideal R[X]} (hI : I.IsRadical) (h0 : I ≠ ⊥) :
    ∃ Q ∈ I, ∃ A B : R[X], ∃ D : R, D ≠ 0 ∧ A * Q + B * derivative Q = C D := by
  classical
  have hex : ∃ d, ∃ P ∈ I, P ≠ 0 ∧ P.natDegree = d := by
    obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    exact ⟨_, P, hP, hP0, rfl⟩
  obtain ⟨Q, hQI, hQ0, hQd⟩ := Nat.find_spec hex
  have hsq := squarefree_map_of_minimal_natDegree hI hQI hQ0
    fun P hP hP0 ↦ hQd ▸ Nat.find_min' hex ⟨P, hP, hP0, rfl⟩
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R
      (FractionRing R)
  have : CharZero (FractionRing R) := charZero_of_injective_algebraMap hinj
  obtain ⟨a, b, hab⟩ := PerfectField.separable_iff_squarefree.2 hsq
  rw [derivative_map] at hab
  obtain ⟨d₁, hd₁, hA⟩ := IsLocalization.integerNormalization_spec R⁰ a
  obtain ⟨d₂, hd₂, hB⟩ := IsLocalization.integerNormalization_spec R⁰ b
  set A := IsLocalization.integerNormalization R⁰ a
  set B := IsLocalization.integerNormalization R⁰ b
  rw [← algebraMap_smul (FractionRing R) d₁ a, smul_eq_C_mul] at hA
  rw [← algebraMap_smul (FractionRing R) d₂ b, smul_eq_C_mul] at hB
  refine ⟨Q, hQI, C d₂ * A, C d₁ * B, d₁ * d₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hd₁) (nonZeroDivisors.ne_zero hd₂), ?_⟩
  apply Polynomial.map_injective _ hinj
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_mul, hA, hB]
  linear_combination (C (algebraMap R (FractionRing R) d₁) * C (algebraMap R (FractionRing R)
      d₂)) * hab

end RealSampling
