-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib

open Filter Topology

namespace SquareDensityRegrouping

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

/-- Summing the estimate at each endpoint accounts for every layer
vertex exactly once, including in the presence of empty fibers. -/
theorem sum_endpoint_bounds (endpoint : I → V) (weight score : I → ℝ)
    (level coefficient : ℝ)
    (localBound : ∀ v, level - (1 - ∑ i ∈ Finset.univ.filter (fun i => endpoint i = v), weight i) ≤
      (∑ i ∈ Finset.univ.filter (fun i => endpoint i = v), score i) +
        coefficient * ∑ _i ∈ Finset.univ.filter (fun i => endpoint i = v), (1 : ℝ)) :
    level * Fintype.card V - ((Fintype.card V : ℝ) - ∑ i, weight i) ≤
      (∑ i, score i) + coefficient * Fintype.card I := by
  have regroup (f : I → ℝ) :
      (∑ v : V, ∑ i ∈ Finset.univ.filter (fun i => endpoint i = v), f i) = ∑ i, f i := by
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (endpoint i)) f
  have counts : (∑ v : V, ((Finset.univ.filter (fun i => endpoint i = v)).card : ℝ)) =
      (Fintype.card I : ℝ) := by
    simpa using regroup (fun _ => 1)
  have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => localBound v)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    regroup, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [counts] at h
  simpa only [mul_comm (Fintype.card V : ℝ) level] using h

/-- The averaged estimate in the square-density argument follows from the
fiber inequalities and the recorded bounds on the averaged weights. -/
theorem density_of_endpoint_bounds [Nonempty V] (endpoint : I → V) (a T : I → ℝ)
    {K J X R density : ℝ}
    (localBound : ∀ v, (0.500665 : ℝ) -
      (1 - ∑ i ∈ Finset.univ.filter (fun i => endpoint i = v), a i) ≤
      (∑ i ∈ Finset.univ.filter (fun i => endpoint i = v), T i) +
        (0.067655 : ℝ) * ∑ _i ∈ Finset.univ.filter (fun i => endpoint i = v), (1 : ℝ))
    (Kdefinition : K = (Fintype.card I : ℝ) / Fintype.card V)
    (weightLower : 1 - R ≤ (∑ i, a i) / Fintype.card V)
    (scoreUpper : (∑ i, T i) / Fintype.card V ≤ X + 0.067655 * J)
    (Xupper : X ≤ 0.228658 + 1.218 * R)
    (densityLower : K + J ≤ density) :
    4.0205 - (2.218 / 0.067655) * R ≤ density := by
  have positive : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have raw := sum_endpoint_bounds endpoint a T (0.500665 : ℝ) (0.067655 : ℝ) localBound
  have divided := div_le_div_of_nonneg_right raw positive.le
  simp only [add_div, sub_div, mul_div_assoc, div_self positive.ne', mul_one,
    ← Kdefinition] at divided
  linarith

/-- The exact decimal survives any error tending to zero. -/
theorem eventually_above_reduced_density (density error : ℕ → ℝ)
    (errorLimit : Tendsto error atTop (𝓝 0))
    (bounds : ∀ᶠ d in atTop, 4.0205 - (2.218 / 0.067655) * error d ≤ density d)
    {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᶠ d in atTop, 4.0205 - epsilon < density d := by
  have tends : Tendsto (fun d => (4.0205 : ℝ) - (2.218 / 0.067655) * error d)
      atTop (𝓝 (4.0205 : ℝ)) := by simpa using
    (tendsto_const_nhds (x := (4.0205 : ℝ))).sub (errorLimit.const_mul (2.218 / 0.067655))
  have near := tends.eventually (Ioi_mem_nhds (show (4.0205 : ℝ) - epsilon < 4.0205 by linarith))
  filter_upwards [near, bounds] with d hnear hbound
  exact hnear.trans_le hbound

end SquareDensityRegrouping

#print axioms SquareDensityRegrouping.sum_endpoint_bounds
#print axioms SquareDensityRegrouping.density_of_endpoint_bounds
#print axioms SquareDensityRegrouping.eventually_above_reduced_density
