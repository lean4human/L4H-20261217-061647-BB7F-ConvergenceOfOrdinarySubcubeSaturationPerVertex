import Target
import Mathlib

open Finset

/-- If every missing edge outside a permitted repair set is already covered,
a maximal feasible repair saturates the entire host. -/
theorem saturate_within_repair_set {α : Type} [DecidableEq α]
    {host layer repair : Finset α} {forbidden : Finset (Finset α)}
    (layerInHost : layer ⊆ host) (repairInHost : repair ⊆ host)
    (avoids : ∀ copy ∈ forbidden, ¬ copy ⊆ layer)
    (covered : ∀ edge ∈ host, edge ∉ layer → edge ∉ repair →
      ∃ copy ∈ forbidden, copy ⊆ insert edge layer) :
    ∃ result, sat600 host forbidden result ∧ layer ⊆ result ∧
      result ⊆ layer ∪ repair ∧ result.card ≤ layer.card + repair.card := by
  classical
  let feasible := (layer ∪ repair).powerset.filter
    (fun edges => layer ⊆ edges ∧ ∀ copy ∈ forbidden, ¬ copy ⊆ edges)
  have layerFeasible : layer ∈ feasible :=
    mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, subset_refl _, avoids⟩
  obtain ⟨result, membership, maximal⟩ := exists_max_image feasible card ⟨layer, layerFeasible⟩
  obtain ⟨bound, contains, free⟩ := mem_filter.mp membership
  have confined := mem_powerset.mp bound
  refine ⟨result, ⟨confined.trans (union_subset layerInHost repairInHost), free, ?_⟩,
    contains, confined, (card_le_card confined).trans (card_union_le _ _)⟩
  intro edge inHost missing
  have missingLayer : edge ∉ layer := fun h => missing (contains h)
  by_cases inRepair : edge ∈ repair
  · by_contra! stillFree
    have enlarged : insert edge result ∈ feasible := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨mem_union_right _ inRepair, confined⟩),
        contains.trans (subset_insert _ _), stillFree⟩
    exact (not_le_of_gt (card_lt_card (ssubset_insert missing))) (maximal _ enlarged)
  · obtain ⟨copy, isForbidden, witness⟩ := covered edge inHost missingLayer inRepair
    exact ⟨copy, isForbidden, witness.trans (insert_subset_insert _ contains)⟩

/-- If a horizontal defect requires the corresponding edge in the opposite
layer and both endpoints in the crossing set, the total repair cost is
bounded by the symmetric difference restricted to those endpoints. -/
theorem paired_layer_repair_bound {α : Type} [DecidableEq α]
    {host trace left right : Finset α} {forbidden : Finset (Finset α)}
    (leftInHost : left ⊆ host) (rightInHost : right ⊆ host)
    (leftFree : ∀ copy ∈ forbidden, ¬ copy ⊆ left)
    (rightFree : ∀ copy ∈ forbidden, ¬ copy ⊆ right)
    (leftCovered : ∀ edge ∈ host, edge ∉ left → edge ∉ (right \ left) ∩ trace →
      ∃ copy ∈ forbidden, copy ⊆ insert edge left)
    (rightCovered : ∀ edge ∈ host, edge ∉ right → edge ∉ (left \ right) ∩ trace →
      ∃ copy ∈ forbidden, copy ⊆ insert edge right)
    {minimum : ℕ} (exactMinimum : exact600 host forbidden minimum) :
    2 * minimum ≤ left.card + right.card +
      (((right \ left) ∪ (left \ right)) ∩ trace).card := by
  let leftRepair := (right \ left) ∩ trace
  let rightRepair := (left \ right) ∩ trace
  have leftOK : leftRepair ⊆ host := inter_subset_left.trans (sdiff_subset.trans rightInHost)
  have rightOK : rightRepair ⊆ host := inter_subset_left.trans (sdiff_subset.trans leftInHost)
  obtain ⟨newLeft, leftSat, _, _, leftBound⟩ :=
    saturate_within_repair_set leftInHost leftOK leftFree leftCovered
  obtain ⟨newRight, rightSat, _, _, rightBound⟩ :=
    saturate_within_repair_set rightInHost rightOK rightFree rightCovered
  have disjoint : Disjoint leftRepair rightRepair := by
    apply disjoint_left.mpr
    intro edge a b
    exact (mem_sdiff.mp (mem_inter.mp a).1).2 (mem_sdiff.mp (mem_inter.mp b).1).1
  have cost : (((right \ left) ∪ (left \ right)) ∩ trace).card =
      leftRepair.card + rightRepair.card := by
    rw [union_inter_distrib_right]
    exact card_union_of_disjoint disjoint
  have leftMin := exactMinimum.2 newLeft leftSat
  have rightMin := exactMinimum.2 newRight rightSat
  omega

#print axioms saturate_within_repair_set
#print axioms paired_layer_repair_bound
