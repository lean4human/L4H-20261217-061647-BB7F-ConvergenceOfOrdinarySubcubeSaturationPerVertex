-- SPDX-License-Identifier: CC-BY-4.0
import LayerRepair

open Finset

namespace SubcubeDirectionDeletion

/-- Count the size-k deletion sets that omit the direction of the edge and
contain every direction of a square witnessing the missing edge. -/
theorem card_deletions {I : Type*} [DecidableEq I] (directions required : Finset I)
    (direction : I) (k : ℕ) (inDirections : direction ∈ directions)
    (allowed : required ⊆ directions.erase direction) :
    ((directions.powersetCard k).filter fun removed =>
      direction ∉ removed ∧ required ⊆ removed).card =
      if required.card ≤ k then (directions.card - 1 - required.card).choose
        (k - required.card) else 0 := by
  have reindex :
      (directions.powersetCard k).filter (fun removed =>
        direction ∉ removed ∧ required ⊆ removed) =
      ((directions.erase direction).powersetCard k).filter (required ⊆ ·) := by
    ext removed
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  rw [reindex]
  by_cases fits : required.card ≤ k
  · rw [ite_eq_left fits, card_filter_powersetCard_subset required _ k allowed fits,
      card_erase_of_mem inDirections]
  · rw [ite_eq_right fits]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro removed mem
    obtain ⟨size, contains⟩ := mem_filter.mp mem
    exact fits ((card_le_card contains).trans_eq (mem_powersetCard.mp size).2)

/-- Count the surviving edges of a kind for one deletion. For present edges
the required set is empty. For missing edges it lists the other directions
in their square witnesses. -/
def cost {I E : Type*} [DecidableEq I] (edges : Finset E)
    (direction : E → I) (required : E → Finset I) (removed : Finset I) : ℕ :=
  (edges.filter fun edge => direction edge ∉ removed ∧ required edge ⊆ removed).card

/-- If a surviving witness direction gives a witness inside the layer, then
only missing edges that lose all such directions can require repair. -/
theorem complete_layer {I : Type*} {E : Type} [DecidableEq I] [DecidableEq E]
    (direction : E → I) (witness : E → Finset I) (removed : Finset I)
    {host layer missing : Finset E} {forbidden : Finset (Finset E)}
    (within : layer ⊆ host) (avoids : ∀ face ∈ forbidden, ¬ face ⊆ layer)
    (survivingDirection : ∀ edge ∈ host, direction edge ∉ removed)
    (missingInHost : ∀ edge ∈ host, edge ∉ layer → edge ∈ missing)
    (survivingWitness : ∀ edge ∈ host, edge ∉ layer →
      ∀ other ∈ witness edge, other ∉ removed →
        ∃ face ∈ forbidden, face ⊆ insert edge layer) :
    ∃ result, sat600 host forbidden result ∧ layer ⊆ result ∧
      result.card ≤ layer.card + cost missing direction witness removed := by
  let charged := missing.filter fun edge => direction edge ∉ removed ∧ witness edge ⊆ removed
  let repair := charged ∩ host
  have covered : ∀ edge ∈ host, edge ∉ layer → edge ∉ repair →
      ∃ face ∈ forbidden, face ⊆ insert edge layer := by
    intro edge inHost absent uncharged
    have lost : ¬ witness edge ⊆ removed := by
      intro allRemoved
      exact uncharged (mem_inter.mpr ⟨mem_filter.mpr
        ⟨missingInHost edge inHost absent, survivingDirection edge inHost, allRemoved⟩, inHost⟩)
    obtain ⟨other, listed, remains⟩ := Finset.not_subset.mp lost
    exact survivingWitness edge inHost absent other listed remains
  obtain ⟨result, sat, contains, _, bound⟩ :=
    saturate_within_repair_set within (inter_subset_right : repair ⊆ host) avoids covered
  exact ⟨result, sat, contains, bound.trans (Nat.add_le_add_left
    (card_le_card (inter_subset_left : repair ⊆ charged)) _)⟩

/-- Sum the repair costs over all deletions of a fixed size. -/
theorem sum_cost {I E : Type*} [DecidableEq I] (directions : Finset I) (k : ℕ)
    (edges : Finset E) (direction : E → I) (required : E → Finset I)
    (inDirections : ∀ edge ∈ edges, direction edge ∈ directions)
    (allowed : ∀ edge ∈ edges, required edge ⊆ directions.erase (direction edge)) :
    ∑ removed ∈ directions.powersetCard k, cost edges direction required removed =
      ∑ edge ∈ edges, if (required edge).card ≤ k then
        (directions.card - 1 - (required edge).card).choose (k - (required edge).card)
        else 0 := by
  calc
    _ = ∑ removed ∈ directions.powersetCard k, ∑ edge ∈ edges,
        if direction edge ∉ removed ∧ required edge ⊆ removed then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro removed _
      exact (sum_boole (fun edge => direction edge ∉ removed ∧ required edge ⊆ removed) edges).symm
    _ = ∑ edge ∈ edges, ∑ removed ∈ directions.powersetCard k,
        if direction edge ∉ removed ∧ required edge ⊆ removed then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro edge mem
      rw [sum_boole]
      exact card_deletions directions (required edge) (direction edge) k
        (inDirections edge mem) (allowed edge mem)

/-- The aggregate inequality follows from the repair bound for each cut.
The smaller saturation number is counted once for each layer in a cut. -/
theorem averaged_bound {I E : Type*} [DecidableEq I] (directions : Finset I) (k : ℕ)
    (present missing : Finset E) (direction : E → I) (witness : E → Finset I)
    (presentDirections : ∀ edge ∈ present, direction edge ∈ directions)
    (missingDirections : ∀ edge ∈ missing, direction edge ∈ directions)
    (allowed : ∀ edge ∈ missing, witness edge ⊆ directions.erase (direction edge))
    (smaller : ℕ)
    (eachCut : ∀ removed ∈ directions.powersetCard k,
      2 ^ k * smaller ≤ cost present direction (fun _ => ∅) removed +
        cost missing direction witness removed) :
    directions.card.choose k * (2 ^ k * smaller) ≤
      present.card * (directions.card - 1).choose k +
        ∑ edge ∈ missing, if (witness edge).card ≤ k then
          (directions.card - 1 - (witness edge).card).choose (k - (witness edge).card)
          else 0 := by
  have summed := sum_le_sum eachCut
  rw [sum_add_distrib,
    sum_cost directions k present direction (fun _ => ∅) presentDirections
      (fun _ _ => empty_subset _),
    sum_cost directions k missing direction witness missingDirections allowed] at summed
  simpa using summed

end SubcubeDirectionDeletion

#print axioms SubcubeDirectionDeletion.card_deletions
#print axioms SubcubeDirectionDeletion.complete_layer
#print axioms SubcubeDirectionDeletion.sum_cost
#print axioms SubcubeDirectionDeletion.averaged_bound
