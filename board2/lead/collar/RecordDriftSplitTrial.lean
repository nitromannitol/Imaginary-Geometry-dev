import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1RetainedThreshold

/-! The retained-label drift and the omitted-label drift are exactly
the original force drift, with every original label counted once. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {nL nR mL mR : ℕ}

theorem remoteRecordDrift_split (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∑ i, (Sum.elim (ρL ∘ eL) (ρR ∘ eR)) i/(w t-retainedRecordForces xL xR eL eR w t i))+
      remoteRecordDrift xL ρL xR ρR eL eR w t =
    (∑ i, ρL i/(w t-recordLeft (xL i) w t))+
      ∑ i, ρR i/(w t-recordRight (xR i) w t) := by
  classical
  let L := fun i => ρL i/(w t-recordLeft (xL i) w t)
  let R := fun i => ρR i/(w t-recordRight (xR i) w t)
  have hL : (∑ i∈Finset.univ.filter (fun i => i∈range eL),L i) = ∑ i,L (eL i) := by
    simpa using retained_weight_sum eL L (fun i => i∈range eL) (fun _ => True)
      (fun _ h => h) (fun i => by simp)
  have hR : (∑ i∈Finset.univ.filter (fun i => i∈range eR),R i) = ∑ i,R (eR i) := by
    simpa using retained_weight_sum eR R (fun i => i∈range eR) (fun _ => True)
      (fun _ h => h) (fun i => by simp)
  rw [Fintype.sum_sum_type]
  change ((∑ i,L (eL i))+(∑ i,R (eR i)))+
    ((∑ i∈Finset.univ.filter (fun i => i∉range eL),L i)+
      (∑ i∈Finset.univ.filter (fun i => i∉range eR),R i)) =
    (∑ i,L i)+∑ i,R i
  rw [←hL,←hR,←Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i∈range eL) L,
    ←Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i∈range eR) R]
  ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.remoteRecordDrift_split
