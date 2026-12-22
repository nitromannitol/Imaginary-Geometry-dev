import IGBlueprint.Targets
import IGBlueprint.Lib.N1_1Access

/-!
# Node 35.3: the image of a radial path tends to its target

* `tendsto_diskToHalf`: the map from the disk to the half-plane is continuous at the center.
* `physicalLimit35`: if the radial tip tends to the center, its image in the region tends to
  the image of the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

theorem tendsto_diskToHalf (u : ℂ) :
    Tendsto (fun z : ℂ => diskToHalf u (pt z)) (𝓝 0) (𝓝 (pt u)) := by
  have hc : ContinuousAt (fun z : ℂ => (u - z * star u) / (1 - z)) 0 := by
    refine ContinuousAt.div ?_ ?_ (by norm_num)
    · fun_prop
    · fun_prop
  have h1 : Tendsto (fun z : ℂ => pt ((u - z * star u) / (1 - z))) (𝓝 0) (𝓝 (pt u)) := by
    have h2 := (N1_1.continuous_pt.continuousAt (x := (u - 0 * star u) / (1 - 0))).tendsto.comp
      hc.tendsto
    have e : (u - 0 * star u) / (1 - 0) = u := by simp
    rw [e] at h2
    exact h2
  refine h1.congr' ?_
  have hn : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
  filter_upwards [hn] with z hz
  show _ = if z = 1 then pole else pt ((u - z * star u) / (1 - z))
  split_ifs
  · contradiction
  · rfl

theorem physicalLimit35 (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (u : ℂ) (hu : u ∈ H) (r : Radial) (ht : Tendsto r.tip atTop (𝓝 0)) :
    Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) := by
  have hc : ContinuousAt f (pt u) :=
    hf.1.1.1.2.2.2.1.continuousAt (N1_1.isOpen_half.mem_nhds ⟨u, hu, rfl⟩)
  exact hc.tendsto.comp ((tendsto_diskToHalf u).comp ht)

end IGBlueprint.Lib.N35_3
