import IGBlueprint.Lib.N4_6HistoryRotation
import IGBlueprint.Lib.N4_6ChartCode

/-! Recover continuous boundary chart codes from Borel upper-plane
evaluations whenever actual finite boundary limits exist. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Classical

namespace IGBlueprint.Lib.N4_6BoundaryCode

open IGBlueprint IGBlueprint.Lib.N4_6HistoryRotation IGBlueprint.Lib.N4_6ChartCode
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A vertical probe sequence approaches every finite closed half-plane point
from the open half-plane. -/
theorem vertical_probe_tendsto {z : ℂ} (hz : z ∈ Hbar) :
    Tendsto (fun n : ℕ => z+openingProbe n) atTop (𝓝[H] z) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
  · have h := (openingProbe_tendsto.mono_right nhdsWithin_le_nhds).const_add z
    simpa only [add_zero] using h
  · apply Eventually.of_forall
    intro n
    change 0 < (z+openingProbe n).im
    rw [add_im]
    exact add_pos_of_nonneg_of_pos hz (openingProbe_mem n)

/-- Total compact continuous chart versions from upper-half-plane evaluations.
The Borel code agrees with every genuine continuous extension on that compact. -/
theorem exists_boundary_code {Ω : Type*} [MeasurableSpace Ω] {K : Set Sph}
    (hK : IsCompact K) (a : K) {F : Ω → ℂ → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ G : Ω → C(K,Sph), Measurable G ∧
      ∀ ω (A : SphereMap), ContinuousOn A K →
        (∀ z ∈ K, value z ∈ Hbar ∧
          Tendsto (fun w => pt (F ω w)) (𝓝[H] (value z)) (𝓝 (A z))) →
        ∀ z : K, G ω z = A z := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  letI : Nonempty K := ⟨a⟩
  let B (ω : Ω) (z : K) := limUnder atTop fun n => pt (F ω (value z + openingProbe n))
  have hBm (z : K) : Measurable fun ω => B ω z := by
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact (PathMeasurable.measurable_pt.comp (hF.comp (measurable_id.prodMk measurable_const))).stronglyMeasurable
  obtain ⟨G,hG,hGe⟩ := exists_continuous_code (X := K) (Y := Sph) hBm
  refine ⟨G,hG,?_⟩
  intro ω A hA hlim z
  have hB (w : K) : B ω w = A w := Tendsto.limUnder_eq
    ((hlim w w.2).2.comp (vertical_probe_tendsto (hlim w w.2).1))
  have hBc : Continuous (B ω) := (hA.comp_continuous continuous_subtype_val fun w => w.2).congr fun w => (hB w).symm
  exact (hGe ω hBc z).trans (hB z)

end IGBlueprint.Lib.N4_6BoundaryCode
