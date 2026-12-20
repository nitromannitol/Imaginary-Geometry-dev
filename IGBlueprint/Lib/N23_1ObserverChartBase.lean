import IGBlueprint.Lib.N23_1PastChartRead
import IGBlueprint.Lib.N74_1Norm
import IGBlueprint.Lib.N1_1LiftMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology
attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A compact set containing zero whose exterior component has an
extended normalized reciprocal chart, with arbitrary conformal radius. -/
def ExteriorHull : Set (NonemptyCompacts ℂ) :=
  {K | (0 : ℂ) ∈ (K : Set ℂ) ∧ ∃ s : ℝ, reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s)}

def hullCapacity (K : NonemptyCompacts ℂ) : ℝ :=
  Classical.epsilon fun s => reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s)

def hullChart (K : NonemptyCompacts ℂ) : SphereMap := exteriorInverse (K : Set ℂ) (hullCapacity K)

theorem reciprocal_hullChart {K : NonemptyCompacts ℂ} (hK : K ∈ ExteriorHull) :
    reciprocalDisk (K : Set ℂ) (hullCapacity K) (hullChart K) := Classical.epsilon_spec hK.2

/-- A compact nontrivial locally connected continuum admits the
normalized chart used by the compact-hull readout. -/
theorem mem_exteriorHull_of_continuum {K : NonemptyCompacts ℂ} (h0 : (0 : ℂ) ∈ (K : Set ℂ))
    (hconn : IsConnected (pt '' (K : Set ℂ))) (hn : (pt '' (K : Set ℂ)).Nontrivial)
    (hLC : LocallyConnectedSpace (pt '' (K : Set ℂ))) :
    K ∈ ExteriorHull := by
  obtain ⟨s,F,hF,hout⟩ := N74_1Norm.exists_reciprocalDisk_of h0
    (K.isCompact.image OnePoint.continuous_coe) hconn hn hLC
  refine ⟨h0,s,?_⟩
  exact (Classical.epsilon_spec (show ∃ f, reciprocalDisk (K : Set ℂ) s f ∧
    ∀ z ∉ closure disc, f z = pole from ⟨F,hF,hout⟩)).1

/-- The normalized chart is Borel in the compact hull and disk point,
even when the capacity is allowed to vary. Kernel continuity directly
compares the normalized charts at their respective capacities. -/
theorem exists_compact_chart :
    ∃ F : NonemptyCompacts ℂ × ℂ → Sph, Measurable F ∧
      ∀ K ∈ ExteriorHull, ∀ z ∈ closure D, F (K,z) = hullChart K (pt z) := by
  let φ : NonemptyCompacts ℂ × ℂ → ℂ := fun b => N21_3.recipChart (hullChart b.1) b.2
  obtain ⟨ψ,hψ,hψe⟩ := N21_3.exists_measurable_eqOn (S := ExteriorHull ×ˢ D) (φ := φ) (by
    intro b hb L hL hlim
    have h1 : Tendsto (fun n => (L n).1) atTop (𝓝 b.1) := (continuous_fst.tendsto b).comp hlim
    have h2 : Tendsto (fun n => (L n).2) atTop (𝓝 b.2) := (continuous_snd.tendsto b).comp hlim
    have hc := N21_3.tendstoLocallyUniformlyOn_recipChart
      (fun n => reciprocal_hullChart (hL n).1) (reciprocal_hullChart hb.1)
      (fun n => (hL n).1.1) hb.1.1 b.1.isCompact (N21_3.hConv_of_tendsto h1)
    exact hc.tendsto_comp ((N21_3.differentiableOn_recipChart (reciprocal_hullChart hb.1) hb.1.1).continuousOn _ hb.2)
      hb.2 (tendsto_nhdsWithin_iff.2 ⟨h2,Eventually.of_forall fun n => (hL n).2⟩))
  let G : NonemptyCompacts ℂ × ℂ → Sph := fun b => invert (pt (ψ b))
  have hG : Measurable G := continuous_invert.measurable.comp (OnePoint.continuous_coe.measurable.comp hψ)
  have hread (K : NonemptyCompacts ℂ) (hK : K ∈ ExteriorHull) {z : ℂ} (hz : z ∈ D) :
      G (K,z) = hullChart K (pt z) := by
    change invert (pt (ψ (K,z))) = _
    rw [hψe _ ⟨hK,hz⟩]
    change invert (pt (value (invert (hullChart K (pt z))))) = _
    have hn : invert (hullChart K (pt z)) ≠ pole := by
      intro he
      have hm := (reciprocal_hullChart hK).1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
      have h0 : hullChart K (pt z) = pt 0 := by
        rw [← invert_invert (hullChart K (pt z)),he,invert_pole]
      rw [h0] at hm
      exact (connectedComponentIn_subset _ _ hm) (mem_image_of_mem pt hK.1)
    rw [SectorSeparation.pt_value_of_ne hn,invert_invert]
  obtain ⟨F,hF,hFread⟩ := exists_closed_disk_read hG
  exact ⟨F,hF,fun K hK => hFread K (hullChart K) (reciprocal_hullChart hK).1.2
    (fun z hz => hread K hK hz)⟩

end IGBlueprint.Lib.N23_1
