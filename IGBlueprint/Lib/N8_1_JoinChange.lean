import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_LocalChange
import IGBlueprint.Lib.N7_3GeomBase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem JoinChange {s : Side} {u : Wall} {A B : Curve} {x : ℝ}
    (ha : A.Simple) (hb : Piece8 s u A B x) :
    (A.join B).Simple ∧ ∃ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧ (A.join B).run θ = A.finish ∧
      ∃ f : ℝ → ℝ, StrictMonoOn f (Ioo 0 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ Ioo (0 : ℝ) θ ∧ (A.join B).run (f t) = A.run t) ∧
        (∀ r ∈ Ioo (0 : ℝ) θ, ∃ t ∈ Ioo (0 : ℝ) 1, f t = r ∧
          local8 s u (A.join B) r = local8 s u A t) ∧
        ∀ r ∈ Ioo θ 1, local8 s u (A.join B) r = x := by
  obtain ⟨hS, -, -, -, θ, φ, ψ, hθ, hφm, hφc, hφ0, hφθ, hφ1, hψm, hψc, hψ0, hψθ, hψ1,
    hψφ, hφψ, hL, hR⟩ := N7_3Geometry.join_reparam ha hb.1 hb.2.1 hb.2.2.1
  have hθI : θ ∈ unitInterval := ⟨hθ.1.le, hθ.2.le⟩
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hhI : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have half : ∀ t ∈ Ioo (0 : ℝ) 1, t / 2 ∈ unitInterval := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have half' : ∀ t ∈ Ioo (0 : ℝ) 1, (t + 1) / 2 ∈ unitInterval := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf1 : ∀ t ∈ Ioo (0 : ℝ) 1, ψ (t / 2) ∈ Ioo (0 : ℝ) θ := by
    intro t ht
    have a := hψm h0I (half t ht) (by linarith [ht.1])
    have b := hψm (half t ht) hhI (by linarith [ht.2])
    rw [hψ0] at a
    rw [hψθ] at b
    exact ⟨a, b⟩
  have hrun1 : ∀ t ∈ Ioo (0 : ℝ) 1, (A.join B).run (ψ (t / 2)) = A.run t := by
    intro t ht
    rw [hL _ ⟨(hf1 t ht).1.le, (hf1 t ht).2.le⟩, hφψ _ (half t ht),
      show 2 * (t / 2) = t by ring]
  have hf2 : ∀ t ∈ Ioo (0 : ℝ) 1, ψ ((t + 1) / 2) ∈ Ioo θ 1 := by
    intro t ht
    have a := hψm hhI (half' t ht) (by linarith [ht.1])
    have b := hψm (half' t ht) h1I (by linarith [ht.2])
    rw [hψθ] at a
    rw [hψ1] at b
    exact ⟨a, b⟩
  have hrun2 : ∀ t ∈ Ioo (0 : ℝ) 1, (A.join B).run (ψ ((t + 1) / 2)) = B.run t := by
    intro t ht
    rw [hR _ ⟨(hf2 t ht).1.le, (hf2 t ht).2.le⟩, hφψ _ (half' t ht),
      show 2 * ((t + 1) / 2) - 1 = t by ring]
  refine ⟨hS, θ, hθ, ?_, fun t => ψ (t / 2), ?_, fun t ht => ⟨hf1 t ht, hrun1 t ht⟩, ?_, ?_⟩
  · rw [hL θ ⟨hθ.1.le, le_rfl⟩, hφθ, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    rfl
  · intro a ha' b hb' hab
    exact hψm (half a ha') (half b hb') (by linarith)
  · intro r hr
    have hrI : r ∈ unitInterval := ⟨hr.1.le, (hr.2.trans hθ.2).le⟩
    have p1 := hφm h0I hrI hr.1
    have p2 := hφm hrI hθI hr.2
    rw [hφ0] at p1
    rw [hφθ] at p2
    have ht : 2 * φ r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hfr : ψ (2 * φ r / 2) = r := by
      rw [show 2 * φ r / 2 = φ r by ring, hψφ r hrI]
    refine ⟨2 * φ r, ht, hfr, ?_⟩
    refine LocalChange s u (f := fun z => 2 * φ z) (g := fun z => ψ (z / 2)) ?_ ?_ ?_ ?_ ?_
    · exact ((hφc.continuousAt (Icc_mem_nhds hr.1 (hr.2.trans hθ.2))).const_mul 2).tendsto
    · have hc : ContinuousAt ψ (2 * φ r / 2) :=
        hψc.continuousAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      have h := (hc.comp (f := fun z : ℝ => z / 2) (continuousAt_id.div_const 2)).tendsto
      simpa only [Function.comp_def, hfr] using h
    · rw [← hrun1 _ ht, hfr]
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
      rw [hL z ⟨hz.1.le, hz.2.le⟩]
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      exact (hrun1 z hz).symm
  · intro r hr
    have hrI : r ∈ unitInterval := ⟨(hθ.1.trans hr.1).le, hr.2.le⟩
    have p1 := hφm hθI hrI hr.1
    have p2 := hφm hrI h1I hr.2
    rw [hφθ] at p1
    rw [hφ1] at p2
    have ht : 2 * φ r - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hgr : ψ ((2 * φ r - 1 + 1) / 2) = r := by
      rw [show (2 * φ r - 1 + 1) / 2 = φ r by ring, hψφ r hrI]
    rw [← hb.2.2.2 _ ht]
    refine LocalChange s u (f := fun z => 2 * φ z - 1) (g := fun z => ψ ((z + 1) / 2)) ?_ ?_ ?_ ?_ ?_
    · exact (((hφc.continuousAt (Icc_mem_nhds (hθ.1.trans hr.1) hr.2)).const_mul 2).sub_const 1)
    · have hc : ContinuousAt ψ ((2 * φ r - 1 + 1) / 2) :=
        hψc.continuousAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      have h := (hc.comp (f := fun z : ℝ => (z + 1) / 2)
        ((continuousAt_id.add continuousAt_const).div_const 2)).tendsto
      simpa only [Function.comp_def, hgr] using h
    · rw [← hrun2 _ ht, hgr]
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
      rw [hR z ⟨hz.1.le, hz.2.le⟩]
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      exact (hrun2 z hz).symm

end IGBlueprint.Lib.N8_1StageAlign
