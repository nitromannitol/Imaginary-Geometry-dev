import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_RealInverse
import IGBlueprint.Lib.N8_1_AffineOnto
import IGBlueprint.Lib.N8_1_AffineUniform
import IGBlueprint.Lib.N8_1_UniformCompose
import IGBlueprint.Lib.N8_1_FullChart
/-! 8.1/73: uniform convergence of charts passes to the normalizations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem NormalLimit {s : Side} {C : Curve} {D : ℕ → Curve} {F : SphereMap} {G : ℕ → SphereMap}
    (hc : Free8 s C) (hd : ∀ n, Free8 s (D n)) (hf : Affine8 s C F)
    (hg : ∀ n, Affine8 s (D n) (G n)) (hu : Uniform8 F G) :
    Uniform8 (inc8 s C) (fun n => inc8 s (D n)) := by
  obtain ⟨hFc, l, y, hl, he⟩ := hf
  choose v w hv hGe using fun n => (hg n).2
  have hFC := FullChart hc
  have honto := AffineOnto hl y
  have hFi : InjOn F (closure half) := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := honto.1.surjOn ha
    obtain ⟨b', hb', rfl⟩ := honto.1.surjOn hb
    have : a' = b' := hFC.2.1 ha' hb' (by rw [he ha', he hb']; exact hab)
    rw [this]
  have he2 : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign, Side.opp]
  have h0 : ∀ x : ℝ, realPt x ∈ closure half := fun x => N1_1.pt_mem_cl (by simp)
  have hz : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have hF0 : F (realPt y) = pt 0 :=
    calc F (realPt y) = F (aff8 l y (realPt 0)) := by rw [honto.2, mul_zero, zero_add]
      _ = inc8 s C (realPt 0) := (he (h0 0)).symm
      _ = pt 0 := by rw [← hz]; exact hFC.2.2.2.1
  have hF1 : F (realPt (l * s.opp.sign + y)) = realPt s.opp.sign :=
    calc F (realPt (l * s.opp.sign + y)) = F (aff8 l y (realPt s.opp.sign)) := by rw [honto.2]
      _ = inc8 s C (realPt s.opp.sign) := (he (h0 _)).symm
      _ = realPt s.opp.sign := hFC.2.2.2.2.2
  have hG0 : ∀ n, G n (realPt (w n)) = pt 0 := fun n =>
    calc G n (realPt (w n)) = G n (aff8 (v n) (w n) (realPt 0)) := by
          rw [(AffineOnto (hv n) (w n)).2, mul_zero, zero_add]
      _ = inc8 s (D n) (realPt 0) := (hGe n (h0 0)).symm
      _ = pt 0 := by rw [← hz]; exact (FullChart (hd n)).2.2.2.1
  have hG1 : ∀ n, G n (realPt (v n * s.opp.sign + w n)) = realPt s.opp.sign := fun n =>
    calc G n (realPt (v n * s.opp.sign + w n)) = G n (aff8 (v n) (w n) (realPt s.opp.sign)) := by
          rw [(AffineOnto (hv n) (w n)).2]
      _ = inc8 s (D n) (realPt s.opp.sign) := (hGe n (h0 _)).symm
      _ = realPt s.opp.sign := (FullChart (hd n)).2.2.2.2.2
  have hw : Tendsto w atTop (𝓝 y) := RealInverse hFc hFi hu (by
    simp only [hG0, hF0]; exact tendsto_const_nhds)
  have h1 : Tendsto (fun n => v n * s.opp.sign + w n) atTop (𝓝 (l * s.opp.sign + y)) :=
    RealInverse hFc hFi hu (by simp only [hG1, hF1]; exact tendsto_const_nhds)
  have hvl : Tendsto v atTop (𝓝 l) := by
    have := (h1.sub hw).mul_const s.opp.sign
    have e1 : ∀ n, (v n * s.opp.sign + w n - w n) * s.opp.sign = v n := fun n => by
      rw [add_sub_cancel_right, mul_assoc, he2, mul_one]
    have e2 : (l * s.opp.sign + y - y) * s.opp.sign = l := by
      rw [add_sub_cancel_right, mul_assoc, he2, mul_one]
    simpa only [e1, e2] using this
  have hc' := UniformCompose hFc hu (AffineUniform hl hvl hw) honto.1.mapsTo
    (fun n => (AffineOnto (hv n) (w n)).1.mapsTo)
  intro ε hε
  filter_upwards [hc' ε hε] with n hn z hz'
  rw [he hz', hGe n hz']
  exact hn z hz'

end IGBlueprint.Lib.N8_1StageAlign
