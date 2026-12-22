import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N1_1Prefix

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem BankClock {s : Side} {C : Curve} (hc : Free8 s C) :
    bank (inc8 s C) s = C.openTrace ∧
    ∃ θ : ℝ → ℝ, BijOn θ (Ioi 0) (Ioo 0 1) ∧ ContinuousOn θ (Ici 0) ∧
      θ 0 = 0 ∧ ∀ r : ℝ, 0 < r → C.run (θ r) = inc8 s C (realPt (s.sign * r)) := by
  obtain ⟨hcont, hinj, -, h0, -, -⟩ := FullChart hc
  have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hbank : bank (inc8 s C) s = C.openTrace := by
    have hfp := N7_3ActiveStep.full_ray_pocket_ext (s := s.opp) hc.1 hc.2.1 hc.2.2
    have h1 := hfp.2.1.2.2.2.2.2.2.2.1
    have hside := hfp.2.2.1
    have hf := hfp.2.2.2.2.1
    have hl := hfp.2.2.2.2.2.1
    have h1' := h1
    rw [hside, show s.opp.opp = s by cases s <;> rfl] at h1'
    unfold inc8
    simpa only [Pocket.arc, hf, hl, N1_1.part_zero_one] using h1'
  refine ⟨hbank, ?_⟩
  have hrc : Continuous fun r : ℝ => realPt (s.sign * r) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  have hinj' : ∀ a b : ℝ, inc8 s C (realPt (s.sign * a)) = inc8 s C (realPt (s.sign * b)) → a = b := by
    intro a b h
    have h1 := hinj (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _) h
    have h2 := Complex.ofReal_injective (OnePoint.coe_injective h1)
    have hsne : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
    exact mul_left_cancel₀ hsne h2
  have hex : ∀ r : ℝ, 0 < r → ∃ t ∈ Ioo (0 : ℝ) 1, C.run t = inc8 s C (realPt (s.sign * r)) := by
    intro r hr
    have hmem : inc8 s C (realPt (s.sign * r)) ∈ bank (inc8 s C) s :=
      ⟨_, ⟨s.sign * r, show 0 < s.sign * (s.sign * r) by rwa [← mul_assoc, hsq, one_mul], rfl⟩, rfl⟩
    rw [hbank] at hmem
    exact hmem
  choose f hf hfe using hex
  let θ : ℝ → ℝ := fun r => if h : 0 < r then f r h else 0
  have hθ : ∀ r (h : 0 < r), θ r = f r h := fun r h => dif_pos h
  have hθ0 : θ 0 = 0 := dif_neg (lt_irrefl _)
  have hrun : ∀ r : ℝ, 0 < r → C.run (θ r) = inc8 s C (realPt (s.sign * r)) := fun r hr => by
    rw [hθ r hr]; exact hfe r hr
  have hmaps : ∀ r : ℝ, 0 < r → θ r ∈ Ioo (0 : ℝ) 1 := fun r hr => by
    rw [hθ r hr]; exact hf r hr
  have hbij : BijOn θ (Ioi 0) (Ioo 0 1) := by
    refine ⟨fun r hr => hmaps r hr, fun a ha b hb h => ?_, fun t ht => ?_⟩
    · exact hinj' a b (by rw [← hrun a ha, ← hrun b hb, h])
    · have hmem : C.run t ∈ bank (inc8 s C) s := hbank ▸ ⟨t, ht, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hmem
      have hx' : 0 < s.sign * x := hx
      have hxe : s.sign * (s.sign * x) = x := by rw [← mul_assoc, hsq, one_mul]
      refine ⟨s.sign * x, hx', ?_⟩
      have h1 : C.run (θ (s.sign * x)) = C.run t := by
        rw [hrun _ hx', hxe]; exact he
      have h2 := hmaps _ hx'
      exact hc.1 ⟨h2.1.le, h2.2.le⟩ ⟨ht.1.le, ht.2.le⟩ h1
  refine ⟨θ, hbij, ?_, hθ0, hrun⟩
  have hI : ∀ r : Ici (0 : ℝ), θ r ∈ unitInterval := by
    rintro ⟨r, hr⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with h | h
    · show θ r ∈ unitInterval
      rw [← h, hθ0]; exact unitInterval.zero_mem
    · exact ⟨(hmaps r h).1.le, (hmaps r h).2.le⟩
  let T : Ici (0 : ℝ) → unitInterval := fun r => ⟨θ r, hI r⟩
  let e : unitInterval → Sph := fun q => C.run q
  have hec : Continuous e := (N17_2Window.continuous_run C).comp continuous_subtype_val
  have hei : Function.Injective e := fun x y hxy => Subtype.ext (hc.1 x.2 y.2 hxy)
  have hemb := (hec.isClosedEmbedding hei).isInducing
  have heT : e ∘ T = fun r : Ici (0 : ℝ) => inc8 s C (realPt (s.sign * (r : ℝ))) := by
    funext ⟨r, hr⟩
    show C.run (θ r) = inc8 s C (realPt (s.sign * r))
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with h | h
    · rw [← h, hθ0, mul_zero, show realPt 0 = pt 0 by simp [realPt], h0]
      exact hc.2.1.1
    · exact hrun r h
  have hT : Continuous T := by
    rw [hemb.continuous_iff, heT]
    exact hcont.comp_continuous (hrc.comp continuous_subtype_val)
      fun r => N4_5J.realPt_mem_closure _
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_subtype_val.comp hT

end IGBlueprint.Lib.N8_1StageAlign
