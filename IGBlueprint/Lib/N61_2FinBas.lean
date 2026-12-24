import IGBlueprint.Lib.N61_2FinDefs
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N28_1FinRadGood
import IGBlueprint.Lib.N23_1FrontierInjective

/-!
# Node 61.2: basic facts on the radial path

`whole_rest`: the rest of a path to the target after a fixed time is such a path.
`arc_disc`: its prefixes lie in the closed disc. `acc_congr`: the accesses depend on the path up to the time of the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.RadSew (shiftW)

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem continuous_cpt : Continuous cpt := OnePoint.continuous_coe.comp continuous_cis

theorem cis_mem (x : ℝ) : cis x ∈ circle := mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I x)

theorem cpt_mem (x : ℝ) : cpt x ∈ unitCircle := mem_image_of_mem _ (cis_mem x)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_two_pi (x : ℝ) : cis (x + fullTurn) = cis x := by
  rw [cis_add]
  have : cis fullTurn = 1 := by
    unfold cis fullTurn; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

theorem cpt_two_pi (x : ℝ) : cpt (x + fullTurn) = cpt x := congrArg pt (cis_two_pi x)

theorem mem_unitCircle {z : ℂ} : pt z ∈ unitCircle ↔ ‖z‖ = 1 :=
  ⟨fun ⟨w, hw, h⟩ => by rw [← OnePoint.coe_injective h]; exact mem_sphere_zero_iff_norm.1 hw, fun h => ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩⟩

/-- The rest of the path goes to the target. -/
theorem lim_rest {r : Radial} (hR : Whole r) (hA : AllGen r.W) (s : ℝ≥0) : Tendsto (radialTip (shiftW r.W s)) atTop (𝓝 0) := by
  have hA' : AllGen (shiftW r.W s) := N28_1Fin.allGen_shift hA s
  have hW := RadSew.contW hA.cont s
  have hd := hA.gen0 s
  have hUo : IsOpen (radialDomain r.W s) := RadGen.isOpen_radialDomain hW
  have h0U : (0 : ℂ) ∈ radialDomain r.W s := RadGen.zero_mem_radialDomain hW
  have h0 : Tendsto (radialTip r.W) atTop (𝓝 0) := hR.lim
  have h00 : Tendsto (fun t : ℝ≥0 => s + t) atTop atTop := tendsto_atTop_mono (fun t => le_add_self) tendsto_id
  have h1 : Tendsto (fun t : ℝ≥0 => radialTip r.W (s + t)) atTop (𝓝 0) := h0.comp h00
  have hstep : ∀ t, radialTip r.W (s + t) = radialInv r.W s (radialTip (shiftW r.W s) t) := fun t =>
    RadSew.radialTip_add hA.cont hd.1 (hA'.gen0 t).1
  have h2 : ∀ᶠ t in atTop, radialMap r.W s (radialTip r.W (s + t)) = radialTip (shiftW r.W s) t := by
    filter_upwards [h1.eventually (hUo.mem_nhds h0U)] with t ht
    have hD : radialTip (shiftW r.W s) t ∈ D := by
      by_contra hn
      have h3 := N49_3Fin.norm_tip hA' t
      have h4 : radialTip (shiftW r.W s) t ∈ circle := mem_sphere_zero_iff_norm.2 (le_antisymm h3 (not_lt.1 fun h => hn (mem_ball_zero_iff.2 h)))
      have h5 := N23_1.radialInv_circle_mem_frontier hA.cont hd h4
      rw [← hstep, hUo.frontier_eq] at h5
      exact h5.2 ht
    rw [hstep]
    exact (RadGen.invOn_radial hW).1 hD
  have hc : ContinuousAt (radialMap r.W s) 0 := (RadGen.hasDerivAt_radialMap_zero hW).continuousAt
  have h3 : Tendsto (fun t => radialMap r.W s (radialTip r.W (s + t))) atTop (𝓝 (radialMap r.W s 0)) := Tendsto.comp hc h1
  rw [RadGen.radialMap_zero hW] at h3
  exact h3.congr' h2

/-- **The rest of the path after a fixed time.** -/
theorem whole_rest {r : Radial} (hR : Whole r) (hA : AllGen r.W) (s : ℝ≥0) : Whole (r.rest s) := by
  have hA' : AllGen (shiftW r.W s) := N28_1Fin.allGen_shift hA s
  constructor
  · have : r.life - s = ⊤ := by rw [hR.life]; exact ENNReal.top_sub_coe
    exact this
  · exact ⟨hA'.tip0.continuousOn, fun t _ => hA'.gen0 t⟩
  · exact lim_rest hR hA s
  · exact hA'.cont

theorem arc_disc {r : Radial} (hR : Whole r) (hA : AllGen r.W) (t T : ℝ≥0) : ((r.rest t).arc T).trace ⊆ closure disc := by
  rw [(whole_rest hR hA t).arc_trace]
  rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
  exact N47_2Fin.mem_cdisc.2 ((whole_rest hR hA t).tip_mem s)

theorem tip_congr {W W' : Angle} {s : ℝ≥0} (h : ∀ u ≤ s, W u = W' u) : radialTip W s = radialTip W' s := by
  unfold radialTip
  rw [N23_1.radialInv_eq_of_prefix fun u hu => h u hu, h s le_rfl]

theorem arcW_congr {W W' : Angle} {t : ℝ≥0} (h : ∀ s ≤ t, W s = W' s) : arcW W t = arcW W' t := by
  unfold arcW
  refine N1_2.ofFun_congr fun v hv => ?_
  have h1 : ((t : ℝ) * v).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.2 hv.2)
  exact congrArg pt (tip_congr fun u hu => h u (hu.trans h1))

theorem acc_congr {u : ℂ} {r r' : Radial} {t : ℝ≥0} (h : ∀ s ≤ t, r.W s = r'.W s) : Acc u r t = Acc u r' t := by
  have h1 : r.inv t = r'.inv t := N23_1.radialInv_eq_of_prefix fun s hs => h s hs
  have h2 : r.arc t = r'.arc t := arcW_congr h
  unfold Acc
  rw [h1, h2]

end IGBlueprint.Lib.N61_2Fin
