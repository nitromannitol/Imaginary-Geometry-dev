import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_0ExteriorPullback
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.RadGen
import IGBlueprint.Lib.RadialHolo
import IGBlueprint.Lib.N20_1RadialConvergence
import IGBlueprint.Lib.N23_1CoverContinuity

/-!
# The driver of the reference line of block Q

The reference driver is the driver of a generated ray up to a time `t0`, and from then on a radial driver
`V` read backwards from the value at `t0`. Here: when `V` is generated at all its restarts, so is every restart
of the glued driver after `t0`; and the radial driver of a reciprocal word is such a `V` almost surely, with
a tip whose lift to the covering never returns and which tends to the target.
-/

noncomputable section

namespace IGBlueprint.Lib.N79_1RefTail

open IGBlueprint IGBlueprint.Lib MeasureTheory Metric Set Filter Topology
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW mem_closure_D_cis radialInv_eq_limit)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N20_0 (exteriorDriver)
open scoped NNReal Real

variable {W : Angle} {t : ℝ≥0}

theorem cis_back (c : ℝ) (z : ℂ) : cis c * (cis (-c) * z) = z := by
  rw [← mul_assoc, ← N21_1.cis_add, add_neg_cancel]; simp [cis]

theorem closure_turn {z : ℂ} (hz : z ∈ closure D) (c : ℝ) : cis c * z ∈ closure D := by
  rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz ⊢
  rwa [norm_mul, norm_cis, one_mul]

/-- The inverse map turns with the driver, also on the circle. -/
theorem inv_turn (hW : Continuous W) (hg : diskGenerated W t) (c : ℝ) {v : ℂ} (hv : v ∈ closure D) :
    radialInv (fun s => c + W s) t v = cis c * radialInv W t (cis (-c) * v) := by
  have key : ∀ q ∈ D, radialInv (fun s => c + W s) t q = cis c * radialInv W t (cis (-c) * q) := fun q hq => by
    rw [← N20_1.radialInv_rotate hW (N20_1.mem_D_rotate (-c) hq) c, cis_back]
  by_cases hvD : v ∈ D
  · exact key v hvD
  · refine radialInv_eq_limit (W := fun s => c + W s) (continuous_const.add hW) hv hvD ?_
    have h1 : Tendsto (fun q => cis c * radialInv W t (cis (-c) * q)) (𝓝[D] v)
        (𝓝 (cis c * radialInv W t (cis (-c) * v))) := by
      refine Tendsto.const_mul _ ((hg.1 _ (closure_turn hv _)).tendsto.comp ?_)
      exact tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto v).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun q hq => subset_closure (N20_1.mem_D_rotate _ hq)⟩
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).symm

theorem tip_turn (hW : Continuous W) (hg : diskGenerated W t) (c : ℝ) :
    radialTip (fun s => c + W s) t = cis c * radialTip W t := by
  unfold radialTip
  rw [inv_turn hW hg c (mem_closure_D_cis _), N21_1.cis_add, ← mul_assoc (cis (-c)), ← N21_1.cis_add, neg_add_cancel]
  simp [cis]

/-- A turned generated driver is generated. -/
theorem gen_turn (hW : Continuous W) (hg : ∀ s ≤ t, diskGenerated W s) (c : ℝ) :
    diskGenerated (fun s => c + W s) t := by
  have hWn : Continuous fun s => c + W s := continuous_const.add hW
  have hWc : ContinuousOn (fun s : ℝ => c + W s.toNNReal) (Icc 0 t) :=
    (hWn.comp continuous_real_toNNReal).continuousOn
  refine ⟨?_, radialInv_differentiableOn hWc, RadGen.bijOn_radialInv hWc, RadGen.invOn_radial hWc,
    RadGen.deriv_radialMap_zero hWc, ?_⟩
  · refine ContinuousOn.congr (f := fun v => cis c * radialInv W t (cis (-c) * v)) ?_ fun v hv =>
      inv_turn hW (hg t le_rfl) c hv
    exact continuousOn_const.mul ((hg t le_rfl).1.comp (continuous_const.mul continuous_id).continuousOn
      fun v hv => closure_turn hv _)
  · have hne : cis c ≠ 0 := norm_pos_iff.1 (by rw [norm_cis]; exact zero_lt_one)
    have h0 : (0 : ℂ) ∈ radialDomain W t :=
      RadGen.zero_mem_radialDomain (hW.comp continuous_real_toNNReal).continuousOn
    have h2 := (hg t le_rfl).2.2.2.2.2
    have h3 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
      rw [h2] at h0; exact connectedComponentIn_subset _ _ h0
    have h4 : (fun z => cis c * z) '' (D \ radialTip W '' Icc 0 t) =
        D \ radialTip (fun s => c + W s) '' Icc 0 t := by
      ext z
      constructor
      · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
        refine ⟨N20_1.mem_D_rotate c hq, ?_⟩
        rintro ⟨s, hs, he⟩
        rw [tip_turn hW (hg s hs.2)] at he
        exact hn ⟨s, hs, mul_left_cancel₀ hne he⟩
      · rintro ⟨hz, hn⟩
        refine ⟨cis (-c) * z, ⟨N20_1.mem_D_rotate _ hz, ?_⟩, cis_back c z⟩
        rintro ⟨s, hs, he⟩
        exact hn ⟨s, hs, by rw [tip_turn hW (hg s hs.2), he, cis_back]⟩
    show radialDomain (fun s => c + W s) t = _
    rw [N20_1.radialDomain_rotate, h2, ← h4]
    have h5 := (Homeomorph.mulLeft₀ (cis c) hne).image_connectedComponentIn h3
    have e : ∀ S : Set ℂ, Homeomorph.mulLeft₀ (cis c) hne '' S = (fun z => cis c * z) '' S := fun S => rfl
    rw [e, e] at h5
    rw [h5]
    congr 1
    show cis c * 0 = 0
    rw [mul_zero]

/-- Every restart of the glued driver after `t0` is generated, with a continuous tip. -/
theorem glue_tail {U : ℝ → ℝ} {t0 : ℝ} {V : Angle} (hV : AllGen V)
    (h : ∀ t, t0 ≤ t → U t = U t0 - (V (t - t0).toNNReal - V 0)) :
    ∀ s, t0 ≤ s → Continuous (radialTip (exteriorDriver U s)) ∧
      ∀ u : ℝ≥0, diskGenerated (exteriorDriver U s) u := by
  intro s hs
  set σ : ℝ≥0 := (s - t0).toNNReal with hσ
  set c : ℝ := -V 0 - U t0 with hc
  have hσs : (σ : ℝ) = s - t0 := Real.coe_toNNReal _ (by linarith)
  have e : exteriorDriver U s = fun u => c + shiftW V σ u := by
    funext u
    have hu : t0 ≤ s + (u : ℝ) := by have := u.coe_nonneg; linarith
    have e1 : (s + (u : ℝ) - t0).toNNReal = σ + u := by
      rw [show s + (u : ℝ) - t0 = ((σ + u : ℝ≥0) : ℝ) by push_cast; rw [hσs]; ring, Real.toNNReal_coe]
    change -U (s + u) = c + V (σ + u)
    rw [h _ hu, e1, hc]
    ring
  have hVσ : Continuous (shiftW V σ) := continuous_shiftW hV.cont σ
  have htip : radialTip (fun u => c + shiftW V σ u) = fun u => cis c * radialTip (shiftW V σ) u :=
    funext fun u => tip_turn hVσ (hV.gen σ u) c
  rw [e, htip]
  exact ⟨continuous_const.mul (hV.tip σ), fun u => gen_turn hVσ (fun r _ => hV.gen σ r) c⟩

/-- A fact about the radial driver passes from the one-force word to the reciprocal word. -/
theorem ae_reciprocal {q ρ μ w v : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) {P : Angle → Prop}
    (h : ∀ᵐ r ∂OneRadial q ρ μ w (v + 2 * π - w), P r.W) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), P r.W := by
  let e : Radial ≃ᵐ Radial :=
    { toFun := N20_1R.Sh (-(2 * π))
      invFun := N20_1R.Sh (2 * π)
      left_inv := fun r => by simpa only [neg_neg] using N20_1R.Sh_Sh (-(2 * π)) r
      right_inv := fun r => N20_1R.Sh_Sh (2 * π) r
      measurable_toFun := N20_1R.measurable_Sh _
      measurable_invFun := N20_1R.measurable_Sh _ }
  rw [N20_0.reciprocal_radial_eq_map q ρ μ w v hρ hx]
  change ∀ᵐ r ∂(OneRadial q ρ μ w (v + 2 * π - w)).map e, P r.W
  rw [e.measurableEmbedding.ae_map_iff]
  exact h

/-- The radial driver of a reciprocal word is generated at all its restarts. -/
theorem ae_allGen_reciprocal {q ρ μ w v : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), AllGen r.W :=
  ae_reciprocal hρ hx (N23_1Fin.ae_allGen hq hρ hx)

/-- The tip of the reciprocal word: its lift to the covering is continuous and never returns, and it
tends to the target. -/
theorem ae_tip_reciprocal {q ρ μ w v : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), AllGen r.W ∧ Continuous (N23_1.radialCoverTip r.W) ∧
      Function.Injective (N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) := by
  refine ae_reciprocal (P := fun W => AllGen W ∧ Continuous (N23_1.radialCoverTip W) ∧
    Function.Injective (N23_1.radialCoverTip W) ∧
    (∀ t : ℝ≥0, Complex.exp (Complex.I * N23_1.radialCoverTip W t) = radialTip W t) ∧
    Tendsto (radialTip W) atTop (𝓝 0)) hρ hx ?_
  filter_upwards [N23_1Fin.ae_coverTip_injective (μ := μ) (w := w) hq hρ hx,
    N20_1.n20_1_radial q ρ μ hq.1 hρ w _ hx] with r hA h0
  obtain ⟨hA, hinj⟩ := hA
  have e0 : shiftW r.W 0 = r.W := funext fun u => by simp [shiftW]
  have hg : ∀ t, diskGenerated r.W t := fun t => e0 ▸ hA.gen 0 t
  exact ⟨hA, N23_1.continuous_radialCoverTip_of_restarts hA.cont hg hA.gen hA.tip, hinj,
    fun t => N23_1.radialCoverTip_exp hA.cont (hg t), h0.1⟩

#print axioms glue_tail
#print axioms ae_allGen_reciprocal
#print axioms ae_tip_reciprocal

end IGBlueprint.Lib.N79_1RefTail
