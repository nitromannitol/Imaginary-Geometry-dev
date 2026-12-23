import IGBlueprint.Lib.N72_3FinRooFst

/-!
# Node 72.3, `RootStep`: `live_first`

At the time of the first visit of a circle point some circle point is alive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin (Live alive_of_closure)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N64_7Fin (Bx near_end mark_dom value_zero)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_zero radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp coverStep coverInv_step coverStep_im coverStep_self continuousOn_backre coverTip_step)

variable {W : Angle}

/-- Two flows one after the other. -/
theorem live_glue {s T : ℝ≥0} {b y : ℝ} (h1 : ∃ θ : ℝ → ℝ, θ 0 = b ∧ θ s = y ∧ MarkFlow W s θ ∧ ∀ x ∈ Icc (0 : ℝ) s, Real.sin ((θ x - W x.toNNReal) / 2) ≠ 0)
    (h2 : Live (shiftW W s) y T) : Live W b (s + T : ℝ≥0) := by
  obtain ⟨θ, a1, a2, a3, a4⟩ := h1
  obtain ⟨η, b1, b2, b3⟩ := h2
  refine ⟨_, ?_, N58_1Fin.glue a3 b2 (b1.trans a2.symm), fun x hx => ?_⟩
  · simp only [NNReal.zero_le_coe, ite_true]; exact a1
  · by_cases h : x ≤ s
    · simp only [h, ite_true]; exact a4 x ⟨hx.1, h⟩
    · simp only [h, ite_false]
      push Not at h
      have h3 : x - s ∈ Icc (0 : ℝ) T := ⟨by linarith, by have := hx.2; rw [NNReal.coe_add] at this; linarith⟩
      have h4 : shiftW W s (x - s).toNNReal = W x.toNNReal := by
        unfold shiftW; rw [← RadSew.toNNReal_add h3.1]; congr 2; ring
      have := b3 _ h3
      rwa [h4] at this

/-- **At a first visit some circle point is alive.** -/
theorem live_first {r : Radial} (hw : Whole r) (hA : AllGen r.W) {t : ℝ≥0} (ht : 0 < t) {z : ℝ} (hz : radialTip r.W t = cis z)
    (hf : ∀ u < t, radialTip r.W u ≠ cis z) : ∃ b, Live r.W b t := by
  have hpi := Real.pi_gt_three
  obtain ⟨n, hn⟩ := cover_real_of hA hz
  set Z : ℝ := z + 2 * π * n with hZ
  have hcZ : cis Z = cis z := cis_turn z n
  have hn' : radialCoverTip r.W t = (Z : ℂ) := by rw [hn, hZ]; push_cast; ring
  obtain ⟨s, -, -, hst, hbox⟩ := N64_7Fin.pick dense_univ (near_end hA t (show (0 : ℝ) < 1 / 2 by norm_num)) ht
  have hbox := hbox hst.le
  set T := t - s with hT
  have hsT : s + T = t := add_tsub_cancel_of_le hst.le
  have hA' : AllGen (shiftW r.W s) := allGen_shift hA s
  have hW0 : shiftW r.W s 0 = r.W s := by unfold shiftW; rw [add_zero]
  have hstep := coverTip_step hA hst.le
  rw [hn'] at hstep
  have him := N28_2P10.real_of_value hA (N23_1Fin.radialCoverTip_im_nonneg' hA s T) hstep.symm
  set p : ℝ := (radialCoverTip (shiftW r.W s) T).re with hpd
  have hp : radialCoverTip (shiftW r.W s) T = p := Complex.ext (by simp [hpd]) (by simpa using him)
  have hpZ : radialCoverInv r.W s p = Z := by rw [← hp]; exact hstep.symm
  have hnoZ : ∀ u ≤ s, radialTip r.W u ≠ cis Z := fun u hu => by rw [hcZ]; exact hf u (hu.trans_lt hst)
  have hadd : ∀ u, radialTip r.W (s + u) = radialInv r.W s (radialTip (shiftW r.W s) u) := fun u =>
    RadSew.radialTip_add hA.cont (hA.gen0 s).1 (hA'.gen0 u).1
  have hf' : ∀ u < T, radialTip (shiftW r.W s) u ≠ radialTip (shiftW r.W s) T := fun u hu he => by
    refine hf (s + u) (by rw [← hsT]; exact add_lt_add_right hu s) ?_
    rw [hadd, he, ← hadd, hsT, hz]
  have hpW : p ≠ r.W s := fun h => by
    have h1 : radialCoverTip r.W s = Z := by rw [← hpZ, h]; rfl
    refine hnoZ s le_rfl ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), h1, cis_eq_exp]
  have hclZ : cis Z ∈ closure (radialDomain r.W s) := by
    rw [hcZ, ← hz]; exact closure_mono (N20_2.radialDomain_anti hst.le) (N20_2.radialTip_mem_closure (hA.gen0 t))
  have hpb : |p - r.W s| ≤ 1 / 2 := by
    have := (hbox T le_rfl).2; rw [hp, Complex.ofReal_re] at this; exact this
  -- the far point
  have hfar : cis (r.W s + π) ∈ closure (radialDomain (shiftW r.W s) T) := by
    have h1 := mark_dom (N61_2Fin.whole_rest hw hA s) hA' (a := r.W s) (δ := 1 / 2) (T := T) hbox (V := r.W s + π) (by linarith) (by linarith)
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨x, h2, h3⟩ := mem_closure_iff_nhds.1 (RadSew.mem_closure_D_cis (r.W s + π)) _ (inter_mem hU h1)
    exact ⟨x, h2.1, h2.2 h3⟩
  have hfar' : cis (r.W s - π) ∈ closure (radialDomain (shiftW r.W s) T) := by
    have := cis_turn (r.W s - π) 1
    rw [← this]; convert hfar using 2; push_cast; ring
  -- the arc beyond the point
  have harc : ∀ y : ℝ, |y - r.W s| ≤ π → (p < r.W s ∧ y < p ∨ r.W s < p ∧ p < y) → ∀ u ≤ T, radialTip (shiftW r.W s) u ≠ cis y := fun y hy hyp u hu he => by
    obtain ⟨k, hk⟩ := cover_real_of hA' he
    have hk' : radialCoverTip (shiftW r.W s) u = ((y + 2 * π * k : ℝ) : ℂ) := by rw [hk]; push_cast; ring
    have h1 := (hbox u hu).2
    rw [hk', Complex.ofReal_re] at h1
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 hy
    have hk0 : k = 0 := by
      have b1 : (k : ℝ) < 1 := by by_contra! h; nlinarith
      have b2 : (-1 : ℝ) < k := by by_contra! h; nlinarith
      have b3 : k < 1 := by exact_mod_cast b1
      have b4 : -1 < k := by exact_mod_cast b2
      omega
    rw [hk0, Int.cast_zero, mul_zero, add_zero] at hk'
    have h4 := first_out hA' hp hf' hu hk'
    rw [hW0] at h4
    rcases hyp with h | h
    · linarith [h4.1 h.1]
    · linarith [h4.2 h.1]
  -- a point of the arc and its value
  have hp1 := abs_le.1 hpb
  obtain ⟨δ, hδ, hnear⟩ := acc_near hA hnoZ hpZ hclZ (show (0 : ℝ) < 1 by norm_num)
  have hfin : ∀ b y : ℝ, (∀ u ≤ s, radialTip r.W u ≠ cis b) → radialCoverInv r.W s y = b → cis y ∈ closure (radialDomain (shiftW r.W s) T) →
      (∀ u ≤ T, radialTip (shiftW r.W s) u ≠ cis y) → ∃ b, Live r.W b t := fun b y h1 h2 h3 h4 =>
    ⟨b, by rw [← hsT]; exact live_glue (acc_flow hA h1 h2) (alive_of_closure hA' h4 h3)⟩
  rcases lt_or_gt_of_ne hpW with h | h
  · obtain ⟨h1, y, h2, h3⟩ := hnear (Z - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
    have h4 := back_order hA h2 hpZ (by linarith)
    have h5 := abs_lt.1 h3
    have hJ : ∀ x ∈ Ico (r.W s - π) p, ∀ u ≤ T, radialTip (shiftW r.W s) u ≠ cis x := fun x hx =>
      harc x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Or.inl ⟨h, hx.2⟩)
    have hy : y ∈ Ico (r.W s - π) p := ⟨by linarith, h4⟩
    exact hfin _ y h1 h2 (arc_alive hA' isPreconnected_Ico hJ ⟨le_rfl, by linarith⟩ hfar' y hy) (hJ y hy)
  · obtain ⟨h1, y, h2, h3⟩ := hnear (Z + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
    have h4 := back_order hA hpZ h2 (by linarith)
    have h5 := abs_lt.1 h3
    have hJ : ∀ x ∈ Ioc p (r.W s + π), ∀ u ≤ T, radialTip (shiftW r.W s) u ≠ cis x := fun x hx =>
      harc x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Or.inr ⟨h, hx.1⟩)
    have hy : y ∈ Ioc p (r.W s + π) := ⟨h4, by linarith⟩
    exact hfin _ y h1 h2 (arc_alive hA' isPreconnected_Ioc hJ ⟨by linarith, le_rfl⟩ hfar y hy) (hJ y hy)

end IGBlueprint.Lib.N72_3Fin.Roo
