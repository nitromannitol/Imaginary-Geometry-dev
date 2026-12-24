import IGBlueprint.Lib.N79_1CmnInnEdv

/-!
# Node 79.1, `InnerEdge`: the mean of one cut at its inner edge (`MeanStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_1Cmn
open N79_2 (logMap logMap_props)

variable {p : PairParameters} {J : AnnularCut}

/-- `diskShift`, read in the strip -/
def shiftFun (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ :=
  (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w + AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w

theorem log_props (hJ : J.marked) : DifferentiableOn ℂ (phys J) (N79_2.strip J.modulus) ∧
    ∀ w ∈ N79_2.strip J.modulus, ∀ w' ∈ N79_2.strip J.modulus, phys J w = phys J w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I := by
  obtain ⟨-, hF, -, -, -, -, -, hpole, -⟩ := cut_data hJ (ray_spec hJ).1 (ray_spec hJ).2
  obtain ⟨h1, -, -, h4, -⟩ := logMap_props hF fun h => hpole h.1
  exact ⟨h1, h4⟩

theorem open_strip (m : ℝ) : IsOpen (N79_2.strip m) := (isOpen_Ioo (a := (0 : ℝ)) (b := m)).preimage Complex.continuous_re

/-- The physical chart of the strip is open. -/
theorem phys_open (hJ : J.marked) : ∀ s ⊆ N79_2.strip J.modulus, IsOpen s → IsOpen (phys J '' s) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hd, hinj⟩ := log_props hJ
  have hpre : IsPreconnected (N79_2.strip J.modulus) := ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  rcases (hd.analyticOnNhd (open_strip _)).is_constant_or_isOpen hpre with ⟨c, hc⟩ | h
  · exfalso
    have hw1 : ((J.modulus / 2 : ℝ) : ℂ) ∈ N79_2.strip J.modulus := by
      show (((J.modulus / 2 : ℝ) : ℂ)).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
    have hw2 : ((J.modulus / 4 : ℝ) : ℂ) ∈ N79_2.strip J.modulus := by
      show (((J.modulus / 4 : ℝ) : ℂ)).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := hinj _ hw1 _ hw2 ((hc _ hw1).trans (hc _ hw2).symm)
    have h := congrArg Complex.re hj
    simp at h
    linarith
  · exact h

/-- A function of the window is continuous when it is so in the strip. -/
theorem cont_of_strip (hJ : J.marked) {f F : ℂ → ℝ} (hF : ContinuousOn F (N79_2.strip J.modulus))
    (h : ∀ w ∈ N79_2.strip J.modulus, f (phys J w) = F w) : ContinuousOn f (points J.window) := by
  intro z hz
  rw [← (phys_props hJ).2.2] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ContinuousAt.continuousWithinAt fun V hV => ?_
  rw [h w hw] at hV
  have h1 : F ⁻¹' V ∈ 𝓝 w := (hF.continuousAt ((open_strip _).mem_nhds hw)) hV
  obtain ⟨O, hO, hOo, hwO⟩ := mem_nhds_iff.1 (inter_mem h1 ((open_strip J.modulus).mem_nhds hw))
  rw [Filter.mem_map]
  refine mem_of_superset ((phys_open hJ O (fun x hx => (hO hx).2) hOo).mem_nhds ⟨w, hwO, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  show f (phys J x) ∈ V
  rw [h x (hO hx).2]
  exact (hO hx).1

/-- The point of the strip over a physical point is the given one, up to turns. -/
theorem strip_phys (hJ : J.marked) {w : ℂ} (hw : w ∈ N79_2.strip J.modulus) :
    stripPoint J (phys J w) ∈ N79_2.strip J.modulus ∧ ∃ j : ℤ, stripPoint J (phys J w) = w + (j * (2 * π) : ℝ) * Complex.I := by
  have hz : phys J w ∈ points J.window := by rw [← (phys_props hJ).2.2]; exact ⟨w, hw, rfl⟩
  have hex : ∃ w' : ℂ, w'.re ∈ Ioo 0 J.modulus ∧ w'.im ∈ Ico 0 fullTurn ∧ J.logPoint w' = pt (phys J w) := by
    set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
    refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_, ?_⟩
    · have h0 : w.re ∈ Ioo 0 J.modulus := hw
      simpa using h0
    · have h1 := Int.floor_le (w.im / (2 * π))
      have h2 := Int.lt_floor_add_one (w.im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [(phys_props hJ).2.1 w hw]
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (J.modulus : ℂ) = (w - J.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h : (stripPoint J (phys J w)).re ∈ Ioo 0 J.modulus ∧ (stripPoint J (phys J w)).im ∈ Ico 0 fullTurn ∧
      J.logPoint (stripPoint J (phys J w)) = pt (phys J w) := Classical.epsilon_spec hex
  refine ⟨h.1, (log_props hJ).2 w hw _ h.1 (OnePoint.coe_injective ?_)⟩
  show pt _ = pt _
  rw [(phys_props hJ).2.1 _ h.1]; exact h.2.2.symm

/-- `diskShift` in the strip; it does not see the turns. -/
theorem shift_strip (hp : p.good) (hJ : J.marked) : ContinuousOn (shiftFun p J) (N79_2.strip J.modulus) ∧
    ∀ w ∈ N79_2.strip J.modulus, diskShift p J (phys J w) = shiftFun p J w := by
  obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩, hbl, -, hbp, -⟩ := ref_data hJ (tipRead hJ)
  obtain ⟨⟨hζd, -, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hJ
  refine ⟨(((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add (continuousOn_const.mul hτl.1), ?_⟩
  have hFp : ∀ (j : ℤ) (w : ℂ), w ∈ N79_2.strip J.modulus →
      shiftFun p J (w + (j * (2 * π) : ℝ) * Complex.I) = shiftFun p J w := by
    refine collar_periodic fun w hw => ?_
    simp only [shiftFun, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, ref_strength p J hp]
    ring
  intro w hw
  obtain ⟨-, j, hj⟩ := strip_phys hJ hw
  show shiftFun p J (stripPoint J (phys J w)) = shiftFun p J w
  rw [hj, hFp j w hw]

/-- The mean of the word, read physically, is the mean of the cut less `gapFun`. -/
theorem mean_eq (hp : p.good) (hJ : J.marked) {w : ℂ} (hw : w ∈ N79_2.strip J.modulus) :
    (refWord p J).harmonic p.q (refC p) (N79_1Cmn.inChart J (phys J w)) + diskShift p J (phys J w) - J.physicalMean p (phys J w) =
      -gapFun p J w := by
  obtain ⟨hs, j, hj⟩ := strip_phys hJ hw
  have hg := (gap_uniform p J hp hJ (tipRead hJ)).1 j w hw
  have e : J.physicalMean p (phys J w) = J.regularMean p (stripPoint J (phys J w)) +
      AnnularCut.γ p * ((J.diskLift (stripPoint J (phys J w))).im - (stripPoint J (phys J w)).im) +
      chi p.q * J.diskTurn (stripPoint J (phys J w)) := rfl
  have e2 : diskShift p J (phys J w) = shiftFun p J (stripPoint J (phys J w)) := rfl
  have e3 : stubMap J (stripPoint J (phys J w)) = stubMap J w := by rw [hj, stub_turn]
  rw [← hg, ← hj, e, e2, in_phys hJ hw, ← e3]
  unfold shiftFun gapFun refC
  ring

/-- **PART 5.** -/
theorem meanStep : MeanStep := by
  intro p J hp hJ
  have hc := chart_in hJ
  obtain ⟨hs1, hs2⟩ := shift_strip hp hJ
  refine ⟨?_, fun ε hε => ?_⟩
  · refine ContinuousOn.add ?_ (cont_of_strip hJ hs1 hs2)
    have h1 : ContinuousOn ((refWord p J).harmonic p.q (refC p)) (Metric.ball 0 1) := fun z hz =>
      (collar_ref_harmonic p J z hz).1.continuousAt.continuousWithinAt
    exact h1.comp hc.diff.continuousOn hc.maps
  · obtain ⟨δ, hδ, h⟩ := (gap_uniform p J hp hJ (tipRead hJ)).2 ε hε
    obtain ⟨-, -, -, -, -, hr5, -⟩ := ref_read J hJ (tipRead hJ)
    obtain ⟨r, hr1, hr⟩ := hr5 δ hδ
    refine ⟨r, hr1, fun z hz hrz => ?_⟩
    rw [← (phys_props hJ).2.2] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [in_phys hJ hw] at hrz
    beta_reduce
    rw [mean_eq hp hJ hw, abs_neg]
    exact h w hw (not_le.1 fun hle => absurd (hr w hw hle) (not_le.2 hrz))

end IGBlueprint.Lib.N79_1CmnInn
