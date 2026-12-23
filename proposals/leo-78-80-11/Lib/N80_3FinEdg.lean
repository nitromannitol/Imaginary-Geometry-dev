import IGBlueprint.Lib.N80_3FinEdgCut

/-!
# Node 80.3: `EdgeStep`

The disk angle along the outer edge is increasing and bi-Lipschitz with one constant for all marked cuts of modulus at least 1.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Edg

open N77_4Cht (openStrip Equiv')

local notation "per" => N77_4Cht.period

theorem flip_flip (m : ℝ) (w : ℂ) : (m : ℂ) - (m - w) = w := by ring

theorem flip_back {m : ℝ} (y : ℝ) : Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[openStrip m] ((m : ℂ) + y * Complex.I))
    (𝓝[openStrip m] ((-y : ℝ) * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have e : ((-y : ℝ) : ℂ) * Complex.I = m - (m + y * Complex.I) := by push_cast; ring
    rw [e]
    exact ((by fun_prop : Continuous fun w : ℂ => (m : ℂ) - w).tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw using flip_mem hw

/-- The chosen `diskLift` is a logarithm of the disk coordinate which goes to 0 at the outer edge at height 0. -/
theorem diskLift_spec {I : AnnularCut} (hI : I.marked) (hm : 1 ≤ I.modulus) : DifferentiableOn ℂ I.diskLift I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
    Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  obtain ⟨F, hF, hFe⟩ := outer_uni hI hm
  have h1 : Tendsto I.diskLog (𝓝[openStrip I.modulus] (I.modulus : ℂ)) (𝓝 1) := hI.2.2.2.2.2.2.2.2.1
  have h0 := hF.pre.tendsto hm 0
  have hn := near_edge hm 0
  have hfl := flip_tendsto (m := I.modulus) 0
  have e0 : (I.modulus : ℂ) + (-0 : ℝ) * Complex.I = I.modulus := by simp
  rw [e0] at hfl
  have h2 : Tendsto (fun w => exp (-F w)) (𝓝[openStrip I.modulus] ((0 : ℝ) * Complex.I)) (𝓝 1) :=
    (h1.comp hfl).congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hFe w hw).symm)
  have h3 := tendsto_nhds_unique ((continuous_exp.tendsto _).comp h0.neg) h2
  obtain ⟨n, hn⟩ := exp_eq_one h3
  refine Classical.epsilon_spec (p := fun ζ : ℂ → ℂ => DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧ Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0))
    ⟨fun w => -F (I.modulus - w) - n * per, ?_, ?_, ?_⟩
  · exact ((hF.dif.comp (by fun_prop) fun w hw => flip_mem hw).neg).sub_const _
  · intro w hw
    rw [exp_sub, exp_int, div_one, hFe _ (flip_mem hw), flip_flip]
  · have h4 := flip_back (m := I.modulus) 0
    rw [ofReal_zero, zero_mul, add_zero, neg_zero] at h4
    have h5 := ((h0.comp h4).neg).sub_const (n * per)
    rw [hn, sub_self] at h5
    exact h5

theorem edgeStep : EdgeStep := by
  refine ⟨edgeC, one_le_edgeC, fun I hI hm => ?_⟩
  obtain ⟨F, hF, hFe⟩ := outer_uni hI hm
  obtain ⟨h1, h2, h3⟩ := diskLift_spec hI hm
  obtain ⟨k, hk⟩ := log_const hm (c := fun w => I.diskLift (I.modulus - w) + F w)
    ((h1.comp (by fun_prop) fun w hw => flip_mem hw).add hF.dif) fun w hw => by
      show exp (I.diskLift (I.modulus - w) + F w) = 1
      rw [exp_add, h2 _ (flip_mem hw), ← hFe w hw, ← exp_add, neg_add_cancel, exp_zero]
  have hlim : ∀ y : ℝ, Tendsto I.diskLift (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (k * per - bdry I.modulus F (-y) * Complex.I)) := fun y => by
    refine (((hF.pre.tendsto hm (-y)).comp (flip_back y)).const_sub (k * per)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have := hk _ (flip_mem hw)
    simp only [flip_flip] at this
    rw [← this]; simp
  have hne : ∀ y : ℝ, (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + y * Complex.I)).NeBot := fun y => by
    have h4 := flip_tendsto (m := I.modulus) (-y)
    rw [neg_neg] at h4
    have := near_edge hm (-y)
    exact h4.neBot
  have he : ∀ y : ℝ, I.edgeAngle y = k * (2 * π) - bdry I.modulus F (-y) := fun y => by
    have := hne y
    have h4 : limUnder (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift = _ := (hlim y).limUnder_eq
    show (limUnder (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift).im = _
    rw [h4]; simp [N77_4Cht.period_im, N77_4Cht.period_re]
  have h0 : I.edgeAngle 0 = 0 := by
    have := hne 0
    have h4 : Tendsto I.diskLift (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + (0 : ℝ) * Complex.I)) (𝓝 0) := by
      rw [ofReal_zero, zero_mul, add_zero]; exact h3
    show (limUnder (𝓝[openStrip I.modulus] ((I.modulus : ℂ) + (0 : ℝ) * Complex.I)) I.diskLift).im = 0
    rw [h4.limUnder_eq, zero_im]
  refine ⟨h0, fun y => ?_, fun y y' hy => ?_⟩
  · rw [he, he]
    have := hF.bdry_add hm (-(y + fullTurn))
    rw [show -(y + fullTurn) + 2 * π = -y by unfold fullTurn; ring] at this
    unfold fullTurn at *; linarith
  · have := (hF.edge_lemma hm).1 (-y') (-y) (by linarith)
    rw [he, he]
    rw [show -y - -y' = y' - y by ring] at this
    constructor <;> linarith [this.1, this.2]

end IGBlueprint.Lib.N80_3Fin.Edg
