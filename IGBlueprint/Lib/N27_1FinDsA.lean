import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N27_1Q8
import IGBlueprint.Lib.N27_1FinTail
import IGBlueprint.Lib.N27_3FinRead

/-!
# Node 27.1: readings of a field near a bank

`ae_sum_top`: let the field in `U` have a zero boundary law in `W`, with a mean whose values at the bank of
the chart `φ` are the constant `c` after the subtraction of the argument. Then the readings of this field
through `φ` at scales shrinking to the origin have an infinite sum, and each of them is dominated by the
reading of the model field in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Q8 (psi psi_diff psi_inj psi_maps psi_im)

theorem coord_cut {U W A : Window} (hWU : W ≤ U) {g : ℂ → ℂ} {b : ℂ → ℝ} (σ : ℝ)
    (hd : DifferentiableOn ℂ g (points A)) (hi : InjOn g (points A)) (hm : MapsTo g (points A) (points W))
    (hb : ContinuousOn b (points A)) (u : Fld U) :
    coordField A g b σ (restrictField W u) = coordField A g b σ u := by
  have h1 : restrictField W u = coordField W (fun z => z) (fun _ => 0) σ u := by
    rw [← N27_3Fin.pullAdd_self hWU]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) u
  rw [h1]
  exact N14_1.coordField_comp_on σ differentiableOn_id (fun _ _ _ _ h => h) hWU continuousOn_const hd hi hm hb
    (fun _ _ => rfl) (fun _ _ => by simp) u

theorem coord_meas {U A : Window} {g : ℂ → ℂ} {b : ℂ → ℝ} (σ : ℝ) (hd : DifferentiableOn ℂ g (points A))
    (hi : InjOn g (points A)) (hm : MapsTo g (points A) (points U)) (hb : ContinuousOn b (points A)) :
    Measurable (coordField A g b σ : Fld U → Fld A) :=
  N27_1Q8.meas_pull hd hi hm (continuousOn_const.mul hb)

theorem psi_norm {w v : ℂ} {ρ : ℝ} (hv : ‖v‖ ≤ ρ) : ‖psi w v‖ ≤ ‖w‖ * (ρ + 1) := by
  have h1 : ‖(w.im : ℂ) * v‖ ≤ ‖w‖ * ρ := by
    rw [norm_mul]
    refine mul_le_mul ?_ hv (norm_nonneg _) (norm_nonneg _)
    rw [Complex.norm_real]; exact Complex.abs_im_le_norm w
  have h2 : ‖(w.re : ℂ)‖ ≤ ‖w‖ := by rw [Complex.norm_real]; exact Complex.abs_re_le_norm w
  unfold psi
  linarith [norm_add_le ((w.im : ℂ) * v) (w.re : ℂ)]

theorem zero_maps (W : Window) : ∀ w ∈ points W, w + 0 ∈ points W := fun w hw => by rwa [add_zero]

/-- The law of a field with a constant added. -/
theorem law_shift {W : Window} (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ} (hm : ContinuousOn m (points W))
    (c : ℝ) : (gffLaw W m).map (moveField W 0 c) = gffLaw W fun w => m w + c := by
  have hml : LocallyIntegrableOn m (points W) := hm.locallyIntegrableOn W.isOpen.measurableSet
  have hml' : LocallyIntegrableOn (fun w => m w + c) (points W) :=
    (hm.add continuousOn_const).locallyIntegrableOn W.isOpen.measurableSet
  have h0 := N25_2.gff_gffLaw hW hml
  have h1 := N25_2.gff_gffLaw hW hml'
  have := N25_2.isProbabilityMeasure_gffLaw hW hml
  have := N25_2.isProbabilityMeasure_gffLaw hW hml'
  have hM : Measurable (moveField W 0 c : Fld W → Fld W) := N28_2Fin.measurable_moveField (zero_maps W)
  refine N21_2Fin.finite_law_fld fun φ => ?_
  have hb : N28_2Fin.bk 0 (zero_maps W) φ = φ := by
    ext w; rw [N28_2Fin.bk_apply, sub_zero]
  rw [integral_map hM.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable]
  have e : ∀ x : Fld W, cis (moveField W 0 c x φ) = cis (c * mass φ) * cis (x φ) := fun x => by
    rw [N28_2Fin.moveField_apply (zero_maps W), hb, add_comm, N21_2.cis_add]
  simp only [e]
  rw [integral_const_mul]
  have h2 := N26_1Fin.gff_char hW h0 φ
  have h3 := N26_1Fin.gff_char hW h1 φ
  simp only [id_eq] at h2 h3
  rw [h2, h3]
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport hφc
  have hi' : Integrable fun w => m w * φ w := N21_2Fin.integrable_mul_test hm φ
  have hmean : ∫ w, (m w + c) * φ w = (∫ w, m w * φ w) + c * mass φ := by
    simp only [add_mul]
    rw [integral_add hi' (hi.const_mul c), integral_const_mul]
    rfl
  rw [hmean]
  have h5 := N25_1Fin.charGaussian_split (∫ w, m w * φ w) (c * mass φ) (greenCov (points W) φ φ) 0 0
  simp only [mul_zero, add_zero, zero_div, neg_zero, sub_zero, Real.exp_zero, Complex.ofReal_one,
    mul_one] at h5
  exact h5.symm

/-- Piece Q3 with a constant subtracted from the argument. -/
theorem bank_ac_shift {W : Window} (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ} (hm : Harmonic (points W) m) {r : ℝ}
    {φ : ℂ → ℂ} (hφ : bankChart (points W) r φ) {τ : ℂ → ℝ} (hτ : Lift (halfDisk r) φ τ) {σ θ c : ℝ}
    (hb : ∀ x ∈ Ioo (-r) r, Tendsto (fun w => m (φ w) - σ * (τ w - θ)) (𝓝[halfDisk r] (x : ℂ)) (𝓝 c)) {r' : ℝ}
    (h0 : 0 < r') (hr : r' < r) :
    (gffLaw W m).map (coordField (hCap r') φ (fun w => τ w - θ) σ) ≪
      (gffLaw hWin fun _ => c).map (restrictField (hCap r')) := by
  have hc : ContinuousOn m (points W) := fun w hw => (hm w hw).1.continuousAt.continuousWithinAt
  have hm' : Harmonic (points W) fun w => m w + σ * θ := fun w hw =>
    (hm w hw).add (N21_3.harmonicAt_const _ _)
  have h1 := N27_1Q3.bank_ac hW hm' hφ hτ (σ := σ) (c := c)
    (fun x hx => (hb x hx).congr fun w => by ring) h0 hr
  rw [← law_shift hW hc] at h1
  have hpt : points (hCap r') = halfDisk r' := N27_1Q3.points_hCap _
  have hsub : halfDisk r' ⊆ halfDisk r := fun v hv => ⟨hv.1, ball_subset_ball hr.le hv.2⟩
  have k1 : DifferentiableOn ℂ φ (points (hCap r')) := hpt ▸ hφ.2.1.mono hsub
  have k2 : InjOn φ (points (hCap r')) := hpt ▸ hφ.2.2.1.mono hsub
  have k3 : MapsTo φ (points (hCap r')) (points W) := hpt ▸ hφ.2.2.2.1.mono_left hsub
  have k4 : ContinuousOn τ (points (hCap r')) := hpt ▸ hτ.1.mono hsub
  rw [Measure.map_map (coord_meas σ k1 k2 k3 k4) (N28_2Fin.measurable_moveField (zero_maps W))] at h1
  have e : (coordField (hCap r') φ (fun w => τ w - θ) σ : Fld W → Fld (hCap r')) =
      coordField (hCap r') φ τ σ ∘ moveField W 0 (σ * θ) := by
    funext u
    have h2 := N4_6FieldCompose.pullAdd_comp (U := W) (V := W) (W := hCap r') (f := fun w => w + 0) (g := φ)
      (a := fun _ => σ * θ) (b := fun w => -σ * τ w) (by fun_prop) (add_left_injective 0).injOn (zero_maps W)
      continuousOn_const k1 k2 k3 (continuousOn_const.mul k4) u
    refine Eq.trans ?_ h2.symm
    exact N14_1.pullAdd_congrOn (fun w _ => (add_zero _).symm) (fun w _ => by ring) u
  rw [e]
  exact h1

theorem ae_sum_top {U W : Window} (hWU : W ≤ U) (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ}
    (hm : Harmonic (points W) m) {μ : Measure (Fld U)} (hμ : μ.map (restrictField W) = gffLaw W m) {r : ℝ}
    {φ : ℂ → ℂ} (hφ : bankChart (points W) r φ) {τ : ℂ → ℝ} (hτ : Lift (halfDisk r) φ τ) {σ θ c : ℝ}
    (hb : ∀ x ∈ Ioo (-r) r, Tendsto (fun w => m (φ w) - σ * (τ w - θ)) (𝓝[halfDisk r] (x : ℂ)) (𝓝 c))
    {A : Window} (hA : A ≤ hWin) (hAb : Bornology.IsBounded (points A)) {G : Fld A → ℝ≥0∞} (hG : Measurable G)
    (hG1 : ∀ u, G u ≤ 1) (hpos : ∫⁻ h, G (restrictField A h) ∂gffLaw hWin (fun _ => c) ≠ 0) {w : ℕ → ℂ}
    (hw : ∀ n, w n ∈ H) (hw0 : Tendsto w atTop (𝓝 0)) :
    (∀ᵐ u ∂μ, ∑' n, G (coordField A (fun v => φ (psi (w n) v)) (fun v => τ (psi (w n) v) - θ) σ u) = ⊤) ∧
      ∀ᶠ n in atTop, MapsTo (psi (w n)) (points A) (halfDisk (r / 2)) ∧
        μ.map (coordField A (fun v => φ (psi (w n) v)) (fun v => τ (psi (w n) v) - θ) σ) ≪
          (gffLaw hWin fun _ => c).map (restrictField A) := by
  have hr := hφ.1
  have hr2 : r / 2 < r := by linarith
  have hsub : halfDisk (r / 2) ⊆ halfDisk r := fun v hv => ⟨hv.1, ball_subset_ball hr2.le hv.2⟩
  obtain ⟨ρ, hρ⟩ := hAb.exists_norm_le
  have hφd := hφ.2.1.mono hsub
  have hφi := hφ.2.2.1.mono hsub
  have hφm := hφ.2.2.2.1.mono_left hsub
  have hτc : ContinuousOn (fun w => τ w - θ) (halfDisk (r / 2)) := (hτ.1.mono hsub).sub continuousOn_const
  -- the readings of all late seeds stay in the half disc of radius `r/2`
  have hev : ∀ᶠ n in atTop, MapsTo (psi (w n)) (points A) (halfDisk (r / 2)) := by
    have h1 : Tendsto (fun n => ‖w n‖ * (|ρ| + 1)) atTop (𝓝 0) := by
      simpa using hw0.norm.mul_const (|ρ| + 1)
    filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < r / 2 by linarith)] with n hn v hv
    refine ⟨psi_maps (hw n) (hA hv), ?_⟩
    rw [mem_ball_zero_iff]
    exact (psi_norm ((hρ v hv).trans (le_abs_self ρ))).trans_lt hn
  have hpt : points (hCap (r / 2)) = halfDisk (r / 2) := N27_1Q3.points_hCap _
  have hC : hCap (r / 2) ≤ hWin := fun v hv => ((hpt ▸ hv : v ∈ halfDisk (r / 2))).1
  -- the field in the chart
  have key : ∀ n, MapsTo (psi (w n)) (points A) (halfDisk (r / 2)) → ∀ u : Fld U,
      coordField A (fun v => φ (psi (w n) v)) (fun v => τ (psi (w n) v) - θ) σ u =
        coordField A (psi (w n)) (fun _ => 0) σ (coordField (hCap (r / 2)) φ (fun w => τ w - θ) σ (restrictField W u)) := by
    intro n hn u
    have h1 : DifferentiableOn ℂ (fun v => φ (psi (w n) v)) (points A) := hφd.comp (psi_diff _ _) hn
    have h2 : InjOn (fun v => φ (psi (w n) v)) (points A) := hφi.comp (psi_inj (hw n) _) hn
    have h3 : ContinuousOn (fun v => τ (psi (w n) v) - θ) (points A) :=
      hτc.comp (psi_diff _ _).continuousOn hn
    rw [← coord_cut hWU σ h1 h2 (hφm.comp hn) h3 u]
    exact (N14_1.coordField_comp_on σ (hpt ▸ hφd) (hpt ▸ hφi) (hpt ▸ hφm) (hpt ▸ hτc) (psi_diff _ _)
      (psi_inj (hw n) _) (by rw [hpt]; exact hn) continuousOn_const (fun _ _ => rfl) (fun _ _ => by simp) _).symm
  have cut0 : ∀ n, MapsTo (psi (w n)) (points A) (halfDisk (r / 2)) → ∀ h : HField,
      coordField A (psi (w n)) (fun _ => 0) σ (restrictField (hCap (r / 2)) h) =
        coordField A (psi (w n)) (fun _ => 0) 0 h := by
    intro n hn h
    rw [coord_cut hC σ (psi_diff _ _) (psi_inj (hw n) _) (by rw [hpt]; exact hn) continuousOn_const h]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) h
  have hmA : ∀ n, MapsTo (psi (w n)) (points A) (halfDisk (r / 2)) →
      Measurable (coordField A (psi (w n)) (fun _ => 0) σ : Fld (hCap (r / 2)) → Fld A) := fun n hn =>
    coord_meas σ (psi_diff _ _) (psi_inj (hw n) _) (by rw [hpt]; exact hn) continuousOn_const
  have hmC : Measurable (coordField (hCap (r / 2)) φ (fun w => τ w - θ) σ : Fld W → Fld (hCap (r / 2))) :=
    coord_meas σ (hpt ▸ hφd) (hpt ▸ hφi) (hpt ▸ hφm) (hpt ▸ hτc)
  have hmW : Measurable (restrictField W : Fld U → Fld W) := N25_2.measurable_restrictField hWU
  have hmR : Measurable (restrictField (hCap (r / 2)) : HField → Fld (hCap (r / 2))) :=
    N25_2.measurable_restrictField hC
  have hac := bank_ac_shift hW hm hφ hτ hb (show 0 < r / 2 by linarith) hr2
  have hlaw : μ.map (fun u => coordField (hCap (r / 2)) φ (fun w => τ w - θ) σ (restrictField W u)) =
      (gffLaw W m).map (coordField (hCap (r / 2)) φ (fun w => τ w - θ) σ) := by
    rw [← hμ, Measure.map_map hmC hmW]; rfl
  constructor
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have h1 := N27_1Q8.scaled_tsum hA hAb hG hG1 hpos (w := fun n => w (n + N)) (fun n => hw _)
      (x := 0) (by
        rw [Complex.ofReal_zero]; exact hw0.comp (tendsto_add_atTop_nat N))
    let T : Fld (hCap (r / 2)) → ℝ≥0∞ := fun g => ∑' n, G (coordField A (psi (w (n + N))) (fun _ => 0) σ g)
    have hT : Measurable T := Measurable.tsum fun n => hG.comp (hmA _ (hN _ (by omega)))
    have h2 : ∀ᵐ g ∂(gffLaw hWin fun _ => c).map (restrictField (hCap (r / 2))), T g = ⊤ := by
      refine (ae_map_iff hmR.aemeasurable (hT (measurableSet_singleton _))).2 ?_
      filter_upwards [h1] with h hh
      refine Eq.trans ?_ hh
      refine tsum_congr fun n => ?_
      rw [cut0 _ (hN _ (by omega))]
      rfl
    have h3 := hac.ae_le h2
    rw [← hlaw] at h3
    have h4 := ae_of_ae_map (hmC.comp hmW).aemeasurable h3
    filter_upwards [h4] with u hu
    refine (tsum_top_shift (fun n => hG1 _) N).1 ?_
    refine Eq.trans ?_ hu
    exact tsum_congr fun n => congrArg G (key _ (hN _ (by omega)) u)
  · filter_upwards [hev] with n hn
    refine ⟨hn, ?_⟩
    have h1 : μ.map (coordField A (fun v => φ (psi (w n) v)) (fun v => τ (psi (w n) v) - θ) σ) =
        ((gffLaw W m).map (coordField (hCap (r / 2)) φ (fun w => τ w - θ) σ)).map (coordField A (psi (w n)) (fun _ => 0) σ) := by
      rw [← hlaw]
      refine Eq.trans ?_ (Measure.map_map (hmA n hn) (hmC.comp hmW)).symm
      exact congrArg (fun f => μ.map f) (funext fun u => key n hn u)
    have h2 : ((gffLaw hWin fun _ => c).map (restrictField (hCap (r / 2)))).map
        (coordField A (psi (w n)) (fun _ => 0) σ) = (gffLaw hWin fun _ => c).map (restrictField A) := by
      have hmp : Measurable (N7_3Fin.affPull (w n).im (w n).re) :=
        N27_1Q8.meas_pull (U := hWin) (V := hWin) (psi_diff _ _) (psi_inj (hw n) _) (psi_maps (hw n))
          continuousOn_const
      rw [Measure.map_map (hmA n hn) hmR]
      conv_rhs => rw [← N27_1Q8.law_scale c (show 0 < (w n).im from hw n) (w n).re,
        Measure.map_map (N25_2.measurable_restrictField hA) hmp]
      refine congrArg (fun f => (gffLaw hWin fun _ => c).map f) (funext fun h => ?_)
      exact (cut0 n hn h).trans (N27_1Q8.read_scale hA (hw n) h)
    rw [h1, ← h2]
    exact hac.map (hmA n hn)

end IGBlueprint.Lib.N27_1Fin
