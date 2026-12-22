import IGBlueprint.Lib.ExtMillerWuGe

/-!
# Miller–Wu, intersection dimension: the dimension near the origin has positive probability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open InteractingSLE
open scoped NNReal ENNReal Pointwise

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N4_7Meas
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

/-- The dimension of the common part in an open set is measurable. -/
theorem measurableSet_dim_open {U : Set ℂ} (hU : IsOpen U) (d : ℝ) :
    MeasurableSet {c : Curve × Curve | dimH (c.1.finiteTrace ∩ c.2.finiteTrace ∩ U) ≤ ENNReal.ofReal d} := by
  obtain ⟨F, hFc, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  set K : ℕ × ℕ → Set ℂ := fun p => F p.1 ∩ closedBall 0 p.2 with hK
  have hKc : ∀ p, IsCompact (K p) := fun p => (isCompact_closedBall 0 _).inter_left (hFc p.1)
  have hKU : ⋃ p, K p = U := by
    ext z
    simp only [mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨m, n, h, -⟩; rw [← hFU]; exact mem_iUnion.2 ⟨m, h⟩
    · intro hz
      rw [← hFU] at hz
      obtain ⟨m, hm⟩ := mem_iUnion.1 hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨m, n, hm, by rwa [mem_closedBall, dist_zero_right]⟩
  have e : {c : Curve × Curve | dimH (c.1.finiteTrace ∩ c.2.finiteTrace ∩ U) ≤ ENNReal.ofReal d} =
      ⋂ m : ℕ × ℕ, ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ),
        {c : Curve × Curve | K m ∩ (c.1.finiteTrace ∩ c.2.finiteTrace) ⊆ cover t} ∩ {_c | N4_7Meas.Small q n t} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    rw [inter_comm, ← hKU, iUnion_inter, dimH_iUnion, iSup_le_iff]
    exact forall_congr' fun m =>
      dimH_le_iff ((hKc m).inter_right ((isClosed_finiteTrace c.1).inter (isClosed_finiteTrace c.2))) d
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => ?_
  exact (measurableSet_sub₂ (hKc m) (isOpen_cover t)).inter (MeasurableSet.const _)

/-- The half disc. -/
def hd (r : ℝ) : Set ℂ := QuantumZipper.H ∩ ball 0 r

theorem isOpen_hd (r : ℝ) : IsOpen (hd r) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem ft_dil (c : Curve) {r : ℝ} (hr : 0 < r) : (c.map (dilation r)).finiteTrace = (fun z : ℂ => (r : ℂ) * z) '' c.finiteTrace := by
  have h := N74_1Sep.trace_map_dil c hr.ne'
  ext z
  show pt z ∈ (c.map (dilation r)).trace ↔ _
  rw [h]
  constructor
  · rintro ⟨w, hw, he⟩
    induction w using OnePoint.rec with
    | infty => exact absurd he (OnePoint.infty_ne_coe z)
    | coe w => exact ⟨w, hw, OnePoint.coe_injective he⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨pt w, hw, rfl⟩

theorem dim_dil (c c' : Curve) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    dimH ((c.map (dilation r)).finiteTrace ∩ (c'.map (dilation r)).finiteTrace ∩ hd (r * R)) =
      dimH (c.finiteTrace ∩ c'.finiteTrace ∩ hd R) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hinj : Function.Injective fun z : ℂ => (r : ℂ) * z := fun a b h => mul_left_cancel₀ hr' h
  have h1 : (fun z : ℂ => (r : ℂ) * z) '' hd R = hd (r * R) := by
    ext z
    constructor
    · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show 0 < ((r : ℂ) * w).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hr h2
      · rw [mem_ball, dist_zero_right] at h3 ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_lt_mul_of_pos_left h3 hr
    · rintro ⟨h2, h3⟩
      refine ⟨z / r, ⟨?_, ?_⟩, mul_div_cancel₀ z hr'⟩
      · show 0 < (z / (r : ℂ)).im
        rw [Complex.div_ofReal_im]; exact div_pos h2 hr
      · rw [mem_ball, dist_zero_right] at h3 ⊢
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]
        linarith
  rw [ft_dil c hr, ft_dil c' hr, ← h1, ← image_inter hinj, ← image_inter hinj]
  exact (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 (r : ℂ) hr')).dimH_image _

variable {k : ℝ}

/-- The fields for which the common part in the half disc has dimension more than `a'`. -/
def Dn (k : ℝ) (b : Steps) (θ₁ θ₂ a' r : ℝ) : Set HField :=
  {g | ¬ dimH ((b.line k 0 θ₂ g).finiteTrace ∩ (b.line k 0 θ₁ g).finiteTrace ∩ hd r) ≤ ENNReal.ofReal a'}

theorem meas_Dn (hk : flowing k) (b : Steps) (θ₁ θ₂ a' r : ℝ) : MeasurableSet (Dn k b θ₁ θ₂ a' r) :=
  (((meas_line hk b θ₂).prodMk (meas_line hk b θ₁)) (measurableSet_dim_open (isOpen_hd r) a')).compl

variable {v a c θ₁ θ₂ ρ a' : ℝ}

theorem Dn_scale (L : Leg k (two v a c) θ₁ θ₂ ρ) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (two v a c).law (Dn k (two v a c) θ₁ θ₂ a' (r * R)) = (two v a c).law (Dn k (two v a c) θ₁ θ₂ a' R) := by
  conv_lhs => rw [← law_dil L.fl L.l1 hr]
  rw [Measure.map_apply (measurable_dilField hr) (meas_Dn L.fl _ _ _ _ _)]
  refine measure_congr ?_
  filter_upwards [line_dil L.fl L.l1 hr, line_dil L.fl L.l2 hr] with g h1 h2
  apply propext
  show (¬ dimH (((two v a c).line k 0 θ₂ (dilField hr g)).finiteTrace ∩ ((two v a c).line k 0 θ₁ (dilField hr g)).finiteTrace ∩
    hd (r * R)) ≤ ENNReal.ofReal a') ↔ _
  rw [h1, h2, dim_dil _ _ hr]
  rfl

/-- **The dimension in the half disc exceeds `a'` with a probability which does not depend on the disc.** -/
theorem Dn_pos (L : Leg k (two v a c) θ₁ θ₂ ρ) (ha : a' < dI k ρ) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ r, 0 < r → (two v a c).law (Dn k (two v a c) θ₁ θ₂ a' r) = p := by
  have h1 : ∀ r, 0 < r → (two v a c).law (Dn k (two v a c) θ₁ θ₂ a' r) = (two v a c).law (Dn k (two v a c) θ₁ θ₂ a' 1) := fun r hr => by
    have := Dn_scale (a' := a') L hr 1
    rwa [mul_one] at this
  refine ⟨_, pos_iff_ne_zero.2 fun h0 => L.low ha ?_, h1⟩
  have h2 : ∀ᵐ g ∂(two v a c).law, ∀ n : ℕ, g ∉ Dn k (two v a c) θ₁ θ₂ a' ((n : ℝ) + 1) := ae_all_iff.2 fun n =>
    measure_eq_zero_iff_ae_notMem.1 ((h1 _ (by positivity)).trans h0)
  filter_upwards [h2] with g h3
  have e : QuantumZipper.H = ⋃ n : ℕ, hd ((n : ℝ) + 1) := by
    ext z
    simp only [mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact ⟨n, h, by rw [mem_ball, dist_zero_right]; linarith⟩
  rw [e, inter_iUnion, dimH_iUnion]
  exact iSup_le fun n => not_not.1 (h3 n)

/-- The germ event. -/
def Gm (k : ℝ) (b : Steps) (θ₁ θ₂ a' : ℝ) : Set HField := ⋂ n : ℕ, Dn k b θ₁ θ₂ a' (1 / ((n : ℝ) + 1))

theorem meas_Gm (hk : flowing k) (b : Steps) (θ₁ θ₂ a' : ℝ) : MeasurableSet (Gm k b θ₁ θ₂ a') :=
  MeasurableSet.iInter fun _ => meas_Dn hk _ _ _ _ _

theorem Dn_mono {b : Steps} {r r' : ℝ} (h : r ≤ r') : Dn k b θ₁ θ₂ a' r ⊆ Dn k b θ₁ θ₂ a' r' := fun _ hg hle =>
  hg ((dimH_mono (inter_subset_inter_right _ (inter_subset_inter_right _ (ball_subset_ball h)))).trans hle)

theorem Gm_pos (L : Leg k (two v a c) θ₁ θ₂ ρ) (ha : a' < dI k ρ) : (two v a c).law (Gm k (two v a c) θ₁ θ₂ a') ≠ 0 := by
  have hp := N42_1Fin.prob_law L.fl (two_valid v a c)
  obtain ⟨p, hp0, h⟩ := Dn_pos L ha
  have h1 : Tendsto (fun n : ℕ => (two v a c).law (Dn k (two v a c) θ₁ θ₂ a' (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 ((two v a c).law (Gm k (two v a c) θ₁ θ₂ a'))) :=
    tendsto_measure_iInter_atTop (fun n => (meas_Dn L.fl _ _ _ _ _).nullMeasurableSet)
      (fun m n hmn => Dn_mono (by gcongr)) ⟨0, measure_ne_top _ _⟩
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (h _ (by positivity)).symm)
  rw [h2]; exact hp0.ne'

end IGBlueprint.Lib.ExtMillerWu
