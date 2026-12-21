import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1RecordPoisson
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N2_2Meas

/-! The closed stopped stage itself reads the Brownian innovation and
every tested predictable sum, including when the horizon is infinite.
Only actual prefix coordinates enter the reading. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedNoise

open N2_2Ito N2_2Adapt N2_2Avg N2_2Integrand N4_1

/-- The integrated driver equation reads the noise from the labelled
force displacements. -/
def noise (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) : ℝ :=
  (a.W t - (∑ i : Fin w.left.length, (-w.ρL i/2)*(a.toDrive.left w i t-w.xL i)) -
    (∑ i : Fin w.right.length, (-w.ρR i/2)*(a.toDrive.right w i t-w.xR i))) / Real.sqrt q

theorem measurable_noise (q : ℝ) (w : Word) (t : ℝ≥0) : Measurable fun a => noise q w a t := by
  unfold noise Drive.left Drive.right
  exact (((N4_1Stage.measurable_W_at t).sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((N4_1Stage.measurable_V_at .left i.val t).sub measurable_const))).sub
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((N4_1Stage.measurable_V_at .right i.val t).sub measurable_const))).div_const _

theorem noise_eq {q : ℝ} (hq : 0<q) {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.toDrive.left w i t) (fun i t => a.toDrive.right w i t) B a.life)
    (hW : Continuous a.W) (hB : Continuous B)
    (hL : ∀ i, Continuous (a.toDrive.left w i)) (hR : ∀ i, Continuous (a.toDrive.right w i))
    (hpos : 0<a.life) {s : ℝ≥0} (hs : (s:ℝ≥0∞)≤a.life) :
    noise q w a s = B s := by
  obtain ⟨T,hT,hTs,hTl⟩ : ∃ T : ℝ≥0, 0<T ∧ s≤T ∧ (T:ℝ≥0∞)≤a.life := by
    by_cases hs0 : s=0
    · obtain ⟨T,hT,hTl⟩ := exists_between_life (d := 0) (by simpa using hpos)
      exact ⟨T,hT,by rw [hs0]; exact bot_le,hTl.le⟩
    · exact ⟨s,bot_lt_iff_ne_bot.2 hs0,le_rfl,hs⟩
  have he : EqOn a.W a.W (Icc 0 T) := fun _ _ => rfl
  obtain ⟨hVL,hVR⟩ := stopped_force_read hp hW hL hR hT hTl hW he
  have hb := record_innovation_of_stopped_driver hq hp hW hB hL hR hT hTl hW he
  have h := hb (show s∈Icc 0 T from ⟨bot_le,hTs⟩)
  unfold recordInnovation at h
  simp_rw [← hVL _ (show s∈Icc 0 T from ⟨bot_le,hTs⟩),
    ← hVR _ (show s∈Icc 0 T from ⟨bot_le,hTs⟩)] at h
  exact h

/-- The stopped predictable sum on the actual closed stage. -/
def closedSum (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) : Stage → ℝ :=
  predSum (fun t a => noise q w a t)
    (fun a u => -testPk (fun t (a : Stage) => a.W t) (fun a => a.life) univ φ a u) n

theorem measurable_closedSum {Y : Type} [MeasurableSpace Y] {Z : Y → Stage} (hZ : Measurable Z)
    (hW : ∀ y, Continuous (Z y).W) (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) :
    Measurable (closedSum q w φ n ∘ Z) := by
  let W : ℝ≥0 → Y → ℝ := fun t y => (Z y).W t
  have hcoeff := measurable_record_poisson (fun t => (N4_1Stage.measurable_W_at t).comp hZ)
    hW (PathMeasurable.measurable_life.comp hZ) φ.continuous.measurable
  have hI (i : ℕ) : Measurable (fun y => avgB n (fun u => -testPk W (fun y => (Z y).life) univ φ y u) i) := by
    unfold avgB
    apply Measurable.div_const
    convert (hcoeff.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (N2_2Avg.grid n (i-1)) (N2_2Avg.grid n i)))).measurable using 1
    funext y
    rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1))]
    rfl
  unfold closedSum predSum elemSum coef
  exact Finset.measurable_sum _ fun i _ => (hI i).mul
    (((measurable_noise q w _).comp hZ).sub ((measurable_noise q w _).comp hZ))

/-- Before the closed lifetime the tested coefficient reads exactly
the original Poisson kernel, even when the horizon is infinite. -/
theorem coefficient_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → Stage}
    {σ : Ω → ℝ≥0∞} {ω : Ω} (hgood : ω ∈ goodSet P X) (hσ : σ ω ≤ (X ω).life)
    (hZlife : (Z ω).life = σ ω)
    (hread : ∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal)
    {u : ℝ} (hu : 0 ≤ u) (hlt : ENNReal.ofReal u < σ ω) (φ : HTest) :
    integrand P X φ ω u =
      -testPk (fun t (a : Stage) => a.W t) (fun a => a.life) univ φ (Z ω) u := by
  obtain ⟨T,huT,hT⟩ := exists_between_life (d := u.toNNReal) (by simpa [ENNReal.ofReal] using hlt)
  have hEq : EqOn (Ito.rpath (drvW X · ω)) (Ito.rpath (Z ω).W) (Icc 0 (T:ℝ)) := by
    intro s hs
    have ht : ((s.toNNReal:ℝ≥0):ℝ≥0∞) ≤ σ ω :=
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hT.le
    simp [Ito.rpath,drvW,hread,min_eq_left ht]
  unfold integrand testPk
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold pkW drvζ
  by_cases hz : z∈H
  · rw [if_pos ⟨hgood,hlt.trans_le hσ,hz⟩,if_pos ⟨mem_univ _,by change ENNReal.ofReal u < (Z ω).life; rw [hZlife]; exact hlt,hz⟩,max_eq_left hu]
    rw [pk_congr hu ((Real.toNNReal_lt_iff_lt_coe hu).1 huT) hEq]
  · rw [if_neg (fun h => hz h.2.2),if_neg (fun h => hz h.2.2)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X Z : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The actual predictable sum is the Borel sum of the closed recorded
stage. A grid block after the stop contributes zero, so no future
coefficient is required. -/
theorem closed_sum_read (hq : 0<q) (hC : SignedCoupling q w P F X B h)
    {σ : Ω → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ (∀ i, Continuous ((X ω).toDrive.left w i)) ∧
      (∀ i, Continuous ((X ω).toDrive.right w i)) ∧ 0 < (X ω).life ∧ σ ω ≤ (X ω).life)
    (hread : ∀ᵐ ω ∂P, (Z ω).life = σ ω ∧
        (∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal))
    (φ : HTest) (n : ℕ) :
    predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P] closedSum q w φ n ∘ Z := by
  filter_upwards [hpath,hread,ae_iff.2 (goodSet_spec hC).2.1,ae_iff.2 (contSet_spec hC).2.1] with ω hp hr hg hb
  obtain ⟨hp,hW,hL,hR,hpos,hσ⟩ := hp
  obtain ⟨hZlife,hZW,hZV⟩ := hr
  have hnoise (t : ℝ≥0) : noise q w (Z ω) t = stoppedProcess (noiseC P B) σ t ω := by
    let s := (min (t:ℝ≥0∞) (σ ω)).toNNReal
    have hs : (s:ℝ≥0∞) ≤ (X ω).life := by
      dsimp [s]
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact (min_le_right _ _).trans hσ
    have he : noise q w (Z ω) t = noise q w (X ω) s := by
      unfold noise Drive.left Drive.right
      simp_rw [hZW,hZV]
      rfl
    rw [he,noise_eq hq hp hW ((contSet_spec hC).2.2 ω hb) hL hR hpos hs]
    unfold stoppedProcess noiseC WholeField.noiseOn
    rw [if_pos hb]
    exact congrArg (fun v => B v ω) (toNNReal_eq_untopA (x := min (t:ℝ≥0∞) (σ ω))
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)))
  unfold closedSum predSum elemSum coef Function.comp
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [hnoise,hnoise]
  by_cases hcut : σ ω ≤ (gridT n i:ℝ≥0∞)
  · have hcut' := hcut.trans (ENNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
    have hcutW : (σ ω : WithTop ℝ≥0) ≤ (gridT n i : WithTop ℝ≥0) := hcut
    have hcutW' : (σ ω : WithTop ℝ≥0) ≤ (gridT n (i+1) : WithTop ℝ≥0) := hcut'
    have hstop_eq : stoppedProcess (noiseC P B) σ (gridT n (i+1)) ω =
        stoppedProcess (noiseC P B) σ (gridT n i) ω := by
      exact (stoppedProcess_eq_of_ge hcutW').trans (stoppedProcess_eq_of_ge hcutW).symm
    rw [hstop_eq,sub_self,mul_zero,mul_zero]
  · congr 1
    unfold avgB
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hu0 : 0 ≤ u := (grid_nonneg n _).trans hu.1
    have hlt : ENNReal.ofReal u < σ ω := by
      apply lt_of_le_of_lt _ (lt_of_not_ge hcut)
      rw [ENNReal.ofReal,ENNReal.coe_le_coe]
      exact Real.toNNReal_le_iff_le_coe.2 hu.2
    exact coefficient_read hg hσ hZlife hZW hu0 hlt φ

/-- The same terminal stochastic integral has a conditional measurable
version whenever the closed stage is measurable from the record. -/
theorem aesm_closed_integral (hC : SignedCoupling q w P F X B h)
    {G : MeasurableSpace Ω} (hZ : Measurable[G] Z) (hW : ∀ ω, Continuous (Z ω).W)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (letI := mΩ; filt F P) σ) (φ : HTest)
    (hread : letI := mΩ; ∀ n, predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P]
      closedSum q w φ n ∘ Z) :
    letI := mΩ
    AEStronglyMeasurable[G] (ilimF hC hσ φ) P := by
  letI := mΩ
  apply aesm_of_tendstoInMeasure (f := fun n => predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n)
  · intro n
    exact ⟨_,(@measurable_closedSum Ω G Z hZ hW q w φ n).stronglyMeasurable,hread n⟩
  · exact (ilimF_spec hC hσ φ).2.2

end IGBlueprint.Lib.N42_1ClosedNoise

#print axioms IGBlueprint.Lib.N42_1ClosedNoise.noise_eq
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.measurable_closedSum
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.coefficient_read
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.closed_sum_read
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.aesm_closed_integral
