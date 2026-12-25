import MoT.S03A1AO
import MoT.S03F1J
import MoT.S03F2Def

/-!
# A1a, part P: the zero boundary field on a disk, the mixed field on a half-disk
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 MoT.S03F2
open QuantumZipper.K3 (discG)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

/-- The Green function of the disk with centre `z₀` and radius `r`. -/
def zbK (z₀ : ℂ) (r : ℝ) (z w : ℂ) : ℝ := discG 0 r (z - z₀) (w - z₀)

/-- Its harmonic part. -/
def zbg (z₀ : ℂ) (r : ℝ) (z w : ℂ) : ℝ := -Real.log ‖(r : ℂ) ^ 2 - (z - z₀) * star (w - z₀)‖ + Real.log r

theorem zbK_eq (z₀ : ℂ) (r : ℝ) (z w : ℂ) : zbK z₀ r z w = -Real.log ‖z - w‖ - zbg z₀ r z w := by
  unfold zbK zbg QuantumZipper.K3.discG
  rw [Complex.ofReal_zero, sub_zero, sub_zero, sub_sub_sub_cancel_right]
  change Real.log ‖(r : ℂ) ^ 2 - (z - z₀) * star (w - z₀)‖ - _ - _ = _
  ring

theorem mem_ballWin {z₀ z : ℂ} {r : ℝ} : z ∈ points (S03F2.ballWin z₀ r) ↔ ‖z - z₀‖ < r := by
  change z ∈ Metric.ball z₀ r ↔ _
  rw [mem_ball_iff_norm]

theorem ball_ne {r : ℝ} {x y : ℂ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : (r : ℂ) ^ 2 - x * star y ≠ 0 := by
  intro h
  have h0 : 0 ≤ r := (norm_nonneg x).trans hx.le
  have h1 : ‖x * star y‖ = r ^ 2 := by
    rw [← sub_eq_zero.1 h, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  rw [norm_mul, norm_star] at h1
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem zbg_symm (z₀ : ℂ) (r : ℝ) (z w : ℂ) : zbg z₀ r z w = zbg z₀ r w z := by
  unfold zbg
  rw [← norm_star ((r : ℂ) ^ 2 - (z - z₀) * star (w - z₀))]
  congr 4
  simp only [star_sub, star_mul', star_star, star_pow]
  have : star (r : ℂ) = r := Complex.conj_ofReal r
  rw [this]; ring

theorem split_zb (z₀ : ℂ) (r : ℝ) : Split (S03F2.ballWin z₀ r) (zbK z₀ r) (fun z w => -zbg z₀ r z w) fun _ => 0 := by
  refine split_mk (fun z w => ?_) (fun z _ w _ => ?_) (fun w hw => ?_) ?_ continuousOn_const
  · rw [zbK_eq, zbK_eq, zbg_symm, norm_sub_rev]
  · rw [zbK_eq]; ring
  · exact (harm_log (f := fun z => (r : ℂ) ^ 2 - (z - z₀) * star (w - z₀)) (by fun_prop)
      (fun z hz => ball_ne (mem_ballWin.1 hz) (mem_ballWin.1 hw)) _).neg
  · exact (cont_log (f := fun p : ℂ × ℂ => (r : ℂ) ^ 2 - (p.1 - z₀) * star (p.2 - z₀))
      (continuous_const.sub ((continuous_fst.sub continuous_const).mul (continuous_star.comp (continuous_snd.sub continuous_const))))
      (fun p hp => ball_ne (mem_ballWin.1 hp.1) (mem_ballWin.1 hp.2)) _).neg

/-- The covariance form of the zero boundary field on a disk with any centre. -/
theorem zb_cov {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (φ : Test (S03F2.ballWin z₀ r)) :
    QuantumZipper.zeroGFFTestCov (Metric.ball z₀ r) φ φ = pair (zbK z₀ r) φ φ := by
  let B : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩
  let ψ : LQGMetric.TestOn B := ⟨fun x => φ (x + z₀), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight z₀), fun x hx => by
      have h1 : x + z₀ ∈ tsupport φ := tsupport_comp_subset_preimage (φ : ℂ → ℝ) (continuous_id.add continuous_const) hx
      have h2 := mem_ballWin.1 (φ.tsupport_subset h1)
      rw [add_sub_cancel_right] at h2
      exact mem_ball_zero_iff.2 h2⟩
  have h1 := LQGMetric.zeroGFFTestCov_affine (z := z₀) one_ne_zero ψ ψ
  have e1 : ((LQGMetric.affOpens 1 z₀ B : TopologicalSpace.Opens ℂ) : Set ℂ) = Metric.ball z₀ r := by
    ext x
    change LQGMetric.affMap 1 z₀ x ∈ Metric.ball (0 : ℂ) r ↔ _
    unfold LQGMetric.affMap
    rw [inv_one, one_smul, mem_ball_zero_iff, mem_ball_iff_norm, sub_eq_add_neg]
  have e2 : (LQGMetric.zbPull 1 z₀ one_ne_zero ψ : ℂ → ℝ) = φ := by
    funext x
    rw [LQGMetric.zbPull_apply]
    change φ (LQGMetric.affMap 1 z₀ x + z₀) = _
    unfold LQGMetric.affMap
    rw [inv_one, one_smul, neg_add_cancel_right]
  rw [e1, e2, one_pow, one_mul] at h1
  have h2 := SupercriticalConformalCovariance.TV.zeroGFFTestCov_disk_eq_discG hr ψ ψ
  refine h1.trans (h2.trans ?_)
  rw [pair_prod (split_zb z₀ r).ker, ← integral_add_right_eq_self
    (μ := (volume : Measure ℂ).prod volume) (fun p : ℂ × ℂ => zbK z₀ r p.1 p.2 * φ p.1 * φ p.2) (z₀, z₀)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [zbK, Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
  change φ (p.1 + z₀) * φ (p.2 + z₀) * _ = _
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem zb_gauss {z₀ : ℂ} {r : ℝ} {Z : Ω → Fld (S03F2.ballWin z₀ r)}
    (hZ : LQGMetric.IsZeroBoundaryGFF (S03F2.ballWin z₀ r) Z P) : IsGauss (S03F2.ballWin z₀ r) (zbK z₀ r) P Z := by
  have hprob := hZ.process.gaussian.isProbabilityMeasure
  refine ⟨hprob, hZ.measurable.aemeasurable, fun φ => ?_⟩
  have hc : cov[fun ω => Z ω φ, fun ω => Z ω φ; P] = pair (zbK z₀ r) φ φ := by
    refine (hZ.process.covariance_eq φ φ).trans ?_
    rcases le_or_gt r 0 with hr | hr
    · have e : (φ : ℂ → ℝ) = fun _ => 0 := funext fun z => test_off φ fun h => by
        have := mem_ballWin.1 h; linarith [norm_nonneg (z - z₀)]
      have h0 : φ = 0 := by ext z; rw [congrFun e z]; rfl
      rw [← hZ.process.covariance_eq φ φ, h0]
      have : (fun ω => Z ω (0 : Test (S03F2.ballWin z₀ r))) = fun _ => 0 := funext fun ω => map_zero _
      rw [this, covariance_const_left]
      unfold S03F1.pair
      simp
    · exact zb_cov hr φ
  have hm := hZ.process.measurable φ
  have hv : Var[fun ω => Z ω φ; P] = pair (zbK z₀ r) φ φ := by rw [← covariance_self hm.aemeasurable]; exact hc
  refine char_of_law hm.aemeasurable (by rw [← hv]; exact variance_nonneg _ _) ?_
  have h1 := (hZ.process.gaussian.hasGaussianLaw_eval φ).map_eq_gaussianReal
  rw [hZ.process.centered φ] at h1
  rw [← hv]; exact h1

/-! ## The mixed field -/

theorem mem_half {x r : ℝ} {z : ℂ} : z ∈ points (Cell.half x r).dom ↔ ‖z - x‖ < r ∧ 0 < z.im := by
  change z ∈ Metric.ball (x : ℂ) r ∩ _ ↔ _
  rw [mem_inter_iff, mem_ball_iff_norm]; rfl

theorem norm_star_sub_real (x : ℝ) (z : ℂ) : ‖star z - x‖ = ‖z - x‖ := by
  have : star z - x = star (z - x) := by rw [star_sub]; congr 1; exact (Complex.conj_ofReal x).symm
  rw [this, norm_star]

theorem zbK_star (x r : ℝ) (z w : ℂ) : zbK x r (star z) (star w) = zbK x r z w := by
  have hx : star (x : ℂ) = x := Complex.conj_ofReal x
  have hr : star (r : ℂ) = r := Complex.conj_ofReal r
  have e1 : (r : ℂ) ^ 2 - (star z - x) * star (star w - x) = star ((r : ℂ) ^ 2 - (z - x) * star (w - x)) := by
    simp only [star_sub, star_mul', star_star, star_pow, hx, hr]
  rw [zbK_eq, zbK_eq]
  unfold zbg
  rw [e1, norm_star, ← star_sub, norm_star]

theorem split_mixed (x r : ℝ) : ∃ g, Split (Cell.half x r).dom (fun z w => zbK x r z w + zbK x r z (star w)) g fun _ => 0 := by
  have h0 : ∀ z ∈ points (Cell.half x r).dom, ∀ w ∈ points (Cell.half x r).dom, z - star w ≠ 0 := by
    intro z hz w hw h
    have h1 := (mem_half.1 hz).2
    have h2 := (mem_half.1 hw).2
    have h3 := congrArg Complex.im h
    simp at h3; linarith
  have h1 : ∀ z ∈ points (Cell.half x r).dom, ∀ w ∈ points (Cell.half x r).dom, (r : ℂ) ^ 2 - (z - x) * star (w - x) ≠ 0 :=
    fun z hz w hw => ball_ne (mem_half.1 hz).1 (mem_half.1 hw).1
  have h2 : ∀ z ∈ points (Cell.half x r).dom, ∀ w ∈ points (Cell.half x r).dom, (r : ℂ) ^ 2 - (z - x) * star (star w - x) ≠ 0 :=
    fun z hz w hw => ball_ne (mem_half.1 hz).1 (by rw [norm_star_sub_real]; exact (mem_half.1 hw).1)
  refine ⟨fun z w => (-Real.log ‖z - star w‖ + 0) + (-zbg x r z w + -zbg x r z (star w)),
    split_mk (fun z w => ?_) (fun z _ w _ => ?_) (fun w hw => ?_) ?_ continuousOn_const⟩
  · have e1 : zbK x r z w = zbK x r w z := (split_zb x r).ker.symm z w
    have e2 : zbK x r z (star w) = zbK x r w (star z) := by
      rw [(split_zb x r).ker.symm z (star w), ← zbK_star x r w (star z), star_star]
    rw [e1, e2]
  · rw [zbK_eq, zbK_eq]; ring
  · exact (harm_log (f := fun z => z - star w) (by fun_prop) (fun z hz => h0 z hz w hw) 0).add
      ((harm_log (f := fun z => (r : ℂ) ^ 2 - (z - x) * star (w - x)) (by fun_prop) (fun z hz => h1 z hz w hw) _).neg.add
        (harm_log (f := fun z => (r : ℂ) ^ 2 - (z - x) * star (star w - x)) (by fun_prop) (fun z hz => h2 z hz w hw) _).neg)
  · refine ContinuousOn.add (cont_log (f := fun p : ℂ × ℂ => p.1 - star p.2)
      (continuous_fst.sub (continuous_star.comp continuous_snd)) (fun p hp => h0 _ hp.1 _ hp.2) 0) (ContinuousOn.add ?_ ?_)
    · exact (cont_log (f := fun p : ℂ × ℂ => (r : ℂ) ^ 2 - (p.1 - x) * star (p.2 - x))
        (continuous_const.sub ((continuous_fst.sub continuous_const).mul (continuous_star.comp (continuous_snd.sub continuous_const))))
        (fun p hp => h1 _ hp.1 _ hp.2) _).neg
    · exact (cont_log (f := fun p : ℂ × ℂ => (r : ℂ) ^ 2 - (p.1 - x) * star (star p.2 - x))
        (continuous_const.sub ((continuous_fst.sub continuous_const).mul (continuous_star.comp
          ((continuous_star.comp continuous_snd).sub continuous_const))))
        (fun p hp => h2 _ hp.1 _ hp.2) _).neg

theorem mixed_gauss {x r : ℝ} {Y : Ω → Fld (Cell.half x r).dom} (hY : IsMixed x r P Y) :
    IsGauss (Cell.half x r).dom (fun z w => zbK x r z w + zbK x r z (star w)) P Y := by
  obtain ⟨hm, Ω', mΩ', P', Z, hZ, hlaw⟩ := hY
  have hU : MapsTo star (points (S03F2.ballWin (x : ℂ) r)) (points (S03F2.ballWin (x : ℂ) r)) := fun z hz => by
    rw [mem_ballWin, norm_star_sub_real]; exact mem_ballWin.1 hz
  have hVU : (Cell.half x r).dom ≤ S03F2.ballWin (x : ℂ) r := inf_le_left
  have hE := IsGauss.even hU hVU (split_zb x r).ker (zbK_star x r) (zb_gauss hZ)
  have p' := hE.prob
  have hp : IsProbabilityMeasure (P.map Y) := by
    rw [hlaw]; exact (Measure.isProbabilityMeasure_map_iff hE.meas).2 p'
  have p : IsProbabilityMeasure P := ⟨by have := hp.measure_univ; rwa [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at this⟩
  exact (isGauss_iff_law hm.aemeasurable).2 (hlaw ▸ (isGauss_iff_law hE.meas).1 hE)

end MoT.S03A1A
