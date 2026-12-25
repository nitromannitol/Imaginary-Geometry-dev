import MoT.Sk03Def
import MoT.S03A2G
import MoT.S03A3

/-!
# A2t, part B: the uniform test estimate is local, kept by continuous additions, and holds almost everywhere for the class

`unif_rest`: restriction to a smaller window. `unif_add`: a bump of size `s` and height `A` has integral at most `π s² A`, so
`|∫ u ψ| ≤ π s² A sup |u| ≤ C A s^{3/2}` in a bounded place. `S03A2.dom_event` carries the estimate from the model fields to the class.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A2M

open MoT.Anc MoT.S03A3 MoT.Sk03

variable {U V W W' : Window}

theorem rest_reg (hVU : V ≤ U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : restrictField V (regular U u) = regular V u := by
  ext φ
  rw [Lib.N2_3R.restrictField_apply hVU, S03A2.reg_apply hu, S03A2.reg_apply (hu.mono hVU)]
  simp only [S03F1.asTest_apply hVU]

theorem unif_rest (hVU : V ≤ U) (hW : W' ≤ W) {h : Fld U} (H : UnifTest W h) : UnifTest W' (restrictField V h) := by
  obtain ⟨C, hC, h1⟩ := H
  refine ⟨C, hC, fun ψ z r A hr hb hψ => ?_⟩
  rw [Lib.N2_3R.restrictField_apply hVU]
  refine h1 _ z r A hr (hb.trans hW) ?_
  rwa [show ⇑(asTest U ψ) = ψ from funext (S03F1.asTest_apply hVU ψ)]

theorem unif_add {h : Fld V} (H : UnifTest W h) {z : ℂ} {ρ M : ℝ} (hM : 0 ≤ M) (hW : points W ⊆ Metric.ball z ρ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points V)) (hb : ∀ w ∈ points V, |u w| ≤ M) : UnifTest W (h + regular V u) := by
  obtain ⟨C, hC, h1⟩ := H
  refine ⟨C + M * π * √|ρ|, by positivity, fun ψ w s A hs hB hψ => ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hψ.bdd w)
  have hsρ : s ≤ ρ := by
    have a1 : w + (s : ℂ) ∈ Metric.ball z ρ := hW (hB (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs.le]; linarith))
    have a2 : w - (s : ℂ) ∈ Metric.ball z ρ := hW (hB (by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; linarith))
    rw [mem_ball_iff_norm] at a1 a2
    have a3 := norm_sub_le (w + (s : ℂ) - z) (w - (s : ℂ) - z)
    rw [show w + (s : ℂ) - z - (w - (s : ℂ) - z) = ((2 * s : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at a3
    linarith
  have hρ : 0 ≤ ρ := hs.le.trans hsρ
  have hint : |∫ x, u x * ψ x| ≤ M * A * (π * s ^ 2) := by
    have e : ∫ x, u x * ψ x = ∫ x in Metric.closedBall w s, u x * ψ x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [hψ.supp x (by simpa [dist_eq_norm] using hx), mul_zero]
    have hv : volume (Metric.closedBall w s) = ENNReal.ofReal (π * s ^ 2) := by
      rw [Complex.volume_closedBall, mul_comm π, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hs.le]
      congr 1
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]; rfl
    rw [e, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M * A) (by rw [hv]; exact ENNReal.ofReal_lt_top) fun x _ => ?_).trans_eq ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ points V
      · exact mul_le_mul (hb x hx) (hψ.bdd x) (abs_nonneg _) hM
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h), abs_zero, mul_zero]
        exact mul_nonneg hM hA
    · rw [Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]
  have hpow : s ^ 2 ≤ √|ρ| * s ^ (3 / 2 : ℝ) := by
    have e : s ^ 2 = √s * s ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs, ← Real.rpow_natCast]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hsρ.trans (le_abs_self _))) (by positivity)
  have e1 : (h + regular V u) ψ = h ψ + ∫ x, u x * ψ x := by rw [← S03A2.reg_apply hu]; rfl
  rw [e1]
  have h2 := h1 ψ w s A hs hB hψ
  have h3 : M * A * (π * s ^ 2) ≤ M * A * (π * (√|ρ| * s ^ (3 / 2 : ℝ))) := by gcongr
  calc |h ψ + ∫ x, u x * ψ x| ≤ |h ψ| + |∫ x, u x * ψ x| := abs_add_le _ _
    _ ≤ C * A * s ^ (3 / 2 : ℝ) + M * A * (π * (√|ρ| * s ^ (3 / 2 : ℝ))) := add_le_add h2 (hint.trans h3)
    _ = _ := by ring

/-! ## The interior -/

theorem ball_mono {z z' : ℂ} {r r' : ℝ} (h : Metric.ball z' r' ⊆ Metric.ball z r) : ballW z' r' ≤ ballW z r := h

theorem locTest_add {h : Fld U} {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) (H : LocTest h) : LocTest (h + regular U u) := by
  intro z hz
  obtain ⟨r, hr, hrU, H1⟩ := H z hz
  have hs : Metric.closedBall z (r / 2) ⊆ points U := (Metric.closedBall_subset_ball (by linarith)).trans hrU
  obtain ⟨M, hM⟩ := (isCompact_closedBall z (r / 2)).exists_bound_of_continuousOn (hu.mono hs)
  have h1 : ballW z (r / 2) ≤ ballW z r := ball_mono (Metric.ball_subset_ball (by linarith))
  have h2 : ballW z (r / 2) ≤ U := h1.trans hrU
  refine ⟨r / 2, by positivity, h2, ?_⟩
  rw [S03S2.rest_add h2, rest_reg h2 hu]
  have H2 := unif_rest h1 h1 H1
  rw [S03S2.rest_rest h1 hrU] at H2
  exact unif_add H2 ((norm_nonneg _).trans (hM z (Metric.mem_closedBall_self (by positivity)))) subset_rfl (hu.mono h2)
    fun w hw => hM w (Metric.ball_subset_closedBall hw)

theorem locTest_of_unif {z : ℂ} {r : ℝ} {h : Fld (ballW z r)} (H : UnifTest (ballW z r) h) : LocTest h := by
  intro w hw
  obtain ⟨s, hs, hsb⟩ := Metric.isOpen_ball.mem_nhds hw |> Metric.mem_nhds_iff.1
  exact ⟨s, hs, hsb, unif_rest (V := ballW w s) hsb hsb H⟩

theorem locTest_ae {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, LocTest h := by
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ h ∂μ, LocTest (restrictField (ballW (z i) (r i)) h) := fun i => by
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable ?_
    have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
    exact S03A2.dom_event (A := points (ballW (z i) (r i))) (E := id) (Good := LocTest) (ballW (z i) (r i)).isOpen.measurableSet
      subset_rfl subset_closure measurable_id (fun h u hu hh => locTest_add hu hh)
      (fun Ω _ P Z hZ => (uniform_test_cell (.disk (z i) (r i)) (S03S2.gff_iff_zb.1 hZ).2).mono fun ω hω => locTest_of_unif hω)
      (S03S2.domGFF_iff.1 (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh w hw
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hw)
  obtain ⟨s, hs, hsb, H⟩ := hh i w hi
  rw [S03S2.rest_rest hsb (hW i)] at H
  exact ⟨s, hs, hsb.trans (hW i), H⟩

/-! ## The edge -/

variable {J : Set ℝ}

theorem half_mono {x x' r r' : ℝ} (h : Metric.ball (x' : ℂ) r' ⊆ Metric.ball (x : ℂ) r) : halfBallW x' r' ≤ halfBallW x r :=
  fun _ hw => ⟨h hw.1, hw.2⟩

theorem edgeTest_add {h : Fld U} {u : ℂ → ℝ} (hJ : FlatEdge U J) (hu : ContinuousOn u (points U ∪ onLine J)) (H : EdgeTest J h) :
    EdgeTest J (h + regular U u) := by
  intro x hx
  obtain ⟨r, hr, hrU, H1⟩ := H x hx
  obtain ⟨t, ht, htJ⟩ := Metric.isOpen_iff.1 hJ.1 x hx
  set s := min r t / 2 with hsdef
  have hs : 0 < s := by have := lt_min hr ht; positivity
  have hsr : s < r := by have := lt_min hr ht; have := min_le_left r t; linarith
  have hst : s < t := by have := lt_min hr ht; have := min_le_right r t; linarith
  have hu' := hu.mono (subset_union_left (s := points U) (t := onLine J))
  have hK : IsCompact (Metric.closedBall (x : ℂ) s ∩ {w | 0 ≤ w.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKU : Metric.closedBall (x : ℂ) s ∩ {w | 0 ≤ w.im} ⊆ points U ∪ onLine J := fun w hw => by
    rcases (show 0 ≤ w.im from hw.2).lt_or_eq with h0 | h0
    · exact Or.inl (hrU ⟨Metric.closedBall_subset_ball hsr hw.1, h0⟩)
    · have e : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simpa using h0)
      refine Or.inr ⟨w.re, htJ ?_, e⟩
      have h1 := mem_closedBall_iff_norm.1 hw.1
      rw [← e, ← Complex.ofReal_sub, Complex.norm_real] at h1
      exact mem_ball_iff_norm.2 (h1.trans_lt hst)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
  have h1 : Metric.ball (x : ℂ) s ⊆ Metric.ball (x : ℂ) r := Metric.ball_subset_ball hsr.le
  have h2 : halfBallW x s ≤ U := (half_mono h1).trans hrU
  refine ⟨s, hs, h2, ?_⟩
  rw [S03S2.rest_add h2, rest_reg h2 hu']
  have H2 := unif_rest (half_mono h1) (ball_mono h1) H1
  rw [S03S2.rest_rest (half_mono h1) hrU] at H2
  exact unif_add H2 ((norm_nonneg _).trans (hM x ⟨Metric.mem_closedBall_self hs.le, by simp⟩)) subset_rfl (hu'.mono h2)
    fun w hw => hM w ⟨Metric.ball_subset_closedBall hw.1, le_of_lt (show 0 < w.im from hw.2)⟩

theorem edgeTest_of_unif {x r : ℝ} {h : Fld (halfBallW x r)} (H : UnifTest (ballW x r) h) : EdgeTest (Ioo (x - r) (x + r)) h := by
  intro t ht
  have h0 : (t : ℂ) ∈ Metric.ball (x : ℂ) r := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real]
    exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨s, hs, hsb⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds h0)
  exact ⟨s, hs, half_mono hsb, unif_rest (half_mono hsb) (ball_mono hsb) H⟩

theorem edgeTest_cell {x r : ℝ} {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ) :
    ∀ᵐ h ∂μ, EdgeTest (Ioo (x - r) (x + r)) h := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have : LocallyCompactSpace (S03A2.halfA x r) := (Metric.isOpen_ball.isLocallyClosed.inter hcl.isLocallyClosed).locallyCompactSpace
  have hB : points (halfBallW x r) ⊆ S03A2.halfA x r := fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have hE : Measurable (S03F1.evenFld (halfBallW x r) : Fld (ballW x r) → _) :=
    S03F1.measurable_evenFld (S03A3.ball_star (x := x) (r := r)) fun z hz => hz.1
  have hA : points (halfBallW x r) ∪ onLine (Ioo (x - r) (x + r)) ⊆ S03A2.halfA x r := by
    refine union_subset hB ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_ball_iff_norm.2 ?_, by simp⟩
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine S03A2.dom_event (A := S03A2.halfA x r) (Good := EdgeTest (Ioo (x - r) (x + r)))
    (Metric.isOpen_ball.measurableSet.inter hcl.measurableSet) hB (S03A2.halfA_closure x r) hE
    (fun h u hu hh => edgeTest_add (S03A2.flat_half x r) (hu.mono hA) hh) (fun Ω _ P Z hZ => ?_) (S03S2.domMixed_iff.1 H)
  have hz := (S03S2.gff_iff_zb.1 hZ).2
  have h1 : S03F2.IsMixed x r P fun ω => S03F1.evenFld (halfBallW x r) (Z ω) := ⟨hE.comp hz.measurable, Ω, _, P, Z, hz, rfl⟩
  exact (uniform_test_cell (.half x r) h1).mono fun ω hω => edgeTest_of_unif hω

theorem edgeTest_ae {μ : Measure (Fld U)} (hμ : LocGFFEdge U J μ) : ∀ᵐ h ∂μ, EdgeTest J h := by
  obtain ⟨x, r, hW, hc, hd⟩ := hμ
  have h1 : ∀ i, ∀ᵐ h ∂μ, EdgeTest (Ioo (x i - r i) (x i + r i)) (restrictField (halfBallW (x i) (r i)) h) := fun i =>
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable (edgeTest_cell (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh w hw
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hw)
  obtain ⟨s, hs, hsb, H⟩ := hh i w hi
  rw [S03S2.rest_rest hsb (hW i)] at H
  exact ⟨s, hs, hsb.trans (hW i), H⟩

end MoT.S03A2M
