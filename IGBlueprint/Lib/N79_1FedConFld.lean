import IGBlueprint.Lib.N79_1FedConCht
import IGBlueprint.Lib.N79_1PosStaFld
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N25_6FinRay

/-!
# `ContactStep` of node 79.1: the fields

`rd` reads a field of the half disc of the edge in the small coordinate. `rd_line`: the field of the steps `b` gives the local field of the launch
`flatB`; `rd_word`: the field pulled back by `Φ` gives the local field of the launch `flatA`. `law_transfer`: almost sure properties of the
restricted field of `b` hold for the pulled-back field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1PosSta (flatA flatB Dw middle_points pull_congr halfDisc_eq)
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.AnnularCut (halfDisc)

variable {Υ Φ : ℂ → ℂ} {a α : ℂ → ℝ} {x₀ δ c ε x r q : ℝ}

/-- The chart is symmetric about the real line. -/
theorem chart_conj (hC : Cht Υ x₀ δ) {z : ℂ} (hz : z ∈ ball (x₀ : ℂ) δ) : (starRingEnd ℂ) (Υ ((starRingEnd ℂ) z)) = Υ z := by
  have hm : ∀ u ∈ ball (x₀ : ℂ) δ, (starRingEnd ℂ) u ∈ ball (x₀ : ℂ) δ := fun u hu => by
    rw [mem_ball, dist_eq_norm] at hu ⊢
    rw [← Complex.conj_ofReal x₀, ← map_sub, Complex.norm_conj]; exact hu
  have hd : DifferentiableOn ℂ (fun u => (starRingEnd ℂ) (Υ ((starRingEnd ℂ) u))) (ball (x₀ : ℂ) δ) := fun u hu =>
    ((hC.diff.differentiableAt (isOpen_ball.mem_nhds (hm u hu))).hasDerivAt.conj_conj.differentiableAt.congr_of_eventuallyEq (by
      simp only [Complex.conj_conj]; rfl) |> fun h => by simpa [Function.comp_def] using h.differentiableWithinAt)
  have h0 : (x₀ : ℂ) ∈ ball (x₀ : ℂ) δ := mem_ball_self hC.pos
  refine (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hC.diff.analyticOnNhd isOpen_ball)
    (convex_ball _ _).isPreconnected h0 ?_ hz
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht h => ht (Complex.ofReal_injective h)⟩
  refine ht.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hC.pos)] with t ht'
  rw [Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.2 (hC.real t ht')

theorem low (hC : Cht Υ x₀ δ) {z : ℂ} (hz : z ∈ ball (x₀ : ℂ) δ) (h : z.im < 0) : (Υ z).im < 0 := by
  have h1 : (starRingEnd ℂ) z ∈ ball (x₀ : ℂ) δ := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [← Complex.conj_ofReal x₀, ← map_sub, Complex.norm_conj]; exact hz
  have h2 := hC.up _ h1 (by rw [Complex.conj_im]; linarith)
  rw [← chart_conj hC hz, Complex.conj_im]; linarith

theorem back_conf (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε) : DifferentiableOn ℂ Φ {ζ : ℂ | ‖ζ + c‖ < 2 * ε} ∧
    InjOn Φ {ζ : ℂ | ‖ζ + c‖ < 2 * ε} ∧ ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → 0 < ζ.im → 0 < (Φ ζ).im := by
  refine ⟨fun ζ hζ => ?_, fun u hu v hv h => ?_, fun ζ hζ hp => ?_⟩
  · obtain ⟨_, -, -, -, hd, -⟩ := back_diff hC hB hζ
    exact hd.differentiableAt.differentiableWithinAt
  · obtain ⟨z, -, e1, e2, -⟩ := back_diff hC hB hu
    obtain ⟨z', -, e1', e2', -⟩ := back_diff hC hB hv
    rw [← e1, ← e1', ← e2, ← e2', h]
  · obtain ⟨z, hz, e1, e2, -⟩ := back_diff hC hB hζ
    rw [← e1] at hp
    rw [e2]
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
      have h3 : |z.re - x₀| < δ := by
        rw [e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz; exact hz
      have h4 := hC.real z.re h3
      rw [← e] at h4
      exact hp.ne' h4
    · exact absurd hp (not_lt.2 (low hC hz h0).le)

/-- Over a real point of the disc there is a real point. -/
theorem back_real (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε) {t : ℝ} (ht : |t + c| < 2 * ε) :
    ∃ s : ℝ, |s - x₀| < δ ∧ Φ t = s ∧ ContinuousAt Φ t := by
  obtain ⟨z, hz, e1, e2, hd, -⟩ := back_diff hC hB (ζ := (t : ℂ)) (by rwa [← Complex.ofReal_add, Complex.norm_real])
  have h0 : z.im = 0 := by
    have h1 : (Υ z).im = 0 := by rw [e1]; exact Complex.ofReal_im t
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact absurd h1 (low hC hz h).ne
    · exact h
    · exact absurd h1 (hC.up z hz h).ne'
  have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
  refine ⟨z.re, ?_, e2.trans e, hd.continuousAt⟩
  rw [e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz; exact hz

def rd (Υ : ℂ → ℂ) (α : ℂ → ℝ) (q x r : ℝ) {V : Window} (k : Fld V) : Fld Dw := coordField Dw (fun z => Υ (spot x r z)) α (chi q) k

theorem disc_le (c ε : ℝ) : halfDisc c ε ≤ hWin := fun _ hz => (mem_disc.1 hz).1

theorem dw_sub {z : ℂ} (hz : z ∈ points Dw) : z ∈ halfDisk 4 ∧ ‖z‖ < 4 := by
  rw [middle_points] at hz
  have h := mem_ball_zero_iff.1 hz.2
  exact ⟨⟨hz.1, mem_ball_zero_iff.2 (by linarith)⟩, by linarith⟩

theorem rd_diff (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) : DifferentiableOn ℂ (fun z => Υ (spot x r z)) (points Dw) :=
  hC.diff.comp (spot_diff x r).differentiableOn fun _ hz => spot_mem hr hin (dw_sub hz).2

theorem rd_inj (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) : InjOn (fun z => Υ (spot x r z)) (points Dw) :=
  fun _ hu _ hv h => spot_inj hr (hC.inj (spot_mem hr hin (dw_sub hu).2) (spot_mem hr hin (dw_sub hv).2) h)

theorem rd_maps (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) (hD : ∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε) :
    MapsTo (fun z => Υ (spot x r z)) (points Dw) (points (halfDisc c ε)) := fun z hz => mem_disc.2
  ⟨hC.up _ (spot_mem hr hin (dw_sub hz).2) (by rw [spot_im]; exact mul_pos hr (dw_sub hz).1.1), hD z (dw_sub hz).2⟩

theorem lift_cont (hα : Lift (ball 0 4) (near Υ x r) α) : ContinuousOn (fun z => -chi q * α z) (points Dw) :=
  continuousOn_const.mul (hα.1.mono fun _ hz => mem_ball_zero_iff.2 (dw_sub hz).2)

/-- The field of the steps. -/
theorem rd_line (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) (hD : ∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε)
    (hα : Lift (ball 0 4) (near Υ x r) α) (W : Word) (g : HField) : rd Υ α q x r (restrictField (halfDisc c ε) g) =
      (flatB W (near Υ x r) α).localField (semiNest 1) q (N79Transfer.shift q (Υ x).re 0 g) := by
  obtain ⟨n1, n2, -, -, n5, -, -⟩ := near_flat hC hr hin
  have hsub : points Dw ⊆ ball 0 4 := fun _ hz => mem_ball_zero_iff.2 (dw_sub hz).2
  have hyr : ((Υ x).re : ℂ) = Υ x := Complex.ext rfl (by simp [hC.real x (by linarith)])
  rw [← N27_5.pullAdd_id_gen (disc_le c ε) (fun _ => 0) (fun _ => rfl) g]
  show pullAdd Dw _ _ (pullAdd (halfDisc c ε) _ _ g) = pullAdd Dw (near Υ x r) (fun z => -chi q * α z) (pullAdd hWin _ _ g)
  rw [N4_6FieldCompose.pullAdd_comp (f := fun z => z) differentiableOn_id (injOn_id _) (fun z hz => disc_le c ε hz) continuousOn_const
      (rd_diff hC hr hin) (rd_inj hC hr hin) (rd_maps hC hr hin hD) (lift_cont hα),
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + ((Υ x).re : ℂ)) (g := near Υ x r) (differentiable_id.add_const _).differentiableOn
      (add_left_injective _).injOn (N79Transfer.mapsTo_shift _) continuousOn_const (n1.mono hsub) (n2.mono hsub)
      (fun z hz => n5 (dw_sub hz).1) (lift_cont hα)]
  refine pull_congr (fun z _ => ?_) (fun z _ => ?_) g
  · show Υ (spot x r z) = near Υ x r z + ((Υ x).re : ℂ)
    rw [hyr, near, sub_add_cancel]
  · show 0 + -chi q * α z = 0 * chi q + -chi q * α z
    rw [zero_mul]

/-- The field of the word. -/
theorem rd_word (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ)
    (hD : ∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε) (hα : Lift (ball 0 4) (near Υ x r) α) (hα0 : ∀ t ∈ Ioo (-4 : ℝ) 4, α t = 0)
    (W : Word) (g : HField) : rd Υ α q x r (coordField (halfDisc c ε) Φ a (chi q) g) =
      (flatA W r).localField (semiNest 1) q (N79Transfer.shift q x 0 g) := by
  have hε := hB.pos
  have harg := back_arg hC hB hr hin hD hα hα0
  have h2 : ∀ ζ ∈ points (halfDisc c ε), ‖ζ + c‖ < 2 * ε := fun ζ hζ => by have := (mem_disc.1 hζ).2; linarith
  obtain ⟨d1, i1, m1⟩ := back_conf hC hB
  replace d1 := d1.mono h2
  replace i1 := i1.mono h2
  replace m1 : MapsTo Φ (points (halfDisc c ε)) (points hWin) := fun ζ hζ => m1 ζ (h2 ζ hζ) (mem_disc.1 hζ).1
  have c1 : ContinuousOn (fun ζ => -chi q * a ζ) (points (halfDisc c ε)) :=
    continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => mem_disc.2 ⟨(mem_disc.1 hζ).1, h2 ζ hζ⟩)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  show pullAdd Dw _ _ (pullAdd (halfDisc c ε) _ _ g) = pullAdd Dw (fun z : ℂ => (r : ℂ) * z) (fun z => -chi q * 0) (pullAdd hWin _ _ g)
  rw [N4_6FieldCompose.pullAdd_comp d1 i1 m1 c1 (rd_diff hC hr hin) (rd_inj hC hr hin) (rd_maps hC hr hin hD) (lift_cont hα),
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + (x : ℂ)) (g := fun z => (r : ℂ) * z) (differentiable_id.add_const _).differentiableOn
      (add_left_injective _).injOn (N79Transfer.mapsTo_shift _) continuousOn_const (differentiable_id.const_mul _).differentiableOn
      (fun a _ b _ h => mul_left_cancel₀ hr' h) (fun z hz => by
        show 0 < ((r : ℂ) * z).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hr (dw_sub hz).1.1) continuousOn_const]
  refine pull_congr (fun z hz => ?_) (fun z hz => ?_) g
  · show Φ (Υ (spot x r z)) = (r : ℂ) * z + x
    rw [hB.left _ (spot_mem hr hin (dw_sub hz).2), spot, add_comm]
  · show -chi q * a (Υ (spot x r z)) + -chi q * α z = 0 * chi q + -chi q * 0
    rw [← mul_add, harg z (dw_sub hz).1]; ring

end IGBlueprint.Lib.N79_1FedCon
