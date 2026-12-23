import IGBlueprint.Lib.N79_1FedBegInv
import IGBlueprint.Lib.N79_1FedBegLch
import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N79_1PosStaFld

/-!
# `BeginStep` of node 79.1: the fields

`field_left`, `field_right`: in the common coordinate these are the local fields of the two launches.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedBeg

open IGBlueprint
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1PosSta (flatA flatB Dw middle_points pull_congr near_bot)

variable {Υ Φ : ℂ → ℂ} {a α : ℂ → ℝ} {δ c ε r s y q v₁ v₂ : ℝ} {b : Steps} {w : Word}

/-- `Υ` sends the small half disc into the half disc of the edge. -/
def Small (Υ : ℂ → ℂ) (c ε s : ℝ) : Prop := ∀ z : ℂ, ‖z‖ ≤ 3 → 0 ≤ z.im → ‖Υ ((s : ℂ) * z) + c‖ < ε

theorem exists_small (h : Cht Υ 0 δ) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) (hy : |y - c| < ε) : ∃ s : ℝ, 0 < s ∧ 4 * s ≤ δ ∧ Small Υ c ε s := by
  have m0 : (0 : ℂ) ∈ ball (((0 : ℝ) : ℂ)) δ := by rw [Complex.ofReal_zero]; exact mem_ball_self h.pos
  have h1 : Tendsto (fun z => ‖Υ z + c‖) (𝓝 0) (𝓝 ‖Υ 0 + c‖) :=
    ((h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds m0)).add continuousAt_const).norm
  have h2 : ‖Υ 0 + c‖ < ε := by
    rw [h0, ← Complex.ofReal_add, Complex.norm_real, show -y + c = -(y - c) by ring, norm_neg]; exact hy
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually_lt_const h2)
  have hδ := h.pos
  refine ⟨min (δ / 4) (ρ / 4), lt_min (by linarith) (by linarith), by linarith [min_le_left (δ / 4) (ρ / 4)], fun z hz _ => h3 _ ?_⟩
  have hs : 0 < min (δ / 4) (ρ / 4) := lt_min (by linarith) (by linarith)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have := mul_le_mul_of_nonneg_left hz hs.le
  linarith [min_le_right (δ / 4) (ρ / 4)]

theorem small_maps (h : Cht Υ 0 δ) (hs : 0 < s) (hsδ : 4 * s ≤ δ) (hS : Small Υ c ε s) {z : ℂ} (hz : z ∈ halfDisk 3) :
    Υ ((s : ℂ) * z) ∈ points (halfDisc c ε) := by
  have h1 := mem_ball_zero_iff.1 hz.2
  refine mem_disc.2 ⟨h.up _ (scale_ball hs hsδ (mem_ball_zero_iff.2 (by linarith))) ?_, hS z h1.le (show 0 < z.im from hz.1).le⟩
  rw [Complex.im_ofReal_mul]; exact mul_pos hs hz.1

theorem cis_cancel {A B : ℂ} {u v : ℝ} (hs : 0 < s) (e : A * B = s) (hA : A = ‖A‖ * cis u) (hB : B = ‖B‖ * cis v) : cis u * cis v = 1 := by
  have hn : ‖A‖ * ‖B‖ = s := by rw [← norm_mul, e, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') ?_
  calc (s : ℂ) * (cis u * cis v) = (‖A‖ * cis u) * (‖B‖ * cis v) := by rw [← hn]; push_cast; ring
    _ = s * 1 := by rw [← hA, ← hB, e, mul_one]

/-- The two arguments cancel. -/
theorem arg_sum (h : Cht Υ 0 δ) (hB : Back Υ Φ a 0 δ c ε) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) (hy : |y - c| < ε) (hs : 0 < s) (hsδ : 4 * s ≤ δ)
    (hS : Small Υ c ε s) (hα : Lift (ball 0 4) (gee Υ s y) α) (hα0 : α 0 = 0) :
    ∀ z ∈ halfDisk 3, a (Υ ((s : ℂ) * z)) + α z = 0 := by
  have hε := hB.pos
  have hG := gee_flt h h0 hs hsδ
  have hsub : halfDisk 3 ⊆ ball (0 : ℂ) 4 := fun z hz => ball_subset_ball (by norm_num) hz.2
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := mem_ball_self (by norm_num)
  have hm2 : ∀ z ∈ halfDisk 3, Υ ((s : ℂ) * z) ∈ points (halfDisc c (2*ε)) := fun z hz =>
    disc_mono (by linarith) (small_maps h hs hsδ hS hz)
  have e0 : ∀ z, Υ ((s : ℂ) * z) = gee Υ s y z - (y : ℂ) := fun z => (add_sub_cancel_right _ _).symm
  have hUc : ContinuousOn (fun z => Υ ((s : ℂ) * z)) (ball 0 4) := by
    simp only [e0]; exact hG.diff.continuousOn.sub continuousOn_const
  have hc : ContinuousOn (fun z => a (Υ ((s : ℂ) * z)) + α z) (halfDisk 3) :=
    (hB.lift.1.comp (hUc.mono hsub) hm2).add (hα.1.mono hsub)
  have hexp : ∀ z ∈ halfDisk 3, Complex.exp (((a (Υ ((s : ℂ) * z)) + α z : ℝ) : ℂ) * Complex.I) = 1 := fun z hz => by
    have d1 := ((phi_diff h hB).differentiableAt (isOpen_dsc.mem_nhds (disc_dsc (hm2 z hz)))).hasDerivAt
    have d2 : HasDerivAt (fun z => Υ ((s : ℂ) * z)) (deriv (gee Υ s y) z) z := by
      have := (hG.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt.sub_const (y : ℂ)
      simpa only [e0] using this
    have d3 : HasDerivAt (Φ ∘ fun z => Υ ((s : ℂ) * z)) (s : ℂ) z := by
      have h1 : HasDerivAt (fun z : ℂ => (s : ℂ) * z) (s : ℂ) z := by simpa using (hasDerivAt_id z).const_mul (s : ℂ)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (hsub hz)] with u hu
      exact hB.left _ (scale_ball hs hsδ hu)
    have d4 := (d1.comp z d2).unique d3
    obtain ⟨-, e1⟩ := hB.lift.2 _ (hm2 z hz)
    obtain ⟨-, e2⟩ := hα.2 _ (hsub hz)
    have hcis : cis (a (Υ ((s : ℂ) * z))) * cis (α z) = 1 := cis_cancel hs d4 e1 e2
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    exact hcis
  have hpre : IsPreconnected (halfDisk 3) := ((convex_halfSpace_im_gt 0).inter (convex_ball 0 3)).isPreconnected
  have hconst : ∀ z ∈ halfDisk 3, ∀ u ∈ halfDisk 3, a (Υ ((s : ℂ) * z)) + α z = a (Υ ((s : ℂ) * u)) + α u := fun z hz u hu => by
    have k := N78_Member.const_of_exp_eq_one (N26_2.isOpen_halfDisk 3) hpre
      (φ := fun z => ((a (Υ ((s : ℂ) * z)) + α z : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp_continuousOn hc).mul continuousOn_const) hexp hz hu
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k)
  intro z hz
  have hb := near_bot (x := 0) (by simp)
  have hnear : ∀ᶠ u in 𝓝[H] (0 : ℂ), u ∈ halfDisk 3 := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3)), self_mem_nhdsWithin] with u h1 h2 using ⟨h2, h1⟩
  have t1 : Tendsto (fun z => Υ ((s : ℂ) * z)) (𝓝[H] 0) (𝓝[points (halfDisc c (2*ε))] (((-y : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hnear.mono hm2⟩
    have := (hUc.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    simpa only [mul_zero, h0] using this
  have t2 : Tendsto α (𝓝[H] 0) (𝓝 0) := by
    have := (hα.1.continuousAt (isOpen_ball.mem_nhds m0)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [hα0] at this
  have t3 := ((hB.zero (-y) (by rw [show -y + c = -(y - c) by ring, abs_neg]; linarith)).comp t1).add t2
  rw [add_zero] at t3
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hnear.mono fun u hu => hconst z hz u hu)) t3

/-- The field of the half disc in the common coordinate. -/
def readTo (Υ : ℂ → ℂ) (α : ℂ → ℝ) (q s : ℝ) {V : Window} (k : Fld V) : Fld Dw :=
  pullAdd Dw (fun z => Υ ((s : ℂ) * z)) (fun z => -chi q * α z) k

theorem ups_diff (h : Cht Υ 0 δ) (hs : 0 < s) (hsδ : 4 * s ≤ δ) :
    DifferentiableOn ℂ (fun z => Υ ((s : ℂ) * z)) (ball 0 4) ∧ InjOn (fun z => Υ ((s : ℂ) * z)) (ball 0 4) :=
  ⟨h.diff.comp (differentiable_id.const_mul _).differentiableOn fun _ hz => scale_ball hs hsδ hz, fun _ hu _ hv e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') (h.inj (scale_ball hs hsδ hu) (scale_ball hs hsδ hv) e)⟩

theorem half23 : halfDisk 2 ⊆ halfDisk 3 := fun _ hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
theorem half24 : halfDisk 2 ⊆ ball (0 : ℂ) 4 := fun _ hz => ball_subset_ball (by norm_num) hz.2

/-- The field of `w` is that of the first launch. -/
theorem field_left (h : Cht Υ 0 δ) (hB : Back Υ Φ a 0 δ c ε) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) (hy : |y - c| < ε) (hs : 0 < s) (hsδ : 4 * s ≤ δ)
    (hS : Small Υ c ε s) (hα : Lift (ball 0 4) (gee Υ s y) α) (hα0 : α 0 = 0) (g : HField) :
    readTo Υ α q s (coordField (halfDisc c ε) Φ a (chi q) g) = (flatA w s).localField (semiNest 1) q g := by
  have hε := hB.pos
  have h1 : points (halfDisc c ε) ⊆ points (halfDisc c (2*ε)) := disc_mono (by linarith)
  obtain ⟨u1, u2⟩ := ups_diff h hs hsδ
  show pullAdd Dw _ _ (pullAdd (halfDisc c ε) Φ (fun z => -chi q * a z) g) =
    pullAdd Dw (fun z : ℂ => (s : ℂ) * z) (fun z => -chi q * 0) g
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (a := fun z => -chi q * a z) ((phi_diff h hB).mono (h1.trans disc_dsc)) ((phi_inj h hB).mono (h1.trans disc_dsc))
    (fun ζ hζ => (phi_spec h hB (disc_dsc (h1 hζ))).2.2.1 (mem_disc.1 hζ).1) (continuousOn_const.mul (hB.lift.1.mono h1))
    (by rw [middle_points]; exact u1.mono half24) (by rw [middle_points]; exact u2.mono half24)
    (by rw [middle_points]; exact fun z hz => small_maps h hs hsδ hS (half23 hz))
    (by rw [middle_points]; exact continuousOn_const.mul (hα.1.mono half24))]
  refine pull_congr (fun z hz => ?_) (fun z hz => ?_) g
  · rw [middle_points] at hz
    exact hB.left _ (scale_ball hs hsδ (half24 hz))
  · rw [middle_points] at hz
    have e := arg_sum h hB h0 hy hs hsδ hS hα hα0 z (half23 hz)
    show -chi q * a (Υ ((s : ℂ) * z)) + -chi q * α z = -chi q * 0
    rw [← mul_add, e]

/-- The field of the steps is that of the second launch. -/
theorem field_right (h : Cht Υ 0 δ) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) (hs : 0 < s) (hsδ : 4 * s ≤ δ) (hS : Small Υ c ε s)
    (hα : Lift (ball 0 4) (gee Υ s y) α) {W : Word} (g : HField) :
    readTo Υ α q s (restrictField (halfDisc c ε) g) = (flatB W (gee Υ s y) α).localField (semiNest 1) q (N79Transfer.shift q (-y) 0 g) := by
  have hle : halfDisc c ε ≤ hWin := fun z hz => (mem_disc.1 hz).1
  have hG := gee_flt h h0 hs hsδ
  obtain ⟨u1, u2⟩ := ups_diff h hs hsδ
  have hαc : ContinuousOn (fun z => -chi q * α z) (points Dw) := by
    rw [middle_points]; exact continuousOn_const.mul (hα.1.mono half24)
  rw [← N27_5.pullAdd_id_gen hle (fun _ => 0) (fun _ => rfl) g]
  show pullAdd Dw _ _ (pullAdd (halfDisc c ε) _ _ g) = pullAdd Dw (gee Υ s y) (fun z => -chi q * α z) (pullAdd hWin _ _ g)
  rw [N4_6FieldCompose.pullAdd_comp (f := fun z => z) differentiableOn_id (injOn_id _) (fun z hz => hle hz) continuousOn_const
      (by rw [middle_points]; exact u1.mono half24) (by rw [middle_points]; exact u2.mono half24)
      (by rw [middle_points]; exact fun z hz => small_maps h hs hsδ hS (half23 hz)) hαc,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + ((-y : ℝ) : ℂ)) (g := gee Υ s y) (differentiable_id.add_const _).differentiableOn
      (add_left_injective _).injOn (N79Transfer.mapsTo_shift _) continuousOn_const (by rw [middle_points]; exact hG.diff.mono half24)
      (by rw [middle_points]; exact hG.inj.mono half24)
      (by rw [middle_points]; exact fun z hz => hG.maps ⟨hz.1, half24 hz⟩) hαc]
  refine pull_congr (fun z _ => ?_) (fun z _ => ?_) g
  · show Υ ((s : ℂ) * z) = Υ ((s : ℂ) * z) + (y : ℂ) + ((-y : ℝ) : ℂ)
    push_cast; ring
  · show 0 + -chi q * α z = 0 * chi q + -chi q * α z
    ring

end IGBlueprint.Lib.N79_1FedBeg
