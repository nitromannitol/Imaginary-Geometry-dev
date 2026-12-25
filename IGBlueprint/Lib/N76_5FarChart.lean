import IGBlueprint.Lib.N76_5FarKoebe
import IGBlueprint.Lib.Koebe
import Mathlib.Topology.MetricSpace.Sequences

/-! Lemma 76.5, far field: the size at infinity of a univalent map between two exterior domains,
read from the radii of the two omitted sets. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric QuantumZipper
open scoped Real

namespace IGBlueprint.N765

variable {F : ℂ → ℂ} {O O' : Set ℂ}

/-- The local inverse of an injective holomorphic map is its inverse near the image point. -/
theorem far_inverse (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) (hbij : BijOn F O O')
    {x : ℂ} (hx : x ∈ O) {U : Set ℂ} (hU : U ∈ 𝓝 x) :
    DifferentiableAt ℂ (Function.invFunOn F O) (F x) ∧ F '' (U ∩ O) ∈ 𝓝 (F x) := by
  have hs : HasStrictDerivAt F (deriv F x) x :=
    ((hF.analyticOnNhd hO) x hx).hasStrictDerivAt
  have hne : deriv F x ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hO hF hbij.injOn hx
  have e1 := (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have e2 := (hs.hasStrictFDerivAt_equiv hne).localInverse_tendsto
  have hg := hs.to_localInverse hne
  set g := HasStrictDerivAt.localInverse F (deriv F x) x hs hne with hgd
  have e : ∀ᶠ y in 𝓝 (F x), F (g y) = y ∧ g y ∈ U ∩ O := by
    refine e1.and ?_
    exact e2 (inter_mem hU (hO.mem_nhds hx))
  constructor
  · refine (hg.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt
    refine e.mono fun y hy => ?_
    have h1 := hbij.injOn.leftInvOn_invFunOn hy.2.2
    rwa [hy.1] at h1
  · exact e.mono fun y hy => ⟨g y, hy.2, hy.1⟩

/-- **The size at infinity.** `R` and `R'` are the radii of the two omitted sets. -/
theorem far_two_sided (hO : IsOpen O) (hF : DifferentiableOn ℂ F O) (hbij : BijOn F O O')
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hE : outer R ⊆ O) (hE' : outer R' ⊆ O')
    (h0 : (0 : ℂ) ∉ O) (h0' : (0 : ℂ) ∉ O')
    (hinf : Tendsto (fun z => ‖F z‖) (cocompact ℂ) atTop)
    {v w : ℂ} (hv : v ∉ O) (hvR : ‖v‖ = R) (hw : w ∉ O') (hwR : ‖w‖ = R') :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ R' ≤ 48 * (a * R) ∧ a * R ≤ 48 * farK ^ 2 * R' ∧
      a * b ≤ farK ^ 2 ∧ 1 ≤ farK ^ 2 * (a * b) ∧
      DifferentiableOn ℂ (Function.invFunOn F O) O' ∧
      (∀ w : ℂ, 2 * R' ≤ ‖w‖ → b * ‖w‖ / farK ≤ ‖Function.invFunOn F O w‖ ∧
        ‖Function.invFunOn F O w‖ ≤ farK * (b * ‖w‖) ∧
        b / farK ≤ ‖deriv (Function.invFunOn F O) w‖ ∧
        ‖deriv (Function.invFunOn F O) w‖ ≤ farK * b) ∧
      ∀ z : ℂ, 2 * R ≤ ‖z‖ → a * ‖z‖ / farK ≤ ‖F z‖ ∧ ‖F z‖ ≤ farK * (a * ‖z‖) ∧
        a / farK ≤ ‖deriv F z‖ ∧ ‖deriv F z‖ ≤ farK * a := by
  have hK := farK_pos
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hvR ▸ hR)
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hwR ▸ hR')
  obtain ⟨a, ha, hom, hest⟩ := far_distortion hR (hF.mono hE) (hbij.injOn.mono hE)
    (fun z hz e => h0' (e ▸ hbij.mapsTo (hE hz))) hinf
  have low : R' ≤ 48 * (a * R) := by
    rw [← hwR]
    refine hom w hw0 fun h => hw ?_
    obtain ⟨z, hz, rfl⟩ := h
    exact hbij.mapsTo (hE hz)
  set G := Function.invFunOn F O with hG
  have hinv : InvOn G F O O' := hbij.invOn_invFunOn
  have hGm : MapsTo G O' O := hbij.surjOn.mapsTo_invFunOn
  have hGd : DifferentiableOn ℂ G O' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    exact (far_inverse hO hF hbij hx univ_mem).1.differentiableWithinAt
  set M := farK * (a * (2 * R)) with hM
  have hM0 : 0 ≤ M := by positivity
  have h2R : ∀ z : ℂ, 2 * R ≤ ‖z‖ → z ∈ O := fun z hz =>
    hE (show R < ‖z‖ by linarith)
  have cover : outer M ⊆ F '' outer (2 * R) := by
    refine (isPreconnected_outer hM0).subset_of_closure_inter_subset ?_ ?_ ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro y ⟨x, hx, rfl⟩
      have hxO : x ∈ O := h2R x (le_of_lt hx)
      exact mem_of_superset (far_inverse hO hF hbij hxO ((isOpen_outer _).mem_nhds hx)).2
        (image_mono inter_subset_left)
    · have h1 : ∀ᶠ z in cocompact ℂ, M < ‖F z‖ ∧ 2 * R < ‖z‖ :=
        (hinf.eventually_gt_atTop M).and
          (tendsto_norm_cocompact_atTop.eventually_gt_atTop (2 * R))
      obtain ⟨z, h2, h3⟩ := h1.exists
      exact ⟨F z, h2, z, h3, rfl⟩
    · rintro y ⟨hcl, hy⟩
      obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
      choose z hz hzs using hs
      have hb : ∃ B, ∀ n, ‖z n‖ ≤ B := by
        have h1 : ∀ᶠ x in cocompact ℂ, ‖y‖ + 1 < ‖F x‖ := hinf.eventually_gt_atTop _
        rw [← Metric.cobounded_eq_cocompact] at h1
        obtain ⟨B, -, hB⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
        have h2 : ∀ᶠ n in atTop, ‖z n‖ ≤ B := by
          refine (hlim.norm.eventually_lt_const (lt_add_one ‖y‖)).mono fun n hn => ?_
          refine le_of_not_gt fun h => ?_
          have h3 := hB (show z n ∈ {x : ℂ | B ≤ ‖x‖} from h.le)
          rw [hzs n] at h3
          exact lt_asymm h3 hn
        obtain ⟨B', hB'⟩ := (isBoundedUnder_of_eventually_le
          (f := atTop) (u := fun n => ‖z n‖) h2).bddAbove_range
        exact ⟨B', fun n => hB' ⟨n, rfl⟩⟩
      obtain ⟨B, hB⟩ := hb
      obtain ⟨x, -, φ, hφ, hx⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0:ℂ))
        (r := B)) (fun n => mem_closedBall_zero_iff.2 (hB n))
      have hx2 : 2 * R ≤ ‖x‖ :=
        ge_of_tendsto' hx.norm fun n => le_of_lt (hz (φ n))
      have hxO := h2R x hx2
      have hFx : F x = y := by
        have h1 : Tendsto (fun n => F (z (φ n))) atTop (𝓝 (F x)) :=
          (hF.differentiableAt (hO.mem_nhds hxO)).continuousAt.tendsto.comp hx
        have h2 : (fun n => F (z (φ n))) = s ∘ φ := funext fun n => hzs (φ n)
        rw [h2] at h1
        exact tendsto_nhds_unique h1 (hlim.comp hφ.tendsto_atTop)
      refine ⟨x, lt_of_le_of_ne hx2 fun e => ?_, hFx⟩
      have h1 := (hest x hx2).2.1
      rw [hFx, ← e] at h1
      exact absurd hy (not_lt.2 h1)
  have hGinf : Tendsto (fun y => ‖G y‖) (cocompact ℂ) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_norm_cocompact_atTop.atTop_div_const (mul_pos hK ha))
    refine (tendsto_norm_cocompact_atTop.eventually_gt_atTop M).mono fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := cover hy
    have hx2 : 2 * R ≤ ‖x‖ := le_of_lt hx
    dsimp only
    rw [hinv.1 (h2R x hx2), div_le_iff₀ (mul_pos hK ha)]
    exact (hest x hx2).2.1.trans_eq (by ring)
  obtain ⟨b, hb, hom', hest'⟩ := far_distortion hR' (hGd.mono hE')
    ((hinv.2.injOn).mono hE') (fun y hy e => h0 (e ▸ hGm (hE' hy))) hGinf
  have up : R ≤ 48 * (b * R') := by
    rw [← hvR]
    refine hom' v hv0 fun h => hv ?_
    obtain ⟨y, hy, rfl⟩ := h
    exact hGm (hE' hy)
  have hab : a * b ≤ farK ^ 2 := by
    have h1 : ∀ᶠ z in cocompact ℂ, 2 * R' ≤ ‖F z‖ ∧ 2 * R ≤ ‖z‖ ∧ 0 < ‖z‖ :=
      (hinf.eventually_ge_atTop _).and
        ((tendsto_norm_cocompact_atTop.eventually_ge_atTop _).and
          (tendsto_norm_cocompact_atTop.eventually_gt_atTop 0))
    obtain ⟨z, h2, h3, h4⟩ := h1.exists
    have h5 := (hest' (F z) h2).1
    rw [hinv.1 (h2R z h3), div_le_iff₀ hK] at h5
    have h6 := (hest z h3).1
    rw [div_le_iff₀ hK] at h6
    have h7 : (a * b) * ‖z‖ ≤ farK ^ 2 * ‖z‖ := by
      calc (a * b) * ‖z‖ = b * (a * ‖z‖) := by ring
        _ ≤ b * (‖F z‖ * farK) := mul_le_mul_of_nonneg_left h6 hb.le
        _ = (b * ‖F z‖) * farK := by ring
        _ ≤ (‖z‖ * farK) * farK := mul_le_mul_of_nonneg_right h5 hK.le
        _ = farK ^ 2 * ‖z‖ := by ring
    exact le_of_mul_le_mul_right h7 h4
  have hba : 1 ≤ farK ^ 2 * (a * b) := by
    have h1 : ∀ᶠ z in cocompact ℂ, 2 * R' ≤ ‖F z‖ ∧ 2 * R ≤ ‖z‖ ∧ 0 < ‖z‖ :=
      (hinf.eventually_ge_atTop _).and
        ((tendsto_norm_cocompact_atTop.eventually_ge_atTop _).and
          (tendsto_norm_cocompact_atTop.eventually_gt_atTop 0))
    obtain ⟨z, h2, h3, h4⟩ := h1.exists
    have h5 := (hest' (F z) h2).2.1
    rw [hinv.1 (h2R z h3)] at h5
    have h6 := (hest z h3).2.1
    have h7 : 1 * ‖z‖ ≤ (farK ^ 2 * (a * b)) * ‖z‖ := by
      calc 1 * ‖z‖ = ‖z‖ := one_mul _
        _ ≤ farK * (b * ‖F z‖) := h5
        _ ≤ farK * (b * (farK * (a * ‖z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hb.le) hK.le
        _ = (farK ^ 2 * (a * b)) * ‖z‖ := by ring
    exact le_of_mul_le_mul_right h7 h4
  refine ⟨a, b, ha, hb, low, ?_, hab, hba, hGd, hest', hest⟩
  calc a * R ≤ a * (48 * (b * R')) := mul_le_mul_of_nonneg_left up ha.le
    _ = 48 * (a * b) * R' := by ring
    _ ≤ 48 * farK ^ 2 * R' := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) hR'.le

end IGBlueprint.N765
