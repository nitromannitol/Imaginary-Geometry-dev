import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N79_1PosStaEqv
import IGBlueprint.Lib.N79_1PosStaPul

/-!
# `follows_edge` of node 79.1: the field in a half disc at the inner edge

`edge_is_read`: if the field of the strip is, in the collar, the disk field of the reference, then `edgeField` is `readHalf` of the disk field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (E halfDisc_eq mem_half turn_re in_strip edge_diff edge_inj map_facts turn_facts)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {I : AnnularCut} {p : PairParameters} {c ε x x' : ℝ}

theorem disc_sub {ζ : ℂ} (hζ : ζ ∈ points (halfDisc c ε)) : ζ ∈ points (halfBall (-c) (2*ε)) := by
  rw [halfDisc_eq, mem_half] at hζ
  exact mem_half.2 ⟨by linarith [hζ.1, norm_nonneg (ζ - ((-c : ℝ) : ℂ))], hζ.2⟩

theorem disc_im {ζ : ℂ} (hζ : ζ ∈ points (halfDisc c ε)) : 0 < ζ.im ∧ ζ.im < ε := by
  rw [halfDisc_eq, mem_half] at hζ
  have h3 := Complex.abs_im_le_norm (ζ - ((-c : ℝ) : ℂ))
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
  exact ⟨hζ.2, by linarith [le_abs_self ζ.im, hζ.1]⟩

theorem disc_strip (hε : 2*ε < min π I.modulus) {ζ : ℂ} (hζ : ζ ∈ points (halfDisc c ε)) : -Complex.I*ζ ∈ I.openStrip :=
  in_strip (hε.trans_le (min_le_right _ _)) (disc_sub hζ)

theorem log_period (w : ℂ) (j : ℤ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
  unfold AnnularCut.logPoint
  rw [show w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + j * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem mem_add_period {w : ℂ} (j : ℤ) : w + (j * (2 * π) : ℝ) * Complex.I ∈ I.openStrip ↔ w ∈ I.openStrip := by
  show (w + (j * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 I.modulus ↔ w.re ∈ Ioo 0 I.modulus
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The strip point over a physical point. -/
theorem strip_over (hI : I.marked) (ht : TipRead I) {u : ℂ} (hu : u ∈ I.openStrip) :
    ∃ j : ℤ, stripPoint I (E I u) = u + (j * (2 * π) : ℝ) * Complex.I := by
  obtain ⟨-, hLpt, hLinj⟩ := cut_chart I hI ht
  have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt (E I u) := by
    set n := ⌊u.im / (2 * π)⌋ with hn
    set w := u + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I with hw
    have hwre : w.re = u.re := by simp [hw]
    have hwim : w.im = u.im - n * (2 * π) := by simp [hw]; ring
    refine ⟨w, hwre ▸ hu, ?_, ?_⟩
    · rw [hwim]
      show _ ∈ Ico 0 (2 * π)
      have h4 := Real.two_pi_pos
      have h5 := Int.floor_le (u.im / (2 * π))
      have h6 := Int.lt_floor_add_one (u.im / (2 * π))
      rw [← hn, le_div_iff₀ h4] at h5
      rw [← hn, div_lt_iff₀ h4] at h6
      exact ⟨by linarith, by linarith⟩
    · rw [hw, log_period]
      exact (hLpt u hu).symm
  have h4 : (stripPoint I (E I u)).re ∈ Ioo 0 I.modulus ∧ (stripPoint I (E I u)).im ∈ Ico 0 fullTurn ∧
      I.logPoint (stripPoint I (E I u)) = pt (E I u) := Classical.epsilon_spec hex
  have h5 : value (I.logPoint (stripPoint I (E I u))) = value (I.logPoint u) := by rw [h4.2.2]; rfl
  obtain ⟨j, hj⟩ := hLinj _ h4.1 u hu h5
  refine ⟨-j, ?_⟩
  nth_rewrite 2 [hj]
  push_cast; ring

theorem stub_period (w : ℂ) (j : ℤ) :
    stubMap I (w + (j * (2 * π) : ℝ) * Complex.I) = stubMap I w := by
  unfold stubMap; rw [log_period]

/-- The half disc is read in the collar. -/
theorem maps_collar (hI : I.marked) (ht : TipRead I) (hε : 2*ε < min π I.modulus) (hεx : ε < x') :
    MapsTo (fun ζ => E I (-Complex.I*ζ)) (points (halfDisc c ε)) (points (collar I x')) := by
  obtain ⟨-, hLpt, -⟩ := cut_chart I hI ht
  have hd : DifferentiableOn ℂ (fun ζ => E I (-Complex.I*ζ)) (points (halfDisc c ε)) :=
    (edge_diff hI (hε.trans_le (min_le_right _ _))).mono fun ζ => disc_sub
  have hi : InjOn (fun ζ => E I (-Complex.I*ζ)) (points (halfDisc c ε)) := (edge_inj hI hε).mono fun ζ => disc_sub
  have hop : IsOpen ((fun ζ => E I (-Complex.I*ζ)) '' points (halfDisc c ε)) := by
    have hpre : IsPreconnected (points (halfDisc c ε)) := by
      have e : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im} ∩ ball ((-c : ℝ) : ℂ) ε := by
        ext ζ; rw [halfDisc_eq, mem_half, mem_inter_iff, mem_ball_iff_norm]; exact and_comm
      rw [e]; exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    rcases (hd.analyticOnNhd (halfDisc c ε).isOpen).is_constant_or_isOpen hpre with ⟨w, hw⟩ | h
    · rcases (points (halfDisc c ε)).eq_empty_or_nonempty with h0 | ⟨ζ, hζ⟩
      · rw [h0, image_empty]; exact isOpen_empty
      · exfalso
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (halfDisc c ε).isOpen ζ hζ
        have h1 : ζ + (δ/2 : ℝ) ∈ points (halfDisc c ε) := hb (by
          rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
        have h2 := hi h1 hζ ((hw _ h1).trans (hw _ hζ).symm)
        have h3 : ((δ/2 : ℝ) : ℂ) = 0 := by simpa using h2
        rw [Complex.ofReal_eq_zero] at h3; linarith
    · exact h _ subset_rfl (halfDisc c ε).isOpen
  refine fun ζ hζ => interior_mono ?_ (hop.interior_eq.symm ▸ mem_image_of_mem _ hζ)
  rintro _ ⟨ξ, hξ, rfl⟩
  refine ⟨-Complex.I*ξ, ?_, (hLpt _ (disc_strip hε hξ)).symm⟩
  show (-Complex.I*ξ).re ∈ Ioo 0 x'
  rw [turn_re]
  exact ⟨(disc_im hξ).1, (disc_im hξ).2.trans hεx⟩

theorem collar_le (hI : I.marked) (ht : TipRead I) (hx' : x' < I.modulus) : collar I x' ≤ I.window := by
  refine interior_mono (preimage_mono ?_)
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w ∈ I.openStrip := ⟨hw.1, hw.2.trans hx'⟩
  have h := (map_facts hI).2.2 ▸ mem_image_of_mem (E I) hw'
  have h2 : pt (E I w) = I.logPoint w := (cut_chart I hI ht).2.1 w hw'
  rw [← h2]; exact h

/-- **The field of the edge is the disk field of the reference.** -/
theorem edge_is_read (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x' ∈ Ioo 0 I.modulus)
    (hε : 2*ε < min π I.modulus) (hεx : ε < x') {h : Fld I.window} {φ : DiskField}
    (hh : restrictField (collar I x') h = toCollar p I x' φ) : I.edgeField p h c ε = readHalf p I c ε φ := by
  obtain ⟨hcd, hci, hcm, hcc⟩ := ref_chart p I hp hI hs ht x' hx
  have hd : DifferentiableOn ℂ (fun ζ => E I (-Complex.I*ζ)) (points (halfDisc c ε)) :=
    (edge_diff hI (hε.trans_le (min_le_right _ _))).mono fun ζ => disc_sub
  have hi : InjOn (fun ζ => E I (-Complex.I*ζ)) (points (halfDisc c ε)) := (edge_inj hI hε).mono fun ζ => disc_sub
  have hm := maps_collar (c := c) hI ht hε hεx
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (turn_facts hI).2.1 (turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
      (points (halfDisc c ε)) := (hang.comp (by fun_prop) fun ζ hζ => disc_strip hε hζ).add continuousOn_const
  have e1 : I.edgeField p h c ε = pullAdd (halfDisc c ε) (fun ζ => E I (-Complex.I*ζ))
      (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h := rfl
  rw [e1, ← IGBlueprint.Lib.N27_5.pullAdd_restrict_left (collar_le hI ht hx.2) hd hi hm ha h, hh]
  unfold toCollar readHalf
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hcd hci hcm hcc hd hi hm ha φ]
  refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun ζ hζ => ?_) (fun ζ hζ => ?_)
  · obtain ⟨j, hj⟩ := strip_over hI ht (disc_strip hε hζ)
    show stubMap I (stripPoint I (E I (-Complex.I*ζ))) = _
    rw [hj, stub_period]
  · obtain ⟨j, hj⟩ := strip_over hI ht (disc_strip hε hζ)
    have h1 := shift_periodic p I hp hI ht _ (disc_strip hε hζ) j
    simp only at h1
    show diskShift p I (E I (-Complex.I*ζ)) + _ = _
    unfold diskShift
    rw [hj, h1]
    ring

end IGBlueprint.Lib.N79_1Fed
