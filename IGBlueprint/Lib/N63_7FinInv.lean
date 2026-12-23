import IGBlueprint.Lib.N63_7FinOut
import IGBlueprint.Lib.N63_7FinDst
import IGBlueprint.Lib.N48_2FinFld

/-!
# Node 63.7: the inverse of the outward chart on a half-disk

`ta c` is the angle of the derivative of `fo c` which belongs to the fields: `field_out`. `Adm c ρ`: the half-disk of radius `ρ` is away from the past
of the cut. `Gi c`: the inverse chart; it is an `Hch` there (`hch`), with the lift `-ta c ∘ Gi c` (`Gi_lift`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cu FF ff tot argOf_pos)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N57_2Fin (neg_inv_mem neg_inv_inv arg_neg_inv arg_contH cut_arg chi_dual H_ne)

/-- The chart of the cut in the coordinate `-1/z`, on the half-plane. -/
def fo (c : OneCut) (z : ℂ) : ℂ := -(ff c (-z⁻¹))⁻¹

/-- The angle of this chart. -/
def ta (c : OneCut) (z : ℂ) : ℝ := 2 * π - 2 * z.arg + tot c (-z⁻¹) - 2 * (ff c (-z⁻¹)).arg

theorem argOf_sq {z : ℂ} (hz : z ≠ 0) : ArgOf (-(2 * z.arg)) (z ^ 2)⁻¹ := by
  have h1 : (z ^ 2)⁻¹ = (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * cis (-(2 * z.arg)) := by
    rw [N49_1Fin.sq_eq, mul_inv, N49_1Fin.cis_neg]; push_cast; rfl
  rw [h1]
  exact argOf_pos (by positivity)

theorem argOf_turn {x : ℝ} {w : ℂ} (h : ArgOf x w) : ArgOf (2 * π + x) w := by
  refine ⟨h.1, h.2.trans ?_⟩
  rw [N57_2Fin.cis_ad]
  have : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this, one_mul]

theorem hasDerivAt_ni {z : ℂ} (hz : z ≠ 0) : HasDerivAt (fun z : ℂ => -z⁻¹) (z ^ 2)⁻¹ z :=
  (hasDerivAt_inv hz).neg.congr_deriv (neg_neg _)

section Cut

variable {c : OneCut} (hc : Cu c)
include hc

theorem Fo_pt {z : ℂ} (hz : z ∈ H) : Fo c (pt z) = pt (fo c z) := by
  show exchange (c.f (exchange (pt z))) = _
  rw [N33_1Fin.exchange_pt (H_ne hz), hc.f_pt (neg_inv_mem hz), N33_1Fin.exchange_pt (H_ne (hc.ff_mem (neg_inv_mem hz)))]; rfl

theorem fo_conf : Conf (fo c) := by
  have hn := N47_2FinLaw.conf_neginv
  refine ⟨hn.hol.comp (hc.ff_diff.comp hn.hol hn.maps) fun z hz => hc.ff_mem (hn.maps hz), fun z hz w hw e => ?_, fun z hz => neg_inv_mem (hc.ff_mem (neg_inv_mem hz))⟩
  have h1 := hc.ff_inj (neg_inv_mem hz) (neg_inv_mem hw) (inv_injective (neg_injective e))
  exact inv_injective (neg_injective h1)

theorem ta_cont : ContinuousOn (ta c) H := by
  have hn := N47_2FinLaw.conf_neginv
  have h1 : ContinuousOn (fun z => tot c (-z⁻¹)) H := hc.tot_cont.comp hn.hol.continuousOn hn.maps
  have h2 : ContinuousOn (fun z => (ff c (-z⁻¹)).arg) H :=
    arg_contH.comp (hc.ff_diff.continuousOn.comp hn.hol.continuousOn hn.maps) fun z hz => hc.ff_mem (neg_inv_mem hz)
  exact ((continuousOn_const.sub (continuousOn_const.mul arg_contH)).add h1).sub (continuousOn_const.mul h2)

theorem fo_deriv {z : ℂ} (hz : z ∈ H) : HasDerivAt (fo c) ((ff c (-z⁻¹) ^ 2)⁻¹ * (deriv (ff c) (-z⁻¹) * (z ^ 2)⁻¹)) z := by
  have hp := neg_inv_mem hz
  have h1 : HasDerivAt (ff c) (deriv (ff c) (-z⁻¹)) (-z⁻¹) :=
    (hc.ff_diff.differentiableAt (Cu.isOpen_H.mem_nhds hp)).hasDerivAt
  have h2 : HasDerivAt (fun z => ff c (-z⁻¹)) (deriv (ff c) (-z⁻¹) * (z ^ 2)⁻¹) z :=
    HasDerivAt.comp (h₂ := ff c) z h1 (hasDerivAt_ni (H_ne hz))
  exact HasDerivAt.comp (h₂ := fun z : ℂ => -z⁻¹) z (hasDerivAt_ni (H_ne (hc.ff_mem hp))) h2

/-- **The angle of the chart.** -/
theorem ta_arg {z : ℂ} (hz : z ∈ H) : ArgOf (ta c z) (deriv (fo c) z) := by
  have hp := neg_inv_mem hz
  rw [(fo_deriv hc hz).deriv]
  have h1 := argOf_turn (N49_1Fin.ArgOf.mul' (argOf_sq (H_ne (hc.ff_mem hp))) (N49_1Fin.ArgOf.mul' (hc.tot_arg hp) (argOf_sq (H_ne hz))))
  convert h1 using 1
  unfold ta; ring

/-- **The outward field of the cut.** -/
theorem field_out {K : ℝ} (hK : 0 < K) (g : HField) :
    centeredOut (dual K) (c.field K g) = pullAdd hWin (fo c) (fun z => -chi (dual K) * ta c z) (centeredOut (dual K) g) := by
  have hn := N47_2FinLaw.conf_neginv
  have hf : Conf (ff c) := ⟨hc.ff_diff, hc.ff_inj, fun z hz => hc.ff_mem hz⟩
  have ha : ContinuousOn (fun z : ℂ => chi (dual K) * (2 * z.arg - π)) H :=
    continuousOn_const.mul ((continuousOn_const.mul arg_contH).sub continuousOn_const)
  have ht : ContinuousOn (fun z => -chi K * tot c z) H := continuousOn_const.mul hc.tot_cont
  have hm : MapsTo (ff c) H (points hWin) := hf.maps
  have ht' : ContinuousOn (fun z => -(-chi K * tot c z)) H := ht.neg
  unfold centeredOut
  rw [hc.field_eq K g, N48_2Fin.pull_neg (U := hWin) hf.hol hf.inj hm ht g, hf.pullAdd_comp hn ht' ha,
    hn.pullAdd_comp (fo_conf hc) (b := fun z => -chi (dual K) * ta c z) ha (continuousOn_const.mul (ta_cont hc)) (-g)]
  refine N42_1Fin.pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) _
  · exact (neg_inv_inv _).symm
  · show -(-chi K * tot c (-z⁻¹)) + chi (dual K) * (2 * z.arg - π) = chi (dual K) * (2 * (fo c z).arg - π) + -chi (dual K) * ta c z
    unfold fo ta
    rw [arg_neg_inv (hc.ff_mem (neg_inv_mem hz)), chi_dual hK]; ring

/-- The chart at the target. -/
theorem fo_centre : fo c (-(c.v)⁻¹) = -(c.u)⁻¹ := by
  unfold fo; rw [neg_inv_inv, hc.ff_centre]

theorem ta_centre : ta c (-(c.v)⁻¹) = c.W - 2 * c.u.arg := by
  unfold ta
  rw [neg_inv_inv, hc.ff_centre, hc.tot_centre, arg_neg_inv hc.v_mem]
  have := cut_arg hc.sep
  unfold fullTurn; linarith

end Cut

/-! ### The inverse chart -/

/-- The half-disk of radius `ρ` is away from the past of the cut. -/
structure Adm (c : OneCut) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cu : Cu c
  gen : AllGen c.r.W
  start : c.r.W 0 = 2 * c.u.arg
  dom : ∀ z ∈ H, ‖z‖ < ρ → exchange (pt z) ∈ c.U
  pst : ∀ z : ℂ, ‖z‖ < ρ → pt z ∉ Pst c
  far : ∀ z : ℂ, ‖z‖ < ρ → Fo c (pt 0) ≠ pt z

/-- The inverse chart. -/
def Gi (c : OneCut) (z : ℂ) : ℂ := value (InverseOn (Fo c) (closure half) (pt z))

namespace Adm

variable {c : OneCut} {ρ : ℝ} (h : Adm c ρ)
include h

/-- A point of the open half-disk is the image of a point of the half-plane. -/
theorem in_half {z : ℂ} (hz : z ∈ halfDisk ρ) : ∃ w ∈ H, fo c w = z := by
  obtain ⟨y, ⟨w, hw, rfl⟩, he⟩ := h.cu.f_image.surjOn (h.dom z hz.1 (mem_ball_zero_iff.1 hz.2))
  refine ⟨-w⁻¹, neg_inv_mem hw, ?_⟩
  have h1 : Fo c (pt (-w⁻¹)) = pt z := by
    show exchange (c.f (exchange (pt (-w⁻¹)))) = _
    rw [N33_1Fin.exchange_pt (H_ne (neg_inv_mem hw)), neg_inv_inv, he, N3_2.exchange_exchange]
  rw [Fo_pt h.cu (neg_inv_mem hw)] at h1
  exact OnePoint.coe_injective h1

theorem closed_image : IsClosed (Fo c '' closure half) :=
  (N47_2Fin.compact_chalf.image_of_continuousOn (Fo_cont h.cu)).isClosed

/-- The half-disk with its diameter is in the image. -/
theorem in_image {z : ℂ} (hz : z ∈ hd0 ρ) : pt z ∈ Fo c '' closure half := by
  have h1 : z ∈ closure (halfDisk ρ) := by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · have h2 : Tendsto (fun t : ℝ => z + t * Complex.I) (𝓝[>] 0) (𝓝 z) := by
        have : Tendsto (fun t : ℝ => z + (t:ℂ) * Complex.I) (𝓝 0) (𝓝 (z + ((0:ℝ):ℂ) * Complex.I)) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
        rw [Complex.ofReal_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [h2.eventually (isOpen_ball.mem_nhds hz.1), eventually_mem_nhdsWithin] with t ht ht0
      refine ⟨?_, ht⟩
      show 0 < (z + t * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, ← h0, zero_add]
      exact ht0
    · exact subset_closure ⟨h0, hz.1⟩
  refine h.closed_image.closure_subset_iff.2 ?_ (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h1, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, hp, hpw⟩ := h.in_half hw
  exact ⟨pt p, subset_closure ⟨p, hp, rfl⟩, by rw [Fo_pt h.cu hp, hpw]; rfl⟩

theorem Fo_pole : Fo c pole ∈ Pst c := by
  refine ⟨c.t, le_rfl, ?_⟩
  show exchange (c.f (exchange pole)) = _
  rw [N33_1Fin.exchange_pole]
  show exchange (diskToHalf c.u (atInfinity (c.r.inv c.t) (c.F (pt 0)))) = _
  rw [h.cu.F_zero]; rfl

/-- **The inverse chart.** -/
theorem Gi_spec {z : ℂ} (hz : z ∈ hd0 ρ) : 0 ≤ (Gi c z).im ∧ Gi c z ≠ 0 ∧ InverseOn (Fo c) (closure half) (pt z) = pt (Gi c z) ∧ Fo c (pt (Gi c z)) = pt z := by
  obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (h.in_image hz)
  have hz' := mem_ball_zero_iff.1 hz.1
  have h3 : InverseOn (Fo c) (closure half) (pt z) = pt (Gi c z) := by
    unfold Gi
    generalize InverseOn (Fo c) (closure half) (pt z) = x at h1 h2
    induction x using OnePoint.rec with
    | infty => exact absurd (h2 ▸ h.Fo_pole) (h.pst z hz')
    | coe p => rfl
  rw [h3] at h1 h2
  exact ⟨N47_2Fin.mem_chalf.1 h1, fun e => h.far z hz' (by rw [← h2, e]), h3, h2⟩

theorem Gi_uniq {z : ℂ} (hz : z ∈ hd0 ρ) {x : Sph} (hx : x ∈ closure half) (he : Fo c x = pt z) : x = pt (Gi c z) := by
  obtain ⟨h1, -, -, h2⟩ := h.Gi_spec hz
  exact Fo_inj h.cu h.gen h.start hx (N47_2Fin.mem_chalf.2 h1) (by rw [he, h2]) (by rw [he]; exact h.pst z (mem_ball_zero_iff.1 hz.1))

theorem Gi_half {z : ℂ} (hz : z ∈ halfDisk ρ) : Gi c z ∈ H ∧ fo c (Gi c z) = z := by
  obtain ⟨w, hw, he⟩ := h.in_half hz
  have h1 := h.Gi_uniq (mem_half hz) (subset_closure (show pt w ∈ half from ⟨w, hw, rfl⟩)) (by rw [Fo_pt h.cu hw, he])
  have h2 : w = Gi c z := OnePoint.coe_injective h1
  rw [← h2]; exact ⟨hw, he⟩

/-- **The inverse chart is continuous**, also at the diameter. -/
theorem Gi_cont : ContinuousOn (Gi c) (hd0 ρ) := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := h.Gi_spec hz
  refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousWithinAt_iff).2 ?_
  show Tendsto (fun w => (pt (Gi c w))) (𝓝[hd0 ρ] z) (𝓝 (pt (Gi c z)))
  refine tendsto_nhds.2 fun O hO hzO => ?_
  have hK : IsClosed (Fo c '' (closure half \ O)) :=
    ((N47_2Fin.compact_chalf.diff hO).image_of_continuousOn ((Fo_cont h.cu).mono sdiff_subset)).isClosed
  have hn : pt z ∉ Fo c '' (closure half \ O) := by
    rintro ⟨x, ⟨hx, hxO⟩, he⟩
    exact hxO (by rw [h.Gi_uniq hz hx he]; exact hzO)
  have h5 : ∀ᶠ w in 𝓝 z, pt w ∉ Fo c '' (closure half \ O) :=
    OnePoint.continuous_coe.continuousAt.eventually (hK.isOpen_compl.mem_nhds hn)
  filter_upwards [h5.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with w hw hw'
  by_contra hc
  obtain ⟨h6, -, -, h7⟩ := h.Gi_spec hw'
  exact hw ⟨pt (Gi c w), ⟨N47_2Fin.mem_chalf.2 h6, hc⟩, h7⟩

theorem Gi_deriv {z : ℂ} (hz : z ∈ halfDisk ρ) : HasDerivAt (Gi c) (deriv (fo c) (Gi c z))⁻¹ z := by
  obtain ⟨h1, h2⟩ := h.Gi_half hz
  have ho : IsOpen (halfDisk ρ) := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have h3 : ContinuousAt (Gi c) z := (h.Gi_cont.mono fun w hw => mem_half hw).continuousAt (ho.mem_nhds hz)
  have h4 := fo_deriv h.cu h1
  rw [h4.deriv]
  refine HasDerivAt.of_local_left_inverse h3 h4 ?_ ?_
  · rw [← h4.deriv]; exact (ta_arg h.cu h1).1
  · filter_upwards [ho.mem_nhds hz] with w hw using (h.Gi_half hw).2

theorem hch : Hch (Gi c) ρ where
  pos := h.pos
  cont := h.Gi_cont
  inj := fun z hz w hw e => by
    have h1 := (h.Gi_spec hz).2.2.2
    rw [e, (h.Gi_spec hw).2.2.2] at h1
    exact (OnePoint.coe_injective h1).symm
  hol := fun z hz => (h.Gi_deriv hz).differentiableAt.differentiableWithinAt
  up := fun z hz => (h.Gi_half hz).1
  re := fun z hz h0 => by
    obtain ⟨h1, -, -, h2⟩ := h.Gi_spec hz
    refine h1.antisymm' (not_lt.1 fun h3 => ?_)
    have h4 := (fo_conf h.cu).maps (show Gi c z ∈ H from h3)
    rw [Fo_pt h.cu h3] at h2
    rw [OnePoint.coe_injective h2] at h4
    exact absurd h0 (ne_of_gt h4)
  ne := fun z hz => (h.Gi_spec hz).2.1

theorem Gi_lift : Lift (halfDisk ρ) (Gi c) (fun z => -ta c (Gi c z)) := by
  refine ⟨((ta_cont h.cu).comp (h.Gi_cont.mono fun w hw => mem_half hw) fun z hz => (h.Gi_half hz).1).neg, fun z hz => ?_⟩
  have h1 := ta_arg h.cu (h.Gi_half hz).1
  rw [(h.Gi_deriv hz).deriv]
  refine ⟨inv_ne_zero h1.1, ?_⟩
  conv_lhs => rw [h1.2]
  rw [mul_inv, N49_1Fin.cis_neg, norm_inv]; push_cast; rfl

end Adm

end IGBlueprint.Lib.N63_7Fin
