import IGBlueprint.Lib.N79_1FedPtdStp
import IGBlueprint.Lib.N79_1FedRwcRfl
import IGBlueprint.Lib.N23_1CoverDomain
import IGBlueprint.Lib.N79_1FedLorMap

/-!
# `DoorChart` of node 79.1: the image of the open door

`Q ζ` is the point `Θ ζ` of the door, read in the exterior disk of the stub. In the open door `Q` is univalent and avoids the tips up to the time `s` (`off_tips`).
So the whole image is in the domain after the time `s` (`in_dom`). Near the flat side `Q` leaves each compact part of this domain (`escape`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPdc

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedRwc (points_half half_eq half_convex half_nonempty)

variable {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve} {τ s : ℝ≥0} {Pt : ℝ≥0 → ℂ} {d : Door} {k : ℤ} {o ρ c ε : ℝ}

/-- The open half disc of the door. -/
abbrev op (d : Door) : Set ℂ := points (halfDisc d.c (2 * (d.ε : ℝ)))

/-- The point of the strip. -/
def wp (d : Door) (ζ : ℂ) : ℂ := -Complex.I * d.Θ ζ

/-- The point of the exterior disk. -/
def Q (I : AnnularCut) (d : Door) (ζ : ℂ) : ℂ := stubMap I (wp d ζ)

theorem wp_re (d : Door) (ζ : ℂ) : (wp d ζ).re = (d.Θ ζ).im := by simp [wp]
theorem wp_im (d : Door) (ζ : ℂ) : (wp d ζ).im = -(d.Θ ζ).re := by simp [wp]

theorem op_low {ζ : ℂ} (h : ζ ∈ op d) : ζ ∈ d.low ∧ 0 < ζ.im := by
  rw [op, points_half] at h
  exact ⟨⟨h.1.le, by simpa using h.2⟩, h.1⟩

/-- What is used of the door: it is small. -/
structure Sml (I : AnnularCut) (x : ℝ) (r : Radial) (s : ℝ≥0) (k : ℤ) (o ρ : ℝ) (d : Door) : Prop where
  on : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ
  mod : ρ < I.modulus
  turn : 2 * ρ < 2 * π

theorem sml (h1 : 2 * ε < min π I.modulus) (h2 : |o + c| + ρ < ε) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) : Sml I x r s k o ρ d := by
  have a1 := h1.trans_le (min_le_left _ _)
  have a2 := h1.trans_le (min_le_right _ _)
  have a3 := abs_nonneg (o + c)
  have a4 : 0 ≤ ρ := by
    have h := (hd.wall (-d.c) (by have : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
                                  simpa using this)).1
    exact dist_nonneg.trans (mem_closedBall.1 h)
  exact ⟨hd, by linarith, by linarith [Real.pi_pos]⟩

variable (S : Sml I x r s k o ρ d)
include S

theorem wp_strip {ζ : ℂ} (h : ζ ∈ op d) : wp d ζ ∈ I.openStrip := by
  obtain ⟨h1, h2⟩ := op_low h
  obtain ⟨-, h3, h4⟩ := S.on.room ζ h1 h2
  show (wp d ζ).re ∈ Ioo 0 I.modulus
  rw [wp_re]
  refine ⟨h3, ?_⟩
  have h5 := (Complex.abs_im_le_norm (d.Θ ζ - o)).trans_lt h4
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h5
  exact (le_abs_self _).trans_lt (h5.trans S.mod)

theorem wp_cont : ContinuousOn (wp d) (op d) :=
  (continuousOn_const.mul S.on.cont).mono fun _ h => (op_low h).1

theorem wp_diff : DifferentiableOn ℂ (wp d) (op d) := S.on.diff.const_mul _

theorem Q_diff (hI : I.marked) (ht : TipRead I) : DifferentiableOn ℂ (Q I d) (op d) :=
  (ref_read I hI ht).1.comp (wp_diff S) fun _ h => wp_strip S h

theorem Q_inj (hI : I.marked) (ht : TipRead I) : InjOn (Q I d) (op d) := by
  intro ζ h ζ' h' e
  obtain ⟨j, hj⟩ := (ref_read I hI ht).2.2.2.1 _ (wp_strip S h) _ (wp_strip S h') e
  have a := (S.on.room ζ (op_low h).1 (op_low h).2).2.2
  have a' := (S.on.room ζ' (op_low h').1 (op_low h').2).2.2
  have b : |(d.Θ ζ - d.Θ ζ').re| < 2 * ρ := by
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    calc ‖d.Θ ζ - d.Θ ζ'‖ = ‖(d.Θ ζ - o) - (d.Θ ζ' - o)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ < 2 * ρ := by linarith
  have c1 : (d.Θ ζ - d.Θ ζ').re = j * (2 * π) := by
    have := congrArg Complex.im hj
    rw [Complex.add_im, wp_im, wp_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at this
    rw [Complex.sub_re]; linarith
  have hj0 : j = 0 := by
    by_contra hne
    have e1 : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [c1, abs_mul, abs_of_pos Real.two_pi_pos] at b
    nlinarith [S.turn, Real.pi_pos]
  rw [hj0] at hj
  have e2 : wp d ζ' = wp d ζ := by rw [hj]; simp
  exact S.on.inj (op_low h).1 (op_low h').1 (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e2).symm

/-- **The open door avoids the tips.** -/
theorem off_tips (hI : I.marked) (ht : TipRead I) (hP : Rp I x r A τ Pt) (hs : s ≤ τ) (hF : Free I x r s d) {ζ : ℂ} (h : ζ ∈ op d) : Q I d ζ ∈ D \ radialTip r.W '' Icc 0 s := by
  have hw := wp_strip S h
  have h1 := (ref_read I hI ht).2.1 _ hw
  refine ⟨mem_ball_zero_iff.2 h1, ?_⟩
  rintro ⟨u, hu, e⟩
  have e' : radialTip r.W u = stubMap I (wp d ζ) := e
  obtain ⟨h2, h3, -⟩ := hP.ins u (hu.2.trans hs) (hP.bd u (hu.2.trans hs) (by rw [e']; exact h1))
  obtain ⟨j, hj⟩ := (ref_read I hI ht).2.2.2.1 _ hw _ h2 (by rw [h3, e'])
  refine hF ζ (op_low h).1 (op_low h).2 j ⟨A, τ, Pt, hP, u, hu.2, hu.2.trans hs, ?_⟩
  rw [hj]; rfl

/-- **The whole open door is in the domain after the time `s`.** -/
theorem in_dom (hI : I.marked) (ht : TipRead I) (hA : N23_1Fin.AllGen r.W)
    (hP : Rp I x r A τ Pt) (hs : s ≤ τ) (hF : Free I x r s d) {ζ₀ : ℂ} (h0 : ζ₀ ∈ op d) (hq : Q I d ζ₀ ∈ radialDomain r.W s) {ζ : ℂ} (h : ζ ∈ op d) :
    Q I d ζ ∈ radialDomain r.W s := by
  have hU := (hA.gen0 s).2.2.2.2.2
  rw [hU] at hq ⊢
  have h1 : IsPreconnected (Q I d '' op d) := (half_convex _ _).isPreconnected.image _ (Q_diff S hI ht).continuousOn
  have h2 := h1.subset_connectedComponentIn (mem_image_of_mem _ h0) (by rintro _ ⟨z, hz, rfl⟩; exact off_tips S hI ht hP hs hF hz)
  rw [connectedComponentIn_eq hq]
  exact h2 (mem_image_of_mem _ h)

/-- **Near the flat side the image leaves each compact part of the domain.** -/
theorem escape (hI : I.marked) (ht : TipRead I) (hA : N23_1Fin.AllGen r.W) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ radialDomain r.W s) {t : ℝ}
    (hr : |t + d.c| < 2 * (d.ε : ℝ)) : ∀ᶠ ζ in 𝓝[op d] (t : ℂ), Q I d ζ ∉ C := by
  have hU := (hA.gen0 s).2.2.2.2.2
  have hsub : radialDomain r.W s ⊆ D \ radialTip r.W '' Icc 0 s := by rw [hU]; exact connectedComponentIn_subset _ _
  have hw : Tendsto (wp d) (𝓝[op d] (t : ℂ)) (𝓝[I.openStrip] (wp d t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ζ h => wp_strip S h⟩
    have h1 : (t : ℂ) ∈ d.low := ⟨by simp, by
      have : ((t : ℂ) + ((d.c : ℝ) : ℂ)) = ((t + d.c : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real]; exact hr⟩
    exact ((continuousOn_const.mul S.on.cont) _ h1).mono fun _ h => (op_low h).1
  obtain ⟨h1, A', τ', Pt', hP', u, hu, huτ, e⟩ := S.on.wall t hr
  have e1 : wp d t + (k * (2 * π) : ℝ) * Complex.I = Pt' u := OnePoint.coe_injective e
  have e2 : (wp d t).re = (Pt' u).re := by
    rw [← e1, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  obtain ⟨r1, r2, -, -, -, -, r7, -, -⟩ := ref_read I hI ht
  rcases (hP'.re u huτ).1.eq_or_lt with h0 | h0
  · -- a contact with the edge
    have e3 : wp d t = ((wp d t).im : ℂ) * Complex.I := Complex.ext (by simp [e2, ← h0]) (by simp)
    rw [e3] at hw
    have h2 := (r7 _).comp hw
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ => notMem_empty _
    obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hsub (hCU hy)).1
    filter_upwards [h2.eventually (lt_mem_nhds hy1)] with ζ h3 h4
    exact absurd (hmax h4) (not_le.2 h3)
  · -- a contact with an earlier turn
    obtain ⟨h2, h3, -⟩ := hP'.ins u huτ h0
    have h4 : wp d t ∈ I.openStrip := by
      show (wp d t).re ∈ Ioo 0 I.modulus
      rw [e2]; exact h2
    have h5 : stubMap I (wp d t) = radialTip r.W u := by
      rw [← h3, ← e1, ← N79_1FedLor.stub_deck hI ht k h4]
      congr 1
      unfold deck fullTurn; push_cast; ring
    have h6 : Tendsto (Q I d) (𝓝[op d] (t : ℂ)) (𝓝 (stubMap I (wp d t))) := (r1.continuousOn _ h4).tendsto.comp hw
    refine h6.eventually (hC.isClosed.isOpen_compl.mem_nhds fun h7 => ?_)
    rw [h5] at h7
    exact (hsub (hCU h7)).2 ⟨u, ⟨zero_le, hu⟩, rfl⟩

end IGBlueprint.Lib.N79_1FedPdc
