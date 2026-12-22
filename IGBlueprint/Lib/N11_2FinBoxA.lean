import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N1_2

/-!
# Node 11.2: the half-plane without a half-disk

`core c ρ` is the inverse of `z ↦ (z - c) + ρ ^ 2 / (z - c) + (c + ρ ^ 2 / c)`. It is a chart of the outside of the half-disk of
radius `ρ < |c|` around the real point `c`, continuous and injective up to the boundary, fixes `0` and the pole.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_2FinBox

open IGBlueprint

def jk (c ρ : ℝ) (z : ℂ) : ℂ := (z - c) + (ρ : ℂ) ^ 2 / (z - c) + (c + (ρ : ℂ) ^ 2 / c)

def out (c ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ρ ≤ ‖z - c‖}
def outo (c ρ : ℝ) : Set ℂ := {z | 0 < z.im ∧ ρ < ‖z - c‖}
def K (c ρ : ℝ) : Set Sph := insert pole (pt '' out c ρ)
def jkS (c ρ : ℝ) : SphereMap := atInfinity (jk c ρ)
def core (c ρ : ℝ) : SphereMap := Function.invFunOn (jkS c ρ) (K c ρ)

variable {c ρ : ℝ}

theorem jkS_pt (z : ℂ) : jkS c ρ (pt z) = pt (jk c ρ z) := rfl
theorem jkS_pole : jkS c ρ pole = pole := rfl

theorem jk_im (z : ℂ) : (jk c ρ z).im = z.im * (1 - ρ ^ 2 / normSq (z - c)) := by
  have h : ((c : ℂ) + (ρ : ℂ) ^ 2 / c).im = 0 := by
    rw [show (c : ℂ) + (ρ : ℂ) ^ 2 / c = ((c + ρ ^ 2 / c : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_im _
  have h2 : ((ρ : ℂ) ^ 2 / (z - c)).im = -(ρ ^ 2 * z.im / normSq (z - c)) := by
    rw [show (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; ring, div_im]
    simp only [ofReal_im, ofReal_re, zero_mul, zero_div, sub_im, sub_zero, zero_sub]
  unfold jk
  rw [add_im, h, add_im, h2, sub_im, ofReal_im]
  ring

theorem jk_zero (hc : c ≠ 0) : jk c ρ 0 = 0 := by
  have : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  unfold jk
  field_simp
  ring

theorem ne_of_out (hρ : 0 < ρ) {z : ℂ} (hz : ρ ≤ ‖z - c‖) : z - c ≠ 0 := norm_pos_iff.1 (hρ.trans_le hz)

theorem frac_le (hρ : 0 < ρ) {z : ℂ} (hz : ρ ≤ ‖z - c‖) : ρ ^ 2 / normSq (z - c) ≤ 1 := by
  have := normSq_pos.2 (ne_of_out hρ hz)
  rw [div_le_one this, normSq_eq_norm_sq]
  exact pow_le_pow_left₀ hρ.le hz 2

theorem frac_lt (hρ : 0 < ρ) {z : ℂ} (hz : ρ < ‖z - c‖) : ρ ^ 2 / normSq (z - c) < 1 := by
  have := normSq_pos.2 (ne_of_out hρ hz.le)
  rw [div_lt_one this, normSq_eq_norm_sq]
  exact pow_lt_pow_left₀ hz hρ.le two_ne_zero

theorem jk_inj (hρ : 0 < ρ) : InjOn (jk c ρ) (out c ρ) := by
  intro z hz z' hz' h
  have h1 := ne_of_out hρ hz.2
  have h2 := ne_of_out hρ hz'.2
  set w := z - c with hw
  set w' := z' - c with hw'
  have hi : 0 ≤ w.im := by simpa [hw] using hz.1
  have hi' : 0 ≤ w'.im := by simpa [hw'] using hz'.1
  suffices w = w' by
    have h3 : z = w + c := by rw [hw]; ring
    have h4 : z' = w' + c := by rw [hw']; ring
    rw [h3, h4, this]
  have h3 : w + (ρ : ℂ) ^ 2 / w = w' + (ρ : ℂ) ^ 2 / w' := by
    have : jk c ρ z = jk c ρ z' := h
    unfold jk at this
    exact add_right_cancel this
  have h4 : (w - w') * (w * w' - (ρ : ℂ) ^ 2) = 0 := by
    field_simp at h3
    linear_combination h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact sub_eq_zero.1 h5
  have h6 : w * w' = (ρ : ℂ) ^ 2 := sub_eq_zero.1 h5
  have h7 : ‖w‖ * ‖w'‖ = ρ ^ 2 := by
    rw [← norm_mul, h6, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have a1 : ‖w‖ = ρ := le_antisymm (by nlinarith [hz.2, hz'.2]) hz.2
  have h8 : w' = (starRingEnd ℂ) w := by
    refine mul_left_cancel₀ h1 ?_
    rw [h6, mul_conj, normSq_eq_norm_sq, a1]
    push_cast; ring
  have h9 : w'.im = -w.im := by rw [h8, conj_im]
  have h10 : w.im = 0 := by linarith
  refine Complex.ext ?_ (by linarith)
  rw [h8, conj_re]

theorem jk_surj (hρ : 0 < ρ) {u : ℂ} (hu : 0 ≤ u.im) : ∃ z ∈ out c ρ, jk c ρ z = u := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  -- a root of `w ^ 2 - v w + ρ ^ 2`
  set v : ℂ := u - (c + (ρ : ℂ) ^ 2 / c) with hv
  have hvi : v.im = u.im := by
    rw [hv, show (c : ℂ) + (ρ : ℂ) ^ 2 / c = ((c + ρ ^ 2 / c : ℝ) : ℂ) by push_cast; ring, sub_im, ofReal_im, sub_zero]
  have key : ∃ w : ℂ, 0 ≤ w.im ∧ ρ ≤ ‖w‖ ∧ w + (ρ : ℂ) ^ 2 / w = v := by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s * s = v ^ 2 - 4 * (ρ : ℂ) ^ 2 := by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ 2 - 4 * (ρ : ℂ) ^ 2) (n := 2) two_pos
      exact ⟨s, by rw [← sq]; exact hs⟩
    set w₁ := (v + s) / 2 with hw₁
    set w₂ := (v - s) / 2 with hw₂
    have hp : w₁ * w₂ = (ρ : ℂ) ^ 2 := by rw [hw₁, hw₂]; linear_combination (-1 / 4 : ℂ) * hs
    have hsum : w₁ + w₂ = v := by rw [hw₁, hw₂]; ring
    have hbig : ∃ w w' : ℂ, w * w' = (ρ : ℂ) ^ 2 ∧ w + w' = v ∧ ρ ≤ ‖w‖ := by
      by_cases h : ρ ≤ ‖w₁‖
      · exact ⟨w₁, w₂, hp, hsum, h⟩
      · refine ⟨w₂, w₁, by rw [mul_comm]; exact hp, by rw [add_comm]; exact hsum, ?_⟩
        by_contra h'
        have h1 : ‖w₁‖ * ‖w₂‖ = ρ ^ 2 := by
          rw [← norm_mul, hp, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        nlinarith [norm_nonneg w₁, norm_nonneg w₂, not_le.1 h, not_le.1 h']
    obtain ⟨w, w', h1, h2, h3⟩ := hbig
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hρ.trans_le h3)
    have h4 : (ρ : ℂ) ^ 2 / w = w' := by rw [← h1]; field_simp
    by_cases h5 : 0 ≤ w.im
    · exact ⟨w, h5, h3, by rw [h4, h2]⟩
    push Not at h5
    have hn : 0 < normSq w := normSq_pos.2 hw0
    have h6 : v.im = w.im * (1 - ρ ^ 2 / normSq w) := by
      rw [← h2, ← h4, add_im, show (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; ring, div_im]
      simp only [ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub]
      ring
    have h7 : ρ ^ 2 / normSq w ≤ 1 := by
      rw [div_le_one hn, normSq_eq_norm_sq]; exact pow_le_pow_left₀ hρ.le h3 2
    have h8 : ρ ^ 2 / normSq w = 1 := by
      refine le_antisymm h7 ?_
      by_contra h9
      push Not at h9
      nlinarith [mul_pos_of_neg_of_neg h5 (show -(1 - ρ ^ 2 / normSq w) < 0 by linarith)]
    have h9 : w' = (starRingEnd ℂ) w := by
      refine mul_left_cancel₀ hw0 ?_
      rw [h1, mul_conj, ← (div_eq_one_iff_eq hn.ne').1 h8]
      push_cast; ring
    have hw' : w' ≠ 0 := by rw [h9]; exact (map_ne_zero _).2 hw0
    refine ⟨w', ?_, ?_, ?_⟩
    · rw [h9, conj_im]; linarith
    · rw [h9, norm_conj]; exact h3
    · rw [← h1, mul_div_assoc, div_self hw', mul_one, add_comm]; exact h2
  obtain ⟨w, h1, h2, h3⟩ := key
  refine ⟨w + c, ⟨by simpa using h1, by simpa using h2⟩, ?_⟩
  unfold jk
  rw [add_sub_cancel_right, h3, hv]
  ring

theorem jk_mem (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ out c ρ) : 0 ≤ (jk c ρ z).im := by
  rw [jk_im]; exact mul_nonneg hz.1 (by linarith [frac_le hρ hz.2])

theorem jk_pos_iff (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ out c ρ) : 0 < (jk c ρ z).im ↔ z ∈ outo c ρ := by
  constructor
  · intro h
    rw [jk_im] at h
    refine ⟨hz.1.lt_of_ne fun e => ?_, hz.2.lt_of_ne fun e => ?_⟩
    · rw [← e, zero_mul] at h; exact lt_irrefl _ h
    · rw [normSq_eq_norm_sq, ← e, div_self (pow_ne_zero 2 hρ.ne'), sub_self, mul_zero] at h
      exact lt_irrefl _ h
  · intro h
    rw [jk_im]; exact mul_pos h.1 (by linarith [frac_lt hρ h.2])

theorem tendsto_jk : Tendsto (jk c ρ) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact]
  have h1 : Tendsto (fun z : ℂ => z - c) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.subRight (c : ℂ)).isClosedEmbedding.tendsto_cocompact
  have h0 : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have h2 : Tendsto (fun z : ℂ => (ρ : ℂ) ^ 2 / (z - c) + (c + (ρ : ℂ) ^ 2 / c)) (cocompact ℂ)
      (𝓝 ((ρ : ℂ) ^ 2 * 0 + (c + (ρ : ℂ) ^ 2 / c))) :=
    ((h0.comp h1).const_mul _).add tendsto_const_nhds
  have h3 := ((tendsto_norm_cocompact_atTop.comp h1)).atTop_add h2.norm.neg
  refine tendsto_atTop_mono (fun z => ?_) h3
  show ‖z - c‖ + -‖(ρ : ℂ) ^ 2 / (z - c) + (c + (ρ : ℂ) ^ 2 / c)‖ ≤ ‖jk c ρ z‖
  have := norm_sub_norm_le (z - c) (-((ρ : ℂ) ^ 2 / (z - c) + (c + (ρ : ℂ) ^ 2 / c)))
  rw [norm_neg, sub_neg_eq_add] at this
  unfold jk
  rw [add_assoc]
  linarith

theorem isClosed_out : IsClosed (out c ρ) :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - c‖))

theorem isCompact_K : IsCompact (K c ρ) := (N5_2Fin.isClosed_insert_pole isClosed_out).isCompact

theorem jkS_cont (hρ : 0 < ρ) : ContinuousOn (jkS c ρ) (K c ρ) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases hx with rfl | ⟨z, hz, rfl⟩
  · refine (OnePoint.continuousAt_infty' (f := jkS c ρ)).2 ?_
    rw [coclosedCompact_eq_cocompact]
    have h := (OnePoint.tendsto_coe_infty (X := ℂ))
    rw [coclosedCompact_eq_cocompact] at h
    exact h.comp tendsto_jk
  · refine (OnePoint.continuousAt_coe (f := jkS c ρ)).2 ?_
    have h0 := ne_of_out hρ hz.2
    have h1 : ContinuousAt (jk c ρ) z := by
      unfold jk
      have : ContinuousAt (fun z : ℂ => (ρ : ℂ) ^ 2 / (z - c)) z :=
        continuousAt_const.div (by fun_prop) h0
      exact ((by fun_prop : ContinuousAt (fun z : ℂ => z - c) z).add this).add continuousAt_const
    exact OnePoint.continuous_coe.continuousAt.comp h1

theorem jkS_inj (hρ : 0 < ρ) : InjOn (jkS c ρ) (K c ρ) := by
  rintro _ (rfl | ⟨z, hz, rfl⟩) _ (rfl | ⟨z', hz', rfl⟩) h
  · rfl
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact congrArg pt (jk_inj hρ hz hz' (OnePoint.coe_injective h))

theorem jkS_image (hρ : 0 < ρ) : jkS c ρ '' K c ρ = closure half := by
  ext q; constructor
  · rintro ⟨_, rfl | ⟨z, hz, rfl⟩, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact N14_1.mem_closure_half_of_im (jk_mem hρ hz)
  · intro hq
    rcases N5_2Fin.closure_half_cases hq with rfl | ⟨u, hu, rfl⟩
    · exact ⟨pole, Or.inl rfl, rfl⟩
    · obtain ⟨z, hz, h⟩ := jk_surj (c := c) hρ hu
      exact ⟨pt z, Or.inr ⟨z, hz, rfl⟩, by rw [jkS_pt, h]⟩

theorem core_jk (hρ : 0 < ρ) {z : Sph} (hz : z ∈ K c ρ) : core c ρ (jkS c ρ z) = z :=
  (jkS_inj hρ).leftInvOn_invFunOn hz

theorem core_mem (hρ : 0 < ρ) {q : Sph} (hq : q ∈ closure half) : core c ρ q ∈ K c ρ ∧ jkS c ρ (core c ρ q) = q := by
  rw [← jkS_image (c := c) hρ] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  rw [core_jk hρ hz]
  exact ⟨hz, rfl⟩

theorem core_cont (hρ : 0 < ρ) : ContinuousOn (core c ρ) (closure half) := by
  rw [← jkS_image (c := c) hρ, continuousOn_iff_isClosed]
  intro t ht
  refine ⟨jkS c ρ '' (t ∩ K c ρ), ?_, ?_⟩
  · exact ((isCompact_K.inter_left ht).image_of_continuousOn ((jkS_cont hρ).mono inter_subset_right)).isClosed
  · ext z
    constructor
    · rintro ⟨h1, u, hu, rfl⟩
      rw [mem_preimage, core_jk hρ hu] at h1
      exact ⟨⟨u, ⟨h1, hu⟩, rfl⟩, u, hu, rfl⟩
    · rintro ⟨⟨u, ⟨h1, hu⟩, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, core_jk hρ hu]; exact h1, h2⟩

theorem core_inj (hρ : 0 < ρ) : InjOn (core c ρ) (closure half) := fun a ha b hb h => by
  rw [← (core_mem (c := c) hρ ha).2, h, (core_mem hρ hb).2]

theorem core_pole (hρ : 0 < ρ) : core c ρ pole = pole := core_jk (z := pole) hρ (Or.inl rfl)

theorem core_zero (hρ : 0 < ρ) (hc : ρ < |c|) : core c ρ (pt 0) = pt 0 := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [abs_zero] at hc; linarith
  have h : jkS c ρ (pt 0) = pt 0 := by rw [jkS_pt, jk_zero hc0]
  conv_lhs => rw [← h]
  refine core_jk hρ (Or.inr ⟨0, ⟨le_rfl, ?_⟩, rfl⟩)
  rw [zero_sub, norm_neg, norm_real]
  exact hc.le

theorem core_half (hρ : 0 < ρ) : BijOn (core c ρ) half (pt '' outo c ρ) := by
  refine ⟨?_, (core_inj hρ).mono subset_closure, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := core_mem (c := c) hρ (subset_closure hq)
    rcases h1 with h1 | ⟨z, hz, h1⟩
    · rw [h1, jkS_pole] at h2
      exact absurd (h2 ▸ hq) N17_2Comp.pole_not_mem_half
    · rw [← h1, jkS_pt] at h2
      rw [← h1]
      refine ⟨z, (jk_pos_iff hρ hz).1 ?_, rfl⟩
      rw [← h2] at hq
      exact N17_2Chart.mem_half.1 hq
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ out c ρ := ⟨hz.1.le, hz.2.le⟩
    exact ⟨jkS c ρ (pt z), N17_2Chart.mem_half.2 ((jk_pos_iff hρ hz').2 hz), core_jk hρ (Or.inr ⟨z, hz', rfl⟩)⟩

theorem isOpen_outo : IsOpen (outo c ρ) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - c‖))

theorem isRegion_outo (hρ : 0 < ρ) : IsRegion (pt '' outo c ρ) := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_outo, ?_⟩
  rw [← (core_half (c := c) hρ).image_eq]
  exact N1_2.isRegion_half.2.image _ ((core_cont hρ).mono subset_closure)

/-- **The chart of the outside of a half-disk.** -/
theorem core_chart (hρ : 0 < ρ) (hc : ρ < |c|) : StripChart (core c ρ) (pt '' outo c ρ) (pt 0) pole := by
  refine ⟨⟨⟨⟨N1_2.isRegion_half, isRegion_outo hρ, core_half hρ, (core_cont hρ).mono subset_closure, ?_⟩,
    core_cont hρ⟩, core_zero hρ hc, core_pole hρ⟩, core_inj hρ⟩
  intro z hz _
  have hv : ∀ u : ℂ, pt u ∈ half → pt (localCoord (core c ρ) u) = core c ρ (pt u) ∧
      localCoord (core c ρ) u ∈ outo c ρ := fun u hu => by
    obtain ⟨v, hv, e⟩ := (core_half (c := c) hρ).mapsTo hu
    have h1 : localCoord (core c ρ) u = v := by
      show value (core c ρ (pt u)) = v
      rw [← e]; rfl
    exact ⟨by rw [h1, e], by rw [h1]; exact hv⟩
  have ho : ∀ᶠ y in 𝓝 z, pt y ∈ half :=
    (OnePoint.continuous_coe.isOpen_preimage _ N1_2.isRegion_half.1).mem_nhds hz
  have hback : ∀ u : ℂ, pt u ∈ half → jk c ρ (localCoord (core c ρ) u) = u := fun u hu => by
    have h := (core_mem (c := c) hρ (subset_closure hu)).2
    rw [← (hv u hu).1, jkS_pt] at h
    exact OnePoint.coe_injective h
  set w := localCoord (core c ρ) z with hw
  have hwo := (hv z hz).2
  have h0 := ne_of_out hρ hwo.2.le
  have hd : HasDerivAt (jk c ρ) (1 + -((ρ : ℂ) ^ 2 * 1) / (w - c) ^ 2) w := by
    have h1 : HasDerivAt (fun z : ℂ => z - c) 1 w := (hasDerivAt_id w).sub_const _
    have h2 : HasDerivAt (fun z : ℂ => (ρ : ℂ) ^ 2 / (z - c)) (-((ρ : ℂ) ^ 2 * 1) / (w - c) ^ 2) w := by
      have h3 := (hasDerivAt_const w ((ρ : ℂ) ^ 2)).div h1 h0
      rw [zero_mul, zero_sub] at h3
      exact h3
    exact (h1.add h2).add_const _
  have hne : (1 + -((ρ : ℂ) ^ 2 * 1) / (w - c) ^ 2) ≠ 0 := by
    intro h
    have h1 : (w - c) ^ 2 = (ρ : ℂ) ^ 2 := by
      rw [mul_one, neg_div, ← sub_eq_add_neg, sub_eq_zero, eq_div_iff (pow_ne_zero 2 h0), one_mul] at h
      exact h
    have h2 := congrArg norm h1
    rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h2
    have := hwo.2
    nlinarith [norm_nonneg (w - c)]
  have hcont : ContinuousAt (localCoord (core c ρ)) z := by
    have h1 : ContinuousAt (fun u : ℂ => core c ρ (pt u)) z :=
      ((core_cont (c := c) hρ).continuousAt (mem_of_superset (N1_2.isRegion_half.1.mem_nhds hz) subset_closure)).comp
        OnePoint.continuous_coe.continuousAt
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousAt_iff.2 (h1.congr ?_)
    filter_upwards [ho] with u hu using (hv u hu).1.symm
  exact (HasDerivAt.of_local_left_inverse hcont hd hne (by filter_upwards [ho] with u hu using hback u hu)).differentiableAt

end IGBlueprint.Lib.N11_2FinBox
