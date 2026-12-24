import IGBlueprint.Lib.N11_4CupEx
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6

/-!
# Node 11.4: the box of the example, its shielding and its change of the reading

The box sits just below `i`. Its crossings and its exterior tube stay away from the gates of the
two comparisons, which gives the shielding, and away from `±1`, which gives the clearance of the
two new marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real

namespace IGBlueprint.Lib.N11_4

/-! ## The data -/

def boxF (η : ℝ) (z : ℂ) : ℂ := I * (1 + η * (z - 4))

def cupData (η : ℝ) (K : Set Curve) : BoxData where
  box := ⟨fun z => pt (boxF η z)⟩
  endAt := .bottom
  outer := ⟨1, fun _ => pt '' {w : ℂ | ‖w‖ < 1 - 18 / 5 * η}⟩
  small := ⟨1, fun _ => pt '' {w : ℂ | ‖w - I‖ < 7 / 2 * η}⟩
  K := K
  fixed := fixedStage

theorem boxF_eq (η : ℝ) (z : ℂ) :
    boxF η z = (-(η * z.im) : ℝ) + (1 + η * (z.re - 4) : ℝ) * I := by
  unfold boxF
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  linear_combination (η : ℂ) * (z.im : ℂ) * Complex.I_sq

theorem boxF_normSq (η : ℝ) (z : ℂ) :
    ‖boxF η z‖ ^ 2 = (η * z.im) ^ 2 + (1 + η * (z.re - 4)) ^ 2 := by
  rw [boxF_eq, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

theorem boxF_im (η : ℝ) (z : ℂ) : (boxF η z).im = 1 + η * (z.re - 4) := by
  rw [boxF_eq]
  simp

/-! ## Curves -/

theorem trace_rev' (c : Curve) : c.rev.trace = c.trace := N14_1.trace_rev_eq c

theorem rev_rev' (c : Curve) : c.rev.rev = c := N14_1.rev_rev_curve c

theorem finish_rev_curve (c : Curve) : c.rev.finish = c.start := by
  have h := N31_6.start_rev c.rev
  rwa [rev_rev', eq_comm] at h

theorem trace_after_through (b : Curve) (A : Set Sph) :
    b.trace = (b.through A).trace ∪ (b.after (b.through A)).trace := by
  have h0 := N2_9.firstTime_nonneg b A
  have h1 := N2_9.firstTime_le_one b A
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval, b.part 0 t = b.through A ∧ b.part t 1 = c :=
    ⟨_, _, ⟨h0, h1⟩, rfl, rfl⟩
  have h2 : ∃ t ∈ unitInterval, b.part 0 t = b.through A ∧
      b.part t 1 = b.after (b.through A) := Classical.epsilon_spec hex
  obtain ⟨t, ht, e1, e2⟩ := h2
  rw [← e2, ← e1, N15_1.trace_part b le_rfl ht.1 ht.2, N15_1.trace_part b ht.1 ht.2 le_rfl,
    ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  conv_lhs => rw [← StrongMarkov.part_zero_one' b]
  rw [N15_1.trace_part b le_rfl zero_le_one le_rfl]

theorem trace_map_on (c : Curve) {f : Sph → Sph} {S : Set Sph} (hf : ContinuousOn f S)
    (hc : c.trace ⊆ S) : (c.map f).trace = f '' c.trace := by
  have h : ContinuousOn (f ∘ c.run) unitInterval :=
    hf.comp (N17_2Window.continuous_run c).continuousOn fun t ht => hc ⟨t, ht, rfl⟩
  rw [Curve.map, N30_2Trace.trace_ofFun h, image_comp]
  rfl

theorem follows_one {T : Tube} (hn : T.n = 1) {c : Curve} (h : T.follows c) :
    c.trace ⊆ T.patch 0 := by
  obtain ⟨a, ⟨ha0, ha1, -⟩, h⟩ := h
  have h1 := h 0 (by omega)
  rw [hn] at ha1
  rw [zero_add, ha0, ha1, StrongMarkov.part_zero_one'] at h1
  exact h1

/-! ## The arcs of the box -/

variable {η : ℝ} {K : Set Curve}

theorem crossing_small (he : Eta η) {c : Curve} (hK : (cupData η K).box.across c) :
    c.trace ⊆ pt '' {w : ℂ | ‖w‖ < 1 - 5 / 4 * η ∧ ‖w - I‖ < 9 / 2 * η} := by
  intro p hp
  obtain ⟨z, ⟨⟨_, him⟩, hre⟩, rfl⟩ := hK.2.2.2.1 hp
  have h1 := he.pos
  have h2 := he.le
  refine ⟨boxF η z, ⟨?_, ?_⟩, rfl⟩
  · have h3 : ‖boxF η z‖ ^ 2 < (1 - 5 / 4 * η) ^ 2 := by
      rw [boxF_normSq]
      have h4 : (η * z.im) ^ 2 ≤ η ^ 2 := by
        rw [mul_pow]
        refine mul_le_of_le_one_right (sq_nonneg _) ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) him.le
      have h5 : (1 + η * (z.re - 4)) ^ 2 ≤ (1 - 2 * η) ^ 2 := by
        refine pow_le_pow_left₀ ?_ ?_ 2
        · nlinarith [hre.1]
        · nlinarith [hre.2]
      nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h3
  · have e : boxF η z - I = I * (η * (z - 4)) := by
      unfold boxF
      ring
    rw [e, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1.le, mul_comm (9 / 2 : ℝ)]
    refine mul_lt_mul_of_pos_left ?_ h1
    have h3 : ‖z - 4‖ ^ 2 < (9 / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h4 : (z - 4).re = z.re - 4 := by simp
      have h5 : (z - 4).im = z.im := by simp
      rw [h4, h5]
      have h6 := abs_lt.1 him
      nlinarith [hre.1, hre.2, h6.1, h6.2]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h3

theorem front_small (he : Eta η) (hK : ∀ c ∈ K, (cupData η K).box.across c) {y : Curve}
    (hy : (cupData η K).front y) : y.trace ⊆ pt '' {w : ℂ | ‖w‖ < 1 - 5 / 4 * η} := by
  obtain ⟨h1, -, h3, h4, -⟩ := hy
  set F := cupData η K with hF
  have hcr : F.box.crossing y = (y.rev.through F.box.v).rev := by
    rw [EndBox.crossing, ← h1]
  have hto : (F.box.toV y).rev = y.rev.after (y.rev.through F.box.v) := by
    rw [EndBox.toV, rev_rev', hcr, rev_rev', ← h1]
  rw [← trace_rev' y, trace_after_through y.rev F.box.v]
  refine union_subset ?_ ?_
  · have h5 := crossing_small he (hK _ h3)
    rw [hcr, trace_rev'] at h5
    exact h5.trans (image_mono fun w hw => hw.1)
  · have h5 := follows_one (T := F.outer) rfl h4
    rw [hto] at h5
    refine h5.trans (image_mono fun w (hw : ‖w‖ < 1 - 18 / 5 * η) => ?_)
    show ‖w‖ < 1 - 5 / 4 * η
    linarith [he.pos]

theorem rear_small (he : Eta η) (hK : ∀ c ∈ K, (cupData η K).box.across c) {y : Curve}
    (hy : (cupData η K).rear y) : y.trace ⊆ pt '' {w : ℂ | ‖w - I‖ < 9 / 2 * η} := by
  obtain ⟨-, -, h3, h4⟩ := hy
  set F := cupData η K with hF
  rw [← trace_rev' y, trace_after_through y.rev F.box.w]
  refine union_subset ?_ ?_
  · exact (crossing_small he (hK _ h3)).trans (image_mono fun w hw => hw.2)
  · refine (follows_one (T := F.small) rfl h4).trans
      (image_mono fun w (hw : ‖w - I‖ < 7 / 2 * η) => ?_)
    show ‖w - I‖ < 9 / 2 * η
    linarith [he.pos]

/-! ## Shielding -/

theorem exp_quarter (he : Eta η) : 1 - 5 / 4 * η ≤ (1 - η) * Real.exp (-(η / 4)) := by
  have h1 := he.pos
  have h2 := he.le
  have h3 := Real.add_one_le_exp (-(η / 4))
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 1 - η)
  nlinarith

/-- A point of a gate is not too close to the centre. -/
theorem arc_lower {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) {z : ℂ} (hz : z ∈ withRails) :
    ρ * Real.exp (-(4 * c)) < ‖arcC ρ c z‖ := by
  rw [arcC_norm hρ]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hρ
  have := (abs_lt.1 hz.1).1
  nlinarith

theorem shield_true (he : Eta η) {r : Side → ℝ} {c : Curve} (hc : c.trace ⊆ closure half)
    (h : c.trace ⊆ pt '' {w : ℂ | ‖w‖ < 1 - 5 / 4 * η}) :
    c.trace ⊆ closure (partTrue η r).common ∧ Disjoint c.trace (partTrue η r).excluded := by
  have hs := he.small
  have h1 := he.pos
  have h2 := he.le
  have h54 : 1 - 5 / 4 * η ≤ 1 - η := by linarith
  refine ⟨fun p hp => ?_, disjoint_left.2 fun p hp hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := h hp
    have hw0 : 0 ≤ w.im := mem_closure_pt.1 (hc hp)
    have hmem : w ∈ closure (HDr (1 - η)) := by
      have h3 : Tendsto (fun t : ℝ => w + t * I) (𝓝[>] 0) (𝓝 w) := by
        have h4 := (show Continuous fun t : ℝ => w + t * I by fun_prop).tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h3 ?_
      have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w + t * I‖ < 1 - η :=
        h3.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (lt_of_lt_of_le hw h54))
      filter_upwards [h5, self_mem_nhdsWithin] with t ht ht0
      have ht' : (0:ℝ) < t := ht0
      refine ⟨ht, ?_⟩
      simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      linarith
    rw [show (partTrue η r).common = pt '' (id '' HDr (1 - η)) from common_eq hs.pos, image_id]
    exact image_closure_subset_closure_image pt_cont ⟨w, hmem, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := h hp
    obtain ⟨_, z, hz, e⟩ := mem_iUnion.1 hx
    have e' : arcC (1 - η) (η / 16) z = w := pt_inj e
    have h3 := arc_lower hs.pos hs.cpos hz
    rw [e'] at h3
    have e2 : 4 * (η / 16) = η / 4 := by ring
    rw [e2] at h3
    exact absurd (hw.trans_le (exp_quarter he)) (not_lt.2 h3.le)

theorem shield_cut (he : Eta η) {r : Side → ℝ} {c : Curve} (hc : c.trace ⊆ closure half)
    (h : cup '' c.trace ⊆ pt '' {w : ℂ | ‖w‖ < 1 - 5 / 4 * η}) :
    c.trace ⊆ closure (partCut η r).common ∧ Disjoint c.trace (partCut η r).excluded := by
  have hs := he.small
  have h1 := he.pos
  have h2 := he.le
  have h54 : 1 - 5 / 4 * η < 1 := by linarith
  have hback : ∀ p ∈ c.trace, ∃ a : ℂ, ‖a‖ < 1 - 5 / 4 * η ∧ 0 ≤ a.im ∧ p = pt (hF a) := by
    intro p hp
    obtain ⟨a, ha, e⟩ := h ⟨p, hp, rfl⟩
    rcases closure_half_cases (hc hp) with rfl | ⟨w, hw, rfl⟩
    · rw [cup_pole] at e
      have e' := pt_inj e
      rw [e'] at ha
      change ‖I‖ < _ at ha
      rw [Complex.norm_I] at ha
      exact absurd ha (not_lt.2 h54.le)
    · rw [cup_pt] at e
      have e' := pt_inj e
      refine ⟨a, ha, ?_, ?_⟩
      · rw [e']
        exact cupF_im_nonneg hw
      · rw [e', hF_cupF hw]
  refine ⟨fun p hp => ?_, disjoint_left.2 fun p hp hx => ?_⟩
  · obtain ⟨a, ha, ha0, rfl⟩ := hback p hp
    have hmem : a ∈ closure (HDr (1 - η)) := by
      have h3 : Tendsto (fun t : ℝ => a + t * I) (𝓝[>] 0) (𝓝 a) := by
        have h4 := (show Continuous fun t : ℝ => a + t * I by fun_prop).tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h3 ?_
      have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a + t * I‖ < 1 - η :=
        h3.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (lt_of_lt_of_le ha (by linarith)))
      filter_upwards [h5, self_mem_nhdsWithin] with t ht ht0
      have ht' : (0:ℝ) < t := ht0
      refine ⟨ht, ?_⟩
      simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      linarith
    have ha1 : a ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (ha.trans h54)
    have hcont : ContinuousWithinAt (fun w => pt (hF w)) (HDr (1 - η)) a :=
      pt_cont.continuousAt.comp_continuousWithinAt
        ((hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ha1)).continuousWithinAt)
    rw [show (partCut η r).common = pt '' (hF '' HDr (1 - η)) from common_eq hs.pos, image_image]
    exact hcont.mem_closure_image hmem
  · obtain ⟨a, ha, -, rfl⟩ := hback p hp
    obtain ⟨_, z, hz, e⟩ := mem_iUnion.1 hx
    have e' : hF (arcC (1 - η) (η / 16) z) = hF a := pt_inj e
    have h4 := hF_inj (mem_ball_zero_iff.2 (hs.arc_lt hz.1)) (mem_ball_zero_iff.2 (ha.trans h54)) e'
    have h3 := arc_lower hs.pos hs.cpos hz
    rw [h4] at h3
    have e2 : 4 * (η / 16) = η / 4 := by ring
    rw [e2] at h3
    exact absurd (ha.trans_le (exp_quarter he)) (not_lt.2 h3.le)

theorem shields_A (he : Eta η) {r : Side → ℝ} (hK : ∀ c ∈ K, (cupData η K).box.across c) :
    (exA η r).shieldsAll (cupData η K).front := by
  intro t p c _ _ hc h
  change (cupData η K).front (c.map p.d.f) at h
  have h1 := front_small he hK h
  cases t
  · change c.trace ⊆ closure (partTrue η r).common ∧ Disjoint c.trace (partTrue η r).excluded
    change (c.map id).trace ⊆ _ at h1
    rw [trace_map_on c continuousOn_id hc, image_id] at h1
    exact shield_true he hc h1
  · change c.trace ⊆ closure (partCut η r).common ∧ Disjoint c.trace (partCut η r).excluded
    change (c.map cup).trace ⊆ _ at h1
    rw [trace_map_on c cup_cont hc] at h1
    exact shield_cut he hc h1

/-- A point near `i` in the half-disc has a large chart coordinate. -/
theorem large_hF {a : ℂ} (ha : 1 + a ^ 2 ≠ 0) (h : ‖a - I‖ < 9 / 40) : 3 < ‖hF a‖ := by
  have h1 : 31 / 40 < ‖a‖ := by
    have h2 := norm_sub_norm_le I a
    rw [Complex.norm_I, norm_sub_rev] at h2
    linarith
  have h3 : ‖a + I‖ ≤ 89 / 40 := by
    have e : a + I = (a - I) + 2 * I := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_two, Complex.norm_I]
    linarith
  have h4 : ‖1 + a ^ 2‖ = ‖a - I‖ * ‖a + I‖ := by
    rw [← norm_mul]
    congr 1
    linear_combination Complex.I_sq
  have h5 : 0 < ‖1 + a ^ 2‖ := norm_pos_iff.2 ha
  rw [hF, norm_div, norm_mul, Complex.norm_two, lt_div_iff₀ h5, h4]
  have h6 : ‖a - I‖ * ‖a + I‖ ≤ 9 / 40 * (89 / 40) :=
    mul_le_mul h.le h3 (norm_nonneg _) (by norm_num)
  nlinarith

theorem shield_back (he : Eta η) {d : ChordData} {c : Curve} (hc : c.trace ⊆ closure half)
    (h : (cup ∘ exchange) '' c.trace ⊆ pt '' {w : ℂ | ‖w - I‖ < 9 / 2 * η}) :
    c.trace ⊆ closure (partK d id (1 / 2) (1 / 16)).common ∧
      Disjoint c.trace (partK d id (1 / 2) (1 / 16)).excluded := by
  have h1 := he.pos
  have h2 := he.le
  have hs := small_half
  have hsm : ∀ p ∈ c.trace, ∃ x : ℂ, ‖x‖ < 1 / 3 ∧ p = pt x := by
    intro p hp
    obtain ⟨a, ha, e⟩ := h ⟨p, hp, rfl⟩
    change ‖a - I‖ < 9 / 2 * η at ha
    replace e : cup (exchange p) = pt a := e.symm
    have ha' : ‖a - I‖ < 9 / 40 := by linarith
    have hfar : ∀ w : ℂ, 0 ≤ w.im → cup (pt w) = pt a → 3 < ‖w‖ := by
      intro w hw e'
      rw [cup_pt] at e'
      have e2 := pt_inj e'
      have h3 : 1 + a ^ 2 ≠ 0 := by
        rw [← e2]
        exact one_add_cupF_sq_ne hw
      have h4 := large_hF h3 ha'
      rwa [← e2, hF_cupF hw] at h4
    rcases closure_half_cases (hc hp) with rfl | ⟨z, hz, rfl⟩
    · have e0 : exchange pole = pt 0 := by
        show pt ((((-1 : ℝ)) : ℂ) * 0) = _
        rw [mul_zero]
      rw [e0, cup_pt, cupF_zero] at e
      rw [← pt_inj e, zero_sub, norm_neg, Complex.norm_I] at ha'
      norm_num at ha'
    by_cases h0 : z = 0
    · exact ⟨z, by rw [h0, norm_zero]; norm_num, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [exchange_pt_ne h0] at e
    have h3 := hfar _ (by rw [neg_inv_im]; exact div_nonneg hz (Complex.normSq_nonneg _)) e
    rw [norm_neg, norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)] at h3
    rwa [one_div]
  refine ⟨fun p hp => ?_, disjoint_left.2 fun p hp hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hsm p hp
    have hx0 : 0 ≤ x.im := mem_closure_pt.1 (hc hp)
    have hmem : x ∈ closure (HDr (1 / 2)) := by
      have h3 : Tendsto (fun t : ℝ => x + t * I) (𝓝[>] 0) (𝓝 x) := by
        have h4 := (show Continuous fun t : ℝ => x + t * I by fun_prop).tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h3 ?_
      have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x + t * I‖ < 1 / 2 :=
        h3.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (hx.trans (by norm_num)))
      filter_upwards [h5, self_mem_nhdsWithin] with t ht ht0
      have ht' : (0:ℝ) < t := ht0
      refine ⟨ht, ?_⟩
      simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      linarith
    rw [show (partK d id (1 / 2) (1 / 16)).common = pt '' (id '' HDr (1 / 2)) from
      common_eq hs.pos, image_id]
    exact image_closure_subset_closure_image pt_cont ⟨x, hmem, rfl⟩
  · obtain ⟨x, hx1, rfl⟩ := hsm p hp
    obtain ⟨_, z, hz, e⟩ := mem_iUnion.1 hx
    have e' : arcC (1 / 2) (1 / 16) z = x := pt_inj e
    have h3 := arc_lower hs.pos hs.cpos hz
    rw [e'] at h3
    have h4 := Real.add_one_le_exp (-(4 * (1 / 16)) : ℝ)
    linarith

theorem shields_E (he : Eta η) {r : Side → ℝ} (hK : ∀ c ∈ K, (cupData η K).box.across c) :
    (exE r).shieldsAll (cupData η K).rear := by
  have hf : (cutStage r).reverse.f = cup ∘ exchange := by rw [check_cut]
  have hcont : ContinuousOn (cup ∘ exchange) (closure half) :=
    cup_cont.comp exchange_cont.continuousOn exchange_maps
  have key : ∀ (d : ChordData), d.f = cup ∘ exchange → ∀ c : Curve, c.trace ⊆ closure half →
      (cupData η K).rear (c.map d.f) →
      c.trace ⊆ closure (partK d id (1 / 2) (1 / 16)).common ∧
        Disjoint c.trace (partK d id (1 / 2) (1 / 16)).excluded := by
    intro d hd c hc h
    have h1 := rear_small he hK h
    rw [hd, trace_map_on c hcont hc] at h1
    exact shield_back he hc h1
  intro t p c _ _ hc h
  cases t
  · exact key _ hf c hc h
  · exact key fixedStage rfl c hc h

/-! ## The change of the reading -/

theorem fixed_launch : fixedStage.launch = pt I := by
  show cup (exchange (pt 0)) = pt I
  have e : exchange (pt 0) = pole := by
    show dilation (-1) (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = _
    rw [if_pos rfl]
    rfl
  rw [e, cup_pole]

theorem cupF_one : cupF 1 = 1 := by
  have h : cupW 1 = 0 := by
    have h0 : upSqrt 0 = 0 := by
      apply Complex.ext <;> simp [upSqrt]
    rw [cupW, sub_self, h0, zero_mul]
  rw [cupF, cupDen, h, mul_zero, sub_zero, div_one]

theorem cupF_neg_one : cupF (-1) = -1 := by
  have h : cupW (-1) = 0 := by
    have h0 : upSqrt 0 = 0 := by
      apply Complex.ext <;> simp [upSqrt]
    rw [cupW, neg_add_cancel, h0, mul_zero]
  rw [cupF, cupDen, h, mul_zero, sub_zero, div_one]

theorem near_of_sBall {x δ : ℝ} (hx : |x| = 1) (hδ : δ ≤ 1 / 4) {p : Sph}
    (hp : p ∈ sBall (realPt x) δ) : ∃ w : ℂ, p = pt w ∧ ‖w - x‖ ≤ 2 * δ := by
  have hg : Real.sqrt (1 + ‖(x:ℂ)‖ ^ 2) = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hx]
    norm_num
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h2' : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have key : ∀ t : ℝ, 0 ≤ t → 2 * Real.arcsin t < δ → t < δ / 2 := by
    intro t ht h
    rcases le_or_gt 1 t with h1 | h1
    · rw [Real.arcsin_of_one_le h1] at h
      linarith [Real.two_le_pi]
    · have h3 := Real.sin_le (Real.arcsin_nonneg.2 ht)
      rw [Real.sin_arcsin (by linarith) h1.le] at h3
      linarith
  rcases p with _ | w
  · change 2 * Real.arcsin (1 / Real.sqrt (1 + ‖(x:ℂ)‖ ^ 2)) < δ at hp
    rw [hg] at hp
    have h3 := key _ (by positivity) hp
    rw [div_lt_iff₀ h2] at h3
    nlinarith
  · change 2 * Real.arcsin (‖(x:ℂ) - w‖ /
      (Real.sqrt (1 + ‖(x:ℂ)‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))) < δ at hp
    rw [hg] at hp
    have hgw : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := by positivity
    have h3 := key _ (by positivity) hp
    rw [div_lt_iff₀ (mul_pos h2 hgw), norm_sub_rev] at h3
    have h4 : Real.sqrt (1 + ‖w‖ ^ 2) ≤ 1 + ‖w‖ := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg w]
    have h5 : ‖w‖ ≤ 1 + ‖w - x‖ := by
      have := norm_sub_norm_le w (x:ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, hx] at this
      linarith
    have hδ0 : 0 < δ := by
      have := Real.arcsin_nonneg.2 (show 0 ≤ ‖(x:ℂ) - w‖ /
        (Real.sqrt 2 * Real.sqrt (1 + ‖w‖ ^ 2)) by positivity)
      linarith
    refine ⟨w, rfl, ?_⟩
    have h6 : Real.sqrt 2 * Real.sqrt (1 + ‖w‖ ^ 2) ≤ 3 / 2 * (2 + ‖w - x‖) :=
      mul_le_mul h2' (by linarith) hgw.le (by norm_num)
    have h7 := h3.trans_le (mul_le_mul_of_nonneg_left h6 (by positivity : (0:ℝ) ≤ δ / 2))
    nlinarith [norm_nonneg (w - x)]

/-- Near `±1` the chart `cup` stays near `±1`. -/
theorem cup_near (he : Eta η) : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 4 ∧ ∀ δ ≤ δ0, ∀ s : Side,
    ∀ p ∈ closure half, p ∈ sBall (realPt (s.sign * 1)) δ →
      ∃ a : ℂ, cup p = pt a ∧ ‖a - (s.sign * 1 : ℝ)‖ < η := by
  have h : ∀ s : Side, ∃ d > 0, ∀ w : ℂ, ‖w - (s.sign * 1 : ℝ)‖ < d →
      ‖cupF w - (s.sign * 1 : ℝ)‖ < η := by
    intro s
    have e : cupF (s.sign * 1 : ℝ) = (s.sign * 1 : ℝ) := by
      cases s
      · simp [Side.sign, cupF_neg_one]
      · simp [Side.sign, cupF_one]
    obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1
      (cupF_cont.continuousAt (x := ((s.sign * 1 : ℝ) : ℂ))) η he.pos
    refine ⟨d, hd, fun w hw => ?_⟩
    have h1 := h (x := w) (by rwa [dist_eq_norm])
    rwa [dist_eq_norm, e] at h1
  obtain ⟨d1, hd1, h1⟩ := h .left
  obtain ⟨d2, hd2, h2⟩ := h .right
  refine ⟨min (1 / 4) (min d1 d2 / 3), lt_min (by norm_num) (div_pos (lt_min hd1 hd2) (by norm_num)),
    min_le_left _ _, fun δ hδ s p hp hb => ?_⟩
  have hx : |s.sign * 1| = 1 := by cases s <;> simp [Side.sign]
  obtain ⟨w, rfl, hw⟩ := near_of_sBall hx (hδ.trans (min_le_left _ _)) hb
  have h3 : δ ≤ min d1 d2 / 3 := hδ.trans (min_le_right _ _)
  refine ⟨cupF w, cup_pt w, ?_⟩
  cases s
  · exact h1 w (by linarith [min_le_left d1 d2])
  · exact h2 w (by linarith [min_le_right d1 d2])

theorem changes_cup (he : Eta η) (hK : ∀ c ∈ K, (cupData η K).box.across c) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ0 → ∀ r : Side → ℝ,
      (cupData η K).changes (cutStage r) r δ := by
  obtain ⟨δ0, h0, h4, h⟩ := cup_near he
  refine ⟨δ0, h0, h4.trans (by norm_num), fun δ hδ hle r => ?_⟩
  have hδ1 : δ ≤ 1 := (hle.trans h4).trans (by norm_num)
  have hgoal : (cutStage r).goal = (cupData η K).fixed.launch :=
    (show (cutStage r).goal = pt I from cup_pole).trans fixed_launch.symm
  refine ⟨hgoal, fun _ => 1, fun s => ⟨⟨hδ1, (one_le_inv₀ hδ).2 hδ1⟩, ?_⟩, ?_⟩
  · cases s <;> simp [cutStage, Word.atSide, Side.select, Side.sign]
  intro c hc _ z hz hsmall s
  have hcl : c.trace ⊆ closure half := hc.2.2
  set F := cupData η K with hF
  have htr : z.trace = cup '' c.trace := trace_map_on c cup_cont hcl
  have h1 := front_small he hK (show F.front (F.box.toW z) from hz)
  have h2 := follows_one (T := F.small) rfl hsmall
  have h3 : z.trace ⊆ (F.box.toW z).trace ∪ (F.box.fromW z).trace :=
    (trace_after_through z F.box.w).le
  refine disjoint_left.2 fun p hp hb => ?_
  obtain ⟨a, ha, hn⟩ := h δ hle s p (hcl hp) hb
  have hx : ‖(((s.sign * 1 : ℝ)) : ℂ)‖ = 1 := by
    rw [Complex.norm_real]
    cases s <;> simp [Side.sign]
  have h7 := he.pos
  have h8 := he.le
  rcases h3 (htr ▸ ⟨p, hp, ha⟩ : pt a ∈ z.trace) with h5 | h5
  · obtain ⟨w, hw, e⟩ := h1 h5
    rw [pt_inj e] at hw
    change ‖a‖ < 1 - 5 / 4 * η at hw
    have h6 := norm_sub_norm_le (((s.sign * 1 : ℝ)) : ℂ) a
    rw [hx, norm_sub_rev] at h6
    linarith
  · obtain ⟨w, hw, e⟩ := h2 h5
    rw [pt_inj e] at hw
    change ‖a - I‖ < 7 / 2 * η at hw
    have h6 : 1 ≤ ‖(((s.sign * 1 : ℝ)) : ℂ) - I‖ := by
      have h9 := Complex.abs_im_le_norm ((((s.sign * 1 : ℝ)) : ℂ) - I)
      simpa using h9
    have h10 := norm_sub_le_norm_sub_add_norm_sub (((s.sign * 1 : ℝ)) : ℂ) a I
    rw [norm_sub_rev _ a] at h10
    linarith

/-! ## The box is admissible -/

theorem cupData_valid (he : Eta η) (hKc : compactCurves K)
    (hK : ∀ c ∈ K, (cupData η K).box.across c) {N : ℕ} (hN : 1 ≤ N) {H : ℝ} (hH : 1 ≤ H) :
    (cupData η K).valid N H ∧ (cupData η K).fixed.launch ∉ (cupData η K).box.w := by
  have h1 := he.pos
  have h2 := he.le
  have him : ∀ z ∈ EndBox.frame, 1 / 2 < (boxF η z).im := by
    intro z hz
    rw [boxF_im]
    nlinarith [hz.1.1]
  have hopen : ∀ s : Set ℂ, IsOpen s → IsOpen (pt '' s) := fun s hs =>
    OnePoint.isOpenEmbedding_coe.isOpenMap _ hs
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ⟨Nat.zero_lt_one, fun _ _ => hopen _ ?_⟩, hN,
    ⟨Nat.zero_lt_one, fun _ _ => hopen _ ?_⟩, hN, hKc, fun c hc => ⟨(hK c hc).1, (hK c hc).2.1, (hK c hc).2.2.1, (hK c hc).2.2.2.1⟩, good_fixed, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (pt_cont.comp (show Continuous (boxF η) by unfold boxF; fun_prop)).continuousOn
  · intro z _ w _ h
    have h3 : boxF η z = boxF η w := pt_inj h
    have h4 := mul_left_cancel₀ I_ne_zero h3
    have h5 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h1.ne') (add_left_cancel h4)
    exact sub_left_injective h5
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_half.2 (by linarith [him z hz])
  · rintro _ ⟨z, hz, rfl⟩
    have h3 : 1 / 2 ≤ ‖boxF η z‖ :=
      ((him z hz).le.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _)
    have h4 : ‖boxF η z‖ ≤ 2 := by
      have h5 : ‖boxF η z‖ ^ 2 ≤ 2 ^ 2 := by
        rw [boxF_normSq]
        have h6 : |η * z.im| ≤ 1 / 5 := by
          rw [abs_mul, abs_of_pos h1]
          nlinarith [hz.2, abs_nonneg z.im]
        have h7 : |1 + η * (z.re - 4)| ≤ 3 / 2 := by
          rw [abs_le]
          constructor <;> nlinarith [hz.1.1, hz.1.2]
        have h8 := abs_le.1 h6
        have h9 := abs_le.1 h7
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h5
    have h6 : |Real.log ‖boxF η z‖| ≤ 1 := by
      have h0 : 0 < ‖boxF η z‖ := lt_of_lt_of_le (by norm_num) h3
      have h7 := Real.log_le_log (by norm_num : (0:ℝ) < 1 / 2) h3
      have h8 := Real.log_le_log h0 h4
      have h9 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      rw [abs_le]
      constructor <;> linarith
    have hlev : level ((cupData η K).box.F z) = Real.log ‖boxF η z‖ := rfl
    have h11 := abs_le.1 (h6.trans hH)
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨_, h⟩)
      · exact pt_ne_pole _ h
      · rw [hlev] at h
        linarith
    · rintro (h | ⟨_, h⟩)
      · have h12 := pt_inj h
        rw [h12, norm_zero] at h3
        norm_num at h3
      · rw [hlev] at h
        linarith
  · exact isOpen_lt continuous_norm continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const
  · show fixedStage.launch ∈ (cupData η K).box.area
    rw [fixed_launch]
    refine ⟨4, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    show pt (boxF η 4) = pt I
    rw [boxF, sub_self, mul_zero, add_zero, mul_one]
  · intro c hc
    refine disjoint_left.2 fun p hp hw => ?_
    obtain ⟨z, ⟨hz, hz2⟩, rfl⟩ := hw
    obtain ⟨w, hw, e⟩ := follows_one (T := (cupData η K).outer) rfl hc hp
    rw [pt_inj e] at hw
    change ‖boxF η z‖ < 1 - 18 / 5 * η at hw
    have h3 := Complex.abs_im_le_norm (boxF η z)
    rw [boxF_im, hz2] at h3
    have h4 := le_abs_self (1 + η * (2 - 4))
    linarith
  · intro c hc hs
    refine ⟨by rw [finish_rev_curve]; exact hs, disjoint_left.2 fun p hp hx => ?_⟩
    rw [trace_rev'] at hp
    obtain ⟨z, ⟨_, hz2, _⟩, rfl⟩ := hx
    obtain ⟨w, hw, e⟩ := follows_one (T := (cupData η K).outer) rfl hc hp
    rw [pt_inj e] at hw
    change ‖boxF η z‖ < 1 - 18 / 5 * η at hw
    have h3 := Complex.abs_im_le_norm (boxF η z)
    rw [boxF_im] at h3
    have h4 := le_abs_self (1 + η * (z.re - 4))
    nlinarith
  · intro c hc
    refine disjoint_left.2 fun p hp hv => ?_
    obtain ⟨z, ⟨_, hz2⟩, rfl⟩ := hv
    obtain ⟨w, hw, e⟩ := follows_one (T := (cupData η K).small) rfl hc hp
    rw [pt_inj e] at hw
    change ‖boxF η z - I‖ < 7 / 2 * η at hw
    have h3 := Complex.abs_im_le_norm (boxF η z - I)
    rw [Complex.sub_im, boxF_im, hz2, Complex.I_im] at h3
    have h4 := neg_le_abs (1 + η * (0 - 4) - 1)
    linarith
  · rw [show (cupData η K).fixed = fixedStage from rfl, fixed_launch]
    rintro ⟨z, ⟨_, hz2⟩, h⟩
    have h3 : (boxF η z).im = I.im := congrArg Complex.im (pt_inj h)
    rw [boxF_im, hz2, Complex.I_im] at h3
    linarith

end IGBlueprint.Lib.N11_4
