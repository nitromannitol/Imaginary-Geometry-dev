import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N43_2FinTop
import IGBlueprint.Lib.N63_7FinRay
import IGBlueprint.Lib.N62_2FinAsm
import IGBlueprint.Lib.N63_7FinCmp
import IGBlueprint.Lib.N64_4FinHgt

/-!
# Node 63.3: the stem of the unweighted field lands at a regular point

`two L R`: the data with the value `L` on the left and `R` on the right of `0`. `two_pole`: for `L - R - period k > -2 λ` a ray misses the pole
(adapted copy of `N43_2Fin.poleStep`, where `L = R`). `reg_bare`: every stem of the unweighted field has a regular landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_1Fin (codeO Reads imW Pair half_fits half_greenian code_sample code_loc)
open IGBlueprint.Lib.N25_6Fin (Alive)
open InteractingSLE (IsBoundedHarmonicExtension)

variable {k θ L R : ℝ} {b : Steps} {z : ℂ}

/-- Two constant heights with a change at `0`. -/
def two (L R : ℝ) : Steps := ⟨fun y => if y < 0 then L else R, {0}⟩

theorem two_valid (L R : ℝ) : (two L R).valid := by
  intro y hy
  rcases lt_or_gt_of_ne (show y ≠ 0 by simpa [two] using hy) with h | h
  · filter_upwards [Iio_mem_nhds h] with w hw
    show (if w < 0 then L else R) = if y < 0 then L else R
    rw [ite_eq_left (show w < 0 from hw), ite_eq_left h]
  · filter_upwards [Ioi_mem_nhds h] with w hw
    show (if w < 0 then L else R) = if y < 0 then L else R
    rw [ite_eq_right (not_lt.2 (show 0 < w from hw).le), ite_eq_right (not_lt.2 h.le)]

/-- The harmonic extension. -/
theorem two_bhe (L R : ℝ) : IsBoundedHarmonicExtension (two L R).value ((two L R).changes : Set ℝ) fun w => (L - R) / π * w.arg + R := by
  have h1 := N25_6Fin.harmonic_mul ((L - R) / π) fun w hw => N25_6Fin.harmonicAt_arg (N25_6Fin.slit_of_H hw)
  refine ⟨fun w hw => (h1 w hw).add (InnerProductSpace.harmonicAt_const _), ⟨|(L - R) / π| * π + |R|, fun w _ => ?_⟩, fun y hy => ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) (abs_nonneg _)
  · rcases lt_or_gt_of_ne (show y ≠ 0 by simpa [two] using hy) with h | h
    · have h2 : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} (y : ℂ) :=
        Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h) (by simp)
      have h3 := ((h2.mono fun z (hz : 0 < z.im) => hz.le).tendsto.const_mul ((L - R) / π)).add_const R
      have e : (two L R).value y = (L - R) / π * Complex.arg (y : ℂ) + R := by
        rw [Complex.arg_ofReal_of_neg h]
        show (if y < 0 then L else R) = _
        rw [ite_eq_left h]; field_simp; ring
      rw [e]; exact h3
    · have h2 : ContinuousAt Complex.arg (y : ℂ) := Complex.continuousAt_arg (Or.inl (by simpa using h))
      have h3 := ((h2.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[QuantumZipper.H] (y : ℂ)) _).const_mul ((L - R) / π)).add_const R
      have e : (two L R).value y = (L - R) / π * Complex.arg (y : ℂ) + R := by
        rw [Complex.arg_ofReal_of_nonneg h.le]
        show (if y < 0 then L else R) = _
        rw [ite_eq_right (not_lt.2 h.le), mul_zero, zero_add]
      rw [e]; exact h3

theorem two_word (hk : 0 < k) : EqOn (((two L R).word k 0 0).mean k) (fun w => (L - R) / π * w.arg + R) H :=
  N42_1Fin.mean_eq (k := k) (w := (two L R).word k 0 0) (two L R).changes.finite_toSet (two_bhe L R) fun x hx hx' => by
    have h0 : x ≠ 0 := fun h => hx' ((N7_1H.mem_marks _ x).2 (Or.inl h))
    rw [N5_2Fin.heights_value hk (two_valid L R) 0 0 h0 (by rw [add_zero]; exact hx), zero_mul, add_zero, add_zero]

/-- **The law of the image field.** -/
theorem map_two (hk : 0 < k) (c : ℝ) : (two L R).law.map (inv k c) = (two (R + c) (L + c - period k)).law := by
  have hb := two_valid L R
  have hpr : IsProbabilityMeasure (two L R).law := by rw [N40_1Fin.law_eq hk hb]; exact N7_1F.isProb_word _ _
  rw [N40_1Fin.law_eq hk (two_valid (R + c) (L + c - period k))]
  have h0 : (two L R).law.map (id : HField → HField) = ((two L R).word k 0 0).field k := by
    rw [Measure.map_id, N40_1Fin.law_eq hk hb]
  refine N42_1Fin.map_eq_field (measurable_inv k c) fun φ => ?_
  have hpp : ∀ h : HField, inv k c h φ = h (conf_J.push φ) + ∫ z, (chi k * JA (N43_2Fin.J z) + c) * φ z := fun h =>
    conf_J.pull (inv_cont k c) h φ
  have h1 : ∀ h : HField, cis (inv k c h φ) = cis (∫ z, (chi k * JA (N43_2Fin.J z) + c) * φ z) * cis (h (conf_J.push φ)) := fun h => by
    rw [hpp, ← N42_1Fin.cis_add, add_comm]
  have h3 := N42_1Fin.char_of_map measurable_id h0 (conf_J.push φ)
  simp only [id] at h3
  simp only [h1]
  have h4 := conf_J.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [show N43_2Fin.J '' QuantumZipper.H = IGBlueprint.H from conf_JJ.bij.image_eq] at h4
  rw [integral_const_mul, h3, N42_1Fin.charGaussian_eq, N42_1Fin.charGaussian_eq, ← mul_assoc, ← N42_1Fin.cis_add, conf_J.push_int, h4]
  congr 2
  have hi : ∀ {f : ℂ → ℝ}, ContinuousOn f H → Integrable fun z => f z * φ z := fun hf =>
    N4_6FieldCompose.integrable_mul_test (U := hWin) hf φ
  have hw0 : ContinuousOn (((two L R).word k 0 0).mean k) H := fun z hz =>
    ((N37_3.mean_spec k ((two L R).word k 0 0)).1 z hz).1.continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z => (((two L R).word k 0 0).mean k) (N43_2Fin.J z)) H := hw0.comp J_diff.continuousOn J_maps
  rw [← integral_add (hi (inv_cont k c)) (hi hw)]
  simp only [← add_mul]
  refine N37_3K0.integral_eq_of_eqOn (fun z hz => ?_) φ
  show chi k * JA (N43_2Fin.J z) + c + (((two L R).word k 0 0).mean k) (N43_2Fin.J z) = _
  have e1 : (N43_2Fin.J z).arg = π - z.arg := by
    have h5 := JA_J hz
    unfold JA at h5; linarith
  rw [two_word hk hz, two_word hk (J_maps hz), JA_J hz]
  show _ + ((L - R) / π * (N43_2Fin.J z).arg + R) = (R + c - (L + c - period k)) / π * z.arg + (L + c - period k)
  rw [e1]
  unfold period
  field_simp
  ring

/-- The bound of 25.6 at `0`. -/
theorem two_zero (R25 : R25.Repaired25_6) (hk : flowing k) (hz : z ∈ H) (h : -2 < (R - L) / lam k) :
    ∀ᵐ g ∂(two L R).law, ¬ Lands k 0 (two L R) z g (realPt 0) := by
  have h3 := (R25 k hk).2.2 (two L R) (two_valid L R) z hz 0
  have h4 := N43_1Fin.sample_proper (h := id) half_greenian.2.1 (version (θ := 0) hk (two_valid L R) hz).2
  simp only [zero_mul, add_zero] at h4
  dsimp only at h3
  rw [← h4.2] at h3
  have e1 : limUnder (𝓝[>] 0) (two L R).value = R := N5_2Fin.limR_eq (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    show (if y < 0 then L else R) = R
    rw [ite_eq_right (not_lt.2 hy.le)])
  have e2 : limUnder (𝓝[<] 0) (two L R).value = L := N5_2Fin.limL_eq (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    show (if y < 0 then L else R) = _
    rw [ite_eq_left hy])
  filter_upwards [ae_of_ae_map h4.1 h3] with g h5 h6
  have h7 := (h5 h6).1
  rw [e1, e2] at h7
  linarith

/-- **The ray misses the pole.** -/
theorem two_pole (hE : Frozen31_2) (R25 : R25.Repaired25_6) (hk : flowing k) (hz : z ∈ H) (hj2 : -2 < (L - R - period k) / lam k) :
    ∀ᵐ h ∂(two L R).law, ¬ Lands k θ (two L R) z h pole := by
  set b := two L R with hbd
  have hb : b.valid := two_valid L R
  set c := θ * (sd k).σ
  set d := two (R + c) (L + c - period k) with hd
  have hdv : d.valid := two_valid _ _
  have hz' : N43_2Fin.J z ∈ H := J_maps hz
  have hinv : AEMeasurable (inv k c) b.law := (measurable_inv k c).aemeasurable
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂d.law, p g) → ∀ᵐ h ∂b.law, p (inv k c h) := fun hp => by
    rw [hd, ← map_two hk.1 c] at hp
    exact ae_of_ae_map hinv hp
  have h25 : ∀ᵐ g ∂d.law, ¬ Lands k 0 d (N43_2Fin.J z) g (realPt 0) := two_zero R25 hk hz' (by
    rwa [show L + c - period k - (R + c) = L - R - period k by ring])
  obtain ⟨j, hj⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hz)
  have hjn : ∀ n, z ∈ points (lev (n + j)) := fun n => lev_mono (Nat.le_add_left j n) (hj rfl)
  have hjn' : ∀ n, N43_2Fin.J z ∈ points (lvJ (n + j)) := fun n => by rw [points_lvJ]; exact mem_image_of_mem N43_2Fin.J (hjn n)
  have hD : Levels (fun n => lev (n + j)) z := ⟨hjn, fun n => lev_conn _, fun n => by
    have := lev_step (n + j)
    rwa [show n + j + 1 = n + 1 + j by ring] at this, fun n => lev_in _⟩
  have hD' : Levels (fun n => lvJ (n + j)) (N43_2Fin.J z) := ⟨hjn', fun n => lvJ_conn _, fun n => by
    have := lvJ_step (n + j)
    rwa [show n + j + 1 = n + 1 + j by ring] at this, fun n => lvJ_in _⟩
  have hcov : ∀ u ∈ H, u ∈ ⋃ n, points (lev (n + j)) := fun u hu => by
    obtain ⟨n, hn⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hu)
    exact mem_iUnion.2 ⟨n, lev_mono (Nat.le_add_right n j) (hn rfl)⟩
  have hcov' : ∀ u ∈ H, u ∈ ⋃ n, points (lvJ (n + j)) := fun u hu => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov (N43_2Fin.J u) (J_maps hu))
    exact mem_iUnion.2 ⟨n, by rw [points_lvJ]; exact ⟨N43_2Fin.J u, hn, J_J u⟩⟩
  filter_upwards [ae_reads (θ := θ) hk hb hz lev_conn lev_step lev_in, ae_image hk hb c z, ae_fine_half (θ := θ) hk hb hz,
    pull (ae_reads (θ := 0) hk hdv hz' lvJ_conn lvJ_step lvJ_in), pull (ae_fine_half (θ := 0) hk hdv hz'),
    pull (landStep hE k 0 d (N43_2Fin.J z) hk hdv hz'), pull h25] with h a1 a2 a3 a4 a5 ⟨q, hq, a6⟩ a7 hl
  have hP := path_of_fine a3
  have hP' := path_of_fine a5
  obtain ⟨T, t1, t2⟩ := exits_of_reads (D := fun n => lev (n + j)) fun n => a1 (n + j) (hjn n)
  obtain ⟨T', s1, s2⟩ := exits_of_reads (D := fun n => lvJ (n + j)) fun n => a4 (n + j) (hjn' n)
  have l1 := (lands_iff.1 hl).comp (exits_late hD hP t1 fun t ht _ => hcov _ (hP.maps ht))
  have l2 := (lands_iff.1 a6).comp (exits_late hD' hP' s1 fun t ht _ => hcov' _ (hP'.maps ht))
  have key : ∀ n, pt (N43_2Fin.J (N43_1Fin.pos hWin z (halfRay k θ b z h) (T n))) =
      pt (N43_1Fin.pos hWin (N43_2Fin.J z) (halfRay k 0 d (N43_2Fin.J z) (inv k c h)) (T' n)) := fun n => by
    rw [← (s2 n).1, ← a2 (n + j) (hjn n), finish_J ((t2 n).2.trans (image_mono (insert_subset hz hP.maps.image_subset))), (t2 n).1]
    rfl
  have l3 := (tendsto_J l1).congr key
  have hq0 : q = realPt 0 := tendsto_nhds_unique l2 l3
  exact a7 (hq0 ▸ a6)

/-- The end of a ray as the end of its curve. -/
theorem end_of (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∃ q ∈ frontier half, Lands k θ b z h q ∧ (halfPath k θ b z h).finish = q := by
  filter_upwards [N43_2Fin.ae_fine_half (θ := θ) hk hb hz, N43_2Fin.landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hq'⟩
  exact ⟨q, hq, hq', (N43_2Fin.closeStep z _ q hz hf hq hq').2.1⟩

/-- **Data with one change at `0`**: the ray has a regular landing. -/
theorem two_reg (R25 : R25.Repaired25_6) (hk : flowing k) (hz : z ∈ H) (hb : b.valid) (hc : b.changes = {0})
    (hL : ∀ x < 0, b.value x = L) (hR : ∀ x > 0, b.value x = R) (h1 : -2 < (R - L) / lam k) (h2 : -2 < (L - R - period k) / lam k) :
    ∀ᵐ h ∂b.law, (⟨k, θ, b, z, h⟩ : Arrival).regularHit := by
  have hv : ∀ x, x ∉ b.changes → b.value x = (two L R).value x := fun x hx => by
    rw [hc, Finset.mem_singleton] at hx
    show _ = if x < 0 then L else R
    rcases lt_or_gt_of_ne hx with h | h
    · rw [ite_eq_left h]; exact hL x h
    · rw [ite_eq_right (not_lt.2 (le_of_lt h))]; exact hR x h
  obtain ⟨hS, h4⟩ := N63_7Fin.rayStep k θ θ b (two L R) z 0 hk hb (two_valid L R) hz fun x hx _ => by rw [hv x hx]; simp
  obtain ⟨hS', h4'⟩ := N63_7Fin.rayStep k θ 0 b (two (L + θ * chi k) (R + θ * chi k)) z 0 hk hb (two_valid _ _) hz fun x hx _ => by
    rw [hv x hx]
    show (if x < 0 then L else R) + θ * chi k = (if x < 0 then L + θ * chi k else R + θ * chi k) + 0 * chi k + ((0 : ℤ) : ℝ) * period k
    split_ifs <;> simp
  have p1 := two_pole (θ := θ) (L := L) (R := R) N31_2Fin.n31_2 R25 hk hz h2
  have p2 := two_zero (L := L + θ * chi k) (R := R + θ * chi k) R25 hk hz (by rwa [show R + θ * chi k - (L + θ * chi k) = R - L by ring])
  have p3 := end_of (θ := θ) hk (two_valid L R) hz
  have p4 := end_of (θ := 0) hk (two_valid (L + θ * chi k) (R + θ * chi k)) hz
  have q1 := ae_of_ae_map hS.1 (by rw [hS.2]; exact p1.and p3)
  have q2 := ae_of_ae_map hS'.1 (by rw [hS'.2]; exact p2.and p4)
  filter_upwards [q1, q2, h4, h4', end_of (θ := θ) hk hb hz, N62_2Fin.endStep k θ b z hk hb hz,
    N43_2Fin.ae_fine_half (θ := θ) hk hb hz] with h ⟨a1, q, hq, a2, a3⟩ ⟨b1, q', hq', b2, b3⟩ c1 c2 ⟨r, hr, d1, d2⟩ e1 hf
  have hrp : r ≠ pole := fun e => a1 (by
    have : q = pole := by rw [← a3, ← c1.1, d2, e]
    rwa [← this])
  have hr0 : r ≠ realPt 0 := fun e => b1 (by
    have : q' = realPt 0 := by rw [← b3, ← c2.1, d2, e]
    rwa [← this])
  rcases N43_3Fin.real_or_pole hr with h5 | ⟨y, rfl⟩
  · exact absurd h5 hrp
  · obtain ⟨g1, g2⟩ := e1 y (by
      have h5 := N43_2Fin.lands_iff.1 d1
      have h6 := (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp h5
      refine h6.congr' ((N43_2Fin.mem_late (N43_2Fin.path_of_fine hf).ne).2 ?_)
      obtain ⟨a, ha⟩ := (N43_2Fin.path_of_fine hf).ne
      exact ⟨a, ha, fun t ht => (N43_1Fin.ray_pos_eq (k := k) (θ := θ) hf ht.1).symm⟩)
    refine ⟨g1, fun hx => ?_⟩
    have hx : (⟨k, θ, b, z, h⟩ : Arrival).x ∈ b.changes := hx
    rw [g2, hc, Finset.mem_singleton] at hx
    exact hr0 (by rw [hx])

/-! ### The unweighted word -/

/-- The two constants: `0 < P < 2 λ`. -/
theorem lam_pos {K : ℝ} (hK : narrow K) : 0 < lam (dual K) := N4_3.lam_pos (N56_9Fin.flowing_dual hK.1).1

theorem per_eq {K : ℝ} (hK : narrow K) : period (dual K) = (4 - dual K) * lam (dual K) := N25_6Fin.period_eq (N56_9Fin.flowing_dual hK.1).1

theorem per_pos {K : ℝ} (hK : narrow K) : 0 < period (dual K) := by
  rw [per_eq hK]; exact mul_pos (by linarith [(N56_9Fin.flowing_dual hK.1).2]) (lam_pos hK)

theorem per_lt {K : ℝ} (hK : narrow K) : period (dual K) < 2 * lam (dual K) := by
  rw [per_eq hK]
  have h1 : 2 < dual K := by show 2 < 16 / K; rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
  exact mul_lt_mul_of_pos_right (by linarith) (lam_pos hK)

/-- **The outward data of the unweighted word.** -/
theorem out_val {K : ℝ} (hK : narrow K) (e : Side) {y : ℝ} (hy : 0 < e.sign * y) :
    (Word.bare.outerSteps K).value y = e.sign * (lam (dual K) - 3 * period (dual K) / 4) := by
  have h1 := N64_4Fin.lam_dual hK
  have h2 : period (dual K) = 2 * (π * chi (dual K)) := by unfold period; ring
  rw [N63_7Fin.bare_outer hK e hy]
  cases e
  · show (period (dual K) - lam K) - _ = -1 * _
    linarith
  · show lam K - _ = 1 * _
    linarith

theorem out_chg (K : ℝ) : (Word.bare.outerSteps K).changes = {0} := by
  show insert 0 (Finset.image (fun x => -x⁻¹) Word.bare.breaks) = {0}
  simp [Word.breaks, Word.bare]

/-- **The stem lands at a regular point.** -/
theorem reg_bare (R25 : R25.Repaired25_6) {K : ℝ} (hK : narrow K) {u : ℂ} (hu : u ∈ H) (θ : ℝ) :
    ∀ᵐ g ∂Word.bare.field K, (outwardArrival K .bare u θ g).regularHit := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have h0 := lam_pos hK
  have h1 := per_pos hK
  have h2 := per_lt hK
  have h := two_reg (θ := θ - π) (L := -(lam (dual K) - 3 * period (dual K) / 4)) (R := lam (dual K) - 3 * period (dual K) / 4) R25 hk
    (N7_1F.J_mem hu) (N47_2Fin.outerSteps_valid K .bare) (out_chg K)
    (fun x hx => (out_val hK .left (show 0 < (-1 : ℝ) * x by linarith)).trans (by simp [Side.sign]))
    (fun x hx => (out_val hK .right (show 0 < (1 : ℝ) * x by linarith)).trans (by simp [Side.sign]))
    (by rw [lt_div_iff₀ h0]; linarith) (by rw [lt_div_iff₀ h0]; linarith)
  rw [← N56_9Fin.out_law K _] at h
  exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h

end IGBlueprint.Lib.N63_3Fin
