import IGBlueprint.Lib.N59_2FinBVa
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 59.2: transport of boundary values

`bv_transport`: a real boundary value `b` of a field on a half disk is carried by a holomorphic
germ, real and increasing on the reals, to the boundary value `b + β₀` of the pulled back field with
an additive continuous correction equal to `β₀` on the reals. The tests are transported by
`trF`, and `transport_sobolev` keeps them bounded in `H³`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

variable {G Ψ : ℂ → ℂ} {p q r ρ : ℝ}

/-- **Transport of boundary values.** -/
theorem bv_transport (h : Germ G Ψ p q r ρ) {ε ε' : ℝ} (hε : ε ≤ r) (hε' : ε' < ρ)
    (hm : MapsTo G (ball (p : ℂ) ε) (ball (q : ℂ) ε')) {U V : Window}
    (hU : points U = ball (p : ℂ) ε ∩ H) (hV : points V = ball (q : ℂ) ε' ∩ H)
    {β : ℂ → ℝ} {β₀ : ℝ} (hβ : ContinuousOn β (ball (p : ℂ) r))
    (hβ₀ : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) r → β x = β₀) {hB : Fld V} {s : Side} {b : ℝ}
    (hb : boundaryValue hB {y | s.sign * (y - q) ∈ Ioo 0 ε'} b) :
    boundaryValue (pullAdd U G β hB) {y | s.sign * (y - p) ∈ Ioo 0 ε} (b + β₀) := by
  intro K hK hKH hKI Φ hΦK ⟨c, hc⟩
  have hsub : ball (p : ℂ) ε ⊆ ball (p : ℂ) r := ball_subset_ball hε
  have hUb : points U ⊆ ball (p : ℂ) r := by rw [hU]; exact inter_subset_left.trans hsub
  have hside : ∀ {x y e : ℝ}, s.sign * (y - x) ∈ Ioo 0 e → (y : ℂ) ∈ ball (x : ℂ) e := by
    intro x y e hy
    rw [ofReal_mem_ball]
    cases s <;> simp only [Side.sign] at hy <;> rw [abs_lt] <;> constructor <;> linarith [hy.1, hy.2]
  obtain ⟨K', hK', hK'H, hK'I, R, t₁, ht₁, ht₁1, hflat⟩ := flat_region (h.rhG.mono hε)
    (fun z hz => h.re z (hsub hz)) (A := {y | s.sign * (y - p) ∈ Ioo 0 ε})
    (B := {y | s.sign * (y - q) ∈ Ioo 0 ε'}) (fun y hy => hside hy)
    (isOpen_Ioo.preimage (by fun_prop)) (fun y hy => hside hy)
    (fun y hy => h.side hε hm s hy) hK (fun z hz => hKH hz) (fun z hz => hKI ⟨z, hz, rfl⟩)
  obtain ⟨C, hC⟩ := transport_sobolev h.rhΨ h.injΨ hε' R
  obtain ⟨A, hA⟩ := sob_ge_ofReal
  have hd : ∀ w ∈ K', ∀ t, 0 < t → t < t₁ → sq t w ∈ ball (q : ℂ) ρ := fun w hw t h0 h1 =>
    ball_subset_ball hε'.le ((hflat t h0 h1).2 w hw).2
  have hKr : ∀ t, 0 < t → t < t₁ → ∀ z ∈ K, sq t z ∈ ball (p : ℂ) r ∧ thS t G z ∈ K' :=
    fun t h0 h1 z hz => ⟨hsub ((hflat t h0 h1).1 z hz).1, ((hflat t h0 h1).1 z hz).2⟩
  -- the transported family
  let F : ℕ → PlaneTest := fun n => if hn : tn n < t₁ then
    ⟨trF Ψ q ρ (tn n) (Φ n),
      trF_contDiff h (tn_pos n).ne' hK' (Φ n).contDiff (hΦK n) (hKr _ (tn_pos n) hn)
        (fun w hw => hd w hw _ (tn_pos n) hn),
      hK'.of_isClosed_subset (isClosed_tsupport _)
        (trF_tsupport h (tn_pos n).ne' hK' (hΦK n) (hKr _ (tn_pos n) hn)), subset_univ _⟩ else 0
  have hF1 : ∀ n, tn n < t₁ → ⇑(F n) = trF Ψ q ρ (tn n) (Φ n) := fun n hn => by
    simp only [F, dif_pos hn]
    rfl
  have hF2 : ∀ n, ¬ tn n < t₁ → ⇑(F n) = 0 := fun n hn => by
    simp only [F, dif_neg hn]
    rfl
  have hFK : ∀ n, tsupport (F n) ⊆ K' := by
    intro n
    by_cases hn : tn n < t₁
    · rw [hF1 n hn]
      exact trF_tsupport h (tn_pos n).ne' hK' (hΦK n) (hKr _ (tn_pos n) hn)
    · rw [hF2 n hn, tsupport_zero]
      exact empty_subset _
  have hFb : ∃ c', ∀ n, sobolevSq 3 (F n) ≤ c' := by
    refine ⟨A * (C * c.toNNReal), fun n => ?_⟩
    suffices hs : InteractingSLE.Sobolev.sobolevSq 3 (⇑(F n)) ≤ ((C * c.toNNReal : NNReal) : ENNReal) by
      have h0 := hA _ (F n).contDiff (F n).hasCompactSupport _ hs
      push_cast at h0
      exact h0
    by_cases hn : tn n < t₁
    · have h1 := hC (tn n) (tn_pos n) (hn.le.trans ht₁1) (Φ n) (Φ n).contDiff
        (Φ n).hasCompactSupport (F n) (F n).contDiff K' hK'
        (fun w hw => ⟨((hflat _ (tn_pos n) hn).2 w hw).1,
          ball_subset_closedBall ((hflat _ (tn_pos n) hn).2 w hw).2⟩) (hFK n)
        (by rw [hF1 n hn]; exact eqOn_indicator)
      refine h1.trans ?_
      push_cast
      gcongr
      exact sob_le_ofReal (Φ n).contDiff (Φ n).hasCompactSupport (hc n)
    · have h1 : InteractingSLE.Sobolev.sobolevSq 3 (⇑(F n)) ≤ 27 * ∫⁻ x, ENNReal.ofReal (D3 (F n) x ^ 2) :=
        sobolevSq_le (F n).contDiff (F n).hasCompactSupport
      have h2 : ∀ x, D3 (F n) x = 0 := fun x => D3_eq_zero (by rw [hF2 n hn]; simp)
      simp only [h2] at h1
      refine h1.trans ?_
      simp
  obtain ⟨-, hlim⟩ := hb K' hK' hK'H (by rintro _ ⟨z, hz, rfl⟩; exact hK'I z hz) F hFK hFb
  have hev : ∀ᶠ n in atTop, tn n < t₁ := tendsto_tn.eventually (gt_mem_nhds ht₁)
  have hsupp : ∀ n, tn n < t₁ → tsupport (thinTest (Φ n) n) ⊆ points U := by
    intro n hn
    refine (thin_tsupport hK (hΦK n)).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hU]
    refine ⟨((hflat _ (tn_pos n) hn).1 z hz).1, ?_⟩
    show 0 < (sq (tn n) z).im
    rw [sq_im]
    exact mul_pos (tn_pos n) (hKH hz)
  refine ⟨hev.mono hsupp, ?_⟩
  -- the pulled back field
  have hmU : MapsTo G (points U) (points V) := by
    intro z hz
    rw [hU] at hz
    rw [hV]
    exact ⟨hm hz.1, im_pos_of_re h.rhG h.re (hsub hz.1) hz.2⟩
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := U)
    (h.rhG.diff.mono hUb) (h.injG.mono hUb) hmU (hβ.mono hUb)
  -- the pushed test is the thin transported test
  have hpush : ∀ n, tn n < t₁ → ∀ w, P (asTest U (thinTest (Φ n) n)) w = thinTest (F n) n w := by
    intro n hn w
    have ht := tn_pos n
    have hthin : thinTest (F n) n w = (tn n)⁻¹ * trF Ψ q ρ (tn n) (Φ n) (sq (tn n)⁻¹ w) := by
      rw [thin_eq, hF1 n hn]
    by_cases hw : w ∈ G '' points U
    · obtain ⟨z, hz, rfl⟩ := hw
      have h1 := hPj (asTest U (thinTest (Φ n) n)) z hz
      rw [asTest_thin (hsupp n hn)] at h1
      have hzb := hUb hz
      have hne : deriv G z ≠ 0 := fun h0 => by
        have := h.re z hzb
        rw [h0] at this
        simp at this
      have hdΨ : deriv Ψ (G z) * deriv G z = 1 := by
        have h2 := ((h.rhΨ.diff.differentiableAt (isOpen_ball.mem_nhds (h.maps hzb))).hasDerivAt.comp z
          (h.rhG.diff.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt)
        have h3 : (Ψ ∘ G) =ᶠ[𝓝 z] id := by
          filter_upwards [isOpen_ball.mem_nhds hzb] with y hy using h.left y hy
        exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id z)
      have hdom : sq (tn n)⁻¹ (G z) ∈ flatDom (tn n) q ρ := by
        show sq (tn n) (sq (tn n)⁻¹ (G z)) ∈ ball (q : ℂ) ρ
        rw [sq_sq' ht.ne']
        exact h.maps hzb
      rw [hthin, trF, indicator_of_mem hdom, thT, thS, thJ, sq_sq' ht.ne', h.left z hzb, ← mul_assoc,
        ← thin_eq, ← h1, mul_assoc, ← mul_pow, ← norm_mul, mul_comm (deriv G z), hdΨ]
      simp
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hw (hPs _ hh), hthin]
      by_contra hne
      have h1 : trF Ψ q ρ (tn n) (Φ n) (sq (tn n)⁻¹ w) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hwd : sq (tn n)⁻¹ w ∈ flatDom (tn n) q ρ := mem_of_indicator_ne_zero h1
      rw [trF, indicator_of_mem hwd, thT] at h1
      have hwd' : w ∈ ball (q : ℂ) ρ := by
        have : sq (tn n) (sq (tn n)⁻¹ w) ∈ ball (q : ℂ) ρ := hwd
        rwa [sq_sq' ht.ne'] at this
      have h2 := hΦK n (subset_tsupport _ (left_ne_zero_of_mul h1))
      have h3 := ((hflat _ ht hn).1 _ h2).1
      have h4 : sq (tn n) (thS (tn n) Ψ (sq (tn n)⁻¹ w)) = Ψ w := by
        rw [thS, sq_sq' ht.ne', sq_sq' ht.ne']
      have h5 : 0 < (sq (tn n) (thS (tn n) Ψ (sq (tn n)⁻¹ w))).im := by
        rw [sq_im]; exact mul_pos ht (hKH h2)
      rw [h4] at h3 h5
      exact hw ⟨Ψ w, by rw [hU]; exact ⟨h3, h5⟩, h.right hwd' (hsub h3)⟩
  have hFint : ∀ n, tn n < t₁ → ∫ z, F n z = ∫ z, Φ n z := by
    intro n hn
    have h1 := hPi (fun _ => 1) (asTest U (thinTest (Φ n) n))
    simp only [one_mul] at h1
    have h2 := integral_thin_mul (F n) n fun _ => 1
    have h3 := integral_thin_mul (Φ n) n fun _ => 1
    simp only [one_mul] at h2 h3
    rw [← h2, ← h3, ← integral_congr_ae (Eventually.of_forall (hpush n hn)), h1]
    exact integral_congr_ae (Eventually.of_forall (asTest_thin (hsupp n hn)))
  -- the correction
  obtain ⟨B, hB0, hBb⟩ := integral_abs_bound hK c
  have hcorr : Tendsto (fun n => ∫ z, (β (sq (tn n) z) - β₀) * Φ n z) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, |β (sq t z) - β₀| < η / (B + 1) := by
      refine hK.eventually_forall_of_forall_eventually
        (P := fun t z => |β (sq t z) - β₀| < η / (B + 1)) fun z hz => ?_
      have hzr : (z.re : ℂ) ∈ ball (p : ℂ) r := hsub (hside (hKI ⟨z, hz, rfl⟩))
      have hs : Tendsto (fun x : ℝ × ℂ => sq x.1 x.2) (𝓝 (0, z)) (𝓝 (z.re : ℂ)) := by
        have := continuous_sq_pair.tendsto (0, z)
        rwa [show sq (0, z).1 (0, z).2 = (z.re : ℂ) from sq_zero z] at this
      have h2 := (hβ.continuousAt (isOpen_ball.mem_nhds hzr)).tendsto.comp hs
      rw [hβ₀ _ hzr] at h2
      have h3 := h2.eventually (Metric.ball_mem_nhds β₀ (show 0 < η / (B + 1) by positivity))
      simpa only [Function.comp_apply, Metric.mem_ball, Real.dist_eq] using h3
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_tn.eventually h1)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
    have hi1 : Integrable fun z => |Φ n z| := (Φ n).continuous.abs.integrable_of_hasCompactSupport
      ((Φ n).hasCompactSupport.comp_left abs_zero)
    calc ∫ z, ‖(β (sq (tn n) z) - β₀) * Φ n z‖ ≤ ∫ z, η / (B + 1) * |Φ n z| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
            (hi1.const_mul _) (Eventually.of_forall fun z => ?_)
          simp only [norm_mul, Real.norm_eq_abs]
          by_cases hz : z ∈ K
          · exact mul_le_mul_of_nonneg_right (hN n hn z hz).le (abs_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hΦK n hh)]
            simp
      _ = η / (B + 1) * ∫ z, |Φ n z| := integral_const_mul _ _
      _ ≤ η / (B + 1) * B := by gcongr; exact hBb _ (Φ n).contDiff (Φ n).hasCompactSupport (hΦK n) (hc n)
      _ < η := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hsum := hlim.add hcorr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with n hn
  have e1 : P (asTest U (thinTest (Φ n) n)) = asTest V (thinTest (F n) n) := by
    symm
    have h1 := Classical.epsilon_spec (p := fun φ : Test V => ∀ z, φ z = thinTest (F n) n z)
      ⟨P (asTest U (thinTest (Φ n) n)), hpush n hn⟩
    exact DFunLike.ext _ _ fun z => (h1 z).trans (hpush n hn z).symm
  have e2 : ∫ z, β z * asTest U (thinTest (Φ n) n) z = ∫ z, β (sq (tn n) z) * Φ n z := by
    rw [← integral_thin_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [asTest_thin (hsupp n hn)])
  have hi1 : Integrable fun z => Φ n z :=
    (Φ n).continuous.integrable_of_hasCompactSupport (Φ n).hasCompactSupport
  have hi2 : Integrable fun z => β (sq (tn n) z) * Φ n z := by
    have hon : IntegrableOn (fun z => β (sq (tn n) z) * Φ n z) K :=
      ((hβ.comp (continuous_sq _).continuousOn fun z hz => (hKr _ (tn_pos n) hn z hz).1).mul
        (Φ n).continuous.continuousOn).integrableOn_compact hK
    exact hon.integrable_of_forall_notMem_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hΦK n hh), mul_zero]
  have e3 : ∫ z, (β (sq (tn n) z) - β₀) * Φ n z =
      (∫ z, β (sq (tn n) z) * Φ n z) - β₀ * ∫ z, Φ n z := by
    rw [← integral_const_mul, ← integral_sub hi2 (hi1.const_mul _)]
    congr 1
    funext z
    ring
  rw [hPe, e1, e2, e3, hFint n hn]
  ring

end IGBlueprint.Lib.N59_2Fin
