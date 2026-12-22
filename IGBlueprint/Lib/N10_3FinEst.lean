import IGBlueprint.Lib.N10_3FinRst
import IGBlueprint.Lib.N8_2FinEsc

/-!
# Node 10.3: comparison of the positions of the marks at a small time

`Est k l r y z`: at arbitrarily small times `t` the driver is small, the marks have left the root when they
start from `y`, and lower semicontinuous means of the positions of the marks at `t` do not drop in the limit
along the starting positions `z n`. `est_ray`: this holds for `y = 0` along a ray. `est_axis`: it holds for
`y = (0, b)` along interior positions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin
open IGBlueprint.Lib.N7_3Fin (Facts)

variable {k l r : ℝ} {y : ℝ × ℝ} {z : ℕ → ℝ × ℝ}

/-- The open quadrant. -/
def Quad : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

theorem isOpen_quad : IsOpen Quad :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

structure EstAt (k l r : ℝ) (y : ℝ × ℝ) (z : ℕ → ℝ × ℝ) (r₀ : ℝ) (M δ : ℝ≥0∞) (t : ℝ≥0) : Prop where
  pos : 0 < t
  sq : √(t : ℝ) ≤ r₀
  sm : stageLaw k (U l r y) (Sm r₀ t)ᶜ ≤ δ
  int : ∀ᵐ a ∂stageLaw k (U l r y), stt t a ∈ Quad
  sms : ∀ᶠ n in atTop, stageLaw k (U l r (z n)) (Sm r₀ t)ᶜ ≤ δ
  low : ∀ G : ℝ × ℝ → ℝ≥0∞, LowerSemicontinuous G → (∀ x, G x ≤ M) → ∀ᶠ n in atTop,
    ∫⁻ a, G (stt t a) ∂stageLaw k (U l r y) ≤ ∫⁻ a, G (stt t a) ∂stageLaw k (U l r (z n)) + δ

def Est (k l r : ℝ) (y : ℝ × ℝ) (z : ℕ → ℝ × ℝ) : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 → ∀ M δ : ℝ≥0∞, M ≠ ⊤ → 0 < δ → ∃ t, EstAt k l r y z r₀ M δ t

/-- At almost every time the marks are away from the root. -/
theorem ae_int (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ∀ᵐ a ∂stageLaw k (U l r y), stt t.toNNReal a ∈ Quad := by
  have hL : (U l r y).legal := legal_U hl hr h1 h2
  have hR := N5_2.ready_of_legal hL
  filter_upwards [ae_sep hk hR .left (i := 0) (by simp [U, Word.atSide, Side.select]),
    ae_sep hk hR .right (i := 0) (by simp [U, Word.atSide, Side.select])] with t e1 e2 ht
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  filter_upwards [e1 ht.le, e2 ht.le, ae_stt hk hl hr h1 h2 ht', N7_2Fin.ae_facts hk hR]
    with a a1 a2 a3 a4
  have hlt : (t.toNNReal : ℝ≥0∞) < a.life := by rw [a4.2.2.2.2.2 hL]; exact ENNReal.coe_lt_top
  exact ⟨lt_of_le_of_ne a3.1 fun h => a1 hlt (sub_eq_zero.1 h.symm),
    lt_of_le_of_ne a3.2 fun h => a2 hlt (sub_eq_zero.1 h.symm).symm⟩

/-- It is enough to look at Lipschitz functions and all small times. -/
theorem est_of (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    (H : ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 → ∀ M δ : ℝ≥0∞, M ≠ ⊤ → 0 < δ → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ≥0, 0 < t →
      (t : ℝ) < τ → √(t : ℝ) ≤ r₀ ∧ stageLaw k (U l r y) (Sm r₀ t)ᶜ ≤ δ ∧
        (∀ᶠ n in atTop, stageLaw k (U l r (z n)) (Sm r₀ t)ᶜ ≤ δ) ∧
        ∀ (G : ℝ × ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ M.toReal) →
          (∀ x x', |G x - G x'| ≤ L * dist x x') → ∀ᶠ n in atTop,
          ∫⁻ a, ENNReal.ofReal (G (stt t a)) ∂stageLaw k (U l r y) ≤
            ∫⁻ a, ENNReal.ofReal (G (stt t a)) ∂stageLaw k (U l r (z n)) + δ) :
    Est k l r y z := by
  intro r₀ h0 h0' M δ hM hδ
  have hP := isProb_stage hk.1 (ordered_U (α := l) (β := r) h1 h2)
  obtain ⟨τ, hτ, hH⟩ := H r₀ h0 h0' M (δ / 2) hM (ENNReal.half_pos hδ.ne')
  obtain ⟨t', ht0, htb, ht1⟩ := exists_typical_time (ae_int hk hl hr h1 h2) hτ
  obtain ⟨t, rfl⟩ : ∃ t : ℝ≥0, (t : ℝ) = t' := ⟨⟨t', ht0.le⟩, rfl⟩
  have ht : 0 < t := NNReal.coe_pos.1 ht0
  obtain ⟨c1, c2, c3, c4⟩ := hH t ht htb
  have hint := ht1 ht0
  rw [Real.toNNReal_coe] at hint
  have hδ2 : δ / 2 ≤ δ := ENNReal.half_le_self
  refine ⟨t, ht, c1, c2.trans hδ2, hint, c3.mono fun n hn => hn.trans hδ2, fun G hG hGM => ?_⟩
  obtain ⟨g, g0, g1, g2, g3, g4, g5⟩ := exists_lip hG hM hGM
  have hgm : ∀ K, Measurable fun a : Stage => ENNReal.ofReal (g K (stt t a)) := fun K => by
    have : Continuous (g K) := (LipschitzWith.of_dist_le_mul (K := (K : ℝ≥0)) fun a b => by
      rw [Real.dist_eq]; exact_mod_cast g2 K a b).continuous
    exact ((this.measurable.comp (measurable_stt t))).ennreal_ofReal
  have e1 : ∫⁻ a, G (stt t a) ∂stageLaw k (U l r y) =
      ⨆ K, ∫⁻ a, ENNReal.ofReal (g K (stt t a)) ∂stageLaw k (U l r y) := by
    rw [← lintegral_iSup hgm fun K K' hK a => ENNReal.ofReal_le_ofReal (g3 _ hK)]
    exact lintegral_congr fun a => (g5 _).symm
  have hfin : ∫⁻ a, G (stt t a) ∂stageLaw k (U l r y) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM ((lintegral_mono fun a => hGM _).trans ?_)
    rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨K, hK⟩ : ∃ K, ∫⁻ a, G (stt t a) ∂stageLaw k (U l r y) ≤
      ∫⁻ a, ENNReal.ofReal (g K (stt t a)) ∂stageLaw k (U l r y) + δ / 2 := by
    by_cases h0 : ∫⁻ a, G (stt t a) ∂stageLaw k (U l r y) = 0
    · exact ⟨0, by rw [h0]; exact zero_le⟩
    · have h3 := ENNReal.sub_lt_self hfin h0 (ENNReal.half_pos hδ.ne').ne'
      conv_rhs at h3 => rw [e1]
      obtain ⟨K, hK⟩ := lt_iSup_iff.1 h3
      exact ⟨K, tsub_le_iff_right.1 hK.le⟩
  filter_upwards [c4 (g K) K (Nat.cast_nonneg K) (g0 K) (g1 K) (g2 K)] with n hn
  refine hK.trans ((add_le_add hn le_rfl).trans ?_)
  rw [add_assoc, ENNReal.add_halves]
  exact add_le_add (lintegral_mono fun a => g4 K _) le_rfl

/-! ### Functions of the positions as functions of the driver -/

/-- The value of `G` at the positions of the marks that start at `p`. -/
def Gf (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ≥0) (x : Pth) : ℝ :=
  Hf (m := 1) (fun q => G (q.1, q.2.2 0)) p.1 (fun _ => p.2) t x

section Gf

variable {G : ℝ × ℝ → ℝ} {L C : ℝ}

theorem gf_lip (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hL : 0 ≤ L) (a b : ℝ × ℝ × (Fin 1 → ℝ)) :
    |(fun q : ℝ × ℝ × (Fin 1 → ℝ) => G (q.1, q.2.2 0)) a - (fun q => G (q.1, q.2.2 0)) b| ≤ L * dist a b := by
  refine (hG _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [Prod.dist_eq, Prod.dist_eq (x := a), Prod.dist_eq (x := a.2)]
  exact max_le_max le_rfl ((dist_le_pi_dist _ _ 0).trans (le_max_right _ _))

theorem gf_lipF (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hL : 0 ≤ L) (hC : ∀ a, |G a| ≤ C) (p : ℝ × ℝ)
    (t : ℝ≥0) : LipF (Gf G p t) t C (2 * L + 2 * C) :=
  lipF_pos hL (gf_lip hG hL) (fun _ => hC _) _ _ t

theorem gf_near (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hL : 0 ≤ L) (p q : ℝ × ℝ) (t : ℝ≥0) (x : Pth) :
    |Gf G p t x - Gf G q t x| ≤ L * dist p q := by
  refine (gf_lip hG hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have := pstn_near (continuous_rx x) (continuous_rx x) t.coe_nonneg le_rfl
    (fun s _ => by rw [sub_self, abs_zero]) p.1 q.1 (fun _ : Fin 1 => p.2) (fun _ => q.2)
  refine this.trans ?_
  rw [mul_zero, zero_add, Prod.dist_eq]
  exact max_le_max le_rfl ((dist_pi_const_le _ _))

theorem gf_stt (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) (t : ℝ≥0) :
    ∀ᵐ a ∂stageLaw k (U l r y), G (stt t a) = Gf G y t a.W := by
  have hL : (U l r y).legal := legal_U hl hr h1 h2
  have hR := N5_2.ready_of_legal hL
  filter_upwards [N7_2Fin.ae_facts hk hR, ae_stage hk hR] with a a1 hF
  have hlt : (t : ℝ≥0∞) < a.life := by rw [a1.2.2.2.2.2 hL]; exact ENNReal.coe_lt_top
  have e1 := reword_lt hF hlt
  have e3 : a.reword (U l r y) t = U l r (stt t a) := wd_U t a
  rw [e3] at e1
  have h5 : -(stt t a).1 = N6_4Fin.posL a.toDrive.realDriver t (-y.1) := by
    have := congrArg (fun w : Word => (w.left.map Prod.fst).head?) e1
    simpa [U, N7_3Fin.pushed] using this
  have h6 : (stt t a).2 = N6_4Fin.posR a.toDrive.realDriver t y.2 := by
    have := congrArg (fun w : Word => (w.right.map Prod.fst).head?) e1
    simpa [U, N7_3Fin.pushed] using this
  have e2 : rx a.W = a.toDrive.realDriver := rx_eq hF.frozen.1
  unfold Gf Hf pstn
  rw [e2]
  congr 1
  exact Prod.ext (by simp only; linarith) h6

theorem lint_gf (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) (t : ℝ≥0) :
    ∫⁻ a, ENNReal.ofReal (G (stt t a)) ∂stageLaw k (U l r y) =
      ∫⁻ a, ENNReal.ofReal (Gf G y t a.W) ∂stageLaw k (U l r y) :=
  lintegral_congr_ae ((gf_stt (G := G) hk hl hr h1 h2 t).mono fun _ h => congrArg ENNReal.ofReal h)

/-- Convergence of the means of the positions from convergence of the law of the driver. -/
theorem mean_conv (hk : ordinary k) {α β : ℝ} (hα : -2 < α) (hβ : -2 < β) {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ}
    (hq : ∀ n, 0 ≤ (q n).1 ∧ 0 ≤ (q n).2) (hq₀ : 0 ≤ q₀.1 ∧ 0 ≤ q₀.2)
    (H : ∀ (F : Pth → ℝ) (S : ℝ≥0) (C L : ℝ), LipF F S C L →
      Tendsto (fun n => phi k α β F (q n)) atTop (𝓝 (phi k α β F q₀)))
    (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hL : 0 ≤ L) (hG0 : ∀ a, 0 ≤ G a) (hC : ∀ a, G a ≤ C)
    {p : ℕ → ℝ × ℝ} {p₀ : ℝ × ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (t : ℝ≥0) :
    Tendsto (fun n => ∫⁻ a, ENNReal.ofReal (Gf G (p n) t a.W) ∂stageLaw k (U α β (q n))) atTop
      (𝓝 (∫⁻ a, ENNReal.ofReal (Gf G p₀ t a.W) ∂stageLaw k (U α β q₀))) := by
  have hC' : ∀ a, |G a| ≤ C := fun a => by rw [abs_of_nonneg (hG0 a)]; exact hC a
  have h1 := H _ _ _ _ (gf_lipF hG hL hC' p₀ t)
  have hP : ∀ q' : ℝ × ℝ, 0 ≤ q'.1 ∧ 0 ≤ q'.2 → IsProbabilityMeasure (stageLaw k (U α β q')) :=
    fun q' h => isProb_stage hk.1 (legal_U hα hβ h.1 h.2).1
  have hm : ∀ p', Measurable fun a : Stage => Gf G p' t a.W := fun p' =>
    (gf_lipF hG hL hC' p' t).meas.comp measurable_drvOf
  have hi : ∀ p' q' : ℝ × ℝ, 0 ≤ q'.1 ∧ 0 ≤ q'.2 →
      Integrable (fun a : Stage => Gf G p' t a.W) (stageLaw k (U α β q')) := fun p' q' h => by
    have := hP q' h
    exact Integrable.of_bound (hm p').aestronglyMeasurable C (ae_of_all _ fun a => hC' _)
  have e1 : ∀ p' q' : ℝ × ℝ, 0 ≤ q'.1 ∧ 0 ≤ q'.2 → ∫⁻ a, ENNReal.ofReal (Gf G p' t a.W)
      ∂stageLaw k (U α β q') = ENNReal.ofReal (∫ a, Gf G p' t a.W ∂stageLaw k (U α β q')) :=
    fun p' q' h => (ofReal_integral_eq_lintegral_ofReal (hi p' q' h) (ae_of_all _ fun a => hG0 _)).symm
  simp only [fun n => e1 (p n) (q n) (hq n), e1 p₀ q₀ hq₀]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  rw [phi_eq _ (gf_lipF hG hL hC' p₀ t).meas] at h1
  have h2 : Tendsto (fun n => L * dist (p n) p₀) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 hp).const_mul L
  have h3 : Tendsto (fun n => (∫ a, Gf G (p n) t a.W ∂stageLaw k (U α β (q n))) -
      ∫ a, Gf G p₀ t a.W ∂stageLaw k (U α β (q n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h2
    have := hP (q n) (hq n)
    rw [← integral_sub (hi _ _ (hq n)) (hi _ _ (hq n))]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun a => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    exact gf_near hG hL _ _ t _
  have h4 := h3.add h1
  simp only [zero_add] at h4
  refine h4.congr fun n => ?_
  rw [phi_eq _ (gf_lipF hG hL hC' p₀ t).meas]
  ring

end Gf

end IGBlueprint.Lib.N10_3Fin
