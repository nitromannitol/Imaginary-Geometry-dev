import IGBlueprint.Lib.N10_3FinEst

/-!
# Node 10.3: the comparison at the corner along rays and on the axis

`est_ray`: `Est` for the start at the corner, along `ρ n • p` for an interior point `p`.
`est_axis`: `Est` for the start at `(0, b)` with `b > 0`, along interior points. Below the second mark the
word is a word with one mark, which is compared near the root by `transfer`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N8_2Fin
open IGBlueprint.Lib.N7_3Fin (Facts)

variable {k l r : ℝ} {y : ℝ × ℝ} {z : ℕ → ℝ × ℝ}

theorem stageJoin (hk : ordinary k) : StageJoin k := fun _ _ hM hA => N8_1Fin.clause_one hk hM hA

/-- The driver from the corner is small at small times, uniformly along starting points from which the
driver converges in law. -/
theorem corner_small (hk : ordinary k) {α β : ℝ} (hα : -2 < α) (hβ : -2 < β) {q : ℕ → ℝ × ℝ}
    (hq : ∀ n, 0 ≤ (q n).1 ∧ 0 ≤ (q n).2)
    (H : ∀ (F : Pth → ℝ) (S : ℝ≥0) (C L : ℝ), LipF F S C L →
      Tendsto (fun n => phi k α β F (q n)) atTop (𝓝 (phi k α β F (0, 0))))
    {r₀ : ℝ} (h0 : 0 < r₀) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ τ : ℝ≥0, 0 < τ ∧ ∀ t : ℝ≥0, t ≤ τ →
      stageLaw k (U α β (0, 0)) (Sm r₀ t)ᶜ ≤ δ ∧
        ∀ᶠ n in atTop, stageLaw k (U α β (q n)) (Sm r₀ t)ᶜ ≤ δ := by
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ≥0, 0 < η ∧ (η : ℝ≥0∞) ≤ δ := by
    obtain ⟨η, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    exact ⟨η, ENNReal.coe_pos.1 h1, h2.le⟩
  obtain ⟨τ, hτ, hτ'⟩ := exists_time hk hα hβ (η := η * r₀) (by positivity)
  have key : ∀ (q' : ℝ × ℝ) (t : ℝ≥0), 0 ≤ q'.1 ∧ 0 ≤ q'.2 → phi k α β (oA t 1) q' < η * r₀ →
      stageLaw k (U α β q') (Sm r₀ t)ᶜ ≤ δ := fun q' t hq' h => by
    refine (sm_compl hk hα hβ hq'.1 hq'.2 h0 (t := t)).trans (le_trans ?_ hη)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ h0).2 h.le)
  refine ⟨τ, hτ, fun t ht => ⟨key _ t ⟨le_rfl, le_rfl⟩ (hτ' t ht), ?_⟩⟩
  filter_upwards [(H _ _ _ _ (lipF_oA (T := t) (h := 1) (by simp))).eventually (gt_mem_nhds (hτ' t ht))]
    with n hn using key _ t (hq n) hn

/-- **Along a ray to the corner.** -/
theorem est_ray (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Est k l r (0, 0) fun n => (ρ n * p.1, ρ n * p.2) := by
  have hq : ∀ n, 0 ≤ (ρ n * p.1, ρ n * p.2).1 ∧ 0 ≤ (ρ n * p.1, ρ n * p.2).2 := fun n =>
    ⟨(mul_pos (hρ0 n) h1).le, (mul_pos (hρ0 n) h2).le⟩
  have H : ∀ (F : Pth → ℝ) (S : ℝ≥0) (C L : ℝ), LipF F S C L →
      Tendsto (fun n => phi k l r F (ρ n * p.1, ρ n * p.2)) atTop (𝓝 (phi k l r F (0, 0))) :=
    fun F S C L hF => phi_ray_tendsto hk (stageJoin hk) hl hr hF h1 h2 hρ0 hρ
  refine est_of hk hl hr le_rfl le_rfl fun r₀ h0 h0' M δ hM hδ => ?_
  obtain ⟨τ, hτ, hτ'⟩ := corner_small hk hl hr hq H h0 hδ
  refine ⟨min τ (r₀ ^ 2), lt_min hτ (by positivity), fun t ht htb => ?_⟩
  have htτ : t ≤ τ := NNReal.coe_le_coe.1 (htb.le.trans (min_le_left _ _))
  obtain ⟨c1, c2⟩ := hτ' t htτ
  refine ⟨Real.sqrt_le_iff.2 ⟨h0.le, htb.le.trans (min_le_right _ _)⟩, c1, c2, fun G L hL g0 g1 g2 => ?_⟩
  have hp : Tendsto (fun n => (ρ n * p.1, ρ n * p.2)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have e1 := hρ.mul_const p.1
    have e2 := hρ.mul_const p.2
    rw [zero_mul] at e1 e2
    exact e1.prodMk_nhds e2
  have h3 := mean_conv hk hl hr hq ⟨le_rfl, le_rfl⟩ H g2 hL g0 g1 hp t
  have hP := isProb_stage hk.1 (legal_U (y := (0, 0)) hl hr le_rfl le_rfl).1
  have hfin : ∫⁻ a, ENNReal.ofReal (Gf G (0, 0) t a.W) ∂stageLaw k (U l r (0, 0)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM ((lintegral_mono fun a => ENNReal.ofReal_le_of_le_toReal (g1 _)).trans ?_)
    rw [lintegral_const, measure_univ, mul_one]
  rw [lint_gf hk hl hr le_rfl le_rfl]
  have h4 := ENNReal.tendsto_nhds hfin |>.1 h3 δ hδ
  filter_upwards [h4] with n hn
  rw [lint_gf hk hl hr (hq n).1 (hq n).2]
  exact tsub_le_iff_right.1 hn.1

/-! ### On the axis -/

theorem cum_U (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) (s : Side) (q : ℝ) : (U l r y).cum s q =
    match s with | .left => if y.1 ≤ q then l else 0 | .right => if y.2 ≤ q then r else 0 := by
  cases s
  · change (∑ i : Fin 1, if |([(-y.1, l)].get i).1| ≤ q then ([(-y.1, l)].get i).2 else 0) = _
    rw [Fin.sum_univ_one]
    show (if |-y.1| ≤ q then l else 0) = _
    rw [abs_neg, abs_of_nonneg h1]
  · change (∑ i : Fin 1, if |([(y.2, r)].get i).1| ≤ q then ([(y.2, r)].get i).2 else 0) = _
    rw [Fin.sum_univ_one]
    show (if |y.2| ≤ q then r else 0) = _
    rw [abs_of_nonneg h2]

theorem mass_U (y y' : ℝ × ℝ) : massTot (U l r y) (U l 0 y') = |l| + |r| + |l| := by
  simp [massTot, absMass_eq, U]

/-- **On the axis.** -/
theorem est_axis (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {b : ℝ} (hb : 0 < b)
    (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 (0, b))) : Est k l r (0, b) z := by
  have h02 : (-2 : ℝ) < 0 := by norm_num
  have hz1 : Tendsto (fun n => (z n).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hzt
  have hz2 : Tendsto (fun n => (z n).2) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hzt
  have hq : ∀ n, 0 ≤ ((z n).1, (0 : ℝ)).1 ∧ 0 ≤ ((z n).1, (0 : ℝ)).2 := fun n => ⟨(hz n).1.le, le_rfl⟩
  have H : ∀ (F : Pth → ℝ) (S : ℝ≥0) (C L : ℝ), LipF F S C L →
      Tendsto (fun n => phi k l 0 F ((z n).1, 0)) atTop (𝓝 (phi k l 0 F (0, 0))) :=
    fun F S C L hF => phi_axis_tendsto hk (stageJoin hk) hl h02 hF (fun n => (hz n).1) hz1
  refine est_of hk hl hr le_rfl hb.le fun r₀ h0 h0' M δ hM hδ => ?_
  -- the constants
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ (2 * η ≤ δ ∧ 6 * (M * η) + η ≤ δ) := by
    have h1 : Tendsto (fun η : ℝ≥0∞ => 6 * (M * η) + η) (𝓝 0) (𝓝 (6 * (M * 0) + 0)) := by
      refine (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul tendsto_id (.inr hM))
        (.inr (by norm_num))).add tendsto_id
    have h2 : Tendsto (fun η : ℝ≥0∞ => 2 * η) (𝓝 0) (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul tendsto_id (.inr (by norm_num))
    simp only [mul_zero, add_zero] at h1 h2
    obtain ⟨η, h3, h4⟩ := (((h2.eventually (gt_mem_nhds hδ)).and
      (h1.eventually (gt_mem_nhds hδ))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ≥0∞) ∈ 𝓝[>] 0)).exists
    exact ⟨η, h4, h3.1.le, h3.2.le⟩
  set S : ℝ := |l| + |r| + |l| with hS
  set X : ℝ := b / 2 with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  obtain ⟨R, ⟨hR1, hR2⟩, hR⟩ := (((terr_tendsto k S X).eventually (gt_mem_nhds hη0)).and
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < X / 10 by positivity)))).and
      self_mem_nhdsWithin |>.exists
  have hR0 : 0 < R := hR
  have hRX : 10 * R ≤ X := by have : R ≤ X / 10 := hR2; linarith
  set r₁ : ℝ := min r₀ (R / 40) with hr₁
  have hr10 : 0 < r₁ := by rw [hr₁]; positivity
  have hr1a : r₁ ≤ r₀ := min_le_left _ _
  have hr1b : r₁ < 1 := hr1a.trans_lt h0'
  have hr1c : r₁ ≤ R / 40 := min_le_right _ _
  obtain ⟨τ, hτ, hτ'⟩ := corner_small hk hl h02 hq H hr10 hη0
  refine ⟨min τ (r₁ ^ 2), lt_min hτ (by positivity), fun t ht htb => ?_⟩
  have htτ : t ≤ τ := NNReal.coe_le_coe.1 (htb.le.trans (min_le_left _ _))
  have hst : √(t : ℝ) ≤ r₁ := Real.sqrt_le_iff.2 ⟨hr10.le, htb.le.trans (min_le_right _ _)⟩
  have hrR : 24 * r₁ + 8 * √(t : ℝ) < R := by linarith
  obtain ⟨c1, c2⟩ := hτ' t htτ
  have hsub : (Sm r₀ t)ᶜ ⊆ (Sm r₁ t)ᶜ := compl_subset_compl.2 fun a ha => le_trans ha hr1a
  have hsub2 : (Sm r₁ t)ᶜ ⊆ ({a | (t : ℝ≥0∞) < a.life} ∩ Sm r₁ t)ᶜ :=
    compl_subset_compl.2 inter_subset_right
  have hcum : ∀ w : ℝ × ℝ, 0 ≤ w.1 → X ≤ w.2 → ∀ s q, 0 ≤ q → q < X →
      (U l r w).cum s q = (U l 0 (w.1, 0)).cum s q := fun w hw1 hw2 s q hq0 hqX => by
    rw [cum_U hw1 (hX0.le.trans hw2), cum_U (y := (w.1, 0)) hw1 le_rfl]
    cases s
    · rfl
    · simp only [ite_self]
      rw [ite_eq_right (by linarith)]
  -- the comparison near the root for one starting point
  have key : ∀ w : ℝ × ℝ, 0 ≤ w.1 → X ≤ w.2 → stageLaw k (U l 0 (w.1, 0)) (Sm r₁ t)ᶜ ≤ η →
      stageLaw k (U l r w) (Sm r₁ t)ᶜ ≤ 2 * η ∧
      ∀ (G : ℝ × ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ M.toReal) →
        (∀ x x', |G x - G x'| ≤ L * dist x x') →
          ∫⁻ a, ENNReal.ofReal (Gf G w t a.W) ∂stageLaw k (U l r w) ≤
            ∫⁻ a, ENNReal.ofReal (Gf G w t a.W) ∂stageLaw k (U l 0 (w.1, 0)) + 4 * (M * η) ∧
          ∫⁻ a, ENNReal.ofReal (Gf G w t a.W) ∂stageLaw k (U l 0 (w.1, 0)) ≤
            ∫⁻ a, ENNReal.ofReal (Gf G w t a.W) ∂stageLaw k (U l r w) + 2 * (M * η) := by
    intro w hw1 hw2 hsm
    have hR' := N5_2.ready_of_legal (legal_U hl hr hw1 (hX0.le.trans hw2))
    have hLv := legal_U (y := (w.1, 0)) hl h02 hw1 le_rfl
    have hm := mass_U (l := l) (r := r) w (w.1, 0)
    have hterr : terr k (massTot (U l r w) (U l 0 (w.1, 0))) R X +
        stageLaw k (U l 0 (w.1, 0)) (Sm r₁ t)ᶜ ≤ 2 * η := by
      rw [hm, two_mul]; exact add_le_add hR1.le hsm
    have h3 := (transfer hk hR' hLv hR0 hRX (hcum w hw1 hw2) (t := t) hr1b hrR (G := fun _ => 0)
      measurable_const (C := 0) (fun _ => le_rfl) fun _ _ _ _ _ => rfl).2.2.trans hterr
    refine ⟨(measure_mono hsub2).trans h3, fun G L hL g0 g1 g2 => ?_⟩
    have hC : ∀ a, |G a| ≤ M.toReal := fun a => by rw [abs_of_nonneg (g0 a)]; exact g1 a
    have hF := gf_lipF g2 hL hC w t
    have hb : ∀ x, ENNReal.ofReal (Gf G w t x) ≤ M := fun x => ENNReal.ofReal_le_of_le_toReal (g1 _)
    obtain ⟨e1, e2, -⟩ := transfer hk hR' hLv hR0 hRX (hcum w hw1 hw2) (t := t) hr1b hrR
      (G := fun x => ENNReal.ofReal (Gf G w t x)) hF.meas.ennreal_ofReal (C := M) hb
      fun x x' hx hx' h => by
        rw [show Gf G w t x = Gf G w t x' from Hf_congr hL (gf_lip g2 hL) (fun _ => hC _) hx hx' h]
    have hMt : M * (terr k (massTot (U l r w) (U l 0 (w.1, 0))) R X +
        stageLaw k (U l 0 (w.1, 0)) (Sm r₁ t)ᶜ) ≤ 2 * (M * η) := by
      rw [show 2 * (M * η) = M * (2 * η) by ring]; exact mul_le_mul_right hterr M
    set A : Set Stage := {a | (t : ℝ≥0∞) < a.life} ∩ Sm r₁ t with hA
    have hAm : MeasurableSet A := (measurableSet_late t).inter (measurableSet_sm r₁ t)
    refine ⟨?_, e2.trans (add_le_add (setLIntegral_le_lintegral _ _) hMt)⟩
    rw [← lintegral_add_compl _ hAm]
    have h5 : ∫⁻ a in Aᶜ, ENNReal.ofReal (Gf G w t a.W) ∂stageLaw k (U l r w) ≤ 2 * (M * η) := by
      refine (lintegral_mono fun a => hb _).trans ?_
      rw [setLIntegral_const, show 2 * (M * η) = M * (2 * η) by ring]
      exact mul_le_mul_right h3 M
    refine (add_le_add (e1.trans (add_le_add le_rfl hMt)) h5).trans (le_of_eq ?_)
    ring
  obtain ⟨d1, d2⟩ := key (0, b) le_rfl (by rw [hX]; linarith) c1
  have hev : ∀ᶠ n in atTop, X ≤ (z n).2 :=
    (hz2.eventually (lt_mem_nhds (show X < b by rw [hX]; linarith))).mono fun n h => h.le
  refine ⟨hst.trans hr1a, (measure_mono hsub).trans (d1.trans hη.1), ?_, fun G L hL g0 g1 g2 => ?_⟩
  · filter_upwards [hev, c2] with n h1 h2
    exact (measure_mono hsub).trans ((key (z n) (hz n).1.le h1 h2).1.trans hη.1)
  · have h3 := mean_conv hk hl h02 hq ⟨le_rfl, le_rfl⟩ H g2 hL g0 g1 hzt t
    have hP := isProb_stage hk.1 (legal_U (y := (0, 0)) hl h02 le_rfl le_rfl).1
    have hfin : ∫⁻ a, ENNReal.ofReal (Gf G (0, b) t a.W) ∂stageLaw k (U l 0 (0, 0)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hM
        ((lintegral_mono fun a => ENNReal.ofReal_le_of_le_toReal (g1 _)).trans ?_)
      rw [lintegral_const, measure_univ, mul_one]
    have h4 := ENNReal.tendsto_nhds hfin |>.1 h3 η hη0
    rw [lint_gf hk hl hr le_rfl hb.le]
    filter_upwards [hev, c2, h4] with n h1 h2 hn
    rw [lint_gf hk hl hr (hz n).1.le (hz n).2.le]
    have e1 := (d2 G L hL g0 g1 g2).1
    have e2 := ((key (z n) (hz n).1.le h1 h2).2 G L hL g0 g1 g2).2
    have e3 := tsub_le_iff_right.1 hn.1
    refine e1.trans ((add_le_add (e3.trans (add_le_add e2 le_rfl)) le_rfl).trans ?_)
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl hη.2)
    ring

end IGBlueprint.Lib.N10_3Fin
