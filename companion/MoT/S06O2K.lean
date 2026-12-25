import MoT.S06O2N

/-!
# O2, part K: the variance of a pairing with `f(x) q(y)` for a kernel with logarithmic singularities
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O2

/-- A covariance kernel on the strip as in the text, after (6.3): logarithmic size, and four-term differences
in the horizontal variables which are of Hölder type, with a loss at the edges and at the diagonal of the
vertical variables. The constant grows linearly, resp. exponentially, in `|x|`. -/
structure Rough (K : ℂ → ℂ → ℝ) (C θ : ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  one_le : 1 ≤ C
  pos : 0 < θ
  le_one : θ ≤ 1
  size : ∀ R : ℝ, 1 ≤ R → ∀ t t' : ℝ, |t| ≤ R → |t'| ≤ R → ∀ p ∈ Sq, p.1 ≠ p.2 →
    |K (pt2 t p.1) (pt2 t' p.2)| ≤ C * R * uu p.1 p.2 ^ (-(1 / 8) : ℝ)
  incr : ∀ R : ℝ, 1 ≤ R → ∀ a a' b b' : ℝ, |a| ≤ R → |a'| ≤ R → |b| ≤ R → |b'| ≤ R →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → |a - a'| ≤ τ → |b - b'| ≤ τ → ∀ p ∈ Sq, p.1 ≠ p.2 →
    |K (pt2 a p.1) (pt2 b p.2) - K (pt2 a' p.1) (pt2 b p.2) - (K (pt2 a p.1) (pt2 b' p.2) - K (pt2 a' p.1) (pt2 b' p.2))| ≤
      C * Real.exp (C * R) * τ ^ θ * uu p.1 p.2 ^ (-(1 / 8) : ℝ)

/-! ## One horizontal variable -/

theorem bump_supp {s : ℝ} (hs : bump.normed volume s ≠ 0) : 0 < s ∧ s < 1 := by
  have h1 : s ∈ Function.support (bump.normed volume) := hs
  rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
  have h2 : bump.rOut = 1 / 4 := rfl
  rw [h2] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem rho_change (a : ℕ) (x : ℝ) (G : ℝ → ℝ) :
    ∫ t, rho a (x - t) * G t = ∫ s, bump.normed volume s * G (x - (2 ^ a)⁻¹ * s) := by
  rw [← integral_sub_left_eq_self (fun t => rho a (x - t) * G t) volume x]
  simp only [sub_sub_cancel]
  have h := Measure.integral_comp_mul_left (fun s => bump.normed volume s * G (x - (2 ^ a)⁻¹ * s)) ((2 : ℝ) ^ a)
  have h0 : (0 : ℝ) < 2 ^ a := by positivity
  rw [abs_of_pos (inv_pos.2 h0), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ h0.ne'] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  show rho a s * G (x - s) = 2 ^ a * (bump.normed volume (2 ^ a * s) * G (x - (2 ^ a)⁻¹ * (2 ^ a * s)))
  rw [inv_mul_cancel_left₀ h0.ne']; unfold rho; ring

/-- The point of the average. -/
theorem pt_mem {a : ℕ} {x R s : ℝ} (hx : |x| + 1 ≤ R) (hs : 0 < s ∧ s < 1) : |x - (2 ^ a)⁻¹ * s| ≤ R := by
  have h1 : ((2 : ℝ) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h2 : (0 : ℝ) ≤ (2 ^ a)⁻¹ := by positivity
  have h3 : (2 ^ a)⁻¹ * s ≤ 1 := (mul_le_of_le_one_left hs.1.le h1).trans hs.2.le
  have h4 : 0 ≤ (2 ^ a)⁻¹ * s := mul_nonneg h2 hs.1.le
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h4]; linarith)

section
variable {G : ℝ → ℝ} {R B B' : ℝ}

theorem bump_int (hG : Measurable G) (hB' : ∀ t, |t| ≤ R → |G t| ≤ B') {a : ℕ} {x : ℝ} (hx : |x| + 1 ≤ R) :
    Integrable fun s => bump.normed volume s * G (x - (2 ^ a)⁻¹ * s) := by
  refine Integrable.mono' (bump.integrable_normed.mul_const B')
    (bump.continuous_normed.measurable.mul (hG.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [norm_mul, Real.norm_of_nonneg (bump.nonneg_normed s), Real.norm_eq_abs]
  by_cases h0 : bump.normed volume s = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hB' _ (pt_mem hx (bump_supp h0))) (bump.nonneg_normed s)

theorem bump_avg_le {H : ℝ → ℝ} (hH : ∀ s, 0 < s ∧ s < 1 → |H s| ≤ B) :
    |∫ s, bump.normed volume s * H s| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (bump.integrable_normed.mul_const B) (ae_of_all _ fun s => ?_)).trans
    (by rw [integral_mul_const, bump.integral_normed, one_mul])
  rw [norm_mul, Real.norm_of_nonneg (bump.nonneg_normed s), Real.norm_eq_abs]
  by_cases h0 : bump.normed volume s = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hH s (bump_supp h0)) (bump.nonneg_normed s)

theorem avg_le {a : ℕ} {x : ℝ} (hx : |x| + 1 ≤ R) (hB : ∀ t, |t| ≤ R → |G t| ≤ B) :
    |∫ t, rho a (x - t) * G t| ≤ B := by
  rw [rho_change]
  exact bump_avg_le fun s hs => hB _ (pt_mem hx hs)

/-- The difference of two averages. -/
def dif (a b : ℕ) (x x' t : ℝ) : ℝ := rho a (x - t) - rho b (x' - t)

theorem hor_dif (a b : ℕ) (x x' : ℝ) : Hor (dif a b x x') := ((fam_rho a).hor x).sub ((fam_rho b).hor x')

theorem dif_le (hG : Measurable G) (hB' : ∀ t, |t| ≤ R → |G t| ≤ B') {a b : ℕ} {x x' : ℝ} (hx : |x| + 1 ≤ R)
    (hx' : |x'| + 1 ≤ R)
    (hB : ∀ s, 0 < s ∧ s < 1 → |G (x - (2 ^ a)⁻¹ * s) - G (x' - (2 ^ b)⁻¹ * s)| ≤ B) :
    |∫ t, dif a b x x' t * G t| ≤ B := by
  have hi : ∀ (a : ℕ) (x : ℝ), |x| + 1 ≤ R → Integrable fun t => rho a (x - t) * G t := fun a x hx => by
    refine Integrable.mono' (g := fun t => rho a (x - t) * B') ?_
      (((rho_smooth a).continuous.measurable.comp (measurable_const.sub measurable_id)).mul hG).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    · exact ((integrable_rho a).comp_sub_left x).mul_const B'
    · rw [norm_mul, Real.norm_of_nonneg (rho_nonneg _ _), Real.norm_eq_abs]
      by_cases h0 : rho a (x - t) = 0
      · rw [h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left (hB' _ ?_) (rho_nonneg _ _)
        have h1 := rho_supp_le a h0
        have h2 := abs_sub_abs_le_abs_sub t x
        rw [abs_sub_comm, abs_of_pos h1.1] at h2
        linarith
  have h1 : ∫ t, dif a b x x' t * G t =
      ∫ s, bump.normed volume s * (G (x - (2 ^ a)⁻¹ * s) - G (x' - (2 ^ b)⁻¹ * s)) := by
    simp only [dif, sub_mul, mul_sub]
    rw [integral_sub (hi a x hx) (hi b x' hx'), rho_change, rho_change,
      ← integral_sub (bump_int hG hB' hx) (bump_int hG hB' hx')]
  rw [h1]
  exact bump_avg_le hB

end

/-! ## Two horizontal variables -/

section
variable {K : ℂ → ℂ → ℝ} {C θ : ℝ}

/-- The horizontal double integral. -/
def inner2 (K : ℂ → ℂ → ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t, f t * ∫ t', f t' * K (pt2 t p.1) (pt2 t' p.2)

theorem Rough.meas2 (hK : Rough K C θ) (p : ℝ × ℝ) : Measurable fun s : ℝ × ℝ => K (pt2 s.1 p.1) (pt2 s.2 p.2) :=
  hK.meas.comp ((continuous_pt2.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
    (continuous_pt2.measurable.comp (measurable_snd.prodMk measurable_const)))

theorem Rough.inner_avg (hK : Rough K C θ) (a : ℕ) {x R : ℝ} (hR : 1 ≤ R) (hx : |x| + 1 ≤ R) {p : ℝ × ℝ} (hp : p ∈ Sq)
    (hne : p.1 ≠ p.2) : |inner2 K (fun t => rho a (x - t)) p| ≤ C * R * uu p.1 p.2 ^ (-(1 / 8) : ℝ) :=
  avg_le hx fun t ht => avg_le hx fun t' ht' => hK.size R hR t t' ht ht' p hp hne

theorem Rough.inner_dif (hK : Rough K C θ) (a b : ℕ) {x x' R τ : ℝ} (hR : 1 ≤ R) (hx : |x| + 1 ≤ R) (hx' : |x'| + 1 ≤ R)
    (hτ : |x - x'| + |((2 : ℝ) ^ a)⁻¹ - (2 ^ b)⁻¹| ≤ τ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2) :
    |inner2 K (dif a b x x') p| ≤ C * Real.exp (C * R) * τ ^ θ * uu p.1 p.2 ^ (-(1 / 8) : ℝ) := by
  set f := dif a b x x'
  set g : ℝ → ℝ → ℝ := fun t t' => K (pt2 t p.1) (pt2 t' p.2)
  set B₀ := C * R * uu p.1 p.2 ^ (-(1 / 8) : ℝ)
  have hm := hK.meas2 p
  have hg1 : ∀ t, Measurable (g t) := fun t => hm.comp (measurable_const.prodMk measurable_id)
  have hb : ∀ t t', |t| ≤ R → |t'| ≤ R → |g t t'| ≤ B₀ := fun t t' h h' => hK.size R hR t t' h h' p hp hne
  have hdist : ∀ s, 0 < s ∧ s < 1 → |(x - (2 ^ a)⁻¹ * s) - (x' - (2 ^ b)⁻¹ * s)| ≤ τ := fun s hs => by
    have e : (x - (2 ^ a)⁻¹ * s) - (x' - (2 ^ b)⁻¹ * s) = (x - x') - (((2 : ℝ) ^ a)⁻¹ - (2 ^ b)⁻¹) * s := by ring
    rw [e]
    refine (abs_sub _ _).trans (le_trans ?_ hτ)
    rw [abs_mul, abs_of_pos hs.1]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hs.2.le) _
  have hfi : ∀ t, |t| ≤ R → Integrable fun t' => f t' * g t t' := fun t ht => by
    have hf := hor_dif a b x x'
    refine Integrable.mono' (g := fun t' => |f t'| * B₀)
      ((hf.smooth.continuous.integrable_of_hasCompactSupport hf.cpt).abs.mul_const _)
      (hf.smooth.continuous.measurable.mul (hg1 t)).aestronglyMeasurable (ae_of_all _ fun t' => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h0 : f t' = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hb t t' ht ?_) (abs_nonneg _)
      have key : ∀ (a : ℕ) (x : ℝ), |x| + 1 ≤ R → rho a (x - t') ≠ 0 → |t'| ≤ R := fun a x hx h => by
        have h1 := rho_supp_le a h
        have h2 := abs_sub_abs_le_abs_sub t' x
        rw [abs_sub_comm, abs_of_pos h1.1] at h2
        linarith
      by_cases h1 : rho a (x - t') = 0
      · refine key b x' hx' fun h2 => h0 ?_
        show rho a (x - t') - rho b (x' - t') = 0
        rw [h1, h2, sub_zero]
      · exact key a x hx h1
  have hGm : Measurable fun t => ∫ t', f t' * g t t' := by
    have h1 : Measurable fun s : ℝ × ℝ => f s.2 * g s.1 s.2 :=
      ((hor_dif a b x x').smooth.continuous.measurable.comp measurable_snd).mul hm
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hGb : ∀ t, |t| ≤ R → |∫ t', f t' * g t t'| ≤ (∫ t', |f t'|) * B₀ := fun t ht => by
    have hf := hor_dif a b x x'
    have hR0 : (0 : ℝ) ≤ R := by linarith
    have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hb 0 0 (by simpa using hR0) (by simpa using hR0))
    rw [← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hf.smooth.continuous.integrable_of_hasCompactSupport hf.cpt).abs.mul_const _)
      (ae_of_all _ fun t' => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h0 : f t' = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hb t t' ht ?_) (abs_nonneg _)
      have key : ∀ (a : ℕ) (x : ℝ), |x| + 1 ≤ R → rho a (x - t') ≠ 0 → |t'| ≤ R := fun a x hx h => by
        have h1 := rho_supp_le a h
        have h2 := abs_sub_abs_le_abs_sub t' x
        rw [abs_sub_comm, abs_of_pos h1.1] at h2
        linarith
      by_cases h1 : rho a (x - t') = 0
      · refine key b x' hx' fun h2 => h0 ?_
        show rho a (x - t') - rho b (x' - t') = 0
        rw [h1, h2, sub_zero]
      · exact key a x hx h1
  refine dif_le (G := fun t => ∫ t', f t' * g t t') hGm hGb hx hx' fun s hs => ?_
  have h1 := pt_mem (a := a) hx hs
  have h2 := pt_mem (a := b) hx' hs
  rw [← integral_sub (hfi _ h1) (hfi _ h2)]
  simp_rw [← mul_sub]
  refine dif_le (G := fun t' => g (x - (2 ^ a)⁻¹ * s) t' - g (x' - (2 ^ b)⁻¹ * s) t') (B' := B₀ + B₀)
    ((hg1 _).sub (hg1 _)) (fun t' ht' => (abs_sub _ _).trans (add_le_add (hb _ _ h1 ht') (hb _ _ h2 ht'))) hx hx'
    fun s' hs' => ?_
  exact hK.incr R hR _ _ _ _ h1 h2 (pt_mem hx hs') (pt_mem hx' hs') τ hτ0 hτ1 (hdist s hs) (hdist s' hs') p hp hne

/-! ## The full pairing -/

/-- `((y, y'), (t, t')) ↦ ((t, y), (t', y'))` preserves the volume. -/
theorem mp_comm4 : MeasurePreserving
    (fun r : (ℝ × ℝ) × (ℝ × ℝ) => ((r.2.1, r.1.1), (r.2.2, r.1.2))) (volume.prod volume) (volume.prod volume) := by
  have h1 : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → _) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have a1 := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ)
  have a2 := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm
  have a3 : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ))
      (volume : Measure ((ℝ × ℝ) × ℝ)) volume :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id _)
  have a4 := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  have a5 := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ)).symm
  have b : MeasurePreserving (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.prodAssoc ∘ Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ) ∘
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm)) (volume : Measure (ℝ × (ℝ × (ℝ × ℝ)))) volume :=
    (MeasurePreserving.id _).prod (a4.comp (a3.comp a2))
  exact a5.comp (b.comp (a1.comp h1))

/-- The integrand in the order: vertical variables, horizontal variables. -/
def integrand (K : ℂ → ℂ → ℝ) (f q : ℝ → ℝ) (r : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  K (pt2 r.2.1 r.1.1) (pt2 r.2.2 r.1.2) * (f r.2.1 * q r.1.1) * (f r.2.2 * q r.1.2)

theorem ver_off {q : ℝ → ℝ} (hq : Ver q) {y : ℝ} (hy : y ∉ Ioo 0 π) : q y = 0 := by
  obtain ⟨a, ha, h⟩ := hq.edge
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
  exact h y (hy.imp (fun h => by linarith) fun h => by linarith)

theorem Rough.integrable (hK : Rough K C θ) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) (hq1 : Thin q 1) {R : ℝ} (hR : 1 ≤ R)
    (hfR : ∀ t, f t ≠ 0 → |t| ≤ R) : Integrable (integrand K f q) (volume.prod volume) := by
  have hf1 : Integrable f := hf.smooth.continuous.integrable_of_hasCompactSupport hf.cpt
  have hfm := hf.smooth.continuous.measurable
  have hqm := hq.smooth.continuous.measurable
  have hF2 : Integrable (fun s : ℝ × ℝ => |f s.1| * |f s.2|) (volume.prod volume) := hf1.abs.mul_prod hf1.abs
  have hF1 : Integrable (Sq.indicator fun p : ℝ × ℝ => C * R * uu p.1 p.2 ^ (-(1 / 4) : ℝ)) :=
    (integrable_indicator_iff measurableSet_Sq).2 (integrableOn_uu.const_mul _)
  refine Integrable.mono' (hF1.mul_prod hF2) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul (Measurable.mul (hK.meas.comp (Measurable.prodMk ?_ ?_)) ?_) ?_
    · exact continuous_pt2.measurable.comp (measurable_snd.fst.prodMk measurable_fst.fst)
    · exact continuous_pt2.measurable.comp (measurable_snd.snd.prodMk measurable_fst.snd)
    · exact (hfm.comp measurable_snd.fst).mul (hqm.comp measurable_fst.fst)
    · exact (hfm.comp measurable_snd.snd).mul (hqm.comp measurable_fst.snd)
  · have h0 : ∀ᵐ r ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))), r.1.1 ≠ r.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae ae_offdiag
    filter_upwards [h0] with r hne
    by_cases hp : r.1 ∈ Sq
    · by_cases h1 : f r.2.1 = 0
      · simp [integrand, h1]
      by_cases h2 : f r.2.2 = 0
      · simp [integrand, h2]
      have h3 := hK.size R hR _ _ (hfR _ h1) (hfR _ h2) r.1 hp hne
      have h4 := thin_le one_pos hq1 hp hne
      rw [Real.one_rpow, one_mul] at h4
      have hCR : 0 ≤ C * R := mul_nonneg (by linarith [hK.one_le]) (by linarith)
      simp only [integrand, indicator_of_mem hp, norm_mul, Real.norm_eq_abs]
      calc |K (pt2 r.2.1 r.1.1) (pt2 r.2.2 r.1.2)| * (|f r.2.1| * |q r.1.1|) * (|f r.2.2| * |q r.1.2|)
          = |K (pt2 r.2.1 r.1.1) (pt2 r.2.2 r.1.2)| * (|q r.1.1| * |q r.1.2|) * (|f r.2.1| * |f r.2.2|) := by ring
        _ ≤ C * R * uu r.1.1 r.1.2 ^ (-(1 / 8) : ℝ) * (|q r.1.1| * |q r.1.2|) * (|f r.2.1| * |f r.2.2|) := by gcongr
        _ = C * R * (|q r.1.1| * |q r.1.2| * uu r.1.1 r.1.2 ^ (-(1 / 8) : ℝ)) * (|f r.2.1| * |f r.2.2|) := by ring
        _ ≤ _ := by gcongr
    · have h1 : q r.1.1 = 0 ∨ q r.1.2 = 0 := by
        rw [Sq, mem_prod, not_and_or] at hp
        exact hp.imp (ver_off hq) (ver_off hq)
      rw [indicator_of_notMem hp, zero_mul]
      rcases h1 with h1 | h1 <;> simp [integrand, h1]

theorem Rough.pair_eq (hK : Rough K C θ) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) (hq1 : Thin q 1) {R : ℝ} (hR : 1 ≤ R)
    (hfR : ∀ t, f t ≠ 0 → |t| ≤ R) :
    S03F1.pair K (prodTest f q) (prodTest f q) = ∫ p in Sq, q p.1 * q p.2 * inner2 K f p := by
  have hi := hK.integrable hf hq hq1 hR hfR
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r =>
    K (pt2 r.1.1 r.1.2) (pt2 r.2.1 r.2.2) * (f r.1.1 * q r.1.2) * (f r.2.1 * q r.2.2)
  let e : (ℝ × ℝ) × (ℝ × ℝ) ≃ (ℝ × ℝ) × (ℝ × ℝ) :=
    ⟨fun r => ((r.2.1, r.1.1), (r.2.2, r.1.2)), fun r => ((r.1.2, r.2.2), (r.1.1, r.2.1)), fun _ => rfl, fun _ => rfl⟩
  have he : MeasurableEmbedding e := (MeasurableEquiv.mk e (by unfold e; dsimp; fun_prop) (by unfold e; dsimp; fun_prop)).measurableEmbedding
  have hH : Integrable H (volume.prod volume) := (mp_comm4.integrable_comp_emb he).1 hi
  have h1 : S03F1.pair K (prodTest f q) (prodTest f q) = ∫ r, H r ∂(volume.prod volume) := by
    rw [integral_prod _ hH]
    unfold S03F1.pair
    rw [integral_complex]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ∫ w, K (pt2 p.1 p.2) w * prodTest f q (pt2 p.1 p.2) * prodTest f q w = _
    rw [integral_complex]
    refine integral_congr_ae (ae_of_all _ fun p' => ?_)
    simp only [prodTest_apply hf hq]; rfl
  rw [h1, ← mp_comm4.integral_comp he]
  show ∫ r, integrand K f q r ∂(volume.prod volume) = _
  rw [integral_prod _ hi, ← integral_indicator measurableSet_Sq]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae, ae_offdiag] with p hp hne
  by_cases hpS : p ∈ Sq
  · rw [indicator_of_mem hpS]
    by_cases hz : q p.1 * q p.2 = 0
    · rw [hz, zero_mul]
      refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
      show K _ _ * (f s.1 * q p.1) * (f s.2 * q p.2) = 0
      rw [show K (pt2 s.1 p.1) (pt2 s.2 p.2) * (f s.1 * q p.1) * (f s.2 * q p.2) =
        K (pt2 s.1 p.1) (pt2 s.2 p.2) * f s.1 * f s.2 * (q p.1 * q p.2) by ring, hz, mul_zero]
    · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hp ⊢
      rw [integral_prod _ hp]
      unfold inner2
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show ∫ t', K (pt2 t p.1) (pt2 t' p.2) * (f t * q p.1) * (f t' * q p.2) = _
      show _ = q p.1 * q p.2 * (f t * ∫ t', f t' * K (pt2 t p.1) (pt2 t' p.2))
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t' => ?_)
      show K (pt2 t p.1) (pt2 t' p.2) * (f t * q p.1) * (f t' * q p.2) = _
      ring
  · rw [indicator_of_notMem hpS]
    have h1 : q p.1 = 0 ∨ q p.2 = 0 := by
      rw [Sq, mem_prod, not_and_or] at hpS
      exact hpS.imp (ver_off hq) (ver_off hq)
    refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
    rcases h1 with h1 | h1 <;> simp [integrand, h1]

/-- **The variance bound.** -/
theorem Rough.pair_le (hK : Rough K C θ) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hqe : Thin q e) {R : ℝ} (hR : 1 ≤ R) (hfR : ∀ t, f t ≠ 0 → |t| ≤ R) {B : ℝ} (hB : 0 ≤ B)
    (hN : ∀ p ∈ Sq, p.1 ≠ p.2 → |inner2 K f p| ≤ B * uu p.1 p.2 ^ (-(1 / 8) : ℝ)) :
    S03F1.pair K (prodTest f q) (prodTest f q) ≤ B * e ^ (1 / 8 : ℝ) * I₀ := by
  rw [hK.pair_eq hf hq ⟨hqe.bdd, fun y hy h => (hqe.thin y hy h).trans he1⟩ hR hfR]
  refine (le_abs_self _).trans ?_
  unfold I₀
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_uu.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Sq, ae_restrict_of_ae ae_offdiag] with p hp hne
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |q p.1| * |q p.2| * |inner2 K f p| ≤ |q p.1| * |q p.2| * (B * uu p.1 p.2 ^ (-(1 / 8) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hN p hp hne) (by positivity)
    _ = B * (|q p.1| * |q p.2| * uu p.1 p.2 ^ (-(1 / 8) : ℝ)) := by ring
    _ ≤ B * (e ^ (1 / 8 : ℝ) * uu p.1 p.2 ^ (-(1 / 4) : ℝ)) := mul_le_mul_of_nonneg_left (thin_le he hqe hp hne) hB
    _ = _ := by ring

end

end MoT.S06O2
