import MoT.S04B3BG
import MoT.S04B3BH
import MoT.S04B3BJ
import MoT.Pf.S02_B7m
import MoT.S04B3A

/-!
# 4.B3b: the excursions of the recurrent Bessel process are Poisson with the bead measure as intensity (text 06-levels 301-323)

By Lemma 2.2 the marks of the gaps are Poisson with some intensity `dv ⊗ n`. For every level `r` the measures `n`
and `excLaw`, restricted to the excursions which reach `r` and seen from their first hit of `r`, are both multiples of the law of the killed Bessel path from `r`
(`real_law`: the first point of a Poisson process and the strong Markov property; `exc_law`: 4.B2 and 4.B1). For `r ↓ 0` the whole excursion is seen, and the
quotients of the masses converge, so `n = C • excLaw` (`eq_smul`). `C` is fixed by the lifetimes: `n(ζ > 1) = 1/Γ(1-β)`.

They are the
hypotheses of `excursions_of`, which uses nothing else that is open; `excursions` is the theorem itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

open S04B1 S04B4 InteractingSLE.Bessel

variable {γ v c : ℝ}

theorem OO_hit {κ : Measure (HalfPath × ℝ≥0)} (h : ∀ᵐ q ∂κ, q ∈ D) {s : ℝ} (hs : 0 < s) : κ (OO s) ≤ κ (Prod.fst ⁻¹' Hit s) := by
  refine measure_mono_ae ?_
  filter_upwards [h] with q hq h1
  exact Ov_hit hs le_rfl hq.1.1 h1

/-- **The intensity.** If the marks of the gaps are Poisson with an intensity `dv ⊗ n` as in Lemma 2.2, then `n` is a multiple of `excLaw`. -/
theorem intensity_eq (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P)
    (hX : ∀ t, Measurable[𝓕 t] (X t)) (hs : ∀ᵐ ω ∂P, IsBesselPath (coef γ v (-c)) 0 (B · ω) (X · ω))
    (hℓ : ∀ᵐ ω ∂P, Lev.IsClock {t | X t ω = 0} (Lev.path ℓ ω)) {n : Measure (HalfPath × ℝ≥0)} [SigmaFinite n]
    (hf : ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤) (hP : Lev.IsPoisson (marks X ℓ) (Lev.leb.prod n) P) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ n = C • Sk04.excLaw γ v c := by
  have hD : ∀ᵐ q ∂n, q ∈ D := by
    refine measure_eq_zero_iff_ae_notMem.1 (null_of_marks hP measurableSet_D.compl ?_) |>.mono fun q hq => not_not.1 hq
    filter_upwards [hs, hℓ, bessel_zero hB hs] with ω h1 h2 h3 v hv hn
    exact hn ((gap_of_label (x := Lev.path X ω) h2 h3 h1.2.1 hv).good h1.1).mem_D
  have hD' := exc_D hγ hv hc
  have hO : ∀ s, 0 < s → n (OO s) ≠ ⊤ := fun s hs => by
    refine ((measure_mono fun q hq => ?_).trans_lt (hf s hs)).ne
    obtain ⟨u, hu⟩ := hq
    exact ⟨u, hu.trans_le (le_abs_self _)⟩
  have hH : ∀ r, 0 < r → n (Prod.fst ⁻¹' Hit r) ≠ ⊤ := fun r hr =>
    ((measure_mono (preimage_mono (hit_subset_Ov (half_lt_self hr)))).trans_lt (lt_top_iff_ne_top.2 (hO _ (half_pos hr)))).ne
  let L : ℝ → ℝ := fun r => 2 / γ * Real.log r
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(2 * c * L r / v)))
  have hρ0 : ∀ r, ρ r ≠ 0 := fun r => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hρt : ∀ r, ρ r ≠ ⊤ := fun r => ENNReal.ofReal_ne_top
  have hE := fun (r : ℝ) (hr : 0 < r) => exc_law (γ := γ) (v := v) (c := c) hγ hv hc (exists_level hγ hr)
  refine eq_smul hD hD' hO (fun s hs => ((OO_hit hD' hs).trans_lt ?_).ne) (fun s hs => ?_) (fun k => n (Prod.fst ⁻¹' Hit (lv k)) / ρ (lv k)) fun k => ?_
  · rw [(hE s hs).2]; exact ENNReal.ofReal_lt_top
  · have h1 : Sk04.excLaw γ v c (Prod.fst ⁻¹' Hit (s + 1)) ≤ Sk04.excLaw γ v c (OO s) := measure_mono (preimage_mono (hit_subset_Ov (lt_add_one s)))
    rw [(hE (s + 1) (by positivity)).2] at h1
    exact ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le h1).ne'
  · rw [(hE _ (lv_pos k)).1, smul_smul]
    have h2 : n (Prod.fst ⁻¹' Hit (lv k)) / ρ (lv k) * ρ (lv k) = n (Prod.fst ⁻¹' Hit (lv k)) := ENNReal.div_mul_cancel (hρ0 _) (hρt _)
    refine Eq.trans ?_ (congrArg (fun x => x • killed γ v c (L (lv k))) h2.symm)
    by_cases h0 : n (Prod.fst ⁻¹' Hit (lv k)) = 0
    · rw [Measure.restrict_eq_zero.2 h0, h0, Measure.map_zero, zero_smul]
    · exact real_law hγ hv hc (exists_level hγ (lv_pos k)) hB hF hX hs hℓ hP h0 (hH _ (lv_pos k))

open scoped Real Classical in
/-- **4.B3b**, from 4.B3a and Lemma 2.2. For `v, c > 0` with `4c < γv` the marks (excursion, lifetime) of the gaps of the zero set of the Bessel process of dimension `2 - 4c/(γv)`, at
their labels of the local time, form a Poisson process of intensity `dv ⊗ C · excLaw γ v c`, with one constant `C > 0` for all realizations. -/
theorem excursions_of (hreg : (∀ {a : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (h𝓕 : Lev.IsIncrFilt 𝓕 B P) (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hs : ∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath a 0 (B · ω) (X · ω)),
    Lev.IsRegen 𝓕 (fun ω => {t | X t ω = 0}) X P ∧
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (1 / 2 - a) ℓ P)) (h22 : type_of% @MoT.Pf.S02_B7m.lemma_2_2.{0, 0}) : (∀ {γ v c : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) (hcv : 4 * c < γ * v),
    AEMeasurable (fun q : TwoSided × ℝ => MoT.Sk04.excClock γ v fun x => q.2 + hat v c q.1 x) (twoSided.prod (maxInt v c)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mΩ)
      (B X : ℝ≥0 → Ω → ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), IsBrownianReal B P → Lev.IsIncrFilt 𝓕 B P → (∀ t, Measurable[𝓕 t] (X t)) →
      (∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath (S04B1.coef γ v (-c)) 0 (B · ω) (X · ω)) →
      Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (2 * c / (γ * v)) ℓ P →
      Lev.IsPoisson (fun ω => Lev.markMeasure (Lev.gapLabels (Lev.path ℓ ω)) (Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω)))
        (Lev.leb.prod (ENNReal.ofReal C • MoT.Sk04.excLaw γ v c)) P) := by
  intro γ v c hγ hv hc hcv
  refine ⟨aemeasurable_EC hγ hv hc, ?_⟩
  have hγv : 0 < γ * v := mul_pos hγ hv
  set β := 2 * c / (γ * v) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 / 2 := by rw [hβ, div_lt_iff₀ hγv]; linarith
  have hcoef : coef γ v (-c) = 1 / 2 - β := by unfold coef dim; rw [hβ]; field_simp; ring
  set κ : ℝ≥0∞ := ENNReal.ofReal ((1 : ℝ) ^ (-β) / Real.Gamma (1 - β)) with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (by simp) (Real.Gamma_pos_of_pos (by linarith)))).ne'
  set T : Set (HalfPath × ℝ≥0) := {q | (1 : ℝ) < q.2}
  set C := (κ / Sk04.excLaw γ v c T).toReal with hC
  refine ⟨if 0 < C then C else 1, by split_ifs with h <;> [exact h; exact one_pos], ?_⟩
  intro Ω mΩ P hprob 𝓕 B X ℓ hB hF hX hs hℓ
  have hs' : ∀ᵐ ω ∂P, IsBesselPath (1 / 2 - β) 0 (B · ω) (X · ω) := by rw [← hcoef]; exact hs
  have hregen := (hreg (a := 1 / 2 - β) ⟨by linarith, by linarith⟩ hB hF hX hs').1
  obtain ⟨n, hσ, -, hlife, hf, hP⟩ := h22 hregen (hs.mono fun ω h => h.1) hβ0 (by linarith) hℓ
  obtain ⟨C', hC't, hn⟩ := intensity_eq hγ hv hc hB hF hX hs hℓ.clock hf hP
  have h1 : κ = C' * Sk04.excLaw γ v c T := by
    have h2 := hlife 1 one_pos
    rw [hn, Measure.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hκt : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC'0 : C' ≠ 0 := fun h => hκ0 (by rw [h1, h, zero_mul])
  have hE0 : Sk04.excLaw γ v c T ≠ 0 := fun h => hκ0 (by rw [h1, h, mul_zero])
  have hEt : Sk04.excLaw γ v c T ≠ ⊤ := fun h => hκt (by rw [h1, h, ENNReal.mul_top hC'0])
  have h3 : κ / Sk04.excLaw γ v c T = C' := by rw [h1, ENNReal.mul_div_cancel_right hE0 hEt]
  have h4 : 0 < C := by rw [hC, h3]; exact ENNReal.toReal_pos hC'0 hC't
  rw [ite_eq_left h4, hC, h3, ENNReal.ofReal_toReal hC't, ← hn]
  exact hP

open scoped Real Classical in
theorem excursions : ∀ {γ v c : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) (hcv : 4 * c < γ * v),
    AEMeasurable (fun q : TwoSided × ℝ => MoT.Sk04.excClock γ v fun x => q.2 + hat v c q.1 x) (twoSided.prod (maxInt v c)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mΩ)
      (B X : ℝ≥0 → Ω → ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), IsBrownianReal B P → Lev.IsIncrFilt 𝓕 B P → (∀ t, Measurable[𝓕 t] (X t)) →
      (∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath (S04B1.coef γ v (-c)) 0 (B · ω) (X · ω)) →
      Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (2 * c / (γ * v)) ℓ P →
      Lev.IsPoisson (fun ω => Lev.markMeasure (Lev.gapLabels (Lev.path ℓ ω)) (Lev.gapMark (Lev.path ℓ ω) (Lev.path X ω)))
        (Lev.leb.prod (ENNReal.ofReal C • MoT.Sk04.excLaw γ v c)) P := excursions_of @MoT.S04B3A.n4_B3a @MoT.Pf.S02_B7m.lemma_2_2

end MoT.S04B3B
