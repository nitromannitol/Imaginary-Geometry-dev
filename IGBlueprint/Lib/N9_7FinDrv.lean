import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N8_2FinCutL
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N8_3FinEvt

/-!
# Node 9.7: laws of chords distinguished by their drivers

`exists_run`: a legal word has a run whose driver is the noise plus the drift at all times.
`int_eq`: equal chordal laws have equal laws of the driver at each time.
`ne_of_signs`: if the drifts of two words have opposite signs and one of them has a unit weight on the left at the
origin, the two chordal laws differ.
`not_dirac`: a chordal law is not a point mass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N9_7Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N8_2Fin
open IGBlueprint.Lib.N7_3Fin (Facts)
open InteractingSLE (IsIntegratedSLEPath)

variable {k : ℝ} {w v : Word}

/-- The facts of a run at almost every point. -/
structure At (k : ℝ) (w : Word) (a : Stage) (b : ℝ≥0 → ℝ) : Prop where
  path : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life
  facts : Facts w a
  life : a.life = ⊤

/-- **A run of a legal word.** -/
theorem exists_run (hk : ordinary k) (hw : w.legal) : ∃ (e : Experiment) (X : e.space → Stage)
    (B : ℝ≥0 → e.space → ℝ), IsProbabilityMeasure e.law ∧ AEMeasurable X e.law ∧
      e.law.map X = stageLaw k w ∧ (∀ t, HasLaw (B t) (gaussianReal 0 t) e.law) ∧
      ∀ᵐ ω ∂e.law, At k w (X ω) fun t => B t ω := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hl := N6_3.life_eq_top_of_legal hw hR
  obtain ⟨-, ⟨F, B, hE⟩, -⟩ := id hR
  have hf := ae_stage hk (N5_2.ready_of_legal hw)
  rw [← hlaw] at hf
  refine ⟨e, X, B, hE.1, hXa, hlaw, fun t => hE.2.1.1.toIsPreBrownianReal.hasLaw_eval t, ?_⟩
  filter_upwards [hE.2.2.2.2.2, ae_of_ae_map hXa hf, hl] with ω h1 h2 h3 using ⟨h1, h2, h3⟩

/-- **Equal chordal laws have equal means of the driver.** -/
theorem int_eq (hk : ordinary k) (hw : w.legal) (hv : v.legal) (h : chordal k w = chordal k v) (t : ℝ≥0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ a, φ (a.W t) ∂stageLaw k w = ∫ a, φ (a.W t) ∂stageLaw k v := by
  obtain ⟨m1, l1, a1, -⟩ := rdr_spec hk (N5_2.ready_of_legal hw)
  obtain ⟨m2, l2, a2, -⟩ := rdr_spec hk (N5_2.ready_of_legal hv)
  have mφ : Measurable fun a : Stage => φ (a.W t) := hφ.measurable.comp (N8_3Fin.measurable_W_at t)
  rw [← l1, ← l2, integral_map m1.aemeasurable mφ.aestronglyMeasurable,
    integral_map m2.aemeasurable mφ.aestronglyMeasurable, ← h]
  rw [← h] at a2
  refine integral_congr_ae ?_
  filter_upwards [a1, a2] with c h1 h2
  have := (Pre.of_facts h1.2).same (Pre.of_facts h2.2) (h1.1.trans h2.1.symm)
  show φ _ = φ _
  rw [this.2.2]

/-- The mean of the noise. -/
def nm (k : ℝ) (t : ℝ≥0) : ℝ := ∫ x, Real.arctan (√k * x) ∂gaussianReal 0 t

theorem int_atan {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : AEMeasurable f P) : Integrable (fun ω => Real.arctan (f ω)) P := by
  refine Integrable.of_bound (Real.continuous_arctan.measurable.comp_aemeasurable hf).aestronglyMeasurable
    (π / 2) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

theorem nm_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → ℝ} {t : ℝ≥0}
    (h : HasLaw b (gaussianReal 0 t) P) : ∫ ω, Real.arctan (√k * b ω) ∂P = nm k t := by
  unfold nm
  rw [← h.map_eq, integral_map h.aemeasurable]
  exact (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).aestronglyMeasurable

theorem int_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Icc a b, f u ≤ 0) : ∫ u in a..b, f u ≤ 0 := by
  have := intervalIntegral.integral_nonneg (μ := volume) (f := fun u => -f u) hab fun u hu => neg_nonneg.2 (h u hu)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- Drift to the left. -/
theorem mean_le (hk : ordinary k) (hw : w.legal) (hL : ∀ i, w.ρL i ≤ 0) (hR : ∀ i, 0 ≤ w.ρR i) :
    ∫ a, Real.arctan (a.W 1) ∂stageLaw k w ≤ nm k 1 := by
  obtain ⟨e, X, B, hP, hX, hl, hB, hA⟩ := exists_run hk hw
  have mW : Measurable fun a : Stage => a.W 1 := N8_3Fin.measurable_W_at 1
  rw [← hl, integral_map hX (f := fun a : Stage => Real.arctan (a.W 1))
    (Real.continuous_arctan.measurable.comp mW).aestronglyMeasurable, ← nm_eq (hB 1)]
  refine integral_mono_ae (int_atan (mW.comp_aemeasurable hX))
    (int_atan ((hB 1).aemeasurable.const_mul _)) ?_
  filter_upwards [hA] with ω ha
  refine Real.arctan_strictMono.monotone ?_
  obtain ⟨-, -, -, -, -, -, -, hLW, hWR, -, -, -, hWe, -⟩ := ha.path
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (X ω).life := fun s => by rw [ha.life]; exact ENNReal.coe_lt_top
  rw [hWe 1 (hlt 1)]
  have h1 : ∑ i, ∫ s in (0 : ℝ)..(1 : ℝ≥0), w.ρL i / ((X ω).W s.toNNReal - (X ω).toDrive.left w i s.toNNReal) ≤ 0 :=
    Finset.sum_nonpos fun i _ => int_nonpos (by simp) fun s _ =>
      div_nonpos_of_nonpos_of_nonneg (hL i) (sub_nonneg.2 (hLW _ (hlt _) i))
  have h2 : ∑ i, ∫ s in (0 : ℝ)..(1 : ℝ≥0), w.ρR i / ((X ω).W s.toNNReal - (X ω).toDrive.right w i s.toNNReal) ≤ 0 :=
    Finset.sum_nonpos fun i _ => int_nonpos (by simp) fun s _ =>
      div_nonpos_of_nonneg_of_nonpos (hR i) (sub_nonpos.2 (hWR _ (hlt _) i))
  linarith

/-- **Opposite drifts give different laws.** -/
theorem ne_of_signs (hk : ordinary k) {r : ℝ} (hr : 0 < r) (hv : v.legal) (hL : ∀ i, v.ρL i ≤ 0)
    (hR : ∀ i, 0 ≤ v.ρR i) : chordal k (.adjacent r 0) ≠ chordal k v := by
  intro h
  have hw : (Word.adjacent r 0).legal := N7_1.legal_adj (by linarith) (by norm_num)
  have h1 := mean_le hk hv hL hR
  rw [← int_eq hk hw hv h 1 Real.continuous_arctan] at h1
  obtain ⟨e, X, B, hP, hX, hl, hB, hA⟩ := exists_run hk hw
  have mW : Measurable fun a : Stage => a.W 1 := N8_3Fin.measurable_W_at 1
  rw [← hl, integral_map hX (f := fun a : Stage => Real.arctan (a.W 1))
    (Real.continuous_arctan.measurable.comp mW).aestronglyMeasurable, ← nm_eq (hB 1)] at h1
  -- the driver is above the noise, by the integral of the drift
  have key : ∀ᵐ ω ∂e.law, √k * B 1 ω < (X ω).W 1 := by
    filter_upwards [hA] with ω ha
    obtain ⟨-, -, -, -, -, -, -, hLW, -, -, hIL, -, hWe, -, -, hcol, -⟩ := ha.path
    have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (X ω).life := fun s => by rw [ha.life]; exact ENNReal.coe_lt_top
    rw [hWe 1 (hlt 1)]
    let i0 : Fin (Word.adjacent r 0).left.length := ⟨0, Nat.one_pos⟩
    set f : ℝ → ℝ := fun s => ((X ω).W s.toNNReal - (X ω).toDrive.left (.adjacent r 0) i0 s.toNNReal)⁻¹ with hf
    have e1 : ∑ i, ∫ s in (0 : ℝ)..(1 : ℝ≥0), (Word.adjacent r 0).ρL i /
        ((X ω).W s.toNNReal - (X ω).toDrive.left (.adjacent r 0) i s.toNNReal) = r * ∫ s in (0 : ℝ)..(1 : ℝ≥0), f s := by
      refine (Fin.sum_univ_one (fun i => ∫ s in (0 : ℝ)..(1 : ℝ≥0), (Word.adjacent r 0).ρL i /
        ((X ω).W s.toNNReal - (X ω).toDrive.left (.adjacent r 0) i s.toNNReal))).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      rfl
    have e2 : ∑ i, ∫ s in (0 : ℝ)..(1 : ℝ≥0), (Word.adjacent r 0).ρR i /
        ((X ω).W s.toNNReal - (X ω).toDrive.right (.adjacent r 0) i s.toNNReal) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (Word.adjacent r 0).ρR i = 0 := by fin_cases i; rfl
      simp [this]
    have hpos : 0 < ∫ s in (0 : ℝ)..(1 : ℝ≥0), f s := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s =>
        inv_nonneg.2 (sub_nonneg.2 (hLW _ (hlt _) i0))) (hIL 1 (hlt 1) i0)]
      refine ⟨by simp, ?_⟩
      have h2 : Ioc (0 : ℝ) (1 : ℝ≥0) ⊆ (Function.support f ∩ Ioc (0 : ℝ) (1 : ℝ≥0)) ∪
          {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < (X ω).life ∧
            (X ω).W s.toNNReal = (X ω).toDrive.left (.adjacent r 0) i0 s.toNNReal} := fun s hs => by
        by_cases h3 : (X ω).W s.toNNReal = (X ω).toDrive.left (.adjacent r 0) i0 s.toNNReal
        · exact Or.inr ⟨hs.1.le, hlt _, h3⟩
        · exact Or.inl ⟨inv_ne_zero (sub_ne_zero.2 h3), hs⟩
      have h3 := (measure_mono h2).trans (measure_union_le (μ := volume) _ _)
      rw [hcol i0, add_zero, Real.volume_Ioc] at h3
      refine lt_of_lt_of_le ?_ h3
      simp
    rw [e1, e2, add_zero]
    have := mul_pos hr hpos
    linarith
  have i1 : Integrable (fun ω => Real.arctan ((X ω).W 1)) e.law := int_atan (mW.comp_aemeasurable hX)
  have i2 := int_atan ((hB 1).aemeasurable.const_mul (√k))
  have h4 : 0 ≤ᵐ[e.law] fun ω => Real.arctan ((X ω).W 1) - Real.arctan (√k * B 1 ω) :=
    key.mono fun ω h => sub_nonneg.2 (Real.arctan_strictMono h).le
  have h5 : ∫ ω, (Real.arctan ((X ω).W 1) - Real.arctan (√k * B 1 ω)) ∂e.law = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae h4)
    rw [integral_sub i1 i2]; linarith
  have h6 := (integral_eq_zero_iff_of_nonneg_ae h4 (i1.sub i2)).1 h5
  obtain ⟨ω, h7, h8⟩ := (key.and h6).exists
  have h9 := Real.arctan_strictMono h7
  simp only [Pi.zero_apply] at h8
  linarith

/-- The marks of a stage are read from its driver. -/
theorem marks_eq {a b : Stage} (ha : Facts w a) (hb : Facts w b) (la : a.life = ⊤) (lb : b.life = ⊤)
    (h : a.W = b.W) : a.toDrive.left w = b.toDrive.left w ∧ a.toDrive.right w = b.toDrive.right w := by
  have hs : ∀ t, a.toDrive.stopW t = b.toDrive.stopW t := fun t => by
    unfold Drive.stopW; rw [h]
  constructor
  · funext i t
    obtain ⟨u, h1, h2⟩ := (ha.trans t (by rw [la]; exact ENNReal.coe_lt_top)).1 i
    obtain ⟨u', h1', h2'⟩ := (hb.trans t (by rw [lb]; exact ENNReal.coe_lt_top)).1 i
    have ht : t ∈ Icc 0 t := ⟨bot_le, le_rfl⟩
    rw [h2 ht, h2' ht, h1.2.2.2 t, h1'.2.2.2 t, hs]
  · funext i t
    obtain ⟨u, h1, h2⟩ := (ha.trans t (by rw [la]; exact ENNReal.coe_lt_top)).2 i
    obtain ⟨u', h1', h2'⟩ := (hb.trans t (by rw [lb]; exact ENNReal.coe_lt_top)).2 i
    have ht : t ∈ Icc 0 t := ⟨bot_le, le_rfl⟩
    rw [h2 ht, h2' ht, h1.2.2.2 t, h1'.2.2.2 t, hs]

/-- **A chordal law is not a point mass.** -/
theorem not_dirac (hk : ordinary k) (hw : w.legal) (c₀ : Curve) : ¬ ∀ᵐ c ∂chordal k w, c = c₀ := by
  intro h
  have h1 : ∀ᵐ a ∂stageLaw k w, a.path = c₀ :=
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h
  obtain ⟨e, X, B, hP, hX, hl, hB, hA⟩ := exists_run hk hw
  rw [← hl] at h1
  have h2 := (ae_of_ae_map hX h1).and hA
  obtain ⟨ω₀, h3, h4⟩ := h2.exists
  have hq : (0 : ℝ) < √k := Real.sqrt_pos.2 hk.1
  have h5 : ∀ᵐ ω ∂e.law, B 1 ω = B 1 ω₀ := by
    filter_upwards [h2] with ω ⟨h6, h7⟩
    have hs := (Pre.of_facts h7.facts).same (Pre.of_facts h4.facts) (h6.trans h3.symm)
    obtain ⟨mL, mR⟩ := marks_eq h7.facts h4.facts h7.life h4.life hs.2.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e1, -⟩ := h7.path
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e2, -⟩ := h4.path
    have e1 := e1 1 (by rw [h7.life]; exact ENNReal.coe_lt_top)
    have e2 := e2 1 (by rw [h4.life]; exact ENNReal.coe_lt_top)
    rw [mL, mR, hs.2.2, e2] at e1
    have e3 : √k * B 1 ω₀ = √k * B 1 ω := by linarith
    exact (mul_left_cancel₀ hq.ne' e3).symm
  have h6 : ∀ᵐ x ∂gaussianReal 0 1, x = B 1 ω₀ := by
    rw [← (hB 1).map_eq]
    exact (ae_map_iff (hB 1).aemeasurable (measurableSet_singleton (B 1 ω₀))).2 h5
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h7 : ∀ᵐ x ∂gaussianReal 0 1, x ≠ B 1 ω₀ := by
    rw [ae_iff]; simp
  obtain ⟨x, h8, h9⟩ := (h6.and h7).exists
  exact h9 h8

end IGBlueprint.Lib.N9_7Fin
