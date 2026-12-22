import IGBlueprint.Lib.N7_4FinLMB
import IGBlueprint.Lib.N7_4FinTVC

/-!
# Node 7.4: the limit of the two cuts

`laws_close`: for every word the two orders give almost the same cut lines at small radii. `lim_ae`, `lim_eq`:
the joint law in the order first line, second line is the joint law in the other order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (sign_opp)

variable {k : ℝ} {s : Side} {w : Word}

theorem beta_fst (hk : 0 < k) (s : Side) : s.sign * (hh k s / lam k) = -(k / 2) := by
  rw [hh_div hk, mul_neg, ← mul_assoc, N7_3Fin.sign_sq, one_mul]

theorem beta_snd (hk : 0 < k) (s : Side) : s.opp.sign * (-hh k s / lam k) = -(k / 2) := by
  rw [sign_opp, neg_div, neg_mul_neg, beta_fst hk]

/-- **The two orders give almost the same cut lines at small radii.** -/
theorem laws_close (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hy : YCut k) (hm : MCut k) (h : St k s w 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, 0 < R → R < R₀ → ∀ G : Curve × Curve → ℝ≥0∞, Measurable G →
      (∀ z, G z ≤ 1) → lawA k s w R G ≤ lawB k s w R G + ENNReal.ofReal ε + ENNReal.ofReal ε := by
  have hk0 := hk.1
  have h0 := flat_st hk0 h
  obtain ⟨X₁, p1, q1⟩ := exists_small w
  obtain ⟨X₂, p2, q2⟩ := exists_small (flat k w)
  obtain ⟨X₃, p3, q3⟩ := exists_small (oword k s w 0)
  obtain ⟨X₄, p4, q4⟩ := exists_small (oword k s (flat k w) 0)
  obtain ⟨X, hX, l1, l2, l3, l4⟩ : ∃ X : ℝ, 0 < X ∧ 8 * X ≤ X₁ ∧ 8 * X ≤ X₂ ∧ 8 * X ≤ X₃ ∧ 8 * X ≤ X₄ := by
    have a1 := min_le_left (min X₁ X₂) (min X₃ X₄)
    have a2 := min_le_right (min X₁ X₂) (min X₃ X₄)
    refine ⟨min (min X₁ X₂) (min X₃ X₄) / 8, by positivity, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left X₁ X₂]
    · linarith [min_le_right X₁ X₂]
    · linarith [min_le_left X₃ X₄]
    · linarith [min_le_right X₃ X₄]
  have hneg : -(k / 2) < 0 := by linarith
  have o1 : ∀ d, (oword k s w 0).cum d 0 = w.cum d 0 - d.sign * s.sign * (k / 2) := fun d =>
    oword_small hk0 h.rdy.1 q1 s d le_rfl p1
  have t1 : -2 < -(k / 2) + w.cum s 0 := by
    have := N8_1Fin.cum_of_ready h.out s
    rw [o1, N7_3Fin.sign_sq, one_mul] at this
    linarith
  have t2 : -2 < -(k / 2) + (oword k s w 0).cum s.opp 0 := by
    have := N8_1Fin.cum_of_ready h.rdy s.opp
    rw [o1, sign_opp, neg_mul, N7_3Fin.sign_sq]
    linarith
  have e1 : ∀ σ r, 0 ≤ r → r < X → w.cum σ r = (flat k w).cum σ r := fun σ r h1 h2 => by
    rw [flat_cum hk0 w σ h1, cum_small q1 σ h1 (by linarith)]
  have e2 : ∀ σ r, 0 ≤ r → r < X → (oword k s (flat k w) 0).cum σ r = (oword k s w 0).cum σ r :=
    fun σ r h1 h2 => by
      rw [oword_flat hk0 w s σ h1, oword_small hk0 h.rdy.1 q1 s σ h1 (by linarith)]
  obtain ⟨R₁, b1, c1⟩ := two_cut_close hk h.rdy h0.rdy hX e1 s (hh k s)
    (fun R hR hRX => ae_sw_ready hk h.rdy p1 q1 (by rw [beta_fst hk0]; exact hneg)
      (by rw [beta_fst hk0]; exact t1) hR (by linarith))
    (fun R hR hRX => ae_sw_ready hk h0.rdy p2 q2 (by rw [beta_fst hk0]; exact hneg)
      (by rw [beta_fst hk0, flat_cum hk0 w s le_rfl]; exact t1) hR (by linarith)) hε
  obtain ⟨R₂, b2, c2⟩ := two_cut_close hk h0.out h.out hX e2 s.opp (-hh k s)
    (fun R hR hRX => ae_sw_ready hk h0.out p4 q4 (by rw [beta_snd hk0]; exact hneg)
      (by rw [beta_snd hk0, e2 _ _ le_rfl hX]; exact t2) hR (by linarith))
    (fun R hR hRX => ae_sw_ready hk h.out p3 q3 (by rw [beta_snd hk0]; exact hneg)
      (by rw [beta_snd hk0]; exact t2) hR (by linarith)) hε
  obtain ⟨R₃, b3, c3⟩ := laws_eq hk h41 hy hm h
  refine ⟨min R₁ (min R₂ R₃), by positivity, fun R hR hRR G hG hG1 => ?_⟩
  obtain ⟨r1, r2, r3⟩ : R < R₁ ∧ R < R₂ ∧ R < R₃ := by simpa only [lt_min_iff] using hRR
  have s1 : lawA k s w R G ≤ lawA k s (flat k w) R G + ENNReal.ofReal ε := c1 R hR r1 G hG hG1
  have s2 : lawB k s (flat k w) R G ≤ lawB k s w R G + ENNReal.ofReal ε :=
    c2 R hR r2 (fun z => G z.swap) (hG.comp measurable_swap) fun z => hG1 _
  rw [c3 R hR r3 G hG hG1] at s1
  exact s1.trans (add_le_add s2 le_rfl)

/-! ### Masses and integrals -/

/-- Integrals of almost everywhere measurable functions against a joint law with a finite kernel. -/
theorem lint_comp' {μ : Measure Curve} [IsFiniteMeasure μ] {K : Kernel Curve Curve} [IsFiniteKernel K]
    {Ψ : Curve × Curve → ℝ≥0∞} (h : AEMeasurable Ψ (μ ⊗ₘ K)) :
    ∫⁻ z, Ψ z ∂(μ ⊗ₘ K) = ∫⁻ c, ∫⁻ y, Ψ (c, y) ∂K c ∂μ := by
  rw [lintegral_congr_ae h.ae_eq_mk, Measure.lintegral_compProd h.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h.ae_eq_mk] with c hc
  exact lintegral_congr_ae (hc.mono fun y hy => hy.symm)

/-- The joint law of a measurable family of measures, the second coordinate first. -/
theorem exists_joint {μ : Measure Curve} [IsFiniteMeasure μ] {J₂ : Curve → Measure Curve} (hm : Measurable J₂)
    (h1 : ∀ Y, J₂ Y univ ≤ 1) : ∃ M : Measure (Curve × Curve), IsFiniteMeasure M ∧
      ∀ Ψ : Curve × Curve → ℝ≥0∞, AEMeasurable Ψ M → ∫⁻ z, Ψ z ∂M = ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂μ := by
  let K : Kernel Curve Curve := ⟨J₂, hm⟩
  have hK : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  refine ⟨(μ ⊗ₘ K).map Prod.swap, inferInstance, fun Ψ hΨ => ?_⟩
  rw [lintegral_map' hΨ measurable_swap.aemeasurable]
  exact lint_comp' (hΨ.comp_measurable measurable_swap)

/-! ### The limit -/

/-- **The joint law in one order is the joint law in the other order**, for almost everywhere measurable
functions. -/
theorem lim_ae (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hy : YCut k) (hm : MCut k) (h : St k s w 0)
    {J : Measure (Curve × Curve)} [IsFiniteMeasure J] {J₂ : Curve → Measure Curve} (hJ₂ : ExtF k s w 0 J₂)
    (hA : Agr k s w J J₂) {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : AEMeasurable Ψ J) :
    ∫⁻ z, Ψ z ∂J = ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂chordal k (oword k s w 0) := by
  have hpo : IsProbabilityMeasure (chordal k (oword k s w 0)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 h.out.1
  obtain ⟨M, hMf, hM⟩ := exists_joint (μ := chordal k (oword k s w 0)) hJ₂.1 hJ₂.2.1
  obtain ⟨X, hX, hag⟩ := hA
  -- a comparison at every error
  have close : ∀ {x y : ℝ≥0∞}, (∀ R, 0 < R → R < X → ∃ K : Curve × Curve → ℝ≥0∞, Measurable K ∧ (∀ z, K z ≤ 1) ∧
      x = lawA k s w R K ∧ lawB k s w R K ≤ y) → x ≤ y := by
    intro x y hxy
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε / 2 := by positivity
    obtain ⟨R₀, hR₀, hc⟩ := laws_close hk h41 hy hm h hε'
    have hR : 0 < min X R₀ / 2 := by positivity
    have hR1 : min X R₀ / 2 < X := by linarith [min_le_left X R₀]
    have hR2 : min X R₀ / 2 < R₀ := by linarith [min_le_right X R₀]
    obtain ⟨K, k1, k2, k3, k4⟩ := hxy _ hR hR1
    rw [k3]
    refine (hc _ hR hR2 K k1 k2).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves, ENNReal.ofReal_coe_nnreal]
    exact add_le_add k4 le_rfl
  have hle : ∀ B : Set (Curve × Curve), MeasurableSet B → J B ≤ M B := fun B hB => by
    have hi : Measurable (B.indicator (1 : Curve × Curve → ℝ≥0∞)) := measurable_one.indicator hB
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB, hM _ hi.aemeasurable]
    exact close fun R hR hRX => (hag R hR hRX).1 _ hi fun z => indicator_le_self' (fun _ _ => zero_le) z
  have hMu : M univ = ∫⁻ Y, J₂ Y univ ∂chordal k (oword k s w 0) := by
    have := hM (fun _ => 1) aemeasurable_const
    simpa only [lintegral_one] using this
  have hM1 : M univ ≤ 1 := by
    rw [hMu]
    exact (lintegral_mono hJ₂.2.1).trans (lintegral_one.trans measure_univ).le
  have hun : J univ = M univ := by
    refine le_antisymm (hle _ MeasurableSet.univ) ?_
    have h1 : 1 - J univ ≤ 1 - M univ := by
      rw [hMu]
      exact close fun R hR hRX => (hag R hR hRX).2
    have h2 := (ENNReal.sub_le_sub_iff_left hM1 ENNReal.one_ne_top).1 h1
    exact h2
  have hJM : J = M := Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 hle) hun
  subst hJM
  exact hM Ψ hΨ

/-- **The limit.** -/
theorem lim_eq (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hy : YCut k) (hm : MCut k) (h : St k s w 0)
    {J : Measure (Curve × Curve)} [IsFiniteMeasure J] (_hJ : FstLaw k s w 0 J)
    {J₂ : Curve → Measure Curve} (hJ₂ : ExtF k s w 0 J₂) (hA : Agr k s w J J₂)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, Ψ z ∂J = ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂chordal k (oword k s w 0) :=
  lim_ae hk h41 hy hm h hJ₂ hA hΨ.aemeasurable

end IGBlueprint.Lib.N7_4Fin
