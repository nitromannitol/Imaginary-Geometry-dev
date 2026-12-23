import IGBlueprint.Lib.N7_4FinBS
import IGBlueprint.Lib.N7_4FinBK

/-!
# Node 7.4: the agreement of the two orders

`agr_of`: from the measurability of the mean after both cuts (`ExK`), one function of the two cut lines gives the
pair in both orders. `hasPair_of_exK`: the pair laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (cut farSet isClosed_farSet pt_mem_farSet measurable_cut)

variable {k : ℝ} {s : Side} {w : Word}

/-- The mean after both cuts agrees almost surely with a measurable function of the two pieces. -/
def ExK (k : ℝ) (s : Side) (w : Word) (R : ℝ) : Prop :=
  ∀ (Ψ : Curve × Curve → ℝ≥0∞), Measurable Ψ → (∀ z, Ψ z ≤ 1) → ∀ K₀ : Curve × Curve → ℝ≥0∞,
    (∀ a b, Ok₁ s w R a → Ok₂ k s w R a b → GA k s w R Ψ a b = K₀ (sgA R a, alA s R a b)) →
    ∃ (K : Curve × Curve → ℝ≥0∞) (N : Set (Curve × Curve)), Measurable K ∧ MeasurableSet N ∧
      (∀ z ∉ N, K z = K₀ z) ∧
      (∀ᵐ a ∂stageLaw k w, ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)),
        (sgA R a, alA s R a b) ∉ N) ∧
      AEMeasurable (fun a => ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)))
        (stageLaw k w)

/-- The law of the two rests has mass at most one. -/
theorem jw_mass (hk : 0 < k) {v : Word} (hv : v.ordered) (e : ℝ) {Φ : Curve × Curve → ℝ≥0∞} (h : ∀ z, Φ z ≤ 1) :
    ∫⁻ z, Φ z ∂Jw k s v e ≤ 1 := by
  have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  refine (lintegral_mono h).trans ?_
  rw [lintegral_one]
  unfold Jw
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Measure.map_apply ((meas_graph hk hv).prodMk (meas_lin2 (s := s) hk v e)) MeasurableSet.univ]
  exact prob_le_one

/-- The mean after both cuts as a function of the two pieces, with the value `c` off the possible pieces. -/
def K₀ (k : ℝ) (s : Side) (w : Word) (R : ℝ) (Ψ : Curve × Curve → ℝ≥0∞) (c : ℝ≥0∞) (z : Curve × Curve) : ℝ≥0∞ := by
  classical
  exact if h : ∃ p : Stage × Stage, Ok₁ s w R p.1 ∧ Ok₂ k s w R p.1 p.2 ∧ (sgA R p.1, alA s R p.1 p.2) = z then
    GA k s w R Ψ h.choose.1 h.choose.2 else c

theorem K₀_cases (R : ℝ) (Ψ : Curve × Curve → ℝ≥0∞) (c : ℝ≥0∞) (z : Curve × Curve) :
    (∃ a b, Ok₁ s w R a ∧ Ok₂ k s w R a b ∧ (sgA R a, alA s R a b) = z ∧
      K₀ k s w R Ψ c z = GA k s w R Ψ a b) ∨ K₀ k s w R Ψ c z = c := by
  classical
  unfold K₀
  by_cases h : ∃ p : Stage × Stage, Ok₁ s w R p.1 ∧ Ok₂ k s w R p.1 p.2 ∧ (sgA R p.1, alA s R p.1 p.2) = z
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec
    exact .inl ⟨_, _, h1, h2, h3, dite_eq_left h⟩
  · exact .inr (dite_eq_right h)

/-- On possible pieces it is the mean. -/
theorem K₀_eq (hk : 0 < k) (hcan : N7_4Fin.can k w = w) {R : ℝ} {a b : Stage} (ha : Ok₁ s w R a)
    (hb : Ok₂ k s w R a b) (Ψ : Curve × Curve → ℝ≥0∞) (c : ℝ≥0∞) :
    GA k s w R Ψ a b = K₀ k s w R Ψ c (sgA R a, alA s R a b) := by
  classical
  have h : ∃ p : Stage × Stage, Ok₁ s w R p.1 ∧ Ok₂ k s w R p.1 p.2 ∧
      (sgA R p.1, alA s R p.1 p.2) = (sgA R a, alA s R a b) := ⟨(a, b), ha, hb, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  unfold K₀
  rw [dite_eq_left h]
  exact GA_GA hk hcan ha hb h1 h2 h3.symm Ψ

theorem GA_le (hk : 0 < k) {R : ℝ} {Ψ : Curve × Curve → ℝ≥0∞} (h : ∀ z, Ψ z ≤ 1) (a b : Stage) :
    GA k s w R Ψ a b ≤ 1 :=
  jw_mass hk (wdOf_ordered _ _ _) _ fun _ => h _

theorem K₀_le (hk : 0 < k) {R : ℝ} {Ψ : Curve × Curve → ℝ≥0∞} (h : ∀ z, Ψ z ≤ 1) {c : ℝ≥0∞} (hc : c ≤ 1)
    (z : Curve × Curve) : K₀ k s w R Ψ c z ≤ 1 := by
  rcases K₀_cases (k := k) (s := s) (w := w) R Ψ c z with ⟨a, b, -, -, -, h1⟩ | h1
  · rw [h1]; exact GA_le hk h a b
  · rw [h1]; exact hc

/-- **One function gives the pair in both orders.** -/
theorem agr_fun (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (hA : OkA k s w R) (hB : OkB k s w R) (hK : ExK k s w R) {J : Measure (Curve × Curve)} [IsFiniteMeasure J]
    (hJ : FstLaw k s w 0 J) {J₂ : Curve → Measure Curve} (hJ₂ : ExtF k s w 0 J₂) {Ψ : Curve × Curve → ℝ≥0∞}
    (hΨ : Measurable Ψ) (hΨ1 : ∀ z, Ψ z ≤ 1) :
    ∃ K : Curve × Curve → ℝ≥0∞, Measurable K ∧ (∀ z, K z ≤ 1) ∧ ∫⁻ z, Ψ z ∂J = lawA k s w R K ∧
      lawB k s w R K ≤ ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂chordal k (oword k s w 0) := by
  obtain ⟨K, N, h1, h2, h3, h4, -⟩ := hK Ψ hΨ hΨ1 (K₀ k s w R Ψ 0) fun a b ha hb => K₀_eq hk.1 h.can ha hb Ψ 0
  have h5 : ∀ z, Nᶜ.indicator K z ≤ K₀ k s w R Ψ 0 z := fun z => by
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (notMem_compl_iff.2 hz)]; exact zero_le
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), h3 z hz]
  have h6 : Measurable (Nᶜ.indicator K) := h1.indicator h2.compl
  refine ⟨_, h6, fun z => (h5 z).trans (K₀_le hk.1 hΨ1 zero_le_one z), ?_, ?_⟩
  · rw [(law_A hk hR hA h6).1, sum_A hk h41 h hR hA hJ hΨ]
    refine lintegral_congr_ae ?_
    filter_upwards [hA.ok₁, hA.ok₂, h4] with a a1 a2 a3
    refine lintegral_congr_ae ?_
    filter_upwards [a2, a3] with b b2 b3
    rw [indicator_of_mem (show _ ∈ Nᶜ from b3), h3 _ b3]
    exact K₀_eq hk.1 h.can a1 b2 Ψ 0
  · rw [law_B hk hR hB h6, sum_B hk h41 h hR hB hJ₂ hΨ]
    refine lintegral_mono_ae ?_
    filter_upwards [hB.ok₁, hB.ok₂] with b b1 b2
    refine lintegral_mono_ae ?_
    filter_upwards [b2] with a a2
    refine (h5 _).trans ?_
    rcases K₀_cases (k := k) (s := s) (w := w) R Ψ 0 (sgB s R b a, sgA R b) with ⟨a', b', c1, c2, c3, c4⟩ | c4
    · rw [c4, GA_GB hk.1 h.can c1 c2 b1 a2 c3 Ψ]
    · rw [c4]; exact zero_le

/-- **The same for the missing mass.** -/
theorem agr_mass (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (hA : OkA k s w R) (hB : OkB k s w R) (hK : ExK k s w R) {J : Measure (Curve × Curve)} [IsFiniteMeasure J]
    (hJ : FstLaw k s w 0 J) {J₂ : Curve → Measure Curve} (hJ₂ : ExtF k s w 0 J₂) :
    ∃ K : Curve × Curve → ℝ≥0∞, Measurable K ∧ (∀ z, K z ≤ 1) ∧ 1 - J univ = lawA k s w R K ∧
      lawB k s w R K ≤ 1 - ∫⁻ Y, J₂ Y univ ∂chordal k (oword k s w 0) := by
  set Ψ : Curve × Curve → ℝ≥0∞ := fun _ => 1 with hΨd
  have hΨ : Measurable Ψ := measurable_const
  have hΨ1 : ∀ z, Ψ z ≤ 1 := fun _ => le_rfl
  obtain ⟨K, N, h1, h2, h3, h4, h7⟩ := hK Ψ hΨ hΨ1 (K₀ k s w R Ψ 1) fun a b ha hb => K₀_eq hk.1 h.can ha hb Ψ 1
  have pw : IsProbabilityMeasure (stageLaw k w) := StageLaw.isProbabilityMeasure_stageLaw hk.1 h.rdy.1
  have pv : IsProbabilityMeasure (stageLaw k (oword k s w 0)) :=
    StageLaw.isProbabilityMeasure_stageLaw hk.1 h.out.1
  have h6 : Measurable (Nᶜ.indicator fun z => 1 - K z) := (measurable_const.sub h1).indicator h2.compl
  refine ⟨_, h6, fun z => (indicator_le_self _ _ z).trans tsub_le_self, ?_, ?_⟩
  · have e1 : J univ = ∫⁻ a, ∫⁻ b, GA k s w R Ψ a b ∂stageLaw k (oword k s (wA k w R a) (eA s R a))
        ∂stageLaw k w := by rw [← sum_A hk h41 h hR hA hJ hΨ, hΨd, lintegral_one]
    have e2 : ∀ᵐ a ∂stageLaw k w,
        ∫⁻ b, GA k s w R Ψ a b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) =
          ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) ∧
        ∀ᵐ b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)), K (sgA R a, alA s R a b) ≤ 1 := by
      filter_upwards [hA.ok₁, hA.ok₂, h4] with a a1 a2 a3
      constructor
      · refine lintegral_congr_ae ?_
        filter_upwards [a2, a3] with b b2 b3
        rw [h3 _ b3]
        exact K₀_eq hk.1 h.can a1 b2 Ψ 1
      · filter_upwards [a3] with b b3
        rw [h3 _ b3]; exact K₀_le hk.1 hΨ1 le_rfl _
    have e3 : J univ = ∫⁻ a, ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a))
        ∂stageLaw k w := e1.trans (lintegral_congr_ae (e2.mono fun a ha => ha.1))
    have e4 : ∀ᵐ a ∂stageLaw k w, ∫⁻ b, (Nᶜ.indicator fun z => 1 - K z) (sgA R a, alA s R a b)
        ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) =
        1 - ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) := by
      filter_upwards [e2, h4, (law_A hk hR hA h1).2, hA.st₁] with a a1 a2 a3 a4
      have pa : IsProbabilityMeasure (stageLaw k (oword k s (wA k w R a) (eA s R a))) :=
        StageLaw.isProbabilityMeasure_stageLaw hk.1 a4.2.out.1
      have a5 : ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) ≤ 1 := by
        refine (lintegral_mono_ae a1.2).trans ?_
        rw [lintegral_one, measure_univ]
      have a6 := lintegral_sub' (f := fun _ => 1) a3 (ne_top_of_le_ne_top ENNReal.one_ne_top a5) a1.2
      rw [lintegral_one, measure_univ] at a6
      rw [← a6]
      refine lintegral_congr_ae ?_
      filter_upwards [a2] with b b2
      rw [indicator_of_mem (show _ ∈ Nᶜ from b2)]
    have e5 : ∀ᵐ a ∂stageLaw k w,
        ∫⁻ b, K (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) ≤ 1 := by
      filter_upwards [e2, hA.st₁] with a a1 a4
      have pa : IsProbabilityMeasure (stageLaw k (oword k s (wA k w R a) (eA s R a))) :=
        StageLaw.isProbabilityMeasure_stageLaw hk.1 a4.2.out.1
      refine (lintegral_mono_ae a1.2).trans ?_
      rw [lintegral_one, measure_univ]
    rw [(law_A hk hR hA h6).1, lintegral_congr_ae e4,
      lintegral_sub' h7 (e3 ▸ measure_ne_top J univ) e5, lintegral_one, measure_univ (μ := stageLaw k w), e3]
  · have e1 : ∫⁻ Y, J₂ Y univ ∂chordal k (oword k s w 0) =
        ∫⁻ b, ∫⁻ a, GB k s w R Ψ b a ∂stageLaw k (yW k s w 0 b (cT (farSet R) b))
          ∂stageLaw k (oword k s w 0) := by
      rw [← sum_B hk h41 h hR hB hJ₂ hΨ]
      simp only [hΨd, lintegral_one]
    have e2 : ∫⁻ Y, J₂ Y univ ∂chordal k (oword k s w 0) ≤ 1 := by
      have : IsProbabilityMeasure (chordal k (oword k s w 0)) := StageLaw.isProbabilityMeasure_chordal hk.1 h.out.1
      refine (lintegral_mono hJ₂.2.1).trans ?_
      rw [lintegral_one, measure_univ]
    refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top e2) ?_
    rw [law_B hk hR hB h6, e1]
    refine (le_lintegral_add _ _).trans ?_
    have e3 : ∫⁻ _, (1 : ℝ≥0∞) ∂stageLaw k (oword k s w 0) = 1 := by rw [lintegral_one, measure_univ]
    refine le_of_le_of_eq (lintegral_mono_ae ?_) e3
    filter_upwards [hB.ok₁, hB.ok₂, hB.st₁] with b b1 b2 b3
    have pb : IsProbabilityMeasure (stageLaw k (yW k s w 0 b (cT (farSet R) b))) :=
      StageLaw.isProbabilityMeasure_stageLaw hk.1 b3.2.rdy.1
    refine (le_lintegral_add _ _).trans ?_
    have e4 : ∫⁻ _, (1 : ℝ≥0∞) ∂stageLaw k (yW k s w 0 b (cT (farSet R) b)) = 1 := by
      rw [lintegral_one, measure_univ]
    refine le_of_le_of_eq (lintegral_mono_ae ?_) e4
    filter_upwards [b2] with a a2
    have c0 : GB k s w R Ψ b a ≤ 1 := jw_mass hk.1 (N5_2.word_ordered _ _ _ _) _ fun _ => le_rfl
    by_cases hz : (sgB s R b a, sgA R b) ∈ N
    · rw [indicator_of_notMem (notMem_compl_iff.2 hz), zero_add]; exact c0
    · rw [indicator_of_mem (show _ ∈ Nᶜ from hz), h3 _ hz]
      rcases K₀_cases (k := k) (s := s) (w := w) R Ψ 1 (sgB s R b a, sgA R b) with ⟨a', b', c1, c2, c3, c4⟩ | c4
      · rw [c4, GA_GB hk.1 h.can c1 c2 b1 a2 c3 Ψ, tsub_add_cancel_of_le c0]
      · rw [c4, tsub_self, zero_add]; exact c0

/-- **The two orders agree.** -/
theorem agr_of (hk : ordinary k) (hE : ∀ R, 0 < R → OkA k s w R → ExK k s w R) (h : St k s w 0)
    {J : Measure (Curve × Curve)} [IsFiniteMeasure J] (hJ : FstLaw k s w 0 J) {J₂ : Curve → Measure Curve}
    (hJ₂ : ExtF k s w 0 J₂) : Agr k s w J J₂ := by
  have h41 := local41 hk
  obtain ⟨X, hX, hO⟩ := ok_both hk h
  refine ⟨X, hX, fun R hR hRX => ?_⟩
  obtain ⟨hA, hB⟩ := hO R hR hRX
  have hK := hE R hR hA
  exact ⟨fun Ψ hΨ hΨ1 => agr_fun hk h41 h hR hA hB hK hJ hJ₂ hΨ hΨ1, agr_mass hk h41 h hR hA hB hK hJ hJ₂⟩

/-- **The pair laws**, from the measurability of the mean after both cuts. -/
theorem hasPair_of_exK (hk : ordinary k)
    (hE : ∀ s w, St k s w 0 → ∀ R, 0 < R → OkA k s w R → ExK k s w R) (s : Side) : HasPair k s :=
  hasPair_of hk (mcut k) (fun s w _ _ _ h hJ hJ₂ => agr_of hk (hE s w h) h hJ hJ₂) s

end IGBlueprint.Lib.N7_4Fin
