import IGBlueprint.Lib.PrintedR4AStopped

/-!
# Where the path under the limit law ends

Under the law obtained by weighting up to a sequence of stopping times, the limit of the path at
a finite end of the lifetime avoids every set which the path under the original law does not
approach, provided the densities are bounded in mean square where the auxiliary quantity stays
away from zero.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

/-- The measure of an eventual event is at most any bound for the single events. -/
theorem measure_eventually_le {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    (A : ℕ → Set α) {b : ℝ≥0∞} {N : ℕ} (h : ∀ J, N ≤ J → μ (A J) ≤ b) :
    μ {a | ∀ᶠ J in atTop, a ∈ A J} ≤ b := by
  have e : {a | ∀ᶠ J in atTop, a ∈ A J} = ⋃ m, ⋂ J ∈ Ici m, A J := by
    ext a
    simp [eventually_atTop]
  have hm : Monotone fun m => ⋂ J ∈ Ici m, A J := fun i j hij =>
    biInter_subset_biInter_left (Ici_subset_Ici.2 hij)
  rw [e, hm.measure_iUnion]
  refine iSup_le fun m => ?_
  exact (measure_mono (biInter_subset_of_mem (le_max_left m N))).trans (h _ (le_max_right m N))

/-- A density bounded in mean square gives a small integral to a small set. -/
theorem setIntegral_le_of_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {S : Set Ω} (hf : IntegrableOn f S P)
    (hi : IntegrableOn (fun o => f o ^ 2) S P) {C t : ℝ} (ht : 0 < t)
    (hC : ∫ o in S, f o ^ 2 ∂P ≤ C) :
    ∫ o in S, f o ∂P ≤ (t * C + P.real S / t) / 2 := by
  have hg : IntegrableOn (fun o => (t * f o ^ 2 + 1 / t) / 2) S P :=
    ((hi.const_mul t).add (integrableOn_const (measure_ne_top P S))).div_const 2
  have hle : ∀ o, f o ≤ (t * f o ^ 2 + 1 / t) / 2 := by
    intro o
    have h1 : 0 ≤ (t * f o - 1) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have h2 : (t * f o - 1) ^ 2 / t = t * f o ^ 2 + 1 / t - 2 * f o := by
      field_simp
      ring
    linarith
  refine (integral_mono hf hg hle).trans ?_
  have hsplit : ∫ o in S, (t * f o ^ 2 + 1 / t) / 2 ∂P
      = (t * ∫ o in S, f o ^ 2 ∂P) / 2 + P.real S / t / 2 := by
    rw [integral_div, integral_add (hi.const_mul t) (integrableOn_const (measure_ne_top P S)),
      integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  rw [hsplit]
  have := mul_le_mul_of_nonneg_left hC ht.le
  linarith

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'}
  {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, E)}
  {Z : ℕ → Ω' → C(ℝ≥0, E)} {c : ℕ → Ω' → ℝ≥0} {G : C(ℝ≥0, E) × ℝ≥0 → ℝ} {x₀ : E}

/-- The path under the limit law. -/
def limPath [Nonempty E] (Z : ℕ → Ω' → C(ℝ≥0, E)) (t : ℝ≥0) (y : Ω') : E :=
  limUnder atTop fun n => Z n y t

/-- The lifetime under the limit law. -/
def limLife (c : ℕ → Ω' → ℝ≥0) (y : Ω') : ℝ≥0∞ := ⨆ n, (c n y : ℝ≥0∞)

/-- Consistency of the stopped paths. -/
def Consistent (Z : ℕ → Ω' → C(ℝ≥0, E)) (c : ℕ → Ω' → ℝ≥0) (y : Ω') : Prop :=
  Monotone (fun n => c n y) ∧ ∀ n m, n ≤ m → ∀ t, Z n y t = Z m y (min t (c n y))

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem limPath_eq [Nonempty E] {y : Ω'} (h : Consistent Z c y) {n : ℕ} {t : ℝ≥0}
    (ht : t ≤ c n y) : limPath Z t y = Z n y t := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [h.2 n m hm t, min_eq_left ht]

theorem lt_limLife_iff {y : Ω'} {t : ℝ≥0} :
    (t : ℝ≥0∞) < limLife c y ↔ ∃ n, t < c n y := by
  simp [limLife, lt_iSup_iff]

/-- A property of the stopped paths which holds under the original law holds under the limit
law. -/
theorem ae_of_stopped_law {M : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) (hY : ∀ n, Measurable (Y n))
    (hσ : ∀ n, Measurable (σ n)) (n : ℕ)
    (hlaw : Q.map (fun y => (Z n y, fun k => c (min k n) y))
      = (doleans P M (σ n)).map (fun o => (Y n o, fun k => σ (min k n) o)))
    {S : Set (C(ℝ≥0, E) × (ℕ → ℝ≥0))} (hS : MeasurableSet S)
    (h : ∀ᵐ o ∂P, (Y n o, fun k => σ (min k n) o) ∈ S) :
    ∀ᵐ y ∂Q, (Z n y, fun k => c (min k n) y) ∈ S := by
  have hm1 : Measurable fun y => (Z n y, fun k => c (min k n) y) :=
    (hZ n).prodMk (measurable_pi_iff.2 fun k => hc _)
  have hm2 : Measurable fun o => (Y n o, fun k => σ (min k n) o) :=
    (hY n).prodMk (measurable_pi_iff.2 fun k => hσ _)
  have h1 : ∀ᵐ x ∂(doleans P M (σ n)).map (fun o => (Y n o, fun k => σ (min k n) o)), x ∈ S :=
    (ae_map_iff hm2.aemeasurable hS).2 ((doleans_absolutelyContinuous (σ n)).ae_le h)
  rw [← hlaw] at h1
  exact (ae_map_iff hm1.aemeasurable hS).1 h1

/-- **The limit of the path at a finite end of the lifetime avoids `K`.** -/
theorem ae_limit_notMem [Nonempty E] [IsFiniteMeasure P]
    (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) (hY : ∀ n, Measurable (Y n))
    (hσ : ∀ n, Measurable (σ n)) (hnn : ∀ t o, 0 ≤ M t o)
    (hint : ∀ n, Integrable (fun o => M (σ n o) o) P)
    (hlaw : ∀ n, Q.map (fun y => (Z n y, fun k => c (min k n) y))
      = (doleans P M (σ n)).map (fun o => (Y n o, fun k => σ (min k n) o)))
    (hcons : ∀ᵐ y ∂Q, Consistent Z c y) (hG : Measurable G)
    (hL2 : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ J (S : Set Ω), MeasurableSet S →
      (∀ᵐ o ∂P, o ∈ S → δ ≤ G (Y J o, σ J o)) →
      IntegrableOn (fun o => M (σ J o) o ^ 2) S P ∧ ∫ o in S, M (σ J o) o ^ 2 ∂P ≤ C)
    {K : Set E} (hK : IsCompact K)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ᵐ o ∂P, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ J in atTop, σ J o ≤ n → δ ≤ G (Y J o, σ J o) → ε < infDist (Y J o (σ J o)) K) :
    ∀ᵐ y ∂Q, ∀ T : ℝ≥0, 0 < T → T ≤ n → (T : ℝ≥0∞) = limLife c y →
      (∀ J, δ ≤ G (Z J y, c J y)) →
      ∀ L ∈ K, ¬ Tendsto (fun t => limPath Z t y) (𝓝[<] T) (𝓝 L) := by
  set B : Set Ω' := {y | Consistent Z c y ∧ ∃ T : ℝ≥0, 0 < T ∧ T ≤ n ∧
    (T : ℝ≥0∞) = limLife c y ∧ (∀ J, δ ≤ G (Z J y, c J y)) ∧
    ∃ L ∈ K, Tendsto (fun t => limPath Z t y) (𝓝[<] T) (𝓝 L)} with hB
  suffices h : Q B = 0 by
    filter_upwards [hcons, measure_eq_zero_iff_ae_notMem.1 h] with y hy hyB T h1 h2 h3 h4 L hL h5
    exact hyB ⟨hy, T, h1, h2, h3, h4, L, hL, h5⟩
  obtain ⟨C, hC⟩ := hL2 δ hδ
  set S : ℝ → ℕ → Set Ω := fun ε J =>
    {o | σ J o ≤ n ∧ infDist (Y J o (σ J o)) K ≤ ε ∧ δ ≤ G (Y J o, σ J o)} with hS
  set A : ℝ → ℕ → Set (C(ℝ≥0, E) × (ℕ → ℝ≥0)) := fun ε J =>
    {p | p.2 J ≤ n ∧ infDist (p.1 (p.2 J)) K ≤ ε ∧ δ ≤ G (p.1, p.2 J)} with hA
  have hev : Measurable fun p : C(ℝ≥0, E) × ℝ≥0 => p.1 p.2 := continuous_eval.measurable
  have hAm : ∀ ε J, MeasurableSet (A ε J) := by
    intro ε J
    have h2 : Measurable fun p : C(ℝ≥0, E) × (ℕ → ℝ≥0) => p.2 J :=
      (measurable_pi_apply J).comp measurable_snd
    have h3 : Measurable fun p : C(ℝ≥0, E) × (ℕ → ℝ≥0) => (p.1, p.2 J) :=
      measurable_fst.prodMk h2
    have h4 : Measurable fun p : C(ℝ≥0, E) × (ℕ → ℝ≥0) => infDist (p.1 (p.2 J)) K :=
      (continuous_infDist_pt K).measurable.comp (hev.comp h3)
    exact (measurableSet_le h2 measurable_const).inter
      ((measurableSet_le h4 measurable_const).inter
        (measurableSet_le measurable_const (hG.comp h3)))
  have hYσ : ∀ J, Measurable fun o => (Y J o, σ J o) := fun J => (hY J).prodMk (hσ J)
  have hSm : ∀ ε J, MeasurableSet (S ε J) := by
    intro ε J
    have h4 : Measurable fun o => infDist (Y J o (σ J o)) K :=
      (continuous_infDist_pt K).measurable.comp (hev.comp (hYσ J))
    exact (measurableSet_le (hσ J) measurable_const).inter
      ((measurableSet_le h4 measurable_const).inter
        (measurableSet_le measurable_const (hG.comp (hYσ J))))
  -- the events of the original law become small
  set D : ℕ → Set Ω := fun k => ⋂ N : ℕ, ⋃ J ∈ Ici N, S (1 / ((k : ℝ) + 1)) J with hD
  have hDm : ∀ k, MeasurableSet (D k) := fun k =>
    .iInter fun N => .biUnion (to_countable _) fun J _ => hSm _ J
  have hDanti : Antitone D := by
    intro i j hij
    refine iInter_mono fun N => iUnion₂_mono fun J _ o ho => ⟨ho.1, ho.2.1.trans ?_, ho.2.2⟩
    exact Nat.one_div_le_one_div hij
  have hD0 : P (⋂ k, D k) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hP.mono fun o ⟨ε, hε, h⟩ ho => ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have h1 := mem_iInter.1 (mem_iInter.1 ho k) N
    obtain ⟨J, hJ, hJS⟩ := mem_iUnion₂.1 h1
    exact lt_irrefl _ (((hN J hJ hJS.1 hJS.2.2).trans_le hJS.2.1).trans hk)
  have hDt : Tendsto (fun k => P (D k)) atTop (𝓝 0) := by
    rw [← hD0]
    exact tendsto_measure_iInter_atTop (fun k => (hDm k).nullMeasurableSet) hDanti
      ⟨0, measure_ne_top _ _⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) zero_le
  rw [zero_add]
  set t : ℝ := η / (|C| + 1) with ht
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have ht0 : 0 < t := div_pos hη' (by positivity)
  obtain ⟨k, hk⟩ := (hDt.eventually_lt_const
    (show 0 < ENNReal.ofReal (t * η) from ENNReal.ofReal_pos.2 (mul_pos ht0 hη'))).exists
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hun : Antitone fun N => ⋃ J ∈ Ici N, S ε J := fun i j hij =>
    biUnion_subset_biUnion_left (Ici_subset_Ici.2 hij)
  have htail : ∃ N, P (⋃ J ∈ Ici N, S ε J) < ENNReal.ofReal (t * η) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun N => (MeasurableSet.biUnion (to_countable (Ici N)) fun J _ => hSm ε J).nullMeasurableSet)
      hun ⟨0, measure_ne_top _ _⟩
    exact (h1.eventually_lt_const hk).exists
  obtain ⟨N, hN⟩ := htail
  -- the single events under the limit law
  have hQA : ∀ J, N ≤ J → Q {y | (Z J y, fun k => c (min k J) y) ∈ A ε J} ≤ η := by
    intro J hJ
    have hm1 : Measurable fun y => (Z J y, fun k => c (min k J) y) :=
      (hZ J).prodMk (measurable_pi_iff.2 fun k => hc _)
    have hm2 : Measurable fun o => (Y J o, fun k => σ (min k J) o) :=
      (hY J).prodMk (measurable_pi_iff.2 fun k => hσ _)
    have hpre : (fun o => (Y J o, fun k => σ (min k J) o)) ⁻¹' A ε J = S ε J := by
      ext o
      simp only [hA, hS, mem_preimage, mem_ofPred_eq, min_self]
    have e : Q {y | (Z J y, fun k => c (min k J) y) ∈ A ε J}
        = ENNReal.ofReal (∫ o in S ε J, M (σ J o) o ∂P) := by
      have h1 := congrArg (fun μ : Measure _ => μ (A ε J)) (hlaw J)
      simp only [Measure.map_apply hm1 (hAm ε J), Measure.map_apply hm2 (hAm ε J), hpre] at h1
      exact h1.trans (doleans_apply (hint J) hnn (hSm ε J))
    obtain ⟨hi, hb⟩ := hC J (S ε J) (hSm ε J) (.of_forall fun o ho => ho.2.2)
    rw [e]
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (setIntegral_le_of_sq (hint J).integrableOn hi ht0 hb).trans ?_
    have h1 : P.real (S ε J) ≤ t * η := by
      have : P (S ε J) ≤ ENNReal.ofReal (t * η) :=
        (measure_mono (subset_biUnion_of_mem (u := fun J => S ε J) (mem_Ici.2 hJ))).trans hN.le
      exact ENNReal.toReal_le_of_le_ofReal (mul_pos ht0 hη').le this
    have h2 : P.real (S ε J) / t ≤ η := by
      rw [div_le_iff₀ ht0, mul_comm]
      exact h1
    have h3 : t * C ≤ η := by
      refine (mul_le_mul_of_nonneg_left ((le_abs_self C).trans (le_add_of_nonneg_right
        zero_le_one)) ht0.le).trans ?_
      rw [ht, div_mul_cancel₀]
      positivity
    linarith
  refine (measure_mono fun y hy => ?_).trans
    (measure_eventually_le Q (fun J => {y | (Z J y, fun k => c (min k J) y) ∈ A ε J}) hQA)
  obtain ⟨hco, T, hT0, hTn, hTl, hGy, L, hL, hlim⟩ := hy
  have hcT : ∀ J, c J y ≤ T := by
    intro J
    have h1 : (c J y : ℝ≥0∞) ≤ limLife c y := le_iSup (fun n => (c n y : ℝ≥0∞)) J
    rw [← hTl] at h1
    exact_mod_cast h1
  -- the stopped values come close to the limit
  have hnear : ∀ᶠ s in 𝓝[<] T, dist (limPath Z s y) L < ε :=
    (Metric.tendsto_nhds.1 hlim) ε hε0
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT0).1 hnear
  have ha' : (a : ℝ≥0∞) < limLife c y := by
    rw [← hTl]
    exact_mod_cast ha
  obtain ⟨J₀, hJ₀⟩ := lt_limLife_iff.1 ha'
  show ∀ᶠ J in atTop, (Z J y, fun k => c (min k J) y) ∈ A ε J
  filter_upwards [eventually_ge_atTop J₀] with J hJ
  have haJ : a < c J y := hJ₀.trans_le (hco.1 hJ)
  simp only [hA, mem_ofPred_eq, min_self]
  refine ⟨(hcT J).trans hTn, ?_, hGy J⟩
  refine (infDist_le_dist_of_mem hL).trans ?_
  have : (𝓝[<] (c J y)).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, haJ⟩
  have h1 : Tendsto (fun s => dist (Z J y s) L) (𝓝[<] (c J y)) (𝓝 (dist (Z J y (c J y)) L)) :=
    (((Z J y).continuous.tendsto _).mono_left nhdsWithin_le_nhds).dist tendsto_const_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT haJ] with s hs
  have h2 : s ∈ Ioo a T := ⟨hs.1, hs.2.trans_le (hcT J)⟩
  rw [← limPath_eq hco hs.2.le]
  exact (show dist (limPath Z s y) L < ε from hsub h2).le

end IGBlueprint.PrintedIV.R4A
