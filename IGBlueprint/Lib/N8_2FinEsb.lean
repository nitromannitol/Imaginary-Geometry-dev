import IGBlueprint.Lib.N8_2FinEst

/-!
# Node 8.2: the value of a piece from the state at a small time

`up_bound`, `low_bound`: the value of a state against the mean, over a set of stages that live longer
than `t`, of a function comparable with the value of the state at `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Facts pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {Φ : Curve → ℝ≥0∞} {n : ℕ} {x : St} {t : ℝ≥0} {A : Set Stage}
  {M : ℝ≥0∞} {F : Stage → ℝ≥0∞}

theorem outS_bdd (hk : ordinary k) (hb : ∀ c, Φ c ≤ M) (a : Stage) : outS Φ (val k s Φ n) x a ≤ M := by
  unfold outS
  split_ifs
  · exact hb _
  · exact val_le hk hb n _

theorem up_bound (hk : ordinary k) (hb : ∀ c, Φ c ≤ M) (hx : Tipped x) (hr : x.2.1.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ x.2.1.cum s.opp r) (ht : 0 < t) (hA : Ame k s Φ n x)
    (hAm : MeasurableSet A) (hAt : A ⊆ {a | (t : ℝ≥0∞) < a.life})
    (h : ∀ᵐ a ∂stageLaw k x.2.1, a ∈ A → val k s Φ (n + 1) (cutS x t a) ≤ F a) :
    val k s Φ (n + 1) x ≤ ∫⁻ a in A, F a ∂stageLaw k x.2.1 +
      (M * stageLaw k x.2.1 Aᶜ + M * stageLaw k x.2.1 Aᶜ) := by
  obtain ⟨hR, hl, -, -⟩ := rdr_spec hk hr
  have hL : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} := measurableSet_late t
  have h1 := (cut_law (s := s) hk hx hr hc ht (Φ := Φ) (n := n) hA).2
  rw [val_ready hr, ← lintegral_add_compl _ (hR hL)]
  rw [show ∫⁻ c in rdr k x.2.1 ⁻¹' {a : Stage | (t : ℝ≥0∞) < a.life},
    outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1 = _ from h1]
  have h2 : ∫⁻ c in (rdr k x.2.1 ⁻¹' {a : Stage | (t : ℝ≥0∞) < a.life})ᶜ,
      outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1 ≤ M * stageLaw k x.2.1 Aᶜ := by
    refine (setLIntegral_mono' (hR hL).compl fun c _ => outS_bdd hk hb _).trans ?_
    rw [setLIntegral_const, ← preimage_compl, ← Measure.map_apply hR hL.compl, hl]
    gcongr
  have h3 : ∫⁻ a in {a : Stage | (t : ℝ≥0∞) < a.life}, val k s Φ (n + 1) (cutS x t a) ∂stageLaw k x.2.1 ≤
      ∫⁻ a in A, F a ∂stageLaw k x.2.1 + M * stageLaw k x.2.1 Aᶜ := by
    rw [← lintegral_inter_add_sdiff (μ := stageLaw k x.2.1) _ {a : Stage | (t : ℝ≥0∞) < a.life} hAm,
      inter_eq_right.2 hAt]
    refine add_le_add (setLIntegral_mono_ae' hAm h) ?_
    refine (lintegral_mono fun a => val_le hk hb _ _).trans ?_
    rw [setLIntegral_const]
    gcongr
    exact fun a ha => ha.2
  calc _ ≤ _ := add_le_add h3 h2
    _ = _ := add_assoc _ _ _

theorem low_bound (hk : ordinary k) (hx : Tipped x) (hr : x.2.1.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ x.2.1.cum s.opp r) (ht : 0 < t) (hA : Ame k s Φ n x)
    (hAm : MeasurableSet A) (hAt : A ⊆ {a | (t : ℝ≥0∞) < a.life}) {δ : ℝ≥0∞}
    (h : ∀ᵐ a ∂stageLaw k x.2.1, a ∈ A → F a ≤ val k s Φ (n + 1) (cutS x t a) + δ) :
    ∫⁻ a in A, F a ∂stageLaw k x.2.1 ≤ val k s Φ (n + 1) x + δ := by
  have : IsProbabilityMeasure (stageLaw k x.2.1) := isProb_stage hk.1 hr.1
  have h1 := (cut_law (s := s) hk hx hr hc ht (Φ := Φ) (n := n) hA).2
  refine (setLIntegral_mono_ae' hAm h).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  refine add_le_add ?_ ((mul_le_mul_right prob_le_one _).trans_eq (mul_one _))
  rw [val_ready hr]
  refine (lintegral_mono_set hAt).trans ?_
  rw [← h1]
  exact setLIntegral_le_lintegral _ _

theorem lim_le_add {a u : ℕ → ℝ≥0∞} {L δ : ℝ≥0∞} (ha : Tendsto a atTop (𝓝 L)) (hL : L ≠ ⊤)
    (h : ∀ᶠ j in atTop, a j ≤ u j + δ) : L ≤ liminf u atTop + δ := by
  rw [← tsub_le_iff_right]
  have h1 : Tendsto (fun j => a j - δ) atTop (𝓝 (L - δ)) :=
    ENNReal.Tendsto.sub ha tendsto_const_nhds (.inl hL)
  rw [← h1.liminf_eq]
  exact liminf_le_liminf (h.mono fun j hj => tsub_le_iff_right.2 hj)

theorem exists_gap {ι : Type*} [Finite ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c ≤ f i := eventually_all.2 fun i =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (h i))
  obtain ⟨c, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨c, h3, h2⟩

theorem terr_tendsto (k S X : ℝ) : Tendsto (fun R => terr k S R X) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun R : ℝ => terr k S R X := by
    unfold terr
    refine ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
    fun_prop
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : terr k S 0 X = 0 := by simp [terr]
  rwa [e] at h1

end IGBlueprint.Lib.N8_2Fin
