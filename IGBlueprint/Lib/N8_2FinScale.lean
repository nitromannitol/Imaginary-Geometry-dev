import IGBlueprint.Lib.N8_2FinGerm2
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Zhan.SeparatedJacobi

/-!
# Node 8.2: support and scaling of the two-mark state

`exists_time_near`: from two adjacent seeds the state comes near every interior point at some
fixed time with positive probability. `map_sdil_U`: Brownian scaling. `exists_time_inner`: from
`(1,0)` the state is interior at some fixed time almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1
open InteractingSLE InteractingSLE.Sec2.TwoSeed

variable {K α β : ℝ} {y : ℝ × ℝ}

theorem continuous_stt {a : Stage} (h : a ∈ StrongMarkov.ContStage) : Continuous fun t => stt t a :=
  (h.1.sub (h.2 .left 0)).prodMk ((h.2 .right 0).sub h.1)

/-- **The state comes near every interior point at some fixed time.** -/
theorem exists_time_near (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 < y.1)
    (h2 : 0 < y.2) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℝ≥0, 0 < q ∧ 0 < stageLaw K (U α β (0, 0)) {a | dist (stt q a) y < r} := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  have hw : U α β (0, 0) = Word.adjacent α β := by simp [U, Word.adjacent]
  have hS := isStageLaw_stageLaw hK.1 hl.1
  have hlg := hl
  rw [hw] at hS hlg ⊢
  obtain ⟨e, X, hrun, hXa, hlaw⟩ := hS
  have hlife := N6_3.life_eq_top_of_legal hlg hrun
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hrun
  haveI := hE.1
  have hE2 := hE.2
  rw [N6_3.xL_adjacent, N6_3.xR_adjacent, N6_3.ρL_adjacent, N6_3.ρR_adjacent] at hE2
  obtain ⟨V, hV, hVe⟩ := exists_isJacobiMP_logAngle hE2 hK.1 hα hβ
  set σ := y.1 + y.2 with hσ
  have hσ0 : 0 < σ := by positivity
  set θ := y.1 / σ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hσ0]; linarith
  set s := max 0 (θ - r / σ) with hs
  have hst : s < min 1 (θ + r / σ) :=
    max_lt (lt_min one_pos (by positivity)) (lt_min (by linarith [show 0 < r / σ by positivity])
      (by linarith [show 0 < r / σ by positivity]))
  have hpos : 0 < e.law (V (Real.log σ) ⁻¹' Ioo s (min 1 (θ + r / σ))) := by
    rw [← Measure.map_apply (hV.measurable _) measurableSet_Ioo,
      hV.map_eq_invLaw hK.1 (by linarith) (by linarith)]
    exact InteractingSLE.Zhan.invLaw_Ioo_pos hK.1 (by linarith) (by linarith) (le_max_left _ _)
      hst (min_le_left _ _)
  have hsub : ∀ᵐ ω ∂e.law, V (Real.log σ) ω ∈ Ioo s (min 1 (θ + r / σ)) →
      ∃ n : ℕ, 0 < TopologicalSpace.denseSeq ℝ≥0 n ∧
        dist (stt (TopologicalSpace.denseSeq ℝ≥0 n) (X ω)) y < r := by
    filter_upwards [hVe, hlife, hae, hE2.2.2.2.2] with ω hω hζ hfr hp hI
    have hζ' : (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ := hζ
    rw [hζ'] at hp hω
    rw [hω] at hI
    obtain ⟨t₀, -, ht₀⟩ := sepN_unbounded_of_top hp σ
    obtain ⟨-, hτ⟩ := hitTime_spec hp (ENNReal.coe_lt_top (r := t₀)) (u := Real.log σ)
      (by rw [Real.exp_log hσ0]; exact ht₀)
    rw [logAngle] at hI
    rw [Real.exp_log hσ0] at hτ hI
    set τ := hitTime (fun i t => ((Stage.toDrive ∘ X) ω).left (Word.adjacent α β) i t)
      (fun i t => ((Stage.toDrive ∘ X) ω).right (Word.adjacent α β) i t) ⊤ (Real.log σ) with hτd
    have e1 : (X ω).V .right 0 τ - (X ω).V .left 0 τ = σ := hτ
    have hI1 : θ - r / σ < ((X ω).W τ - (X ω).V .left 0 τ) / σ :=
      (le_max_right _ _).trans_lt hI.1
    have hI2 : ((X ω).W τ - (X ω).V .left 0 τ) / σ < θ + r / σ := hI.2.trans_le (min_le_right _ _)
    have hd : dist (stt τ (X ω)) y < r := by
      rw [hθ, ← sub_div, div_lt_div_iff_of_pos_right hσ0] at hI1
      rw [hθ, ← add_div, div_lt_div_iff_of_pos_right hσ0] at hI2
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [stt]
      refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hτ0 : 0 < τ := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0] at e1
      have h3 := hp.2.1 ⟨0, by simp [Word.adjacent]⟩
      have h4 := hp.2.2.1 ⟨0, by simp [Word.adjacent]⟩
      have h3' : (X ω).V .left 0 0 = 0 := h3
      have h4' : (X ω).V .right 0 0 = 0 := h4
      rw [h3', h4'] at e1
      linarith
    have hC : X ω ∈ StrongMarkov.ContStage := ⟨hfr.1.1, hfr.1.2.1⟩
    have hop : IsOpen {t : ℝ≥0 | 0 < t ∧ dist (stt t (X ω)) y < r} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt ((continuous_stt hC).dist continuous_const) continuous_const)
    exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hop ⟨τ, hτ0, hd⟩
  by_contra hcon
  push Not at hcon
  have hm : ∀ q, MeasurableSet {a : Stage | dist (stt q a) y < r} := fun q =>
    measurableSet_lt ((measurable_stt q).dist measurable_const) measurable_const
  have hz : ∀ n, 0 < TopologicalSpace.denseSeq ℝ≥0 n →
      e.law {ω | dist (stt (TopologicalSpace.denseSeq ℝ≥0 n) (X ω)) y < r} = 0 := fun n hn => by
    have := hcon _ hn
    rw [← hlaw, Measure.map_apply hXm (hm _)] at this
    exact le_antisymm this bot_le
  have hz' : ∀ᵐ ω ∂e.law, ∀ n, 0 < TopologicalSpace.denseSeq ℝ≥0 n →
      ¬ dist (stt (TopologicalSpace.denseSeq ℝ≥0 n) (X ω)) y < r := by
    rw [ae_all_iff]; intro n
    by_cases hn : 0 < TopologicalSpace.denseSeq ℝ≥0 n
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hz n hn)] with ω hω _ using hω
    · exact ae_of_all _ fun _ h => absurd h hn
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hsub, hz'] with ω h3 h4 h5
  obtain ⟨n, h6, h7⟩ := h3 h5
  exact h4 n h6 h7

/-! ### Scaling -/

theorem wdil_U (ρ : ℝ) (y : ℝ × ℝ) : N61_1.wdil ρ (U α β y) = U α β (ρ * y.1, ρ * y.2) := by
  simp [N61_1.wdil, U]

/-- **Brownian scaling.** -/
theorem map_sdil_U (hK : 0 < K) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {c : ℝ≥0} (hc : c ≠ 0) :
    (stageLaw K (U α β y)).map (N61_1.sdil c) =
      stageLaw K (U α β ((√(c : ℝ))⁻¹ * y.1, (√(c : ℝ))⁻¹ * y.2)) := by
  have hpos : 0 ≤ (√(c : ℝ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h := N61_1.isStageLaw_sdil hc (isStageLaw_stageLaw hK (ordered_U (α := α) (β := β) h1 h2))
  rw [wdil_U] at h
  have ho : (U α β ((√(c : ℝ))⁻¹ * y.1, (√(c : ℝ))⁻¹ * y.2)).ordered :=
    ordered_U (mul_nonneg hpos h1) (mul_nonneg hpos h2)
  exact N2_3.isStageLaw_unique hK ho h (isStageLaw_stageLaw hK ho)

theorem stt_sdil (c t : ℝ≥0) (a : Stage) : stt t (N61_1.sdil c a) =
    ((√(c : ℝ))⁻¹ * (stt (c * t) a).1, (√(c : ℝ))⁻¹ * (stt (c * t) a).2) := by
  refine Prod.ext ?_ ?_
  · show (√(c : ℝ))⁻¹ * a.W (c * t) - (√(c : ℝ))⁻¹ * a.V .left 0 (c * t) = _
    simp only [stt]; ring
  · show (√(c : ℝ))⁻¹ * a.V .right 0 (c * t) - (√(c : ℝ))⁻¹ * a.W (c * t) = _
    simp only [stt]; ring

/-- The time factor that scales space by `ρ`. -/
def tf (ρ : ℝ) : ℝ≥0 := (ρ⁻¹ ^ 2).toNNReal

theorem tf_ne {ρ : ℝ} (hρ : 0 < ρ) : tf ρ ≠ 0 := by
  have : 0 < ρ⁻¹ ^ 2 := by positivity
  exact (Real.toNNReal_pos.2 this).ne'

theorem sqrt_tf {ρ : ℝ} (hρ : 0 < ρ) : (√(tf ρ : ℝ))⁻¹ = ρ := by
  rw [tf, Real.coe_toNNReal _ (by positivity), Real.sqrt_sq (inv_nonneg.2 hρ.le), inv_inv]

theorem map_sdil_tf (hK : 0 < K) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {ρ : ℝ} (hρ : 0 < ρ) :
    (stageLaw K (U α β y)).map (N61_1.sdil (tf ρ)) =
      stageLaw K (U α β (ρ * y.1, ρ * y.2)) := by
  have h := map_sdil_U (α := α) (β := β) hK h1 h2 (tf_ne hρ)
  rwa [sqrt_tf hρ] at h

theorem stt_tf {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ≥0) (a : Stage) : stt t (N61_1.sdil (tf ρ) a) =
    (ρ * (stt (tf ρ * t) a).1, ρ * (stt (tf ρ * t) a).2) := by
  rw [stt_sdil, sqrt_tf hρ]

/-- **From `(1,0)` the state is interior at some fixed time.** -/
theorem exists_time_inner (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ a ∂stageLaw K (U α β (1, 0)), 0 < (stt c a).1 ∧ 0 < (stt c a).2 := by
  have hl : (U α β (1, 0)).legal := legal_U hα hβ zero_le_one le_rfl
  obtain ⟨e, X, hrun, hXa, hlaw⟩ := isStageLaw_stageLaw hK.1 hl.1
  have hlife := N6_3.life_eq_top_of_legal hl hrun
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hrun
  haveI := hE.1
  have hz : ∀ᵐ ω ∂e.law, ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      (stt s.toNNReal (X ω)).1 ≠ 0 ∧ (stt s.toNNReal (X ω)).2 ≠ 0 := by
    filter_upwards [hlife, hE.2.2.2.2.2] with ω hζ hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcL, hcR, -⟩ := hp
    have h3 := hcL ⟨0, by simp [U]⟩
    have h4 := hcR ⟨0, by simp [U]⟩
    have hζ' : ∀ s : ℝ, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < (Drive.life ∘ (Stage.toDrive ∘ X)) ω :=
      fun s => by show _ < (X ω).life; rw [hζ]; exact ENNReal.coe_lt_top
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h3),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h4),
      ae_restrict_mem measurableSet_Ioc] with s h5 h6 h7
    refine ⟨fun h => h5 ⟨h7.1.le, hζ' s, ?_⟩, fun h => h6 ⟨h7.1.le, hζ' s, ?_⟩⟩
    · exact sub_eq_zero.1 h
    · exact (sub_eq_zero.1 h).symm
  have hjm : Measurable (Function.uncurry fun (s : ℝ) (a : Stage) =>
      (StrongMarkov.cW a s.toNNReal - StrongMarkov.cV .left 0 a s.toNNReal,
        StrongMarkov.cV .right 0 a s.toNNReal - StrongMarkov.cW a s.toNNReal)) := by
    have hg : Measurable fun p : ℝ × Stage => (p.1.toNNReal, p.2) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
    have hW := StrongMarkov.measurable_cW_uncurry.comp hg
    have hL := (StrongMarkov.measurable_cV_uncurry .left 0).comp hg
    have hR := (StrongMarkov.measurable_cV_uncurry .right 0).comp hg
    exact (hW.sub hL).prodMk (hR.sub hW)
  set g : ℝ → Stage → ℝ × ℝ := fun s a =>
    (StrongMarkov.cW a s.toNNReal - StrongMarkov.cV .left 0 a s.toNNReal,
      StrongMarkov.cV .right 0 a s.toNNReal - StrongMarkov.cW a s.toNNReal) with hg
  have hgs : ∀ ω, (X ω).toDrive.frozen (U α β (1, 0)) → ∀ s : ℝ,
      g s (X ω) = stt s.toNNReal (X ω) := fun ω hf s => by
    have hC : X ω ∈ StrongMarkov.ContStage := ⟨hf.1, hf.2.1⟩
    simp only [hg, StrongMarkov.cW, StrongMarkov.cV, if_pos hC, stt]
  have hset : MeasurableSet {p : ℝ × e.space | (g p.1 (X p.2)).1 ≠ 0 ∧ (g p.1 (X p.2)).2 ≠ 0} := by
    have hm : Measurable fun p : ℝ × e.space => g p.1 (X p.2) :=
      hjm.comp (measurable_fst.prodMk (hXm.comp measurable_snd))
    exact ((measurableSet_singleton (0 : ℝ)).compl.preimage hm.fst).inter
      ((measurableSet_singleton (0 : ℝ)).compl.preimage hm.snd)
  have hz' : ∀ᵐ ω ∂e.law, ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      (g s (X ω)).1 ≠ 0 ∧ (g s (X ω)).2 ≠ 0 := by
    filter_upwards [hz, hae] with ω h1 h2
    filter_upwards [h1] with s hs
    rwa [hgs ω h2.1 s]
  have hcomm := (Measure.ae_ae_comm (μ := volume.restrict (Ioc (0 : ℝ) 1)) (ν := e.law)
    (p := fun s ω => (g s (X ω)).1 ≠ 0 ∧ (g s (X ω)).2 ≠ 0) hset).2 hz'
  haveI : NeZero (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]; simp⟩
  obtain ⟨s, hs, hs0⟩ := (hcomm.and (ae_restrict_mem measurableSet_Ioc)).exists
  have hs0' : 0 < s.toNNReal := Real.toNNReal_pos.2 hs0.1
  refine ⟨s.toNNReal, hs0', ?_⟩
  have hm : MeasurableSet {a : Stage | 0 < (stt s.toNNReal a).1 ∧ 0 < (stt s.toNNReal a).2} :=
    (measurableSet_lt measurable_const (measurable_stt _).fst).inter
      (measurableSet_lt measurable_const (measurable_stt _).snd)
  have hnn := ae_QK hK.1 hα hβ (y := (1, 0)) zero_le_one le_rfl hs0'
  rw [← hlaw] at hnn ⊢
  refine (ae_map_iff hXm.aemeasurable hm).2 ?_
  filter_upwards [ae_of_ae_map hXa hnn, hs, hae] with ω h1 h2 h3
  rw [hgs ω h3.1 s] at h2
  exact ⟨lt_of_le_of_ne h1.1 h2.1.symm, lt_of_le_of_ne h1.2.1 h2.2.symm⟩

end IGBlueprint.Lib.N8_2Fin
