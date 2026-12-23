import IGBlueprint.Lib.N42_3FinRst
import IGBlueprint.Lib.N42_3FinSml
import InteractingSLE.Spec.Supplement.GW2PsmTrace

/-!
# Node 42.3: the chord before it meets the first piece

`slit_step`: before the chord meets the first piece, its points lie in the closure of the tips after programs of constant times which
start with that piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Supp8.GB6 InteractingSLE.Sec7.StripSysField
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open IGBlueprint.Lib.N42_1Fin (turnW Reg)
open IGBlueprint.Lib.N40_1Fin (cut cs Al ae_rg)
open IGBlueprint.Lib.N47_2FinTip
open QuantumZipper (chiC)

variable {k : ℝ} {b : Steps} {φ : ℝ} {s : ℝ≥0}

/-- The points of a segment. -/
theorem seg_mem {v : Word} {a : Stage} (h : Reg v a) {r t : ℝ≥0} (hr : r ≤ t) : pt (a.η r) ∈ (a.segment t).trace := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  rw [hR, N19_2.trace_ofRaw]
  rcases eq_or_ne t 0 with rfl | ht
  · obtain rfl : r = 0 := le_antisymm hr bot_le
    exact ⟨0, by rw [hRu]; simp⟩
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    refine ⟨⟨r / t, by positivity, (div_le_one ht').2 hr⟩, ?_⟩
    rw [hRu]
    congr 2
    rw [show ((t : ℝ) * (r / t)) = r by field_simp]
    exact Real.toNNReal_coe

theorem exch_sphere (z : ℂ) : exchange (pt z) = sphereInv (z : OnePoint ℂ) := by
  by_cases hz : z = 0
  · subst hz
    rw [N6_3.exchange_zero, sphereInv_coe, ite_eq_left rfl]
    rfl
  · rw [N6_3.exchange_pt hz, sphereInv_coe_of_ne hz]
    rfl

/-- **The counterflow before the contact is in a closed set which contains its good points.** -/
theorem slit_det {η : ℝ≥0 → OnePoint ℂ} {α Γ : ℝ≥0 → ℂ} {ℓ : ℝ≥0 → ℝ≥0} {s : ℝ≥0} (hη : Continuous η) (hℓ : Continuous ℓ)
    (hα : ContinuousOn α (Icc 0 s))
    (hr : range ℓ = {t : ℝ≥0 | (t : ℝ≥0∞) < firstContactTime η ((fun t => (α t : OnePoint ℂ)) '' Icc 0 s)})
    (hΓ : TransientDenseQ Γ) {T : Set (OnePoint ℂ)}
    (hT : ∀ q : ℚ, Γ (q : ℝ).toNNReal ∈ QuantumZipper.H → η (ℓ (q : ℝ).toNNReal) ∈ closure T) {t : ℝ≥0}
    (ht : ∀ r ≤ t, ∀ q ≤ s, η r ≠ (α q : OnePoint ℂ)) : η t ∈ closure T := by
  have h1 : IsClosed ((fun t => (α t : OnePoint ℂ)) '' Icc 0 s) :=
    (isCompact_Icc.image_of_continuousOn (OnePoint.continuous_coe.comp_continuousOn hα)).isClosed
  have h2 : (t : ℝ≥0∞) < firstContactTime η ((fun t => (α t : OnePoint ℂ)) '' Icc 0 s) :=
    Theorem14.GW2Psm.lt_firstContactTime_of_forall h1 (lt_add_one t) hη.continuousOn fun u hu ⟨q, hq, he⟩ =>
      ht u hu q hq.2 he.symm
  obtain ⟨u, rfl⟩ : t ∈ range ℓ := by rw [hr]; exact h2
  have h3 : u ∈ closure {v : ℝ≥0 | ∃ q : ℚ, v = (q : ℝ).toNNReal ∧ Γ v ∈ QuantumZipper.H} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨q₁, a1, a2⟩ := exists_rat_btwn (show (u : ℝ) < u + ε by linarith)
    obtain ⟨q₂, a3, a4⟩ := exists_rat_btwn a2
    have a0 : (0 : ℝ) ≤ q₁ := u.coe_nonneg.trans a1.le
    obtain ⟨q, a5, a6, a7⟩ := hΓ.2 q₁ q₂ (by exact_mod_cast a0) (by exact_mod_cast a3)
    have a5' : (q₁ : ℝ) < q := by exact_mod_cast a5
    have a6' : (q : ℝ) < q₂ := by exact_mod_cast a6
    refine ⟨(q : ℝ).toNNReal, ⟨q, rfl, a7⟩, ?_⟩
    rw [NNReal.dist_eq, Real.coe_toNNReal _ (by linarith), abs_lt]
    constructor <;> linarith
  have h4 := map_mem_closure (hη.comp hℓ) h3 (t := closure T) (by rintro _ ⟨q, rfl, hq⟩; exact hT q hq)
  rwa [closure_closure] at h4

/-- **The counterflow before it meets the first piece.** -/
theorem slit_ae (hk : flowing k) (hb : b.valid) {W : ℝ≥0 → HField → ℝ} {ζ : HField → ℝ≥0∞} {γ : HField → ℝ≥0 → ℂ}
    (hcf : IsCenteredCounterflowDriver k b.law id W ζ) (hζ : ∀ᵐ ω ∂b.law, ζ ω = ⊤)
    (hγ : ∀ᵐ ω ∂b.law, IsGeneratingTrace (fun t => W t ω) ⊤ (γ ω) ∧ Tendsto (fun t => ‖γ ω t‖) atTop atTop)
    (hγc : ∀ᵐ ω ∂b.law, Continuous fun t => sphereInv (γ ω t : OnePoint ℂ))
    {A : Set ℝ} (hA : A.Countable) (hAo : A ⊆ ordinaryAngles) (hAd : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A) (hs : s ∈ ratT) :
    ∀ᵐ ω ∂b.law, (c0 k b ω).available k (sw φ s) → ∀ t : ℝ≥0,
      (∀ r ≤ t, ∀ q ≤ s, sphereInv (γ ω r : OnePoint ℂ) ≠ (((c0 k b ω).strand k φ).η q : OnePoint ℂ)) →
      sphereInv (γ ω t : OnePoint ℂ) ∈ closure (Tips₁ k A ratT φ (c0 k b ω)) := by
  have := N40_1Fin.prob_b hk.1 hb
  have : StandardBorelSpace HField := standardBorelSpace_distOn hWin
  have hG := N27_4Fin.gff_law hb
  obtain ⟨E, -, hF⟩ := exists_drv hk hb φ
  have hα := ae_flo hk hb φ hF (first_flow hk hb φ hF)
  set α := Theorem14.GW2aSingle.chosenTrace (fun t ω => (E ω).1 t) (fun ω => (E ω).2) with hαdef
  have hkey := ob_key hk hb φ s
  have hrec := rec_key hk hb φ hs.1 hF hα
  have hav : ∀ᵐ ω ∂b.law, (c0 k b ω).available k (sw φ s) ↔ (s : ℝ≥0∞) < (E ω).2 ∧ α ω s ∈ QuantumZipper.H :=
    hα.mono fun ω h => h.2.av hs.1
  obtain ⟨X, hXm, h1, h2⟩ := restart_good (h := id) (θ := φ) hk.1 hk.2 (hAo hφ).1.le (hAo hφ).2.le hb hG hcf hζ hγ hF
    (hα.mono fun ω h => h.1) s measurable_hc
    (by
      filter_upwards [hav, hrec] with ω a1 a2 a3 a4
      exact (a2 (a1.2 ⟨a3, a4⟩)).tr)
    measurable_ob measurableSet_EvB
    (by filter_upwards [hav, hkey] with ω a1 a2 using a2.1.trans a1)
    measurable_rho
    (by filter_upwards [hkey, hrec] with ω a1 a2 a3 using (a2 (a1.1.1 a3)).rc)
    (by filter_upwards [ob_law hk hb φ s] with ω₀ a1 a2 using ret_word (a1 a2))
  have h3 : ∀ᵐ ω ∂b.law, ∀ q : ℚ, _ := ae_all_iff.2 fun q : ℚ =>
    slit_point hk hb hA hAo hAd hφ hs hXm h1 (h2.mono fun ω h hω => (h hω).1) (q : ℝ).toNNReal
  filter_upwards [hα, hkey, hrec, h2, h3, hγc, hav, ae_driver_zero_continuousOn hF]
    with ω a1 a2 a3 a4 a5 a6 a7 a8 ha t ht
  have hω := a2.1.2 ha
  obtain ⟨g1, -, ℓ, g3, -, g5, g6⟩ := a4 hω
  obtain ⟨d1, d2⟩ := isGeneratingTrace_gb6Γ g1
  have hsl := (a7.1 ha).1
  have hαs : ∀ q ≤ s, α ω q = ((c0 k b ω).strand k φ).η q := fun q hq =>
    (a1.2.eq ha.1 q ((ENNReal.coe_le_coe.2 hq).trans_lt hsl)).2
  refine slit_det (α := α ω) a6 g3 ?_ g5 (transientDenseQ_of_isGeneratingTrace d1 (continuous_gb6WC _) g1.2 d2)
    (fun q hq => ?_) fun r hr q hq => by rw [hαs q hq]; exact ht r hr q hq
  · exact a1.1.2.1.mono fun q hq => ((ENNReal.coe_le_coe.2 hq.2).trans_lt hsl).le
  · rw [show sphereInv (γ ω (ℓ (q : ℝ).toNNReal) : OnePoint ℂ) = _ from g6 _ hq]
    have e := (a3 ha).map _ hq
    have e' := a5 q hω hq
    rw [← e] at e'
    exact e'

/-- The chord is the exchanged trace of the counterflow of the first paper. -/
theorem chord_drv {K : ℝ} {w : Word} (hK : 4 < K) (hw : w.legal) :
    ∃ (W : ℝ≥0 → HField → ℝ) (ζ : HField → ℝ≥0∞), IsCenteredCounterflowDriver (dual K) (w.outerSteps K).law id W ζ ∧
      ∀ᵐ ω ∂(w.outerSteps K).law, ζ ω = ⊤ ∧ ∃ a : Stage, N16_1Fin.Nice a ∧ (a.W = fun t => W t ω) ∧
        chord K w ω = a.path.map exchange := by
  have hk := hK_dual hK
  have hK0 : 0 < K := by linarith
  have hb : (w.outerSteps K).valid := outer_valid
  have := N40_1Fin.prob_b hk.1 hb
  have hh := hasData_law (w := w) (K := K) hb
  have hcf := InteractingSLE.Theorem14.GW4Traverse.isCenteredCounterflowDriver_cfDrv theorem12Param hk.1
    (w.outerSteps K).value (w.outerSteps K).changes N2_3.theorem13 hb hh
  refine ⟨_, _, hcf, ?_⟩
  obtain ⟨-, -, p3⟩ := N16_1Fin.counterflow_path hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (inW_legal hK0 hw) rfl
  have p4 := N33_1FinBd.counterflow_pair hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (inW_legal hK0 hw) rfl
  rw [paired_inW hK0 hw] at p4
  have h1 := (N15_6.fieldGraph_graphPath hK0 hw.1).2
  rw [← p4.2] at h1
  filter_upwards [p3, ae_of_ae_map p4.1 h1] with ω ⟨a0, a, a2, a3, a4⟩ b1
  refine ⟨a0, a, a2, a3, ?_⟩
  have b2 : graphPath K w (returnField (π * chiC (dual K)) (chiC (dual K)) ω) = _ := b1
  unfold chord
  rw [signedIn_eq, b2]
  exact congrArg (fun c : Curve => c.map exchange) a4

/-- **The chord before it meets the first piece.** -/
theorem slit_step : SlitStep := by
  intro K w A φ s hK hw hA hAo hAd hφ hs
  have hk := hK_dual hK
  have hb : (w.outerSteps K).valid := outer_valid
  obtain ⟨W, ζ, hcf, h1⟩ := chord_drv hK hw
  have h2 : ∀ ω : HField, ∃ a : Stage, (∃ a : Stage, N16_1Fin.Nice a ∧ (a.W = fun t => W t ω) ∧
      chord K w ω = a.path.map exchange) → N16_1Fin.Nice a ∧ (a.W = fun t => W t ω) ∧ chord K w ω = a.path.map exchange := by
    intro ω
    by_cases h : ∃ a : Stage, N16_1Fin.Nice a ∧ (a.W = fun t => W t ω) ∧ chord K w ω = a.path.map exchange
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(st K w ω).strand (dual K) φ, fun h' => absurd h' h⟩
  choose S hS using h2
  have h3 := h1.mono fun ω h => hS ω h.2
  have h4 := slit_ae (φ := φ) (s := s) (γ := fun ω => (S ω).η) hk hb hcf (h1.mono fun ω h => h.1)
    (h3.mono fun ω h => ⟨by have := h.1.trace; rwa [h.2.1] at this, by
      have e1 := h.1.1.2.2.2 h.1.2.1
      have e2 : Tendsto (S ω).η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 e1
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at e2
      exact tendsto_norm_cocompact_atTop.comp e2⟩)
    (h3.mono fun ω h => by
      simp only [← exch_sphere]
      exact N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp h.1.cont)) hA hAo hAd hφ hs
  filter_upwards [h3, h4, ae_rg hk hb 0 (cs [(φ, s)]) (valid_cs _)] with ω ⟨a1, _, a2⟩ a3 a4 ha u hu hd
  have ha' : (SwitchState.start (dual K) (w.outerSteps K) 0 ω).available (dual K) (φ, fun _ _ => (s : ℝ≥0∞)) := ha.1
  obtain ⟨g1, g2⟩ := a4 [] _ [] rfl trivial ha'.1
  have hp := past_first ha' g1 g2
  have hst : st K w ω = c0 (dual K) (w.outerSteps K) ω := start_root ω
  rcases N15_1.cf_time a1.1 a1.2.1 ⟨hu.1, hu.2.le⟩ with h | ⟨t, hut⟩
  · exact absurd h hu.2.ne
  rw [hut, a2, N15_1.cf_run a1.1 a1.2.1, exch_sphere, hst]
  refine a3 (by rw [← hst]; exact ha') t fun r hr q hq he => ?_
  have h5 : exchange (pt ((S ω).η r)) ∈ (chord K w ω).run '' Icc 0 u := by
    rw [hut]
    refine ⟨_, ⟨(N4_3Rep.Phi _ (N15_1.tauI r)).2.1, N15_1.Phi_tau_mono a1.1 a1.2.1 hr⟩, ?_⟩
    rw [a2, N15_1.cf_run a1.1 a1.2.1]
  refine disjoint_left.1 hd h5 ?_
  unfold st
  rw [hp, exch_sphere, he, ← hst]
  exact Or.inr (seg_mem g1 hq)

end IGBlueprint.Lib.N42_3Fin
