import IGBlueprint.Lib.ExtMillerWuCv
import IGBlueprint.Lib.ExtMillerWuBd
import IGBlueprint.Lib.ExtMillerWuChd
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_7Dim

/-!
# Miller–Wu, intersection dimension: almost every chord carries the covering sums
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Dimension QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5I

/-- The driver and the trace of a chord. -/
structure Drv (c : Curve) (w : ℝ≥0 → ℝ) (η : ℝ → ℂ) : Prop where
  smp : Smp (fun s : ℝ => w s.toNNReal) η
  wc : Continuous w
  tr : c.finiteTrace = η '' Ici 0

/-- The sums near the times at which the trace is in the open half plane. -/
def Sums (α a : ℝ) (w : ℝ≥0 → ℝ) (η : ℝ → ℂ) : Prop :=
  ∀ t₀ : ℝ, 0 < t₀ → η t₀ ∈ QuantumZipper.H → ∃ ε > 0, ∀ q u : ℚ, 0 ≤ q → 0 < u → t₀ - ε < q → (q : ℝ) < t₀ → t₀ < q + u →
    (q : ℝ) + u < t₀ + ε → ∀ M : ℕ, 0 < M → ∑' p : GI M, ENNReal.ofReal (gw M a (qt u) (drA w (qt q)) p.1 p.2) *
      ENNReal.ofReal ((gR M p - gL M p) ^ α) ≠ ∞

theorem drv_of_stage {a : Stage} (h : a ∈ StrongMarkov.GoodSt) (hs : InjOn a.η univ) :
    Drv a.path a.W (fun s : ℝ => a.η s.toNNReal) := by
  obtain ⟨hg, hl, hcs, h0⟩ := h
  have hW : Continuous a.W := hcs.1
  have hgen : IsGeneratingTrace a.W ⊤ a.η := by have := hg.1; rwa [hl] at this
  have hηc : Continuous a.η := continuousOn_univ.1 (by simpa using hgen.2.1)
  refine ⟨⟨isLoewnerTrace_of_isGeneratingTrace hgen, hW.comp continuous_real_toNNReal, by simpa using h0,
    fun s hs' t ht he => ?_, ?_⟩, hW, ?_⟩
  · have := hs (mem_univ _) (mem_univ _) he
    exact (Real.toNNReal_eq_toNNReal_iff hs' ht).1 this
  · have h1 : Tendsto (fun t : ℝ≥0 => ‖a.η t‖) atTop atTop := by
      rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
        ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      exact hg.2.2.2 hl
    exact h1.comp tendsto_real_toNNReal_atTop
  · have hgd := PathMeasurable.good_of_generated hg
    ext z
    show pt z ∈ a.path.trace ↔ _
    rw [PathMeasurable.path_eq_raw hgd, N4_7Dim.trace_ofRaw]
    constructor
    · rintro ⟨u, hu⟩
      rw [PathMeasurable.raw_apply, ite_eq_left hgd] at hu
      unfold Stage.fromTime at hu
      split_ifs at hu with h1
      · exact ⟨((u : ℝ) / (1 - u)), div_nonneg u.2.1 (by linarith), OnePoint.coe_injective hu⟩
      · unfold Stage.endPoint at hu
        rw [ite_eq_left hl] at hu
        exact absurd hu (OnePoint.infty_ne_coe z)
    · rintro ⟨t, ht, rfl⟩
      have ht' : (0:ℝ) ≤ t := ht
      have h2 : t / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
      refine ⟨⟨t / (1 + t), by positivity, h2.le⟩, ?_⟩
      rw [PathMeasurable.raw_apply, ite_eq_left hgd]
      unfold Stage.fromTime
      rw [ite_eq_left h2]
      have h3 : t / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
      simp only [h3]

theorem chordal_map {k : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage} (hX : Measurable X)
    (hlaw : e.law.map X = stageLaw k w) (hg : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt) {p : Curve → Prop}
    (hstd : StandardBorelSpace e.space) (hP : IsProbabilityMeasure e.law) (h : ∀ᵐ ω ∂e.law, p (X ω).path) :
    ∀ᵐ c ∂chordal k w, p c := by
  rw [chordal_eq_map hX hlaw hg]
  refine ae_map_of_ae (PathMeasurable.measurable_path'.comp hX) ?_
  filter_upwards [h, hg] with ω h1 h2
  show p (Curve.ofRaw (PathMeasurable.raw (X ω)))
  rwa [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h2.1)]

/-- **Almost every chord carries the sums.** -/
theorem chordal_drv {k r α : ℝ} {w : Word} (hk : 0 < k) (hk4 : k ≤ 4) (hw : w.ready) (hl : w.legal) (hr : 0 ≤ r)
    (hrz : 0 ≤ rsZeta k r) (hlam : 0 < rsLam k r) (hs : 1 < α + rsLam k r - gg k r) :
    ∀ᵐ c ∂chordal k w, ∃ w' η, Drv c w' η ∧ Sums α (rsLam k r) w' η := by
  obtain ⟨e, X, hstd, hRun, hlaw⟩ := exists_std_run hk hl.1
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hfr⟩ := id hRun
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hk hl
    rw [← hlaw] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have hsimple := n2_8 k w ⟨hk, hk4⟩ hw
  rw [← hlaw] at hsimple
  have hsimple := ae_of_ae_map hXm.aemeasurable hsimple
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ := hgood.mono fun ω h => h.2.1
  refine chordal_map hXm hlaw hgood hstd hP ?_
  filter_upwards [hgood, hsimple, hζ, evo_sum hk hr hrz hlam hs hE hζ, hE.ae_forall_ne_of_mem_H, hE.2.2.2.2]
    with ω h1 h2 h3 h4 h5 h6
  have hinj : InjOn (X ω).η univ := by
    have := h2.1
    rwa [show {t : ℝ≥0 | (t : ℝ≥0∞) < (X ω).life} = univ by ext t; simp [h1.2.1]] at this
  refine ⟨_, _, drv_of_stage h1 hinj, fun t₀ ht₀ hH => ?_⟩
  have hgen : IsGeneratingTrace (fun t => (X ω).W t) ((Drive.life ∘ (Stage.toDrive ∘ X)) ω) (X ω).η := h1.1.1
  have hlt : ((t₀.toNNReal : ℝ≥0) : ℝ≥0∞) < (Drive.life ∘ (Stage.toDrive ∘ X)) ω := by rw [h3]; exact ENNReal.coe_lt_top
  obtain ⟨g1, g2⟩ := h5 _ hgen t₀.toNNReal hlt hH
  obtain ⟨ε, hε, hεg⟩ := exists_gap_half_lt (ζ := (Drive.life ∘ (Stage.toDrive ∘ X)) ω)
    (w := fun t => (X ω).W t) (vL := fun i t => ((Stage.toDrive ∘ X) ω).left w i t)
    (vR := fun i t => ((Stage.toDrive ∘ X) ω).right w i t) h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2.1 hlt
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn1, hn2⟩ := ((Filter.eventually_all.2 fun i => h0.eventually_le_const
      (half_pos (abs_pos.2 (sub_ne_zero.2 (g1 i))))).and (Filter.eventually_all.2 fun i => h0.eventually_le_const
      (half_pos (abs_pos.2 (sub_ne_zero.2 (g2 i)))))).exists
  refine ⟨ε, hε, fun q u hq hu k1 k2 k3 k4 M hM => h4 q u M n hM fun s hs1 hs2 => ?_⟩
  have hqt : (qt q : ℝ) = q := Real.coe_toNNReal _ (by exact_mod_cast hq)
  have hut : (qt u : ℝ) = u := Real.coe_toNNReal _ (by exact_mod_cast hu.le)
  have hs1' : (q : ℝ) ≤ s := by rw [← hqt]; exact_mod_cast hs1
  have hs2' : (s : ℝ) ≤ q + u := by rw [← hqt, ← hut]; exact_mod_cast hs2
  have hd : dist s t₀.toNNReal < ε := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ ht₀.le, abs_lt]
    constructor <;> linarith
  obtain ⟨G1, G2⟩ := hεg s hd
  exact ⟨fun i => (hn1 i).trans ((G1 i).resolve_right (g1 i)).le, fun i => (hn2 i).trans ((G2 i).resolve_right (g2 i)).le⟩

end IGBlueprint.Lib.ExtMillerWu
