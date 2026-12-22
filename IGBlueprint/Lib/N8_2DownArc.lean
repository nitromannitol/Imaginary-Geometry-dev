import IGBlueprint.Lib.N8_2Split
import IGBlueprint.Lib.N8_2TV
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Big
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 8.2, rows 15-18: the downward comparison through truncated arcs (C1 board draft)

`downRead k r` is the incident-chart reading of the arc `Pass.arc` of the downward pass
(`downRead_eq`, definitional). Full-curve laws with a far force point are in general not close
in total variation, so the downward comparison `DownMatch` is reduced here to three local
estimates. Each holds for matched records outside small mass, after truncating the arcs by a
measurable `T` (for instance, stopping at the exit of a large ball):

* (a) rows 16/17 (C4 drift removal by Girsanov, C5 thresholds via the 8.1 word clause):
  the truncated arc laws are close in total variation;
* (b) row 18 (C6 hull displacement / transience): truncation moves each read arc little;
* (c) row 15 (C3 chart convergence): the two matched readings of one truncated arc are close.

* `near_map_self`: one law read by two maps gives `Near` with the outer mass of the
  far-apart set (no measurability of that set needed).
* `near_of_trunc`: (a), (b), (c) give `Near` between the two read laws (radius `4ρ`).
* `arcRead`, `arcLaw`: the arc before the chart and its law under the fresh field.
* `readKernel_eq`: a reading `Φ (r, y) = F r (arcRead … y)` has kernel `(arcLaw …).map (F r)`.
* `dist_map_map_le` (deterministic part of (c)): two charts that are `r`-close on a compact set
  containing a curve's trace read that curve `r`-close.
* `measure_far_eq_zero`: so (c) holds with zero mass once the truncated traces lie in such a
  compact set and the two charts are uniformly `r₀`-close there with `r₀ < ε/4` (C3).
* `stopAt`, `dist_stopAt_le` (deterministic part of (b)): a curve stopped at `τ` (its cut joined
  with the constant at the stopping point) is within the tail's deviation from that point.
* `DownArc k F M`: the named premise (a)+(b)+(c) for the matched family `M`.
* `DownSquash`, `downArc_of_squash`: with the squash truncation `T γ = γ.map φ` (continuous `φ`
  moved at most `ε/8` by the charts on a compact `K` holding the traces), (b) holds with mass zero
  (`measure_squash_far_eq_zero`, `exists_squash_delta`); only (a) and (c) remain.
* `downMatch_of_arc`: `DownArc k F M → DownMatch k (readKernel k Φ) M`, which is the
  `DownMatch` form that `N8_2Match.nearTop_of_matchTV` consumes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2DownArc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split
  IGBlueprint.Lib.N8_2Prox

section Generic

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **One law read twice.** The images of `μ` under `f` and `g` are `ρ`-near up to the outer
`μ`-mass of the points that `f` and `g` send at least `ρ` apart. -/
theorem near_map_self {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → X}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (ρ : ℝ) :
    Near ρ (μ {x | ρ ≤ dist (f x) (g x)}) (μ.map f) (μ.map g) := by
  intro B hB
  rw [Measure.map_apply_of_aemeasurable hf hB,
    Measure.map_apply_of_aemeasurable hg isOpen_thickening.measurableSet]
  have hsub : f ⁻¹' B ⊆ g ⁻¹' thickening ρ B ∪ {x | ρ ≤ dist (f x) (g x)} := by
    intro x hx
    by_cases h : ρ ≤ dist (f x) (g x)
    · exact Set.mem_union_right _ (show x ∈ {x | ρ ≤ dist (f x) (g x)} from h)
    · have hd : dist (g x) (f x) < ρ := by
        rw [dist_comm]
        exact not_le.1 h
      exact Set.mem_union_left _
        (Set.mem_preimage.2 (mem_thickening_iff.2 ⟨f x, Set.mem_preimage.1 hx, hd⟩))
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Truncated comparison.** If the truncated laws are close in total variation (a), truncation
moves each reading little (b), and the two readings of one truncated arc are close (c), then
the read laws are near. -/
theorem near_of_trunc {Z : Type} [MeasurableSpace Z] {μ₁ μ₂ : Measure Z} {T : Z → Z}
    (hT : Measurable T) {f₁ f₂ : Z → X} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {ρ : ℝ}
    (hρ : 0 < ρ) {η₁ η₂ η₃ η₄ : ℝ≥0∞}
    (ha : N8_2TV.TVLe (μ₁.map T) (μ₂.map T) η₁)
    (hb₁ : μ₁ {z | ρ ≤ dist (f₁ z) (f₁ (T z))} ≤ η₂)
    (hc : μ₂ {z | ρ ≤ dist (f₁ (T z)) (f₂ (T z))} ≤ η₃)
    (hb₂ : μ₂ {z | ρ ≤ dist (f₂ (T z)) (f₂ z)} ≤ η₄) :
    Near (ρ + ρ + ρ + ρ) (η₂ + η₁ + η₃ + η₄) (μ₁.map f₁) (μ₂.map f₂) := by
  have h1 : Near ρ η₂ (μ₁.map f₁) (μ₁.map (f₁ ∘ T)) :=
    near_mono le_rfl hb₁ (near_map_self μ₁ hf₁.aemeasurable (hf₁.comp hT).aemeasurable ρ)
  have h2 : Near ρ η₁ (μ₁.map (f₁ ∘ T)) (μ₂.map (f₁ ∘ T)) := by
    rw [← Measure.map_map hf₁ hT, ← Measure.map_map hf₁ hT]
    exact N8_2TV.near_of_tvLe hρ (N8_2TV.tvLe_map hf₁ ha)
  have h3 : Near ρ η₃ (μ₂.map (f₁ ∘ T)) (μ₂.map (f₂ ∘ T)) :=
    near_mono le_rfl hc
      (near_map_self μ₂ (hf₁.comp hT).aemeasurable (hf₂.comp hT).aemeasurable ρ)
  have h4 : Near ρ η₄ (μ₂.map (f₂ ∘ T)) (μ₂.map f₂) :=
    near_mono le_rfl hb₂ (near_map_self μ₂ (hf₂.comp hT).aemeasurable hf₂.aemeasurable ρ)
  exact near_trans (near_trans (near_trans h1 h2) h3) h4

end Generic

/-- **Two charts read one curve closely** (deterministic part of row 15). If the charts are
continuous and `r`-close on a compact set containing the trace, the two read curves are `r`-close. -/
theorem dist_map_map_le {c : Curve} {f g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) {r : ℝ}
    (h : ∀ z ∈ K, sdist (f z) (g z) ≤ r) : dist (c.map f) (c.map g) ≤ r := by
  rw [N17_2Chart.map_eq hK hc hf, N17_2Chart.map_eq hK hc hg, CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans
    (CurveBorel.mc_le _ _ _ fun u => ?_)
  rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply, OrderIso.refl_apply]
  exact h _ (hc (N17_2Chart.rep_mem_trace c u))

/-- **Uniformly close charts leave no far mass** (row 15 in mass form). If every truncated curve
has its trace in a compact `K` on which the charts are continuous and `r₀`-close with `r₀ < r`,
then no truncated curve is read `r`-far. -/
theorem measure_far_eq_zero (μ : Measure Curve) {T : Curve → Curve} {f g : SphereMap}
    {K : Set Sph} (hK : IsCompact K) (hT : ∀ γ, (T γ).trace ⊆ K) (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) {r₀ r : ℝ} (h : ∀ z ∈ K, sdist (f z) (g z) ≤ r₀) (hr : r₀ < r) :
    μ {γ | r ≤ dist ((T γ).map f) ((T γ).map g)} = 0 := by
  have e : {γ | r ≤ dist ((T γ).map f) ((T γ).map g)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun γ hγ =>
      not_le.2 ((dist_map_map_le hK (hT γ) hf hg h).trans_lt hr)
        (show r ≤ dist ((T γ).map f) ((T γ).map g) from hγ)
  rw [e, measure_empty]

/-- The curve stopped at parameter `τ`: its cut followed by the constant at the stopping point. -/
def stopAt (c : Curve) (τ : ℝ) : Curve := (c.part 0 τ).join (Curve.const (c.run τ))

/-- **Stopping moves a curve by at most the deviation of its tail** (deterministic part of
row 18). -/
theorem dist_stopAt_le {c : Curve} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hL : 0 < N1_1.Lc c)
    (h1 : c.run τ ≠ c.run 1) {K : Set Sph} (hK : IsCompact K) (htail : (c.part τ 1).trace ⊆ K)
    {r : ℝ} (hr : ∀ z ∈ K, sdist z (c.run τ) ≤ r) : dist c (stopAt c τ) ≤ r := by
  have hab : (c.part 0 τ).finish = (c.part τ 1).start := by
    rw [N1_1J.part_finish, N1_1J.part_start]
  have hab' : (c.part 0 τ).finish = (Curve.const (c.run τ)).start := by
    rw [N1_1J.part_finish, N17_2Big.start_const]
  have h2 : dist (c.part τ 1) (Curve.const (c.run τ)) ≤ r := by
    have e1 : (c.part τ 1).map id = c.part τ 1 := N1_1.map_id _
    have e2 : (c.part τ 1).map (fun _ => c.run τ) = Curve.const (c.run τ) := rfl
    rw [← e1, ← e2]
    exact dist_map_map_le hK htail continuousOn_id continuousOn_const fun z hz => hr z hz
  calc dist c (stopAt c τ)
      = dist ((c.part 0 τ).join (c.part τ 1)) (stopAt c τ) := by
        rw [N1_1J.join_part c hτ hL h1]
    _ ≤ max (dist (c.part 0 τ) (c.part 0 τ)) (dist (c.part τ 1) (Curve.const (c.run τ))) :=
        CurveMeas.dist_join_le hab hab'
    _ ≤ r := max_le (by rw [dist_self]; exact dist_nonneg.trans h2) h2

/-- The downward arc before the incident chart: the `Pass.arc` inside `downRead`. -/
def arcRead (k : ℝ) (s : Side) (u : Wall) (noise : HField) : Curve :=
  Pass.arc ⟨k, s.opp, u.flip, pullAdd hWin (fun y => -y⁻¹)
      (fun y => chi k * (2 * y.arg - Real.pi) + s.sign * 2 * lp k) noise⟩

/-- **The downward reading is the incident chart of the arc** (definitional). -/
theorem downRead_eq (k : ℝ) (r : UpData) (noise : HField) :
    downRead k r noise = (arcRead k r.2.2.1 r.2.2.2 noise).map
      ((incident (arcOf r.2.1) r.2.2.1.opp.sign).chart ∘ exchange) := rfl

/-- The law of the downward arc under the fresh field of the remaining wall. -/
def arcLaw (k : ℝ) (s : Side) (u : Wall) : Measure Curve :=
  ((passWord k s u).field k).map (arcRead k s u)

/-- **A reading through the arc has kernel the read arc law.** -/
theorem readKernel_eq {k : ℝ} {Φ : UpData × HField → Curve} {F : UpData → Curve → Curve}
    (hF : ∀ r, Measurable (F r)) (hΦ : ∀ r y, Φ (r, y) = F r (arcRead k r.2.2.1 r.2.2.2 y))
    (hθ : ∀ s u, AEMeasurable (arcRead k s u) ((passWord k s u).field k)) (r : UpData) :
    readKernel k Φ r = (arcLaw k r.2.2.1 r.2.2.2).map (F r) := by
  have e : (fun y => Φ (r, y)) = F r ∘ arcRead k r.2.2.1 r.2.2.2 := funext fun y => hΦ r y
  unfold readKernel arcLaw
  rw [e, AEMeasurable.map_map_of_aemeasurable (hF r).aemeasurable (hθ _ _)]

/-- **The truncated downward comparison (rows 15-18, named premise).** For every `ε`, some
tolerance and some measurable set of original records of mass at least `1 - ε` such that every
matched pair has a measurable truncation with (a) truncated arc laws `ε/4`-close in total
variation, (b) truncation moving each reading `ε/4` except on mass `ε/4`, and (c) the two
readings of one truncated arc `ε/4`-close except on mass `ε/4`. -/
def DownArc (k : ℝ) (F : UpData → Curve → Curve) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Set UpData, MeasurableSet A ∧ upLaw k w Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ l ∈ M ρ, l.2 ∈ A → ∃ T : Curve → Curve, Measurable T ∧
        N8_2TV.TVLe ((arcLaw k l.1.2.2.1 l.1.2.2.2).map T) ((arcLaw k l.2.2.2.1 l.2.2.2.2).map T)
          (ENNReal.ofReal (ε / 4)) ∧
        arcLaw k l.1.2.2.1 l.1.2.2.2 {γ | ε / 4 ≤ dist (F l.1 γ) (F l.1 (T γ))} ≤
          ENNReal.ofReal (ε / 4) ∧
        arcLaw k l.2.2.2.1 l.2.2.2.2 {γ | ε / 4 ≤ dist (F l.1 (T γ)) (F l.2 (T γ))} ≤
          ENNReal.ofReal (ε / 4) ∧
        arcLaw k l.2.2.2.1 l.2.2.2.2 {γ | ε / 4 ≤ dist (F l.2 (T γ)) (F l.2 γ)} ≤
          ENNReal.ofReal (ε / 4)

theorem four_quarters {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) +
      ENNReal.ofReal (ε / 4) = ENNReal.ofReal ε := by
  have hq : 0 ≤ ε / 4 := by linarith
  have h2 : 0 ≤ ε / 4 + ε / 4 := by linarith
  have h3 : 0 ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
  rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add h2 hq, ← ENNReal.ofReal_add h3 hq]
  congr 1
  ring

/-- **DownMatch from the truncated comparison.** -/
theorem downMatch_of_arc {k : ℝ} {Φ : UpData × HField → Curve} {F : UpData → Curve → Curve}
    {M : ℝ → Set (UpData × UpData)} (hF : ∀ r, Measurable (F r))
    (hΦ : ∀ r y, Φ (r, y) = F r (arcRead k r.2.2.1 r.2.2.2 y))
    (hθ : ∀ s u, AEMeasurable (arcRead k s u) ((passWord k s u).field k))
    (h : DownArc k F M) : DownMatch k (readKernel k Φ) M := by
  intro w hw ht ε hε
  obtain ⟨ρ, hρ, A, hA, hAc, hl⟩ := h w hw ht ε hε
  refine ⟨ρ, hρ, A, hA, hAc, fun l hlM hlA => ?_⟩
  obtain ⟨T, hT, ha, hb₁, hc, hb₂⟩ := hl l hlM hlA
  rw [readKernel_eq hF hΦ hθ, readKernel_eq hF hΦ hθ]
  have hq : 0 < ε / 4 := by linarith
  have key := near_of_trunc hT (hF l.1) (hF l.2) hq ha hb₁ hc hb₂
  refine near_mono (le_of_eq ?_) (le_of_eq (four_quarters hε.le)) key
  ring

/-! ### Squash truncation: the deterministic form of (b)

Take `T γ = γ.map φ`, for a continuous `φ` that keeps a compact `K` holding the traces and moves
each point of `K` so little that the charts move it at most `ε/8`. Then `T` is measurable and
(b) holds with mass zero; nothing probabilistic is needed. For the downward arc, `φ` can squash
a neighbourhood of `∞` (which `exchange` sends to the base point of the chart) onto `∞`. The
transience estimate then belongs to (a). -/

/-- **Uniform continuity in the spherical distance.** -/
theorem exists_squash_delta {g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ w ∈ K, sdist z w < δ → sdist (g z) (g w) ≤ ε := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun z hz w hw hzw => ?_⟩
  have h1 : dist z w < δ := (CurveBorel.dist_le_sdist _ _).trans_lt hzw
  have h2 := h z hz w hw h1
  calc sdist (g z) (g w) ≤ Real.pi / 2 * dist (g z) (g w) := CurveBorel.sdist_le_dist _ _
    _ ≤ Real.pi / 2 * (ε / 2) := mul_le_mul_of_nonneg_left h2.le (by positivity)
    _ ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hε.le]

/-- **A squash moves no reading far** (the deterministic form of (b)). -/
theorem measure_squash_far_eq_zero (μ : Measure Curve) {g φ : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hμ : ∀ᵐ γ ∂μ, γ.trace ⊆ K) (hg : ContinuousOn g K)
    (hφ : ContinuousOn φ K) (hφK : MapsTo φ K K) {r₀ r : ℝ}
    (h : ∀ z ∈ K, sdist (g z) (g (φ z)) ≤ r₀) (hr : r₀ < r) :
    μ {γ | r ≤ dist (γ.map g) ((γ.map φ).map g)} = 0 := by
  refine measure_mono_null (fun γ hγ => ?_) (ae_iff.1 hμ)
  have hγ' : r ≤ dist (γ.map g) ((γ.map φ).map g) := hγ
  show ¬γ.trace ⊆ K
  intro hγK
  rw [N17_2Chart.map_map hK hK hγK hφ hφK hg] at hγ'
  have hle : dist (γ.map g) (γ.map (g ∘ φ)) ≤ r₀ :=
    dist_map_map_le hK hγK hg (hg.comp hφ hφK) fun z hz => h z hz
  exact not_le.2 (hle.trans_lt hr) hγ'

/-- **The named premise with squash truncations.** Per matched pair: a compact `K` holding both
arcs' traces, on which both charts are continuous; a continuous `φ` keeping `K` and moved at most
`ε/8` by both charts; (a) the squashed arc laws are `ε/4`-close in total variation; (c) the two
charts read one squashed arc `ε/4`-close except on mass `ε/4`. -/
def DownSquash (k : ℝ) (G : UpData → SphereMap) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Set UpData, MeasurableSet A ∧ upLaw k w Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ l ∈ M ρ, l.2 ∈ A → ∃ (K : Set Sph) (φ : SphereMap), IsCompact K ∧ Continuous φ ∧
        MapsTo φ K K ∧
        (∀ᵐ γ ∂(arcLaw k l.1.2.2.1 l.1.2.2.2), γ.trace ⊆ K) ∧
        (∀ᵐ γ ∂(arcLaw k l.2.2.2.1 l.2.2.2.2), γ.trace ⊆ K) ∧
        ContinuousOn (G l.1) K ∧ ContinuousOn (G l.2) K ∧
        (∀ z ∈ K, sdist (G l.1 z) (G l.1 (φ z)) ≤ ε / 8) ∧
        (∀ z ∈ K, sdist (G l.2 z) (G l.2 (φ z)) ≤ ε / 8) ∧
        N8_2TV.TVLe ((arcLaw k l.1.2.2.1 l.1.2.2.2).map fun γ => γ.map φ)
          ((arcLaw k l.2.2.2.1 l.2.2.2.2).map fun γ => γ.map φ) (ENNReal.ofReal (ε / 4)) ∧
        arcLaw k l.2.2.2.1 l.2.2.2.2
            {γ | ε / 4 ≤ dist ((γ.map φ).map (G l.1)) ((γ.map φ).map (G l.2))} ≤
          ENNReal.ofReal (ε / 4)

/-- **`DownArc` from squash truncations**: (b) is discharged deterministically. -/
theorem downArc_of_squash {k : ℝ} {G : UpData → SphereMap} {M : ℝ → Set (UpData × UpData)}
    (h : DownSquash k G M) : DownArc k (fun r γ => γ.map (G r)) M := by
  intro w hw ht ε hε
  obtain ⟨ρ, hρ, A, hA, hAc, hl⟩ := h w hw ht ε hε
  refine ⟨ρ, hρ, A, hA, hAc, fun l hlM hlA => ?_⟩
  obtain ⟨K, φ, hK, hφ, hφK, h1K, h2K, hG1, hG2, hc1, hc2, ha, hc⟩ := hl l hlM hlA
  have h8 : ε / 8 < ε / 4 := by linarith
  have hb₁ := measure_squash_far_eq_zero (arcLaw k l.1.2.2.1 l.1.2.2.2) hK h1K hG1
    hφ.continuousOn hφK hc1 h8
  have hb₂ := measure_squash_far_eq_zero (arcLaw k l.2.2.2.1 l.2.2.2.2) hK h2K hG2
    hφ.continuousOn hφK hc2 h8
  refine ⟨fun γ => γ.map φ, (N17_2Chart.continuous_mapCurve hφ).measurable, ha, ?_, hc, ?_⟩
  · show arcLaw k l.1.2.2.1 l.1.2.2.2
        {γ | ε / 4 ≤ dist (γ.map (G l.1)) ((γ.map φ).map (G l.1))} ≤ ENNReal.ofReal (ε / 4)
    rw [hb₁]
    exact zero_le
  · have e : {γ : Curve | ε / 4 ≤ dist ((γ.map φ).map (G l.2)) (γ.map (G l.2))} =
        {γ | ε / 4 ≤ dist (γ.map (G l.2)) ((γ.map φ).map (G l.2))} := by
      ext γ
      exact ⟨fun hγ => le_of_le_of_eq hγ (dist_comm _ _),
        fun hγ => le_of_le_of_eq hγ (dist_comm _ _)⟩
    show arcLaw k l.2.2.2.1 l.2.2.2.2
        {γ | ε / 4 ≤ dist ((γ.map φ).map (G l.2)) (γ.map (G l.2))} ≤ ENNReal.ofReal (ε / 4)
    rw [e, hb₂]
    exact zero_le

end IGBlueprint.Lib.N8_2DownArc
