import IGBlueprint.Lib.N72_0FinNic
import IGBlueprint.Lib.N27_1FinRdA
import IGBlueprint.Lib.CondKernelAe

/-!
# Node 72.0: one line on the image of another, as a measurable event

`On E e e' T T'`: near `-∞` the line of `e'` lies on the image under `E` of the line of `e`. `on_null`: for maps `E x` which are continuous and
measurable in `x` this is an event up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

/-- Near `-∞` the line `L'` lies on the image of the line `L`. -/
def On (E : ℂ → ℂ) (L L' : ℝ → ℂ) (T T' : ℝ) : Prop := ∃ t₀ ≤ T', ∀ t ≤ t₀, ∃ s ≤ T, L' t = E (L s)

/-- A map of logarithms. -/
structure Lm (E : ℂ → ℂ) : Prop where
  cont : ContinuousOn E {v | v.re < 0}
  low : ∀ M : ℝ, ∃ R : ℝ, ∀ v : ℂ, v.re < R → (E v).re < M

variable {E : ℂ → ℂ} {L L' : ℝ → ℂ} {T T' : ℝ}

theorem closed_line {F : ℝ → ℂ} (hF : ContinuousOn F (Iic T)) (hl : Tendsto (Complex.re ∘ F) atBot atBot) : IsClosed (F '' Iic T) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hl.eventually (eventually_lt_atBot (z.re - 1)))
  have h1 : z ∈ closure (F '' Icc a T) := by
    rw [Metric.mem_closure_iff] at hz ⊢
    intro ε hε
    obtain ⟨w, ⟨s, hs, rfl⟩, hw⟩ := hz (min ε 1) (lt_min hε one_pos)
    refine ⟨F s, ⟨s, ⟨?_, hs⟩, rfl⟩, hw.trans_le (min_le_left _ _)⟩
    by_contra h
    have h2 : (F s).re < z.re - 1 := ha s (not_le.1 h).le
    have h3 := Complex.abs_re_le_norm (z - F s)
    rw [← dist_eq_norm, Complex.sub_re] at h3
    have h4 := hw.trans_le (min_le_right _ _)
    linarith [le_abs_self (z.re - (F s).re)]
  have h2 : IsClosed (F '' Icc a T) := (isCompact_Icc.image_of_continuousOn (hF.mono Icc_subset_Iic_self)).isClosed
  rw [h2.closure_eq] at h1
  exact image_mono Icc_subset_Iic_self h1

theorem line_map (hE : Lm E) (hL : ContinuousOn L (Iic T)) (hl : Tendsto (Complex.re ∘ L) atBot atBot) (hn : ∀ s ≤ T, (L s).re < 0) :
    ContinuousOn (fun s => E (L s)) (Iic T) ∧ Tendsto (Complex.re ∘ fun s => E (L s)) atBot atBot := by
  refine ⟨hE.cont.comp hL fun s hs => hn s hs, tendsto_atBot.2 fun M => ?_⟩
  obtain ⟨R, hR⟩ := hE.low M
  filter_upwards [hl.eventually (eventually_lt_atBot R)] with s hs using (hR _ hs).le

/-- The countable form. -/
theorem on_iff (hE : Lm E) (hL : ContinuousOn L (Iic T)) (hl : Tendsto (Complex.re ∘ L) atBot atBot) (hn : ∀ s ≤ T, (L s).re < 0)
    (hL' : ContinuousOn L' (Iic T')) :
    On E L L' T T' ↔ ∃ N : ℕ, ∀ q : ℚ, (q : ℝ) < -(N : ℝ) → (q : ℝ) ≤ T' ∧ ∀ m : ℕ, ∃ s : ℚ, (s : ℝ) ≤ T ∧ ‖L' q - E (L s)‖ < 1 / ((m : ℝ) + 1) := by
  obtain ⟨c1, c2⟩ := line_map hE hL hl hn
  constructor
  · rintro ⟨t₀, h0, h1⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (-t₀)
    refine ⟨N, fun q hq => ⟨by linarith, fun m => ?_⟩⟩
    obtain ⟨s, hs, he⟩ := h1 q (by linarith)
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h2 := (Metric.continuousWithinAt_iff.1 (c1 s hs)) _ hm
    obtain ⟨δ, hδ, h3⟩ := h2
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s - δ < s by linarith)
    refine ⟨r, hr2.le.trans hs, ?_⟩
    have h4 := h3 (x := (r : ℝ)) (hr2.le.trans hs) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [he, ← dist_eq_norm, dist_comm]; exact h4
  · rintro ⟨N, hN⟩
    have hT : ∀ t < -(N : ℝ), t ≤ T' := fun t ht => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ht
      exact hq1.le.trans (hN q hq2).1
    refine ⟨-(N : ℝ) - 1, hT _ (by linarith), fun t ht => ?_⟩
    have ht' : t < -(N : ℝ) := by linarith
    have hcl := closed_line c1 c2
    suffices h : L' t ∈ closure ((fun s => E (L s)) '' Iic T) by
      rw [hcl.closure_eq] at h
      obtain ⟨s, hs, he⟩ := h
      exact ⟨s, hs, he.symm⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, h3⟩ := (Metric.continuousWithinAt_iff.1 (hL' t (hT t ht'))) (ε / 2) (half_pos hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min (t + δ) (-(N : ℝ)) from lt_min (by linarith) ht')
    obtain ⟨h4, h5⟩ := hN q (hq2.trans_le (min_le_right _ _))
    have h6 := h3 (x := (q : ℝ)) h4 (by
      have := hq2.trans_le (min_le_left _ _)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨s, hs, h7⟩ := h5 m
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    calc dist (L' t) (E (L s)) ≤ dist (L' t) (L' q) + dist (L' q) (E (L s)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h6) (by rw [dist_eq_norm]; exact h7.trans hm)
      _ = ε := add_halves ε

/-- A map which is measurable in the parameter and continuous in the variable, at a random point. -/
theorem aem_eval {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → ℂ → ℂ} (hE : ∀ v : ℂ, v.re < 0 → AEMeasurable (fun x => E x v) P)
    (hc : ∀ᵐ x ∂P, ContinuousOn (E x) {v | v.re < 0}) {w : Ω → ℂ} (hw : Measurable w) (hn : ∀ x, (w x).re < 0) :
    AEMeasurable (fun x => E x (w x)) P := by
  classical
  let A : ℕ → SimpleFunc ℂ ℂ := fun n => SimpleFunc.approxOn id measurable_id {v : ℂ | v.re < 0} (-1) (by simp) n
  have hA : ∀ n v, (A n v).re < 0 := fun n v => show A n v ∈ {v : ℂ | v.re < 0} from SimpleFunc.approxOn_mem measurable_id _ n v
  have h1 : ∀ n, AEMeasurable (fun x => E x (A n (w x))) P := fun n => by
    have h2 : (fun x => E x (A n (w x))) = fun x => ∑ v ∈ (A n).range, ((fun x => A n (w x)) ⁻¹' {v}).indicator (fun x => E x v) x := by
      funext x
      rw [Finset.sum_eq_single (A n (w x))]
      · rw [indicator_of_mem]; rfl
      · intro v _ hv
        exact indicator_of_notMem (fun h => hv h.symm) _
      · intro h
        exact absurd (SimpleFunc.mem_range_self _ _) h
    rw [h2]
    refine Finset.aemeasurable_fun_sum _ fun v hv => ?_
    obtain ⟨u, rfl⟩ := SimpleFunc.mem_range.1 hv
    exact (hE _ (hA n u)).indicator (((A n).measurable.comp hw) (measurableSet_singleton _))
  refine aemeasurable_of_tendsto_metrizable_ae atTop h1 ?_
  filter_upwards [hc] with x hx
  have h3 : Tendsto (fun n => A n (w x)) atTop (𝓝 (w x)) :=
    SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure (hn x))
  exact ((hx (w x) (hn x)).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun n => hA n _⟩)

end IGBlueprint.Lib.N72_0Fin.Loc
