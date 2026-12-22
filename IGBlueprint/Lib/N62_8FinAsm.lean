import IGBlueprint.Lib.N62_8FinInc
import IGBlueprint.Lib.N28_2FinRuleB
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N27_3K7Side
import IGBlueprint.Lib.N18_1FinAsm

/-!
# Node 62.8: the assembly

`n62_8_of_steps`: the frozen statement from the six steps of `N62_8FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

variable {d : Receiver} {a b : Passage} {U : Window} {k θ q t u : ℝ}

/-- The good samples of the held stage. -/
theorem stage_ae (hS : StageStep k) {S : Set Sample} (hc : Carrier k S) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → HeldStage} (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, StageGood k S (Y x).w (Y x).X (Y x).h := by
  obtain ⟨E, hE, h1, h2⟩ := hS S hc
  have : Nonempty (Stage × HField) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x⟩ : Nonempty Ω := by
      by_contra h'
      rw [not_nonempty_iff] at h'
      have := measure_univ (μ := P)
      rw [Set.eq_empty_of_isEmpty (univ : Set Ω), measure_empty] at this
      exact zero_ne_one this
    exact h.false ((Y x).X, (Y x).h)
  have h3 : MeasurableSet {p : (Word × (ℕ → ℝ)) × (Stage × HField) | (p.1.1, p.2) ∈ E} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hE
  filter_upwards [N1_1.ae_of_conditional hy h3 fun b J hJ => hJ.2.ae_le (h1 b.1 hJ.1)] with x hx
  exact h2 _ hx

/-- The stage does not run along the wall, so the wall and the ray have no common incoming arc. -/
theorem not_sameIn (hF : ContinuousOn d.F d.rim) (h0 : 0 < d.radius) (hi : InjOn d.F d.rim) {X : Curve}
    (hl : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → ∃ r ∈ Ioo s t, X.run r ∈ half)
    (ha : IsPath a) (hb : IsPath b) (ht : t ∈ Ioo (0 : ℝ) 1) {x₀ : ℝ} (hx : x₀ ∈ d.base) {ρ : ℝ → ℝ}
    (r1 : ContinuousOn ρ d.base) (r2 : StrictMonoOn (fun x => d.s.sign * ρ x) d.base)
    (r3 : ∀ x ∈ d.base, ρ x ∈ a.I ∧ d.F (realPt x) = pt (a.pos (ρ x))) {s' : ℝ} (hs' : s' ∈ Ico 0 t)
    {σ : ℝ → ℝ} (h : Carried d X b s' t σ) : ¬ a.sameIn b (ρ x₀) (σ t) := by
  intro hc
  have hσt := h.mem t ⟨hs'.2.le, le_rfl⟩
  obtain ⟨u', hu', τ, t0, t1, t2, t3⟩ := ((sameIn_iff ha hb (r3 x₀ hx).1 hσt.2.1).1 hc).symm
  have hN : ρ '' d.base ∈ 𝓝 (ρ x₀) := by
    have hop : IsOpen d.base := isOpen_Ioo
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hop x₀ hx
    have hsub : Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ d.base := fun y hy => hB (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have m1 : x₀ - ε / 2 ∈ d.base := hsub ⟨le_rfl, by linarith⟩
    have m2 : x₀ + ε / 2 ∈ d.base := hsub ⟨by linarith, le_rfl⟩
    have g1 := r2 m1 hx (by linarith)
    have g2 := r2 hx m2 (by linarith)
    have hcc := r1.mono hsub
    have hiv := intermediate_value_uIcc (a := x₀ - ε / 2) (b := x₀ + ε / 2) (f := ρ)
      (by rwa [uIcc_of_le (by linarith)])
    refine mem_of_superset ?_ (hiv.trans (by rw [uIcc_of_le (by linarith)]; exact image_mono hsub))
    cases hs : d.s <;> rw [hs] at g1 g2 <;> simp only [Side.sign] at g1 g2
    · rw [uIcc_of_ge (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
    · rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  -- near the visit the stage is on the wall
  have h1 : ∀ᶠ r in 𝓝[<] t, X.run r ∈ realPt '' d.base := by
    have e1 : Tendsto (fun r => -σ r) (𝓝[<] t) (𝓝[≥] (-σ t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (h.cont t ⟨hs'.2.le, le_rfl⟩).neg
        exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs'.2)
          Ioo_subset_Icc_self))
      · filter_upwards [Ioo_mem_nhdsLT hs'.2] with r hr
        exact neg_le_neg (h.mono ⟨hr.1.le, hr.2.le⟩ ⟨hs'.2.le, le_rfl⟩ hr.2).le
    have e2 : ∀ᶠ y in 𝓝[≥] (-σ t), y ∈ Icc (-σ t) u' := Icc_mem_nhdsGE hu'
    have e3 : ∀ᶠ y in 𝓝[≥] (-σ t), -τ y ∈ ρ '' d.base := by
      have := (t1 (-σ t) ⟨le_rfl, hu'.le⟩).neg
      rw [ContinuousWithinAt, Pi.neg_apply, t0, neg_neg, nhdsWithin_Icc_eq_nhdsGE hu'] at this
      exact this hN
    filter_upwards [e1.eventually e2, e1.eventually e3, Ioo_mem_nhdsLT hs'.2] with r k1 k2 k3
    obtain ⟨x, hx', hxe⟩ := k2
    have k4 := t3 _ k1
    simp only [neg, neg_neg] at k4
    have k5 := h.mem r ⟨k3.1.le, k3.2.le⟩
    refine ⟨x, hx', hi (real_mem_rim ⟨hx'.1.le, hx'.2.le⟩ h0) k5.1 ?_⟩
    rw [(r3 x hx').2, k5.2.2, hxe, k4]
  obtain ⟨p, hp, hp'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show t - 1 < t by linarith)).1 h1
  obtain ⟨r, hr, hr'⟩ := hl (max p 0) t (le_max_right _ _) (max_lt hp ht.1) ht.2
  obtain ⟨x, -, hx'⟩ := hp' ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
  obtain ⟨w, hw, hw'⟩ := hr'
  have := pt_inj (hw'.trans hx'.symm)
  rw [this] at hw
  exact absurd (show (0 : ℝ) < (x : ℂ).im from hw) (by simp)

end IGBlueprint.Lib.N62_8Fin
