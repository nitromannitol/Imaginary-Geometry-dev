import IGBlueprint.Lib.N21_1PairEntranceLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LP.LP4HB

/-- Positive original-clock cuts of the uniform entrance limit solve
the exact marked equation. The nonzero width permits the previously
proved strong construction and deterministic continuous dependence,
without exchanging any singular integral with a pointwise limit. -/
theorem entrance_limit_positive_cut {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {z : ℝ × (ι → ℝ)} (U : ∀ n : ℕ, IterPaths F (fun _ => entranceStart z n))
    (V : IterPaths F (fun _ => (0,(0,z))))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω))
    {T a : ℝ≥0} (ha : 0 < a) (haT : a ≤ T)
    (hU : ∀ n, ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (B · ω) ((U n).1 · ω) T)
    (hV : ∀ᵐ ω ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ≤ T, ‖(U n).1 t ω-V.1 t ω‖<ε) :
    ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (fun t => B (a+t) ω-B a ω)
      (fun t => V.1 (a+t) ω) (T-a) := by
  let m := Real.sqrt (8*(a:ℝ))
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hsum : a+(T-a)=T := add_tsub_cancel_of_le haT
  have hwidth {n : ℕ} {ω : Ω} (h : MarkedPairPath q μ l r R dr (B · ω) ((U n).1 · ω) T) :
      m ≤ ((U n).1 a ω).1+((U n).1 a ω).2.1 := by
    have hN := h.nonneg a haT
    have hS := (h.width_growth hq ((U n).2.2.1 ω) hR.continuous hRp a haT).1
    exact Real.sqrt_le_iff.2 ⟨add_nonneg hN.1 hN.2,by nlinarith [sq_nonneg (((U n).1 0 ω).1+((U n).1 0 ω).2.1)]⟩
  have hpoint {ω : Ω}
      (hh : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ≤ T, ‖(U n).1 t ω-V.1 t ω‖<ε)
      (t : ℝ≥0) (ht : t ≤ T) : Tendsto (fun n => (U n).1 t ω) atTop (𝓝 (V.1 t ω)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    exact (hh ε hε).mono fun n hn => by simpa only [dist_eq_norm] using hn t ht
  let G := {ω : Ω | 0 ≤ (V.1 a ω).1 ∧ 0 ≤ (V.1 a ω).2.1 ∧ m ≤ (V.1 a ω).1+(V.1 a ω).2.1}
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [ae_all_iff.2 hU,hV] with ω hu hv
    have he := hpoint hv a haT
    have hx := continuous_fst.continuousAt.tendsto.comp he
    have hy := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp he
    have hw := hx.add hy
    exact ⟨ge_of_tendsto' hx fun n => ((hu n).nonneg a haT).1,
      ge_of_tendsto' hy fun n => ((hu n).nonneg a haT).2,
      ge_of_tendsto' hw fun n => hwidth (hu n)⟩
  have hGm : MeasurableSet[F a] G := by
    letI : MeasurableSpace Ω := F a
    have hx := (V.2.1 a).fst
    have hy := (V.2.1 a).snd.fst
    exact (measurableSet_le measurable_const hx).inter ((measurableSet_le measurable_const hy).inter
      (measurableSet_le measurable_const (hx.add hy)))
  let z' (ω : Ω) : MarkedPairState ι := if ω ∈ G then V.1 a ω else (m,(0,0))
  have hzm : Measurable[shiftFiltration F a 0] z' := by
    change Measurable[F (a+0)] z'
    rw [add_zero]
    exact Measurable.ite hGm (V.2.1 a) measurable_const
  have hzn (ω : Ω) : 0 ≤ (z' ω).1 ∧ 0 ≤ (z' ω).2.1 := by
    by_cases hω : ω ∈ G
    · exact ⟨by simpa only [z',hω,if_true] using hω.1,by simpa only [z',hω,if_true] using hω.2.1⟩
    · simp [z',hω,hm.le]
  have hzw (ω : Ω) : m ≤ (z' ω).1+(z' ω).2.1 := by
    by_cases hω : ω ∈ G
    · simpa only [z',hω,if_true] using hω.2.2
    · simp [z',hω]
  let B' (t : ℝ≥0) (ω : Ω) := B (a+t) ω-B a ω
  have hB' : IsFilteredBrownianReal (shiftFiltration F a) B' P := isFilteredBrownianReal_shift hB a
  have hBc' (ω : Ω) : Continuous (B' · ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hB0' (ω : Ω) : B' 0 ω=0 := by simp [B']
  obtain ⟨W,hW⟩ := exists_marked_positive_width (μ := μ) (l := l) (r := r) hq hl hr hm
    hzm hzn hzw (null_shift a hnull) hB' hBc' hB0' dr hR hRb hRp (T-a)
  filter_upwards [hGa,hV,ae_all_iff.2 hU,hW] with ω hG hv hu hw
  have hW0 : W.1 0 ω=V.1 a ω := by rw [W.2.2.2]; simp only [z',hG,if_true]
  obtain ⟨C,δ,hC,hδ,hcmp⟩ := exists_uniform_marked_comparison hq hl hr hm dr hR hRb hRp (hBc' ω) (T-a)
  apply hw.congr
  intro t ht
  have ht' : a+t ≤ T := (add_le_add_right ht a).trans_eq hsum
  have hNear : ∀ᶠ n in atTop, ‖(U n).1 a ω-W.1 0 ω‖ ≤ δ := by
    filter_upwards [hv δ hδ] with n hn
    rw [hW0]
    exact (hn a haT).le
  have he : ∀ᶠ n in atTop, ‖(U n).1 (a+t) ω-W.1 t ω‖ ≤ C*‖(U n).1 a ω-W.1 0 ω‖ := by
    filter_upwards [hNear] with n hn
    have hp := (hu n).shift hq (show a+(T-a)≤T by rw [hsum]) ((U n).2.2.1 ω) hR.continuous
    have hx := hcmp hp hw (((U n).2.2.1 ω).comp (continuous_const.add continuous_id))
      (W.2.2.1 ω) (by simpa only [add_zero] using hwidth (hu n))
      (by rw [W.2.2.2]; exact hzw ω) (by simpa only [add_zero] using hn) t ht
    simpa only [add_zero] using hx
  have hlim₁ : Tendsto (fun n => ‖(U n).1 (a+t) ω-W.1 t ω‖) atTop (𝓝 ‖V.1 (a+t) ω-W.1 t ω‖) :=
    ((hpoint hv (a+t) ht').sub_const (W.1 t ω)).norm
  have hlim₂ : Tendsto (fun n => C*‖(U n).1 a ω-W.1 0 ω‖) atTop (𝓝 0) := by
    rw [hW0]
    simpa only [sub_self,norm_zero,mul_zero] using
      tendsto_const_nhds.mul (((hpoint hv a haT).sub_const (V.1 a ω)).norm : Tendsto
        (fun n => ‖(U n).1 a ω-V.1 a ω‖) atTop (𝓝 ‖V.1 a ω-V.1 a ω‖))
  have hzero := le_antisymm (le_of_tendsto_of_tendsto hlim₁ hlim₂ he) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 hzero)).symm

end IGBlueprint.Lib.N21_1Pair
