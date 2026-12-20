import IGBlueprint.Lib.N21_1PairRadialMarkedDrift
import IGBlueprint.Lib.N21_1PairRadialCorner
import IGBlueprint.Lib.N21_1PairLocalContinuation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Adaptedness of the actual marked state is inherited from the frozen
radial past, with the redundant regular coordinates set to zero. -/
theorem adapted_markedRadialState {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} (a : CircleWord) (i₀ i₁ : a.Idx)
    (hX : Adapted F (fun t ω => (X ω).past t)) :
    ∀ t, Measurable[F t] (fun ω => markedRadialState a i₀ i₁ (X ω) t) := by
  intro t
  have hw : Measurable[F t] (fun ω => (X ω).W t) := by
    have h : Measurable[F t] (fun ω => (X ω).W (min t t)) := (measurable_pi_apply t).comp (hX t).fst
    simpa only [min_self] using h
  have hv (i : a.Idx) : Measurable[F t] (fun ω => (X ω).V i.val t+a.offset i) := by
    have h : Measurable[F t] (fun ω => (X ω).V i.val (min t t)) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply i.val).comp (hX t).snd.fst)
    simpa only [min_self] using h.add_const (a.offset i)
  have hg (i : a.Idx) : Measurable[F t] (fun ω => (X ω).gap a i t) := (hv i).sub hw
  refine (measurable_const.sub (hg i₁)).prodMk ((hg i₀).prodMk (hw.prodMk ?_))
  letI : MeasurableSpace Ω := F t
  apply Measurable.of_eval
  intro i
  by_cases hi : a.gap i=0 ∨ a.gap i=2*π
  · simp only [hi,if_true]; exact measurable_const
  · simp only [hi,if_false]; exact hv i

/-- Read the actual marked state as continuous adapted paths everywhere
after patching the exceptional initial null event. -/
theorem exists_markedRadial_state_paths {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} {i₀ i₁ : a.Idx}
    (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π) {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB₀ : ∀ ω, B 0 ω=0) (hX : Adapted F (fun t ω => (X ω).past t))
    (hsol : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S) :
    ∃ U : IterPaths F (fun _ => markedRadialStart a), ∀ᵐ ω ∂P, ∀ t,
      U.1 t ω=markedRadialState a i₀ i₁ (X ω) t := by
  classical
  let G := (toMeasurable P {ω | ¬(X ω).solves q μ a (B · ω)})ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff,show {ω | ω ∉ G} = toMeasurable P {ω | ¬(X ω).solves q μ a (B · ω)} by ext ω; simp [G],measure_toMeasurable]
    exact ae_iff.1 hsol
  have hG0 : MeasurableSet[F 0] G := by
    simpa only [compl_compl] using (hnull Gᶜ hGm.compl (ae_iff.1 hGa)).compl
  have hgood (ω : Ω) (hw : ω ∈ G) : (X ω).solves q μ a (B · ω) := by
    by_contra he
    exact hw (subset_toMeasurable P _ he)
  let U (t : ℝ≥0) (ω : Ω) := if ω ∈ G then markedRadialState a i₀ i₁ (X ω) t else markedRadialStart a
  have hUm (t : ℝ≥0) : Measurable[F t] (U t) :=
    Measurable.ite (F.mono zero_le _ hG0) (adapted_markedRadialState a i₀ i₁ hX t) measurable_const
  have hUc (ω : Ω) : Continuous (U · ω) := by
    by_cases hω : ω ∈ G
    · simpa only [U,hω,if_true] using continuous_markedRadialState (hgood ω hω).1
    · simp only [U,hω,if_false]; exact continuous_const
  have hU0 (ω : Ω) : U 0 ω=markedRadialStart a := by
    by_cases hω : ω ∈ G
    · simpa only [U,hω,if_true] using markedRadialState_zero hi₀ hi₁ (hgood ω hω) (hB₀ ω)
    · simp [U,hω]
  exact ⟨⟨U,hUm,hUc,hU0⟩,hGa.mono fun ω hw t => by simp [U,hw]⟩

/-- A common deterministic bound on the displacement of the marked
state from its initial value keeps every interior label away from both
singular endpoints and keeps both adjacent gaps small. -/
theorem markedRadial_small_window {a : CircleWord} (ha : a.ordered) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < π ∧ 0 < δ ∧ δ ≤ 1/10 ∧
      ∀ i₀ i₁ : a.Idx, ∀ (R : Radial) (t : ℝ≥0),
        ‖markedRadialState a i₀ i₁ R t-markedRadialStart a‖ ≤ δ →
        (2*π-R.gap a i₁ t ≤ 1/10 ∧ R.gap a i₀ t ≤ 1/10) ∧
        ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) → R.gap a i t ∈ Icc ε (2*π-ε) := by
  classical
  let G := Finset.univ.filter fun i : a.Idx => a.gap i=0 ∨ a.gap i=2*π
  have hG (i : a.Idx) (hi : i ∉ G) : a.gap i ∈ Ioo 0 (2*π) := by
    have hn : ¬(a.gap i=0 ∨ a.gap i=2*π) := by simpa [G] using hi
    exact ⟨lt_of_le_of_ne (ha.2 i).1 (Ne.symm (not_or.1 hn).1),lt_of_le_of_ne (ha.2 i).2 (not_or.1 hn).2⟩
  obtain ⟨η,hη,hηπ,s,-,-,h⟩ := finite_interior_window
    (X := fun i _ => a.gap i) (Y := fun i _ => a.gap i)
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => rfl) (fun _ => rfl) G hG one_pos
  let ε := η/2
  let δ := min (1/10) (η/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨ε,δ,by dsimp [ε]; positivity,by dsimp [ε]; linarith,hδ,min_le_left _ _,?_⟩
  intro i₀ i₁ R t hb
  let v := markedRadialState a i₀ i₁ R t
  let z := markedRadialStart a
  have hh : ‖v-z‖ ≤ δ := hb
  have hdx : |v.1-z.1| ≤ δ := (norm_prod_le_iff.1 hh).1
  have hdy : |v.2.1-z.2.1| ≤ δ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 hh).2).1
  have hdw : |v.2.2.1-z.2.2.1| ≤ δ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 hh).2).2).1
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [v,z,markedRadialState,markedRadialStart,sub_zero] using (le_abs_self (v.1-z.1)).trans (hdx.trans (min_le_left _ _))
  · simpa only [v,z,markedRadialState,markedRadialStart,sub_zero] using (le_abs_self (v.2.1-z.2.1)).trans (hdy.trans (min_le_left _ _))
  · intro i hi
    have hn : i ∉ G := by simpa [G] using hi
    have hinit := (h i hn 0 zero_le).1
    have hdV : |v.2.2.2 i-z.2.2.2 i| ≤ δ := by
      have hr : |v.2.2.2 i-z.2.2.2 i| ≤ ‖v.2.2.2-z.2.2.2‖ := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v.2.2.2-z.2.2.2) i
      exact hr.trans (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 hh).2).2).2
    have he : R.gap a i t-a.gap i=(v.2.2.2 i-z.2.2.2 i)-(v.2.2.1-z.2.2.1) := by
      simp only [v,z,markedRadialState,markedRadialStart,hi,if_false]
      unfold Radial.gap CircleWord.gap
      ring
    have hdist : |R.gap a i t-a.gap i| ≤ 2*δ := by
      rw [he]; exact (abs_sub _ _).trans (by linarith)
    have hδ' : δ ≤ η/4 := min_le_right _ _
    exact ⟨by dsimp [ε]; linarith [(abs_le.1 hdist).1,hinit.1],by dsimp [ε]; linarith [(abs_le.1 hdist).2,hinit.2]⟩

end IGBlueprint.Lib.N21_1Pair
