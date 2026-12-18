import IGBlueprint.Lib.N21_1PairExtendedWindow
import InteractingSLE.Spec.Supplement.LP4HalfBallFuture

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open LP.LP4HB

/-- The usual initial completion property is inherited by every
deterministically shifted filtration. -/
theorem null_shift {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (a : ℝ≥0)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A) :
    ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[shiftFiltration F a 0] A := by
  intro A hA h0
  exact F.mono zero_le A (hnull A hA h0)

/-- Concatenation at a deterministic grid point is continuous and adapted
for any continuous adapted state space, if the new initial state is the
old value at the grid point. -/
def paste_grid {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    {F : Filtration ℝ≥0 mΩ} {z : Ω → E} {a : ℝ≥0} (U : IterPaths F z)
    (V : IterPaths (shiftFiltration F a) (U.1 a)) : IterPaths F z := by
  let W (t : ℝ≥0) (ω : Ω) := if a ≤ t then V.1 (t-a) ω else U.1 t ω
  have hWm (t : ℝ≥0) : Measurable[F t] (W t) := by
    by_cases ht : a ≤ t
    · simp only [W,ht,if_true]
      have h := V.2.1 (t-a)
      change Measurable[F (a+(t-a))] (V.1 (t-a)) at h
      rwa [add_tsub_cancel_of_le ht] at h
    · simpa only [W,ht,if_false] using U.2.1 t
  have hWc (ω : Ω) : Continuous (W · ω) := by
    have hc : Continuous (fun t : ℝ≥0 => t-a) := continuous_real_toNNReal.comp
      (NNReal.continuous_coe.sub continuous_const)
    refine Continuous.if_le ((V.2.2.1 ω).comp hc) (U.2.2.1 ω) continuous_const continuous_id ?_
    intro t ht
    change a = t at ht
    simp [← ht,V.2.2.2]
  have hW0 (ω : Ω) : W 0 ω = z ω := by
    by_cases ha : a = 0
    · subst a
      simp [W,V.2.2.2,U.2.2.2]
    · have h : ¬ a ≤ 0 := fun h => ha (le_antisymm h zero_le)
      simp only [W,h,if_false,U.2.2.2]
  exact ⟨W,hWm,hWc,hW0⟩

theorem paste_grid_of_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    {F : Filtration ℝ≥0 mΩ} {z : Ω → E} {a t : ℝ≥0} (U : IterPaths F z)
    (V : IterPaths (shiftFiltration F a) (U.1 a)) (h : t ≤ a) (ω : Ω) :
    (paste_grid U V).1 t ω = U.1 t ω := by
  change (if a ≤ t then V.1 (t-a) ω else U.1 t ω) = _
  rcases h.lt_or_eq with ht | ht
  · rw [if_neg (not_le_of_gt ht)]
  · subst t
    simp [V.2.2.2]

theorem paste_grid_of_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    {F : Filtration ℝ≥0 mΩ} {z : Ω → E} {a t : ℝ≥0} (U : IterPaths F z)
    (V : IterPaths (shiftFiltration F a) (U.1 a)) (h : a ≤ t) (ω : Ω) :
    (paste_grid U V).1 t ω = V.1 (t-a) ω := by
  change (if a ≤ t then V.1 (t-a) ω else U.1 t ω) = _
  rw [if_pos h]

/-- Read the nonsingular portion of a density on a translated grid
interval. This is also valid for an integrable reciprocal, including its
arbitrary value at contacts. -/
theorem integral_shift_grid {g : ℝ≥0 → ℝ} {a t : ℝ≥0} (ht : a ≤ t) :
    (∫ u in (a : ℝ)..t, g u.toNNReal) =
      ∫ u in (0 : ℝ)..(t-a : ℝ≥0), g (a+u.toNNReal) := by
  rw [← ChartRad.integral_shift g a (show 0 ≤ ((t-a:ℝ≥0):ℝ) from (t-a).2),← NNReal.coe_add,add_tsub_cancel_of_le ht]

/-- Once the successful grids agree pathwise on a finite clock horizon,
their eventual value is an adapted continuous process on the same
probability space. No measurable choice of a success index is required. -/
theorem exists_eventual_grid_limit {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [MetricSpace E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty E]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {z : Ω → E}
    (hzm : Measurable[F 0] z)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    (T : ℝ≥0) (U : ℕ → IterPaths F z)
    (hstable : ∀ᵐ ω ∂P, ∃ n, ∀ k ≥ n, ∀ t ≤ T, (U k).1 t ω = (U n).1 t ω) :
    ∃ V : IterPaths F z, ∀ᵐ ω ∂P, ∃ n, ∀ k ≥ n, ∀ t ≤ T,
      V.1 t ω = (U k).1 t ω := by
  classical
  let G (ω : Ω) := ∃ n, ∀ k ≥ n, ∀ t ≤ T, (U k).1 t ω = (U n).1 t ω
  let A := (toMeasurable P {ω | ¬G ω})ᶜ
  have hAm : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hAa : ∀ᵐ ω ∂P, ω ∈ A := by
    rw [ae_iff,show {ω | ω ∉ A} = toMeasurable P {ω | ¬G ω} by ext ω; simp [A],measure_toMeasurable]
    exact ae_iff.1 hstable
  have hA0 : MeasurableSet[F 0] A := by
    simpa only [compl_compl] using (hnull Aᶜ hAm.compl (ae_iff.1 hAa)).compl
  have hAg (ω : Ω) (hω : ω ∈ A) : G ω := by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  let V (t : ℝ≥0) (ω : Ω) := if ω ∈ A then limUnder atTop (fun n => (U n).1 (min t T) ω) else z ω
  have hVm (t : ℝ≥0) : Measurable[F t] (V t) := by
    letI : MeasurableSpace Ω := F t
    apply Measurable.ite (F.mono zero_le A hA0)
    · exact (StronglyMeasurable.limUnder (l := atTop) (fun n =>
        (((U n).2.1 (min t T)).mono (F.mono (min_le_left _ _)) le_rfl).stronglyMeasurable)).measurable
    · exact hzm.mono (F.mono zero_le) le_rfl
  have hread (ω : Ω) (hω : ω ∈ A) {n : ℕ}
      (hn : ∀ k ≥ n, ∀ t ≤ T, (U k).1 t ω = (U n).1 t ω) (t : ℝ≥0) :
      V t ω = (U n).1 (min t T) ω := by
    have he : (fun k : ℕ => (U k).1 (min t T) ω) =ᶠ[atTop] (fun _ => (U n).1 (min t T) ω) :=
      eventually_atTop.2 ⟨n,fun k hk => hn k hk _ (min_le_right _ _)⟩
    have h : Tendsto (fun k => (U k).1 (min t T) ω) atTop (𝓝 ((U n).1 (min t T) ω)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (U n).1 (min t T) ω) atTop _).congr' he.symm
    simp only [V,hω,if_true,h.limUnder_eq]
  have hVc (ω : Ω) : Continuous (V · ω) := by
    by_cases hω : ω ∈ A
    · obtain ⟨n,hn⟩ := hAg ω hω
      rw [show (fun t => V t ω) = fun t => (U n).1 (min t T) ω from funext (hread ω hω hn)]
      exact ((U n).2.2.1 ω).comp (continuous_id.min continuous_const)
    · simp only [V,hω,if_false]; exact continuous_const
  have hV0 (ω : Ω) : V 0 ω = z ω := by
    by_cases hω : ω ∈ A
    · obtain ⟨n,hn⟩ := hAg ω hω
      rw [hread ω hω hn,min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)]
      exact (U n).2.2.2 ω
    · simp only [V,hω,if_false]
  refine ⟨⟨V,hVm,hVc,hV0⟩,hAa.mono fun ω hω => ?_⟩
  obtain ⟨n,hn⟩ := hAg ω hω
  exact ⟨n,fun k hk t ht => by
    change V t ω = (U k).1 t ω
    rw [hread ω hω hn,min_eq_left ht,hn k hk t ht]⟩

/-- Construct finitely many consecutive one-window solutions at deterministic
grid points. The local condition refers only to the restriction of its path
to one cell, so extending the concatenation preserves every previous cell.
The invariant is imposed at all clock times, including exceptional samples
on which the local equation is not asserted. -/
theorem exists_finite_grid {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [TopologicalSpace E]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {z : Ω → E} (hzm : Measurable[F 0] z)
    (Inv : E → Prop) (hz : ∀ ω, Inv (z ω)) (h : ℝ≥0)
    (Good : ℕ → Ω → E → (ℝ≥0 → E) → Prop)
    (hcongr : ∀ n ω v (X Y : ℝ≥0 → E), (∀ t ≤ h, X t = Y t) → Good n ω v X → Good n ω v Y)
    (hstep : ∀ n : ℕ, ∀ w : Ω → E, Measurable[F ((n:ℝ≥0)*h)] w → (∀ ω, Inv (w ω)) →
      ∃ V : IterPaths (shiftFiltration F ((n:ℝ≥0)*h)) w,
        (∀ t ω, Inv (V.1 t ω)) ∧ ∀ᵐ ω ∂P, Good n ω (w ω) (V.1 · ω)) :
    ∀ N : ℕ, ∃ U : IterPaths F z, (∀ t ω, Inv (U.1 t ω)) ∧
      ∀ᵐ ω ∂P, ∀ n < N, Good n ω (U.1 ((n:ℝ≥0)*h) ω)
        (fun t => U.1 ((n:ℝ≥0)*h+t) ω) := by
  intro N
  induction N with
  | zero =>
    exact ⟨⟨fun _ => z,fun t => hzm.mono (F.mono zero_le) le_rfl,fun _ => continuous_const,fun _ => rfl⟩,
      fun _ ω => hz ω,ae_of_all _ fun ω n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨U,hUInv,hU⟩ := ih
    let a : ℝ≥0 := (N:ℝ≥0)*h
    obtain ⟨V,hVInv,hV⟩ := hstep N (U.1 a) (U.2.1 a) (hUInv a)
    let W := paste_grid U V
    refine ⟨W,fun t ω => ?_,?_⟩
    · rcases le_total t a with ht | ht
      · rw [show W.1 t ω = U.1 t ω from paste_grid_of_le U V ht ω]
        exact hUInv t ω
      · rw [show W.1 t ω = V.1 (t-a) ω from paste_grid_of_ge U V ht ω]
        exact hVInv _ _
    · filter_upwards [hU,hV] with ω hu hv
      intro n hn
      rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with hn' | he
      · have hna : (n:ℝ≥0)*h ≤ a := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn'.le) zero_le
        have hstart := paste_grid_of_le U V hna ω
        change W.1 ((n:ℝ≥0)*h) ω = U.1 ((n:ℝ≥0)*h) ω at hstart
        rw [hstart]
        apply hcongr n ω _ _ _ (fun t ht => ?_) (hu n hn')
        have hta : (n:ℝ≥0)*h+t ≤ a := by
          calc
            _ ≤ (n:ℝ≥0)*h+h := add_le_add_right ht _
            _ = ((n+1:ℕ):ℝ≥0)*h := by simp [Nat.cast_add,add_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt hn')) zero_le
        exact (paste_grid_of_le U V hta ω).symm
      · subst n
        have hstart := paste_grid_of_le U V (le_refl a) ω
        change W.1 a ω = U.1 a ω at hstart
        change Good N ω (W.1 a ω) (fun t => W.1 (a+t) ω)
        rw [hstart]
        apply hcongr N ω _ _ _ (fun t ht => ?_) hv
        have heq := paste_grid_of_ge U V (show a ≤ a+t from le_self_add) ω
        change W.1 (a+t) ω = V.1 (a+t-a) ω at heq
        rw [add_tsub_cancel_left] at heq
        exact heq.symm

end IGBlueprint.Lib.N21_1Pair
