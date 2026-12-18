import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N29_1

/-- Convergence to zero in truncated mean implies convergence in measure. -/
theorem tendstoInMeasure_zero_of_truncated {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (h : Tendsto (fun n => ∫ x, min 1 |X n x| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [sub_zero,Real.norm_eq_abs]
  let a := min 1 ε
  have ha : 0 < a := lt_min (by norm_num) hε
  have hbound (n : ℕ) : P.real {x | ε ≤ |X n x|} ≤
      (∫ x, min 1 |X n x| ∂P)/a := by
    let B := {x | ε ≤ |X n x|}
    have hB : NullMeasurableSet B P := nullMeasurableSet_le aemeasurable_const (hX n).abs
    have hZ : Integrable (fun x => min 1 |X n x|) P := by
      refine Integrable.of_bound (aemeasurable_const.min (hX n).abs).aestronglyMeasurable (C := 1) ?_
      exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) (abs_nonneg _))]; exact min_le_left _ _
    have hBi : Integrable (B.indicator (fun _ => a)) P :=
      (integrable_const _).indicator₀ hB
    have hh := integral_mono_ae hBi hZ (Eventually.of_forall fun x => by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
        exact min_le_min le_rfl hx
      · rw [indicator_of_notMem hx]
        exact le_min (by norm_num) (abs_nonneg _))
    rw [integral_indicator₀ hB,integral_const,smul_eq_mul] at hh
    exact (le_div_iff₀ ha).2 (by simpa [B,measureReal_def,mul_comm] using hh)
  have hlim := h.div_const a
  simp only [zero_div] at hlim
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbound hlim

/-- A finite sum of sequences converging to zero in measure converges to zero
in measure, by the triangle inequality and the union bound. -/
theorem tendstoInMeasure_add_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure P X atTop (fun _ => 0))
    (hY : TendstoInMeasure P Y atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n x => X n x+Y n x) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at *
  intro ε hε
  simp only [sub_zero,Real.norm_eq_abs] at *
  have hh := (hX (ε/2) (by positivity)).add (hY (ε/2) (by positivity))
  simp only [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => zero_le) ?_
  exact Eventually.of_forall fun n => (measure_mono (show
      {x | ε ≤ |X n x+Y n x|} ⊆ {x | ε/2 ≤ |X n x|} ∪ {x | ε/2 ≤ |Y n x|} from by
    intro x hx
    by_contra hn
    change ε ≤ |X n x+Y n x| at hx
    have h1 : |X n x| < ε/2 := lt_of_not_ge fun h => hn (Or.inl h)
    have h2 : |Y n x| < ε/2 := lt_of_not_ge fun h => hn (Or.inr h)
    exact (not_lt_of_ge hx) ((abs_add_le _ _).trans_lt (by linarith)))).trans (measure_union_le _ _)

/-- In a finite chain the endpoint difference converges in measure whenever
every successive difference does. Intermediate individual readings need not
have limits. -/
theorem tendstoInMeasure_telescoping {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → ℕ → Ω → ℝ} (m : ℕ)
    (h : ∀ j < m, TendstoInMeasure P (fun n x => B n (j+1) x-B n j x) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n x => B n m x-B n 0 x) atTop (fun _ => 0) := by
  induction m with
  | zero =>
    simp only [sub_self]
    intro ε hε
    simpa [not_le_of_gt hε] using tendsto_const_nhds (x := (0 : ℝ≥0∞))
  | succ m ih =>
    have hh := tendstoInMeasure_add_zero (ih (fun j hj => h j (hj.trans (Nat.lt_succ_self m))))
      (h m (Nat.lt_succ_self m))
    convert hh using 1
    funext n x
    ring

/-- Endpoint readings that already converge almost surely must agree if they can
be connected by finite chains of vanishing differences on a countable cover. -/
theorem ae_endpoint_eq_of_chains {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : ℕ → Ω → ℝ} {u v : Ω → ℝ}
    (hU : ∀ᵐ x ∂P, Tendsto (fun n => U n x) atTop (𝓝 (u x)))
    (hV : ∀ᵐ x ∂P, Tendsto (fun n => V n x) atTop (𝓝 (v x)))
    (E : ℕ → Set Ω) (hE : ∀ m, MeasurableSet (E m))
    (hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m)
    (hchain : ∀ m, ∃ B : ℕ → ℕ → Ω → ℝ,
      (∀ n, B n 0 = U n ∧ B n m = V n) ∧
      ∀ j < m, TendstoInMeasure (P.restrict (E m))
        (fun n x => B n (j+1) x-B n j x) atTop (fun _ => 0)) :
    ∀ᵐ x ∂P, u x = v x := by
  have hlocal (m : ℕ) : ∀ᵐ x ∂P.restrict (E m), u x = v x := by
    obtain ⟨B,hB,h⟩ := hchain m
    have ht := tendstoInMeasure_telescoping m h
    have ht' : TendstoInMeasure (P.restrict (E m)) (fun n x => V n x-U n x) atTop (fun _ => 0) := by
      have hB0 (n : ℕ) := (hB n).1
      have hBm (n : ℕ) := (hB n).2
      simpa only [hB0,hBm] using ht
    obtain ⟨ns,hns,hlim⟩ := ht'.exists_seq_tendsto_ae
    filter_upwards [ae_restrict_of_ae hU,ae_restrict_of_ae hV,hlim] with x hu hv hx
    have he := tendsto_nhds_unique ((hv.sub hu).comp hns.tendsto_atTop) hx
    linarith
  have hh : ∀ᵐ x ∂P, ∀ m, x ∈ E m → u x = v x :=
    ae_all_iff.2 fun m => (ae_restrict_iff' (hE m)).1 (hlocal m)
  filter_upwards [hh,hcover] with x hx ⟨m,hm⟩
  exact hx m hm

end IGBlueprint.Lib.N29_1
