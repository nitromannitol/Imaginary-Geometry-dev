import IGBlueprint.Lib.N78_MseLim

/-!
# Node 78.1, the Markov step: `path_zero`

A harmonic function of a parameter, whose values at the exits through the levels of the two sets have weak limit `0`, is `0` at the start of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_not_mem exitPoint_mem_closure)

variable {Ω Θ : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace Θ] {W : Measure Ω}

theorem or_mem {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} {d f g : Ξ → ℝ} (hd : AEStronglyMeasurable d Q) (hf : MemLp f 2 Q) (hg : MemLp g 2 Q)
    (h : ∀ᵐ x ∂Q, d x = f x ∨ d x = g x ∨ d x = 0) : MemLp d 2 Q := by
  refine (hf.norm.add hg.norm).of_le hd (h.mono fun x h => ?_)
  show ‖d x‖ ≤ ‖‖f x‖ + ‖g x‖‖
  refine le_trans ?_ (le_abs_self _)
  rcases h with e | e | e <;> rw [e]
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [norm_zero]; positivity

/-- **The function is `0` at the start.** -/
theorem path_zero (hO : OrthStep) {Q : Measure Θ} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W)
    {x₀ : ℂ} (hx : ∀ ω, Z 0 ω = x₀) {m : ℕ} (hm : 0 < m) {C : ℝ} {U₁ U₂ : Θ → Set ℂ} {u : Θ × ℂ → ℝ} (gU₁ : Measurable fun x : Θ × ℂ => gauge (U₁ x.1) x.2)
    (gU₂ : Measurable fun x : Θ × ℂ => gauge (U₂ x.1) x.2) (mu : Measurable u)
    (good : ∀ᵐ θ ∂Q, (IsOpen (U₁ θ) ∧ U₁ θ ⊆ H) ∧ (IsOpen (U₂ θ) ∧ U₂ θ ⊆ H) ∧ Harmonic (U₁ θ ∩ U₂ θ) fun z => u (θ, z))
    (side : ∀ᵐ θ ∂Q, x₀ ∈ U₁ θ ∩ U₂ θ → ∀ᵐ ω ∂W,
      (∀ᶠ k in atTop, x₀ ∈ lev (U₁ θ) (ev₁ m (2 * k)) ∩ lev (U₂ θ) (ev₂ m (2 * k)) ∧
        exitPoint (lev (U₁ θ) (ev₁ m (2 * k)) ∩ lev (U₂ θ) (ev₂ m (2 * k))) (Z · ω) ∉ lev (U₁ θ) (ev₁ m (2 * k))) ∨
      ∀ᶠ k in atTop, x₀ ∈ lev (U₁ θ) (ev₁ m (2 * k + 1)) ∩ lev (U₂ θ) (ev₂ m (2 * k + 1)) ∧
        exitPoint (lev (U₁ θ) (ev₁ m (2 * k + 1)) ∩ lev (U₂ θ) (ev₂ m (2 * k + 1))) (Z · ω) ∉ lev (U₂ θ) (ev₂ m (2 * k + 1)))
    {K₁ K₂ : ℕ → Θ × Ω → ℝ} (b₁ : ∀ n, MemLp (K₁ n) 2 (Q.prod W) ∧ ∫ x, K₁ n x ^ 2 ∂Q.prod W ≤ C)
    (b₂ : ∀ n, MemLp (K₂ n) 2 (Q.prod W) ∧ ∫ x, K₂ n x ^ 2 ∂Q.prod W ≤ C)
    (w₁ : ∀ X : Θ × Ω → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K₁ n x ∂Q.prod W) atTop (𝓝 0))
    (w₂ : ∀ X : Θ × Ω → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K₂ n x ∂Q.prod W) atTop (𝓝 0))
    (v₁ : ∀ᵐ x ∂Q.prod W, ∀ n, x ∈ evs Ω x₀ U₁ U₂ m n → plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x ∉ lev (U₁ x.1) (ev₁ m n) →
      u (x.1, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x) = K₁ n x)
    (v₂ : ∀ᵐ x ∂Q.prod W, ∀ n, x ∈ evs Ω x₀ U₁ U₂ m n → plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x ∉ lev (U₂ x.1) (ev₂ m n) →
      u (x.1, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x) = K₂ n x) :
    ∀ᵐ θ ∂Q, x₀ ∈ U₁ θ ∩ U₂ θ → u (θ, x₀) = 0 := by
  have hW : IsProbabilityMeasure W := hZ.isProbabilityMeasure
  have zm : ∀ t, Measurable (Z t) := fun t => (hZ.measurable t).mono (𝓕.le t) le_rfl
  let y := plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m)
  let d := dval Z x₀ U₁ U₂ u m
  have my : ∀ n, Measurable (y n) := fun n => lev_exit_meas₂ gU₁ gU₂ zm hZ.continuous _ _
  have mE : ∀ n, MeasurableSet (evs Ω x₀ U₁ U₂ m n) := fun n =>
    (lev_event gU₁ (y := fun _ => x₀) measurable_const _).inter (lev_event gU₂ (y := fun _ => x₀) measurable_const _)
  have md : ∀ n, Measurable (d n) := fun n => (mu.comp (measurable_fst.prodMk (my n))).indicator (mE n)
  let N₁ : ℕ → Set (Θ × Ω) := fun n => evs Ω x₀ U₁ U₂ m n ∩ {x | y n x ∈ lev (U₁ x.1) (ev₁ m n)}ᶜ
  let N₂ : ℕ → Set (Θ × Ω) := fun n => evs Ω x₀ U₁ U₂ m n ∩ {x | y n x ∈ lev (U₂ x.1) (ev₂ m n)}ᶜ
  have mN₁ : ∀ n, MeasurableSet (N₁ n) := fun n => (mE n).inter (lev_event gU₁ (my n) _).compl
  have mN₂ : ∀ n, MeasurableSet (N₂ n) := fun n => (mE n).inter (lev_event gU₂ (my n) _).compl
  let C₁ : Set (Θ × Ω) := {x | ∀ᶠ k in atTop, x ∈ N₁ (2 * k)}
  let C₂ : Set (Θ × Ω) := {x | ∀ᶠ k in atTop, x ∈ N₂ (2 * k + 1)}
  have m₁ : MeasurableSet C₁ := meas_ev fun k => mN₁ (2 * k)
  have m₂ : MeasurableSet C₂ := meas_ev fun k => mN₂ (2 * k + 1)
  have dv : ∀ {n x}, x ∈ evs Ω x₀ U₁ U₂ m n → d n x = u (x.1, y n x) := fun h => indicator_of_mem h _
  have d0 : ∀ {n x}, x ∉ evs Ω x₀ U₁ U₂ m n → d n x = 0 := fun h => indicator_of_notMem h _
  have good' : ∀ᵐ x ∂Q.prod W, (IsOpen (U₁ x.1) ∧ U₁ x.1 ⊆ H) ∧ (IsOpen (U₂ x.1) ∧ U₂ x.1 ⊆ H) ∧ Harmonic (U₁ x.1 ∩ U₂ x.1) fun z => u (x.1, z) :=
    Measure.quasiMeasurePreserving_fst.ae good
  have hfin : ∀ᵐ x ∂Q.prod W, x₀ ∈ H → exitTime H (Z · x.2) ≠ ⊤ := by
    by_cases h : x₀ ∈ H
    · have h1 : ∀ᵐ ω ∂W, exitTime H (Z · ω) ≠ ⊤ := (hZ.ae_exitTime_H_lt_top hx h).mono fun ω h => h.ne
      exact (Measure.quasiMeasurePreserving_snd.ae h1).mono fun x hx _ => hx
    · exact .of_forall fun x hx => absurd hx h
  have hor : ∀ᵐ x ∂Q.prod W, ∀ n, d n x = K₁ n x ∨ d n x = K₂ n x ∨ d n x = 0 := by
    filter_upwards [v₁, v₂, good', hfin] with x a b g hf n
    by_cases hE : x ∈ evs Ω x₀ U₁ U₂ m n
    · have hxH : x₀ ∈ H := g.1.2 (lev_sub g.1.1 g.1.2 _ hE.1)
      by_cases h1 : y n x ∈ lev (U₁ x.1) (ev₁ m n)
      · have h2 : y n x ∉ lev (U₂ x.1) (ev₂ m n) := fun h2 => by
          refine exitPoint_not_mem ((lev_open _ _).inter (lev_open _ _)) (hZ.continuous x.2)
            (fin_of (hf hxH) ((inter_subset_left.trans (lev_sub g.1.1 g.1.2 (ev₁ m n))).trans g.1.2)) (show y n x ∈ _ from ⟨h1, h2⟩)
        exact Or.inr (Or.inl ((dv hE).trans (b n hE h2)))
      · exact Or.inl ((dv hE).trans (a n hE h1))
    · exact Or.inr (Or.inr (d0 hE))
  have hdm : ∀ n, MemLp (d n) 2 (Q.prod W) := fun n =>
    or_mem (md n).aestronglyMeasurable (b₁ n).1 (b₂ n).1 (hor.mono fun x h => h n)
  have hcov : ∀ᵐ x ∂Q.prod W, x ∈ C₁ ∨ x ∈ C₂ ∨ ∀ n, d n x = 0 := by
    have hs : MeasurableSet (C₁ ∪ (C₂ ∪ ⋂ n, (evs Ω x₀ U₁ U₂ m n)ᶜ)) := m₁.union (m₂.union (MeasurableSet.iInter fun n => (mE n).compl))
    have h1 : ∀ᵐ x ∂Q.prod W, x ∈ C₁ ∪ (C₂ ∪ ⋂ n, (evs Ω x₀ U₁ U₂ m n)ᶜ) := by
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
      filter_upwards [side, good] with θ a g
      by_cases hA : x₀ ∈ U₁ θ ∩ U₂ θ
      · filter_upwards [a hA] with ω b
        exact b.imp (fun h => h) fun h => Or.inl h
      · refine .of_forall fun ω => Or.inr (Or.inr (mem_iInter.2 fun n hE => hA ?_))
        exact ⟨lev_sub g.1.1 g.1.2 _ hE.1, lev_sub g.2.1.1 g.2.1.2 _ hE.2⟩
    filter_upwards [h1] with x h
    exact h.imp id fun h => h.imp id fun h n => d0 (mem_iInter.1 h n)
  have ho : ∀ i j, i ≤ j → ∫ x, d i x * d j x ∂Q.prod W = ∫ x, d i x ^ 2 ∂Q.prod W := fun i j hij => by
    have i1 : Integrable (fun x => d i x * d j x) (Q.prod W) := (hdm i).integrable_mul (hdm j)
    rw [integral_prod _ i1, integral_prod _ (hdm i).integrable_sq]
    refine integral_congr_ae (good.mono fun θ g => ?_)
    exact dval_orth hO hZ hx g.1.1 g.1.2 g.2.1.1 g.2.1.2 g.2.2 m hij
  have key := mart_zero (fun n => (md n).aestronglyMeasurable) b₁ b₂ w₁ w₂ hor m₁ m₂
    (by filter_upwards [v₁] with x a h
        exact h.mono fun k hk => (dv hk.1).trans (a _ hk.1 hk.2))
    (by filter_upwards [v₂] with x a h
        exact h.mono fun k hk => (dv hk.1).trans (a _ hk.1 hk.2)) hcov ho
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_all_iff.2 key), good] with θ hθ g hA
  obtain ⟨n, h1, h2⟩ := (((ev_lim hm).1.eventually (lev_compact g.1.1 g.1.2 isCompact_singleton (singleton_subset_iff.2 hA.1))).and
    ((ev_lim hm).2.eventually (lev_compact g.2.1.1 g.2.1.2 isCompact_singleton (singleton_subset_iff.2 hA.2)))).exists
  have hE : x₀ ∈ lev (U₁ θ) (ev₁ m n) ∩ lev (U₂ θ) (ev₂ m n) := ⟨singleton_subset_iff.1 h1, singleton_subset_iff.1 h2⟩
  have h3 := hZ.integral_exitPoint_eq hx ((lev_open (U₁ θ) (ev₁ m n)).inter (lev_open (U₂ θ) (ev₂ m n)))
    ((lev_bounded g.1.1 g.1.2 _).subset inter_subset_left) hE (u := fun z => u (θ, z)) fun z hz => g.2.2 z
      ⟨closure_lev g.1.1 g.1.2 _ (closure_mono inter_subset_left hz), closure_lev g.2.1.1 g.2.1.2 _ (closure_mono inter_subset_right hz)⟩
  rw [← h3]
  refine integral_eq_zero_of_ae (hθ.mono fun ω h => ?_)
  exact (dv (x := (θ, ω)) hE).symm.trans (h n)

end IGBlueprint.Lib.N78_Mse
