import IGBlueprint.Lib.N21_1PairData

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC IGBlueprint.Lib.StrongW

/-- An equation known only before a finite stop still gives a primitive
on the whole real line when its density and path are stopped at that
same time. The reciprocal need only be integrable up to the stop. -/
theorem isPrim_stopPath_local {F : ℝ≥0 → ℝ} {g : ℝ → ℝ} {τ : ℝ≥0}
    (hg : IntervalIntegrable g volume 0 τ)
    (hF : ∀ t ≤ τ, F t = F 0 + ∫ v in (0 : ℝ)..t, g v) :
    IsPrim (fun v : ℝ => F (min v.toNNReal τ)) (cutAt τ (posDens g)) := by
  let k := cutAt (τ : ℝ) (posDens g)
  have hk : k = (Ioo (0 : ℝ) (τ : ℝ)).indicator g := by
    funext u
    by_cases h₀ : 0 < u <;> by_cases hτ : u < (τ:ℝ) <;>
      simp [k,cutAt,posDens,indicator,mem_Ioo,h₀,hτ]
  have hki : Integrable k := by
    rw [hk,integrable_indicator_iff measurableSet_Ioo]
    exact hg.1.mono_set Ioo_subset_Ioc_self
  have hI (t : ℝ≥0) (ht : t ≤ τ) :
      (∫ v in (0 : ℝ)..t, k v) = ∫ v in (0 : ℝ)..t, g v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (τ : ℝ))] with u hu hIu
    rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hIu
    have hlt : u < (τ:ℝ) := lt_of_le_of_ne (hIu.2.trans (NNReal.coe_le_coe.2 ht)) hu
    simp [k,cutAt,posDens,hlt,hIu.1]
  have hEq (t : ℝ≥0) : F (min t τ) = F (min 0 τ) + ∫ v in (0 : ℝ)..t, k v := by
    rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ τ)]
    by_cases ht : t ≤ τ
    · rw [min_eq_left ht,hI t ht]
      exact hF t ht
    · have ht' := le_of_not_ge ht
      rw [min_eq_right ht',hF τ le_rfl,← hI τ le_rfl]
      have hz : (∫ v in (τ : ℝ)..t, k v) = 0 := by
        calc
          _ = ∫ v in (τ:ℝ)..t, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro u hu
            rw [uIcc_of_le (NNReal.coe_le_coe.2 ht')] at hu
            simp [k,cutAt,not_lt_of_ge hu.1]
          _ = 0 := by simp
      have he := intervalIntegral.integral_add_adjacent_intervals
        (hki.intervalIntegrable (a := 0) (b := (τ:ℝ))) (hki.intervalIntegrable (a := (τ:ℝ)) (b := (t:ℝ)))
      rw [hz,add_zero] at he
      rw [he]
  have h := isPrim_stopPath (F := fun t => F (min t τ)) (g := k)
    (fun t _ => hki.intervalIntegrable) hEq τ
  refine h.congr (fun u => by simp) (fun u => ?_)
  by_cases h₀ : 0 < u <;> by_cases hτ : u < (τ:ℝ) <;> simp [k,cutAt,posDens,h₀,hτ]

theorem isPrim_absStop_local {F : ℝ≥0 → ℝ} {g : ℝ → ℝ} {τ : ℝ≥0}
    (hg : IntervalIntegrable g volume 0 τ)
    (hF : ∀ t ≤ τ, F t = F 0 + ∫ v in (0 : ℝ)..t, g v) :
    IsPrim (fun v : ℝ => |F (min v.toNNReal τ)|)
      (cutAt τ (posDens fun v => sgnDens (F v.toNNReal) (g v))) :=
  (isPrim_stopPath_local hg hF).abs.congr (fun _ => rfl) (abs_dens_eq τ)

/-- The exact integrated radial equations on a finite initial clock
interval. Auxiliary paths are free to follow the extended system outside
this interval. -/
structure PairEquationsOn {Ω : Type*} (q μ l r : ℝ)
    (M x y W : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) : Prop where
  nonneg : ∀ t ω, t ≤ τ ω → 0 ≤ x t ω ∧ 0 ≤ y t ω
  occ : ∀ ω, ∀ᵐ v : ℝ, 0 < v → v.toNNReal < τ ω → rp x ω v ≠ 0 ∧ rp y ω v ≠ 0
  int : ∀ ω, IntervalIntegrable (fun v => twoDx q μ l r (rp x ω v) (rp y ω v)) volume 0 (τ ω) ∧
    IntervalIntegrable (fun v => twoDy q μ l r (rp x ω v) (rp y ω v)) volume 0 (τ ω) ∧
    IntervalIntegrable (fun v => twoDW q μ l r (rp x ω v) (rp y ω v)) volume 0 (τ ω)
  x_eq : ∀ t ω, t ≤ τ ω → x t ω = x 0 ω+M t ω+∫ v in (0 : ℝ)..t, twoDx q μ l r (rp x ω v) (rp y ω v)
  y_eq : ∀ t ω, t ≤ τ ω → y t ω = y 0 ω-M t ω+∫ v in (0 : ℝ)..t, twoDy q μ l r (rp x ω v) (rp y ω v)
  W_eq : ∀ t ω, t ≤ τ ω → W t ω = W 0 ω+M t ω+∫ v in (0 : ℝ)..t, twoDW q μ l r (rp x ω v) (rp y ω v)

theorem PairEquationsOn.int_le {Ω : Type*} {q μ l r : ℝ}
    {M x y W : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}
    (h : PairEquationsOn q μ l r M x y W τ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ τ ω) :
    IntervalIntegrable (fun v => twoDx q μ l r (rp x ω v) (rp y ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDy q μ l r (rp x ω v) (rp y ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDW q μ l r (rp x ω v) (rp y ω v)) volume 0 t := by
  have hs : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (τ ω : ℝ≥0) := by
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ ((τ ω:ℝ≥0):ℝ) from (τ ω).2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  exact ⟨(h.int ω).1.mono_set hs,(h.int ω).2.1.mono_set hs,(h.int ω).2.2.mono_set hs⟩

/-- The comparison data can be obtained from locally valid pair equations
and the same stopped window bounds as in the global pair theorem. -/
theorem pairData_of_local_equations {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ} (w : Wts r l)
    {τ : Ω → ℝ≥0} {m N : ℝ} {T : ℝ≥0}
    (hm : 0 < m) (hN : π ≤ N)
    (hτs : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, (τ ω : ℝ) ≤ T)
    (hK : ∀ ω (t : ℝ≥0), t ≤ τ ω → pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regK (pairδ q μ w) m N)
    (hO : ∀ ω (t : ℝ≥0), t < τ ω → pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regO (pairδ q μ w) m N)
    (hmart : Martingale M 𝓕 P) (hM0 : ∀ ω, M 0 ω = 0)
    (had : StronglyAdapted 𝓕 x₁ ∧ StronglyAdapted 𝓕 x₂ ∧ StronglyAdapted 𝓕 y₁ ∧
      StronglyAdapted 𝓕 y₂ ∧ StronglyAdapted 𝓕 W₁ ∧ StronglyAdapted 𝓕 W₂)
    (hcont : ∀ ω, Continuous (fun t => M t ω) ∧ Continuous (fun t => x₁ t ω) ∧
      Continuous (fun t => x₂ t ω) ∧ Continuous (fun t => y₁ t ω) ∧ Continuous (fun t => y₂ t ω) ∧
      Continuous (fun t => W₁ t ω) ∧ Continuous (fun t => W₂ t ω))
    (h₁ : PairEquationsOn q μ l r M x₁ y₁ W₁ τ) (h₂ : PairEquationsOn q μ l r M x₂ y₂ W₂ τ) :
    w.PairData (K₀ q μ l r) P 𝓕 τ
      (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpP M τ)
      (stpL x₁ x₂ τ) (stpL y₁ y₂ τ) (stpL W₁ W₂ τ)
      (dσ q μ l r x₁ x₂ y₁ y₂ τ) (dμ q μ l r x₁ x₂ y₁ y₂ τ)
      (dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂ τ)
      (rprod x₁ x₂) (rprod y₁ y₂) m N (pcA l r * (2 * π) + pcB q μ l r * T) T := by
  refine pairData_of_stopped_primitives w hm hN hτs hτT hK hO hmart had hcont
    (fun t ω ht => ⟨(h₁.nonneg t ω ht).1,(h₂.nonneg t ω ht).1,(h₁.nonneg t ω ht).2,(h₂.nonneg t ω ht).2⟩)
    (fun ω => ?_) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [h₁.occ ω,h₂.occ ω] with v hv₁ hv₂ hv0 hvτ
    exact ⟨(hv₁ hv0 hvτ).1,(hv₂ hv0 hvτ).1,(hv₁ hv0 hvτ).2,(hv₂ hv0 hvτ).2⟩
  · intro ω
    apply isPrim_stopPath_local (F := fun t => pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω))
    · exact (((h₁.int ω).1.add (h₂.int ω).1).div_const 2).add
        (((h₁.int ω).2.1.add (h₂.int ω).2.1).div_const 2)
    · intro t ht
      obtain ⟨i1,i3,-⟩ := h₁.int_le ω ht
      obtain ⟨i2,i4,-⟩ := h₂.int_le ω ht
      unfold pσ
      rw [intervalIntegral.integral_add ((i1.add i2).div_const 2) ((i3.add i4).div_const 2),
        intervalIntegral.integral_div,intervalIntegral.integral_div,
        intervalIntegral.integral_add i1 i2,intervalIntegral.integral_add i3 i4,
        h₁.x_eq t ω ht,h₂.x_eq t ω ht,h₁.y_eq t ω ht,h₂.y_eq t ω ht]
      unfold pS
      ring
  · intro ω
    apply isPrim_stopPath_local (F := fun t => (x₁ t ω+x₂ t ω)/2-M t ω)
    · exact ((h₁.int ω).1.add (h₂.int ω).1).div_const 2
    · intro t ht
      unfold pμ
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add (h₁.int_le ω ht).1 (h₂.int_le ω ht).1,
        h₁.x_eq t ω ht,h₂.x_eq t ω ht,hM0 ω]
      ring
  · intro ω
    apply isPrim_absStop_local (F := fun t => x₁ t ω-x₂ t ω)
    · exact (h₁.int ω).1.sub (h₂.int ω).1
    · intro t ht
      rw [intervalIntegral.integral_sub (h₁.int_le ω ht).1 (h₂.int_le ω ht).1,
        h₁.x_eq t ω ht,h₂.x_eq t ω ht]
      ring
  · intro ω
    apply isPrim_absStop_local (F := fun t => y₁ t ω-y₂ t ω)
    · exact (h₁.int ω).2.1.sub (h₂.int ω).2.1
    · intro t ht
      rw [intervalIntegral.integral_sub (h₁.int_le ω ht).2.1 (h₂.int_le ω ht).2.1,
        h₁.y_eq t ω ht,h₂.y_eq t ω ht]
      ring
  · intro ω
    apply isPrim_absStop_local (F := fun t => W₁ t ω-W₂ t ω)
    · exact (h₁.int ω).2.2.sub (h₂.int ω).2.2
    · intro t ht
      rw [intervalIntegral.integral_sub (h₁.int_le ω ht).2.2 (h₂.int_le ω ht).2.2,
        h₁.W_eq t ω ht,h₂.W_eq t ω ht]
      ring

end IGBlueprint.Lib.N21_1Pair
