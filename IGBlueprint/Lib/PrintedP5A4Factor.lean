import IGBlueprint.Lib.PrintedP5A4Glue

/-!
# IG IV, Theorem 1.7: a variable which is a function of what is known

* `exists_factor`: a variable with values in a standard Borel space, all of whose events are known from `y`, is
  a.e. a measurable function of `y`.
* `factor_of_cis`: a field is a function of `y` if the unit numbers `cis` of its small multiples are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The sets which are equal modulo `P` to a set of `m`. -/
@[instance_reducible] def knownSp {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (m : MeasurableSpace Ω) :
    MeasurableSpace Ω where
  MeasurableSet' := @Known Ω mΩ P m
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl := fun A ⟨B, hB, h⟩ => ⟨Bᶜ, hB.compl, h.mono fun _ h => not_congr h⟩
  measurableSet_iUnion := fun A h => by
    have h' : ∀ n, ∃ B : Set Ω, MeasurableSet[m] B ∧ ∀ᵐ ω ∂P, ω ∈ A n ↔ ω ∈ B := h
    choose B hB e using h'
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 e] with ω hω
    simp only [mem_iUnion]
    exact exists_congr hω

/-- The number of a cut of the rationals is measurable. -/
theorem measurable_cut {Ω : Type} {m : MeasurableSpace Ω} {C : ℚ → Set Ω} (hC : ∀ q, MeasurableSet (C q)) :
    Measurable fun ω => (⨅ q : ℚ, if ω ∈ C q then ((q : ℝ) : EReal) else ⊤).toReal :=
  measurable_ereal_toReal.comp
    (Measurable.iInf fun q => Measurable.ite (hC q) measurable_const measurable_const)

theorem exists_factor {Ω Y β : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {P : Measure Ω} {y : Ω → Y} {N : Ω → β}
    (h : ∀ B : Set β, MeasurableSet B → Known P (MeasurableSpace.comap y inferInstance) (N ⁻¹' B)) :
    ∃ N' : Y → β, Measurable N' ∧ N =ᵐ[P] fun ω => N' (y ω) := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real β
  have hC : ∀ q : ℚ, ∃ C : Set Ω, MeasurableSet[MeasurableSpace.comap y inferInstance] C ∧
      ∀ᵐ ω ∂P, ω ∈ N ⁻¹' (e ⁻¹' Iio (q : ℝ)) ↔ ω ∈ C := fun q => h _ (he.measurable measurableSet_Iio)
  choose C hCm hCe using hC
  set g : Ω → ℝ := fun ω => (⨅ q : ℚ, if ω ∈ C q then ((q : ℝ) : EReal) else ⊤).toReal with hg
  have hgm : Measurable[MeasurableSpace.comap y inferInstance] g := measurable_cut hCm
  obtain ⟨k, hk, hgk⟩ := hgm.exists_eq_measurable_comp
  refine ⟨fun v => Function.extend e id (fun _ => Classical.arbitrary β) (k v),
    (he.measurable_extend measurable_id measurable_const).comp hk, ?_⟩
  filter_upwards [ae_all_iff.2 hCe] with ω hω
  have key : (⨅ q : ℚ, if ω ∈ C q then ((q : ℝ) : EReal) else ⊤) = (e (N ω) : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 ha
      have h3 : ω ∈ C q := (hω q).1 (show e (N ω) < (q : ℝ) from EReal.coe_lt_coe_iff.1 h1)
      refine (iInf_le _ q).trans ?_
      rw [if_pos h3]
      exact h2.le
    · split_ifs with hq
      · have : e (N ω) < (q : ℝ) := (hω q).2 hq
        exact EReal.coe_le_coe_iff.2 this.le
      · exact le_top
  have hge : g ω = e (N ω) := by
    simp only [hg, key, EReal.toReal_coe]
  have hkω : k (y ω) = e (N ω) := by
    rw [← hge]
    exact (congrFun hgk ω).symm
  show N ω = Function.extend e id (fun _ => Classical.arbitrary β) (k (y ω))
  rw [hkω, he.injective.extend_apply]
  rfl

/-- **A field from the unit numbers of its small multiples.** -/
theorem factor_of_cis {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {V : Window}
    {y : Ω → Y} {N : Ω → Fld V}
    (h : ∀ (φ : Test V) (n : ℕ), ∃ Ψ : Y → ℂ, Measurable Ψ ∧
      (fun ω => cis (N ω ((1 / ((n : ℝ) + 1)) • φ))) =ᵐ[P] fun ω => Ψ (y ω)) :
    ∃ N' : Y → Fld V, Measurable N' ∧ N =ᵐ[P] fun ω => N' (y ω) := by
  have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  refine exists_factor fun B hB => ?_
  set m := MeasurableSpace.comap y (inferInstance : MeasurableSpace Y) with hm
  have key : @Measurable Ω (Fld V) (knownSp P m) _ N := by
    refine (@LQGMetric.measurable_distOn_iff _ _ (knownSp P m) _).2 fun φ => ?_
    intro S hS
    choose Ψ hΨ e using h φ
    set G : Y → ℝ := fun v => liminf (fun n : ℕ => ((n : ℝ) + 1) * Complex.arg (Ψ n v)) atTop with hG
    have hGm : Measurable G :=
      Measurable.liminf fun n => (Complex.measurable_arg.comp (hΨ n)).const_mul _
    refine ⟨y ⁻¹' (G ⁻¹' S), ⟨_, hGm hS, rfl⟩, ?_⟩
    filter_upwards [ae_all_iff.2 e] with ω hω
    have lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Complex.arg (Ψ n (y ω))) atTop (𝓝 (N ω φ)) := by
      refine tendsto_const_nhds.congr' ?_
      have big : ∀ᶠ n : ℕ in atTop, |N ω φ| < (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_gt_atTop _
      filter_upwards [big] with n hn
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      set θ : ℝ := (1 / ((n : ℝ) + 1)) * N ω φ with hθ
      have hθ1 : |θ| < 1 := by
        rw [hθ, abs_mul, abs_of_pos (one_div_pos.2 hn1), one_div_mul_eq_div, div_lt_one hn1]
        linarith
      have hθI : θ ∈ Ioc (-π) π := by
        have h3 := Real.pi_gt_three
        have := abs_lt.1 hθ1
        exact ⟨by linarith, by linarith⟩
      have e1 : Ψ n (y ω) = cis θ := by
        rw [← hω n, map_smul, smul_eq_mul]
      have e2 : Complex.arg (cis θ) = θ := by
        unfold cis
        rw [Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I hθI
      rw [e1, e2, hθ]
      field_simp
    have hGN : G (y ω) = N ω φ := lim.liminf_eq
    show N ω φ ∈ S ↔ G (y ω) ∈ S
    rw [hGN]
  exact key hB

end IGBlueprint.PrintedP5
