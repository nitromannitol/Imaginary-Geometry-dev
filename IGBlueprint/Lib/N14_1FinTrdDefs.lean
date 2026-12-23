import IGBlueprint.Lib.N14_1FinTrn

/-!
# Node 14.1, uniqueness: the single transition with a free right test

In `Trans11_4In` the right test is the fixed set `RightD`: the whole arc of the right curve in the window `2 a` is close to
the ray. This couples the exterior part of the curve with its record. The proof of uniqueness needs only a measurable
right test which contains `RightD`.

* **`Trans11_4D k w`**: `Trans11_4In` with any measurable right tests `D n ⊇ RightD a θ ρ₀ n`. It is weaker than
  `Trans11_4In` (`Trans11_4In.toD`).
* **`uniq_of_steps_free`**: uniqueness from `Trans11_4D`, `Overlap` (unchanged) and `CoverIn` (unchanged).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

attribute [-instance] curveTopology

/-- The single transition for the models of the class `P`, with a free right test `D`. -/
def TransFree (P : ℝ → ℝ → Curve → Prop) (k : ℝ) (w : Word) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ (D : ℕ → Set Curve) (R : ℕ → Curve → Curve), (∀ n, MeasurableSet (D n)) ∧
      (∀ n, RightD a θ ρ₀ n ⊆ D n) ∧ (∀ n, Measurable (R n)) ∧
      ∀ γ : End → Curve, (∀ e, P a θ (γ e)) →
        ∃ (ρ₁ : ℝ) (M : ℝ≥0∞) (N : ℕ) (ε : ℕ → ℝ), 0 < ρ₁ ∧ M ≠ ∞ ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ n, N ≤ n → ∃ (A : Set Curve) (L fil : Curve → Curve) (B B' : Kernel Curve Curve),
            Step k w a θ n M (ε n) (D n) (LongL a ρ₁ n γ) A L fil (R n) B B'

/-- **The single transition of node 11.4** for models without returns, with a free right test. -/
def Trans11_4D (k : ℝ) (w : Word) : Prop := TransFree ModelIn k w

variable {k : ℝ} {w : Word}

/-- A common part on a set is a common part on every larger set. -/
theorem overlap_mono {μ ν : Measure Curve} {D₀ D : Set Curve} (h : D₀ ⊆ D) {R : Curve → Curve} (hR : Measurable R)
    (hO : ¬ (μ.restrict D₀).map R ⟂ₘ (ν.restrict D₀).map R) : ¬ (μ.restrict D).map R ⟂ₘ (ν.restrict D).map R := fun hs =>
  hO (hs.mono_ac (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ h) hR))
    (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ h) hR)))

/-- **The tests from the three steps**, with a free right test. The proof is that of `tests_on`; the overlap on `RightD`
passes to the larger test. -/
theorem tests_free {P : ℝ → ℝ → Curve → Prop} (hT : TransFree P k w) (hO : Overlap k w) (hC : CoverOn P k w) :
    ∀ ν π, Bichord k w ν → Bichord k w π →
      ∃ F : Frame, Nonempty (Tested F (ν.map Prod.fst)) ∧ Nonempty (Tested F (π.map Prod.fst)) := by
  intro ν π hν hπ
  obtain ⟨a₀, ha₀, hT⟩ := hT
  obtain ⟨a, haa, θ, hθ, hθ', K, hK, hcov⟩ := hC a₀ ha₀
  have ha : 0 < a := ha₀.trans_le haa
  obtain ⟨ρ₀, hρ₀, D, R, hD, hDs, hR, hT⟩ := hT a haa θ hθ hθ'
  obtain ⟨N₀, hO⟩ := hO a ha θ hθ hθ' ρ₀ hρ₀
  choose! ρ₁ M N ε hρ₁ hM hε hS using hT
  obtain ⟨t, ht, hcv⟩ := finite_labels (fun e => (hK e).1) (a := a) ρ₁ fun γ h => hρ₁ γ fun e => (hK e).2 _ (h e)
  obtain ⟨N₁, h₁⟩ := hcov ν hν
  obtain ⟨N₂, h₂⟩ := hcov π hπ
  -- the labels, the first level and the constant
  set e := t.equivFin.symm with he
  let γ : Fin t.card → End → Curve := fun i => (e i).1
  have hγ : ∀ i j, P a θ (γ i j) := fun i j => (hK j).2 _ (ht _ (e i).2 j)
  set N' : ℕ := N₀ + N₁ + N₂ + ∑ i, N (γ i) with hN'
  have hN : ∀ i n, N (γ i) ≤ n + N' := fun i n => by
    have := Finset.single_le_sum (f := fun i => N (γ i)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  set M' : ℝ≥0∞ := 1 + ∑ i, M (γ i) with hM'
  have hM0 : M' ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hM1 : M' ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun i _ => hM _ (hγ i)⟩
  choose A L fil B B' hst using fun (n : ℕ) (i : Fin t.card) => hS (γ i) (hγ i) (n + N') (hN i n)
  have hst' : ∀ n i, Step k w a θ (n + N') M' (ε (γ i) (n + N')) (D (n + N'))
      (LongL a (ρ₁ (γ i)) (n + N') (γ i)) (A n i) (L n i) (fil n i) (R (n + N')) (B n i) (B' n i) := fun n i =>
    (hst n i).mono ((Finset.single_le_sum (f := fun i => M (γ i)) (fun j _ => bot_le) (Finset.mem_univ i)).trans
      le_add_self)
  have hE : ∀ n i, MeasurableSet (LongL a (ρ₁ (γ i)) n (γ i)) := fun n i => measurableSet_longL ha _ _ _
  let F : Frame :=
    { m := t.card, δ := 1 / 2, c := M'⁻¹, C := M'
      δ_nonneg := by norm_num, δ_lt := by norm_num
      c_ne_zero := ENNReal.inv_ne_zero.2 hM1, c_ne_top := ENNReal.inv_ne_top.2 hM0, C_ne_top := hM1
      X := fun _ _ => Curve, Y := fun _ => Curve, mX := fun _ _ => inferInstance, mY := fun _ => inferInstance
      r := fun _ _ x => x, measurable_r := fun _ _ => measurable_id
      B := B, B' := B', finB := fun n i => (hst n i).finB, finB' := fun n i => (hst n i).finB'
      G := fun n i => Gd a θ (n + N') (A n i) (L n i) (fil n i)
      overlap := fun n i j x hx x' hx' => (hst n i).overlap (hst n j)
        (fun z z' hz hz' => overlap_mono (hDs _) (hR _) (hO (n + N') (by omega) z z' hz hz' _ (hR _))) hx hx' }
  have key : ∀ σ, Bichord k w σ → (∀ n, N' ≤ n → 1 / 2 ≤ (σ.map Prod.fst) (InK a n K)) →
      Nonempty (Tested F (σ.map Prod.fst)) := by
    intro σ hσ hc
    have := hσ.1
    have : IsProbabilityMeasure (σ.map Prod.fst) := ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
    have : IsFiniteMeasure (σ.map Prod.snd) := Measure.isFiniteMeasure_map _ _
    have hlR : ∀ᵐ x ∂σ.map Prod.fst, Lft x := (ae_map_iff measurable_fst.aemeasurable measurableSet_lft).2
      (hσ.2.1.mono fun z hz => ⟨hz.1.1, hz.1.2.2.1, hz.2.2.1⟩)
    have hj := fun n i => (hst' n i).joint hσ (hD _) (hE _ i) (hR _) hM0 hM1
    refine ⟨{
      E := fun n i => ((σ.map Prod.fst).restrict (LongL a (ρ₁ (γ i)) (n + N') (γ i))).map (L n i)
      A := fun n i => ((σ.map Prod.fst).restrict (A n i)).map (L n i)
      D := fun n => ((σ.map Prod.snd).restrict (D (n + N'))).map (R (n + N'))
      Q := fun n i => (σ.restrict (A n i ×ˢ D (n + N'))).map (Prod.map (L n i) (R (n + N')))
      finE := fun n i => Measure.isFiniteMeasure_map _ _
      finA := fun n i => Measure.isFiniteMeasure_map _ _
      finD := fun n => Measure.isFiniteMeasure_map _ _
      forward_low := fun n i => (hj n i).1
      forward_up := fun n i => (hj n i).2.1
      back_low := fun n i => (hj n i).2.2.1
      back_up := fun n i => (hj n i).2.2.2
      longer := fun n i => ?_
      cover := ?_ }⟩
    · refine (ae_map_iff (hst n i).measL.aemeasurable (hst n i).measG).2 ?_
      filter_upwards [ae_restrict_of_ae hlR, ae_restrict_mem (hE (n + N') i)] with x h1 h2
      exact (hst n i).fil_mem x h2 h1
    · rintro f ⟨Λ, hf⟩ h01
      refine ⟨fun n => Λ * ∑ i, |ε (γ i) (n + N')|, ?_, fun n => ?_⟩
      · have h1 : ∀ i, Tendsto (fun n => |ε (γ i) (n + N')|) atTop (𝓝 0) := fun i => by
          have := ((hε _ (hγ i)).comp (tendsto_add_atTop_nat N')).abs
          simpa using this
        have h2 := (tendsto_finsetSum Finset.univ fun i _ => h1 i).const_mul (Λ : ℝ)
        simpa using h2
      · refine cover_bound (fun i => hE _ i) (fun i => (hst n i).measA) (fun i => (hst n i).measL)
          (fun i => hlR.mono fun x h1 h2 => ((hst n i).near x ((hst n i).sub x h2 h1)).trans (le_abs_self _))
          (fun i x hx => ((hst n i).near x hx).trans (le_abs_self _)) (fun i => abs_nonneg _) ?_ hf h01
        refine (hc (n + N') (by omega)).trans (measure_mono fun x hx => ?_)
        obtain ⟨γ', h1, h2⟩ := mem_iUnion₂.1 (hcv _ hx)
        refine mem_iUnion.2 ⟨e.symm ⟨γ', h1⟩, ?_⟩
        show x ∈ LongL a (ρ₁ (e (e.symm ⟨γ', h1⟩)).1) (n + N') (e (e.symm ⟨γ', h1⟩)).1
        rw [Equiv.apply_symm_apply]
        exact h2
  exact ⟨F, key ν hν fun n hn => h₁ n (by omega), key π hπ fun n hn => h₂ n (by omega)⟩

/-- `Trans11_4In` is the case `D = RightD`. -/
theorem Trans11_4In.toD (h : Trans11_4In k w) : Trans11_4D k w := by
  obtain ⟨a₀, h0, h⟩ := h
  refine ⟨a₀, h0, fun a ha θ h1 h2 => ?_⟩
  obtain ⟨ρ₀, h3, R, hR, h⟩ := h a ha θ h1 h2
  exact ⟨ρ₀, h3, fun n => RightD a θ ρ₀ n, R, measurableSet_rightD (h0.trans_le ha) θ ρ₀, fun _ => Subset.rfl, hR, h⟩

/-- **Uniqueness of the bichordal law from the three steps, with a free right test.** -/
theorem uniq_of_steps_free (hT : Trans11_4D k w) (hO : Overlap k w) (hC : CoverIn k w) : Uniq k w :=
  uniq_of_tests (tests_free hT hO hC)

end IGBlueprint.Lib.N14_1FinTst
