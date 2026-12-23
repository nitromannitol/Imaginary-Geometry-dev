import IGBlueprint.Lib.N14_1FinTstAsm

/-!
# Node 14.1, uniqueness: the single transition for models without returns

`Trans11_4` of `N14_1FinTstDefs.lean` asks for the bounds around EVERY simple model `γ` of the window of half height
`4 a`. The right test controls the right curve only in the window `2 a`. A model which goes back and forth between
the levels `-3 a` and `3 a` therefore leaves the region where both curves are controlled, and the records of node
11.4 (one arc between two cuts) do not exist for it. The models of the frozen 11.4 (`BandTests.regular`) have no
returns at the intermediate levels. The same condition is added here.

* `ModelIn a θ γ`: a `Model` without returns at the two ends of the inner window of half height `a`.
* **`Trans11_4In k w`**: the single transition for these models. It is weaker than `Trans11_4`.
* `CoverIn k w`: the cover by these models. It is stronger than `Cover`.
* **`uniq_of_steps_in`**: uniqueness from `Trans11_4In`, `Overlap` (unchanged) and `CoverIn`.
* `TransOn P`, `CoverOn P`, `uniq_on`: the same for any class `P` of models.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

attribute [-instance] curveTopology

/-- The single transition for the models of the class `P`. The bounds `Step` are unchanged. -/
def TransOn (P : ℝ → ℝ → Curve → Prop) (k : ℝ) (w : Word) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ R : ℕ → Curve → Curve, (∀ n, Measurable (R n)) ∧
      ∀ γ : End → Curve, (∀ e, P a θ (γ e)) →
        ∃ (ρ₁ : ℝ) (M : ℝ≥0∞) (N : ℕ) (ε : ℕ → ℝ), 0 < ρ₁ ∧ M ≠ ∞ ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ n, N ≤ n → ∃ (A : Set Curve) (L fil : Curve → Curve) (B B' : Kernel Curve Curve),
            Step k w a θ n M (ε n) (RightD a θ ρ₀ n) (LongL a ρ₁ n γ) A L fil (R n) B B'

/-- The cover by compact families of models of the class `P`. -/
def CoverOn (P : ℝ → ℝ → Curve → Prop) (k : ℝ) (w : Word) : Prop :=
  ∀ a₀ : ℝ, 0 < a₀ → ∃ a, a₀ ≤ a ∧ ∃ θ, 0 < θ ∧ θ < Real.pi / 8 ∧ ∃ K : End → Set Curve,
    (∀ e, IsCompact (K e) ∧ ∀ γ ∈ K e, P a θ γ) ∧
    ∀ σ, Bichord k w σ → ∃ N : ℕ, ∀ n, N ≤ n → 1 / 2 ≤ (σ.map Prod.fst) (InK a n K)

/-- The models without returns at the ends of the inner window: once above the level `a` they stay above `7 a / 8`,
and once above the level `-7 a / 8` they stay above `-a`. -/
structure ModelIn (a θ : ℝ) (γ : Curve) : Prop extends Model a θ γ where
  up : noReturn (15 * a / 16) (a / 16) γ
  down : noReturn (-(15 * a / 16)) (a / 16) γ

/-- **The single transition of node 11.4**, for models without returns. -/
def Trans11_4In (k : ℝ) (w : Word) : Prop := TransOn ModelIn k w

/-- **The cover**, by compact families of models without returns. -/
def CoverIn (k : ℝ) (w : Word) : Prop := CoverOn ModelIn k w

theorem transOn_model {k : ℝ} {w : Word} : TransOn Model k w ↔ Trans11_4 k w := Iff.rfl

theorem coverOn_model {k : ℝ} {w : Word} : CoverOn Model k w ↔ Cover k w := Iff.rfl

theorem TransOn.mono {P Q : ℝ → ℝ → Curve → Prop} (h : ∀ a θ γ, Q a θ γ → P a θ γ) {k : ℝ} {w : Word}
    (hT : TransOn P k w) : TransOn Q k w := by
  obtain ⟨a₀, h0, hT⟩ := hT
  refine ⟨a₀, h0, fun a ha θ h1 h2 => ?_⟩
  obtain ⟨ρ₀, h3, R, hR, hT⟩ := hT a ha θ h1 h2
  exact ⟨ρ₀, h3, R, hR, fun γ hγ => hT γ fun e => h _ _ _ (hγ e)⟩

theorem CoverOn.mono {P Q : ℝ → ℝ → Curve → Prop} (h : ∀ a θ γ, Q a θ γ → P a θ γ) {k : ℝ} {w : Word}
    (hC : CoverOn Q k w) : CoverOn P k w := by
  intro a₀ h0
  obtain ⟨a, ha, θ, h1, h2, K, hK, hc⟩ := hC a₀ h0
  exact ⟨a, ha, θ, h1, h2, K, fun e => ⟨(hK e).1, fun γ hγ => h _ _ _ ((hK e).2 γ hγ)⟩, hc⟩

/-- The new transition is weaker than the old one. -/
theorem Trans11_4.toIn {k : ℝ} {w : Word} (h : Trans11_4 k w) : Trans11_4In k w :=
  TransOn.mono (P := Model) (fun _ _ _ h => h.toModel) h

/-- The new cover is stronger than the old one. -/
theorem CoverIn.toCover {k : ℝ} {w : Word} (h : CoverIn k w) : Cover k w :=
  CoverOn.mono (P := Model) (fun _ _ _ h => h.toModel) h

variable {k : ℝ} {w : Word}

/-- **The tests from the three steps**, for any class `P` of models. The proof is that of `tests_of_steps`: the class
is only passed from the cover to the transition. -/
theorem tests_on {P : ℝ → ℝ → Curve → Prop} (hT : TransOn P k w) (hO : Overlap k w) (hC : CoverOn P k w) :
    ∀ ν π, Bichord k w ν → Bichord k w π →
      ∃ F : Frame, Nonempty (Tested F (ν.map Prod.fst)) ∧ Nonempty (Tested F (π.map Prod.fst)) := by
  intro ν π hν hπ
  obtain ⟨a₀, ha₀, hT⟩ := hT
  obtain ⟨a, haa, θ, hθ, hθ', K, hK, hcov⟩ := hC a₀ ha₀
  have ha : 0 < a := ha₀.trans_le haa
  obtain ⟨ρ₀, hρ₀, R, hR, hT⟩ := hT a haa θ hθ hθ'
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
  have hst' : ∀ n i, Step k w a θ (n + N') M' (ε (γ i) (n + N')) (RightD a θ ρ₀ (n + N'))
      (LongL a (ρ₁ (γ i)) (n + N') (γ i)) (A n i) (L n i) (fil n i) (R (n + N')) (B n i) (B' n i) := fun n i =>
    (hst n i).mono ((Finset.single_le_sum (f := fun i => M (γ i)) (fun j _ => bot_le) (Finset.mem_univ i)).trans
      le_add_self)
  have hD : ∀ n, MeasurableSet (RightD a θ ρ₀ n) := measurableSet_rightD ha θ ρ₀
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
        (fun z z' hz hz' => hO (n + N') (by omega) z z' hz hz' _ (hR _)) hx hx' }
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
      D := fun n => ((σ.map Prod.snd).restrict (RightD a θ ρ₀ (n + N'))).map (R (n + N'))
      Q := fun n i => (σ.restrict (A n i ×ˢ RightD a θ ρ₀ (n + N'))).map (Prod.map (L n i) (R (n + N')))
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

/-- Uniqueness from the three steps, for any class of models. -/
theorem uniq_on {P : ℝ → ℝ → Curve → Prop} (hT : TransOn P k w) (hO : Overlap k w) (hC : CoverOn P k w) : Uniq k w :=
  uniq_of_tests (tests_on hT hO hC)

/-- **Uniqueness of the bichordal law from the three steps, for models without returns.** -/
theorem uniq_of_steps_in (hT : Trans11_4In k w) (hO : Overlap k w) (hC : CoverIn k w) : Uniq k w :=
  uniq_on hT hO hC

end IGBlueprint.Lib.N14_1FinTst
