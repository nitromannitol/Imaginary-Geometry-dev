import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N8_2FinGerm2
import LQGMetric.Papers.CONF.S3D112M2

/-!
# 11.Za, part D: a law with a density near the root is close to the model on the germ

* `saturated`: a Borel event which only depends on `f x` is an event of `f`.
* `germ_close`: if `Q` has a density with respect to `M` on the events of `𝒜 0`, and `𝒜 n` decreases to a trivial σ-algebra, then `Q` and `M`
  are uniformly close on the events of `𝒜 n`. Text `13-roots.tex` 88 to 96.
* `small_events`: events of `𝒜 0` which are small for `M` are small for `Q`.
* `tv_pi`: total variation of finite products.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.TV (tvDist)
open QuantumZipper.GermZeroOne (IsTrivialSigma tendsto_integral_abs_condExp_sub)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA

/-- A Borel event which only depends on `f x` is an event of `f`. -/
theorem saturated {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y}
    (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) (h : ∀ x x', f x = f x' → x ∈ S → x' ∈ S) :
    MeasurableSet[MeasurableSpace.comap f mY] S := by
  let _ := upgradeStandardBorel Y
  have a1 : AnalyticSet (f '' S) := hS.analyticSet_image hf
  have a2 : AnalyticSet (f '' Sᶜ) := hS.compl.analyticSet_image hf
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact hx' (h x x' he.symm hx)
  obtain ⟨V, h1, h2, hV⟩ := a1.measurablySeparable a2 hd
  refine ⟨V, hV, Set.ext fun x => ⟨fun hx => ?_, fun hx => h1 ⟨x, hx, rfl⟩⟩⟩
  by_contra hc
  exact Set.disjoint_left.1 h2 ⟨x, hc, rfl⟩ hx

variable {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] {M N : Measure X} [IsProbabilityMeasure M] [IsProbabilityMeasure N]

/-- The density on the events of `f`. -/
theorem exists_density {f : X → Y} (hf : Measurable f) (hac : N.map f ≪ M.map f) :
    ∃ D : X → ℝ≥0∞, Measurable D ∧ ∫⁻ x, D x ∂M = 1 ∧ ∀ S, MeasurableSet[MeasurableSpace.comap f mY] S → N S = ∫⁻ x in S, D x ∂M := by
  have key : ∀ S, MeasurableSet[MeasurableSpace.comap f mY] S → N S = ∫⁻ x in S, (N.map f).rnDeriv (M.map f) (f x) ∂M := by
    rintro _ ⟨V, hV, rfl⟩
    rw [← Measure.map_apply hf hV, ← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ hV,
      setLIntegral_map hV (Measure.measurable_rnDeriv _ _) hf]
    simp only [Measure.withDensity_rnDeriv_eq _ _ hac]
  refine ⟨fun x => (N.map f).rnDeriv (M.map f) (f x), (Measure.measurable_rnDeriv _ _).comp hf, ?_, key⟩
  rw [← setLIntegral_univ, ← key univ MeasurableSet.univ, measure_univ]

/-- Events of `f` which are small for `M` are small for `N`. -/
theorem small_events {f : X → Y} (hf : Measurable f) (hac : N.map f ≪ M.map f) {T : Type} {l : Filter T} {B : T → Set X}
    (hB : ∀ t, MeasurableSet[MeasurableSpace.comap f mY] (B t)) (h : Tendsto (fun t => M (B t)) l (𝓝 0)) :
    Tendsto (fun t => N (B t)) l (𝓝 0) := by
  obtain ⟨D, -, h1, hS⟩ := exists_density hf hac
  simp only [fun t => hS _ (hB t)]
  exact tendsto_setLIntegral_zero (by rw [h1]; exact ENNReal.one_ne_top) h

/-- **The two laws are close on the germ.** -/
theorem germ_close {f : X → Y} (hf : Measurable f) (hac : N.map f ≪ M.map f) {𝒜 : ℕ → MeasurableSpace X} (hle : ∀ n, 𝒜 n ≤ mX)
    (hanti : Antitone 𝒜) (htriv : IsTrivialSigma (⨅ n, 𝒜 n) M) (hsub : ∀ᶠ n in atTop, 𝒜 n ≤ MeasurableSpace.comap f mY)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ S, MeasurableSet[𝒜 n] S →
      N S ≤ M S + ENNReal.ofReal ε ∧ M S ≤ N S + ENNReal.ofReal ε := by
  obtain ⟨D, hD, h1, hS⟩ := exists_density hf hac
  have hfin : ∀ᵐ x ∂M, D x < ⊤ := ae_lt_top hD (by rw [h1]; exact ENNReal.one_ne_top)
  have hi : Integrable (fun x => (D x).toReal) M := integrable_toReal_of_lintegral_ne_top hD.aemeasurable (by rw [h1]; exact ENNReal.one_ne_top)
  have hone : ∫ x, (D x).toReal ∂M = 1 := by rw [integral_toReal hD.aemeasurable hfin, h1, ENNReal.toReal_one]
  have hlim := tendsto_integral_abs_condExp_sub hle hanti htriv hi
  rw [hone] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε), hsub] with n hn hs S hS'
  have hSm : MeasurableSet S := hle n _ hS'
  have e1 : (N S).toReal = ∫ x in S, (D x).toReal ∂M := by
    rw [hS S (hs _ hS'), integral_toReal hD.aemeasurable (ae_restrict_of_ae hfin)]
  have e2 : ∫ x in S, (D x).toReal ∂M = ∫ x in S, (M[fun x => (D x).toReal | 𝒜 n]) x ∂M := (setIntegral_condExp (hle n) hi hS').symm
  have e3 : (M S).toReal = ∫ x in S, (1 : ℝ) ∂M := by rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  have hci : Integrable (fun x => (M[fun x => (D x).toReal | 𝒜 n]) x - 1) M := integrable_condExp.sub (integrable_const _)
  have hd : |(N S).toReal - (M S).toReal| ≤ ε := by
    rw [e1, e2, e3, ← integral_sub integrable_condExp.integrableOn (integrable_const _).integrableOn]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ hn.le)
    exact setIntegral_le_integral hci.abs (ae_of_all _ fun _ => abs_nonneg _)
  have conv : ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → a.toReal ≤ b.toReal + ε → a ≤ b + ENNReal.ofReal ε := fun {a b} ha hb hab => by
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    exact ENNReal.ofReal_le_ofReal hab
  have h2 := abs_le.1 hd
  exact ⟨conv (measure_ne_top _ _) (measure_ne_top _ _) (by linarith), conv (measure_ne_top _ _) (measure_ne_top _ _) (by linarith)⟩

/-! ## Products -/

/-- Total variation of finite products. -/
theorem tv_fin : ∀ (n : ℕ) (Z : Fin n → Type) [∀ i, MeasurableSpace (Z i)] (μ ν : ∀ i, Measure (Z i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)
  | 0, Z, _, μ, ν, _, _ => by
    have e : Measure.pi μ = Measure.pi ν := by congr 1; funext i; exact i.elim0
    rw [e, QuantumZipper.TV.tvDist_self]; exact zero_le
  | n + 1, Z, _, μ, ν, _, _ => by
    have e1 := (measurePreserving_piFinSuccAbove μ 0).symm
    have e2 := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← e1.map_eq, ← e2.map_eq, Fin.sum_univ_succ]
    refine (QuantumZipper.TV.tvDist_map_le (MeasurableEquiv.measurable _)).trans ?_
    refine QuantumZipper.D3Plus.lscc_tvDist_prod_le.trans (add_le_add le_rfl ?_)
    exact tv_fin n (fun j => Z (Fin.succAbove 0 j)) (fun j => μ (Fin.succAbove 0 j)) fun j => ν (Fin.succAbove 0 j)

theorem tv_pi {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, MeasurableSpace (Z i)] (μ ν : ∀ i, Measure (Z i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i) := by
  let e := (Fintype.equivFin ι).symm
  have h1 := measurePreserving_piCongrLeft μ e
  have h2 := measurePreserving_piCongrLeft ν e
  rw [← h1.map_eq, ← h2.map_eq]
  refine (QuantumZipper.TV.tvDist_map_le (MeasurableEquiv.measurable _)).trans ((tv_fin _ _ _ _).trans_eq ?_)
  exact e.sum_comp fun i => tvDist (μ i) (ν i)

end MoT.S11ZA
