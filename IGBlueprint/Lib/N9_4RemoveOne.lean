import IGBlueprint.Lib.N9_4Conjugate
import IGBlueprint.Lib.N7_4Stationary
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N8_2Wall
import IGBlueprint.Lib.N8_4Integrate

/-! Node 9.4, removal of one negative end (`removeOne`).

The statement is proved here from three named inputs: the limit of one shield law when the bottom end
(`BottomCut`, node 8.4) or the top end (`TopCut`, node 8.2) of a wall is cut, on either side, and the
weak continuity of the redraw law in the pair of shields (`RedrawCont`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_4 (FreeChord exists_markov_kernel_ae measurable_shields measurable_shield
  aemeasurable_redraw_twoWalls)

/-- Cutting the bottom end far down changes each shield law little. -/
def BottomCut (k : ℝ) : Prop :=
  ∀ (s : Side) (u : Wall), u.valid → u.bottom < 0 → ∀ M, Middle M → ∀ a : ℕ → ℝ,
    (∀ n, 0 < a n ∧ ∀ i, a n < u.pos i) → Tendsto a atTop (𝓝 0) →
    u.shieldLimit (fun n => u.changeBottom (a n)) k s M

/-- Cutting the top end far up changes each shield law little. -/
def TopCut (k : ℝ) : Prop :=
  ∀ (s : Side) (u : Wall), u.valid → u.top < 0 → ∀ M, Middle M → ∀ b : ℕ → ℝ,
    (∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) → Tendsto b atTop atTop →
    u.shieldLimit (fun n => u.changeTop (b n)) k s M

/-- The integral of a bounded continuous function against the redraw law is continuous on safe
pairs of shields. -/
def RedrawCont (k : ℝ) : Prop :=
  ∀ Φ : Shields × Curve → ℝ, Continuous Φ → (∃ C, ∀ x, |Φ x| ≤ C) →
    ∀ (S : Shields) (Sn : ℕ → Shields), SafeShields S → (∀ n, SafeShields (Sn n)) →
      Tendsto Sn atTop (𝓝 S) →
      Tendsto (fun n => ∫ c, Φ (Sn n, c)
          ∂betweenLaw (Sn n).1 (Sn n).2 (adjLaw k (avoid k) (avoid k))) atTop
        (𝓝 (∫ c, Φ (S, c) ∂betweenLaw S.1 S.2 (adjLaw k (avoid k) (avoid k))))

/-! ### Measure theory -/

/-- Weak convergence of laws carried by `G` passes to functions continuous on `G`. -/
theorem tendsto_integral_of_relCont {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : ℕ → Measure X} {ν : Measure X} [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] {G : Set X} (hμ : ∀ n, ∀ᵐ x ∂μ n, x ∈ G) (hν : ∀ᵐ x ∂ν, x ∈ G)
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)))
    (φ : X → ℝ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (hφμ : ∀ n, AEStronglyMeasurable φ (μ n))
    (hcont : ∀ x ∈ G, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ G, dist x y < δ → |φ x - φ y| < ε) :
    Tendsto (fun n => ∫ x, φ x ∂μ n) atTop (𝓝 (∫ x, φ x ∂ν)) := by
  -- one-sided bound, applied to `φ` and `-φ`
  have key : ∀ ψ : X → ℝ, (∀ x, |ψ x| ≤ C) → (∀ n, AEStronglyMeasurable ψ (μ n)) →
      (∀ x ∈ G, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ G, dist x y < δ → |ψ x - ψ y| < ε) →
      AEStronglyMeasurable ψ ν ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∫ x, ψ x ∂μ n ≤ ∫ x, ψ x ∂ν + ε := by
    intro ψ hψC hψμ hψ
    obtain ⟨x0, hx0⟩ := hν.exists
    haveI : Nonempty G := ⟨⟨x0, hx0⟩⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hψC x0)
    let f : ℕ → X → ℝ := fun m x => ⨆ y : G, (ψ y - m * dist x y)
    let F : ℕ → X → ℝ := fun m x => max (f m x) (-C)
    have hbdd : ∀ (m : ℕ) (x : X), BddAbove (range fun y : G => ψ y - m * dist x y) := by
      intro m x
      refine ⟨C, ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 := (abs_le.1 (hψC y)).2
      have h2 : (0 : ℝ) ≤ m * dist x y := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
      dsimp only
      linarith
    have hfC : ∀ m x, f m x ≤ C := by
      intro m x
      refine ciSup_le fun y => ?_
      have h1 := (abs_le.1 (hψC y)).2
      have h2 : (0 : ℝ) ≤ m * dist x y := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
      linarith
    have hflip : ∀ m : ℕ, LipschitzWith m (f m) := by
      intro m
      refine LipschitzWith.of_le_add_mul _ fun x x' => ?_
      refine ciSup_le fun y => ?_
      have h1 : ψ y - m * dist x' y ≤ f m x' := le_ciSup (hbdd m x') y
      have h2 : dist x' y ≤ dist x' x + dist x y := dist_triangle _ _ _
      have h3 : (m : ℝ) * dist x' y ≤ m * (dist x x' + dist x y) := by
        rw [dist_comm x x']
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      push_cast
      nlinarith
    have hFC : ∀ m x, |F m x| ≤ C := fun m x =>
      abs_le.2 ⟨le_max_right _ _, max_le (hfC m x) (by linarith)⟩
    have hFc : ∀ m, Continuous (F m) := fun m => (hflip m).continuous.max continuous_const
    have hge : ∀ m x, x ∈ G → ψ x ≤ F m x := by
      intro m x hx
      refine le_trans ?_ (le_max_left _ _)
      have := le_ciSup (hbdd m x) ⟨x, hx⟩
      simpa using this
    have hlim : ∀ x ∈ G, Tendsto (fun m => F m x) atTop (𝓝 (ψ x)) := by
      intro x hx
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := hψ x hx (ε / 2) (by linarith)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / δ)
      refine ⟨N, fun m hm => ?_⟩
      have h1 : F m x ≤ ψ x + ε / 2 := by
        refine max_le (ciSup_le fun y => ?_) ?_
        · by_cases hxy : dist x y < δ
          · have h2 := (abs_lt.1 (hd y y.2 hxy)).1
            have h3 : (0 : ℝ) ≤ m * dist x y := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
            linarith
          · have h2 : 2 * C < m * dist x y := by
              have h4 : 2 * C < N * δ := by rwa [div_lt_iff₀ hδ] at hN
              refine h4.trans_le ?_
              exact mul_le_mul (by exact_mod_cast hm) (not_lt.1 hxy) hδ.le (Nat.cast_nonneg _)
            have h5 := (abs_le.1 (hψC y)).2
            have h6 := (abs_le.1 (hψC x)).1
            linarith
        · have h6 := (abs_le.1 (hψC x)).1
          linarith
      have h7 := hge m x hx
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hψν : AEStronglyMeasurable ψ ν :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hFc m).aestronglyMeasurable)
        (hν.mono fun x hx => hlim x hx)
    refine ⟨hψν, fun ε hε => ?_⟩
    have hDCT : Tendsto (fun m => ∫ x, F m x ∂ν) atTop (𝓝 (∫ x, ψ x ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun m => (hFc m).aestronglyMeasurable) (integrable_const _)
        (fun m => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFC m x)
        (hν.mono fun x hx => hlim x hx)
    obtain ⟨m, hm⟩ := (hDCT.eventually_lt_const
      (show ∫ x, ψ x ∂ν < ∫ x, ψ x ∂ν + ε / 2 by linarith)).exists
    let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (F m) (hFc m) C
      (fun x => by rw [Real.norm_eq_abs]; exact hFC m x)
    have hg := (hw g).eventually_lt_const
      (show ∫ x, g x ∂ν < ∫ x, ψ x ∂ν + ε by
        change ∫ x, F m x ∂ν < _
        linarith)
    filter_upwards [hg] with n hn
    have hi1 : Integrable ψ (μ n) := Integrable.of_bound (hψμ n) C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hψC x)
    have hi2 : Integrable (F m) (μ n) := Integrable.of_bound (hFc m).aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFC m x)
    have hle : ∫ x, ψ x ∂μ n ≤ ∫ x, F m x ∂μ n :=
      integral_mono_ae hi1 hi2 ((hμ n).mono fun x hx => hge m x hx)
    exact hle.trans (le_of_lt hn)
  obtain ⟨-, h1⟩ := key φ hC hφμ hcont
  obtain ⟨-, h2⟩ := key (fun x => -φ x) (fun x => by rw [abs_neg]; exact hC x)
    (fun n => (hφμ n).neg) (fun x hx ε hε => by
      obtain ⟨δ, hδ, hd⟩ := hcont x hx ε hε
      refine ⟨δ, hδ, fun y hy hxy => ?_⟩
      rw [neg_sub_neg, abs_sub_comm]
      exact hd y hy hxy)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 (ε / 2) (by linarith)).and (h2 (ε / 2) (by linarith)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, b⟩ := hN n hn
  rw [integral_neg, integral_neg] at b
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Setwise convergence of the laws and bounded pointwise convergence of the integrands. -/
theorem tendsto_integral_setwise {X : Type} [MeasurableSpace X] {Q : ℕ → Measure X}
    {Q0 : Measure X} [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q0]
    (hQ : Setwise atTop Q Q0) {F : ℕ → X → ℝ} {F0 : X → ℝ} (hF : ∀ n, Measurable (F n))
    (hF0 : Measurable F0) {C : ℝ} (hC : ∀ n x, |F n x| ≤ C) (hC0 : ∀ x, |F0 x| ≤ C)
    (hlim : ∀ᵐ x ∂Q0, Tendsto (fun n => F n x) atTop (𝓝 (F0 x)))
    (hlimn : ∀ m, ∀ᵐ x ∂Q m, Tendsto (fun n => F n x) atTop (𝓝 (F0 x))) :
    Tendsto (fun n => ∫ x, F n x ∂Q n) atTop (𝓝 (∫ x, F0 x ∂Q0)) := by
  let G : ℕ → X → ℝ := fun N x => ⨆ j : ℕ, |F (j + N) x - F0 x|
  have hb : ∀ n x, |F n x - F0 x| ≤ 2 * C := fun n x => by
    have h1 := abs_le.1 (hC n x)
    have h2 := abs_le.1 (hC0 x)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbdd : ∀ N x, BddAbove (range fun j : ℕ => |F (j + N) x - F0 x|) := fun N x =>
    ⟨2 * C, by rintro _ ⟨j, rfl⟩; exact hb _ _⟩
  have hGm : ∀ N, Measurable (G N) := fun N =>
    Measurable.iSup fun j => ((hF (j + N)).sub hF0).abs
  have hG0 : ∀ N x, 0 ≤ G N x := fun N x =>
    le_trans (abs_nonneg _) (le_ciSup (hbdd N x) 0)
  have hGb : ∀ N x, |G N x| ≤ 2 * C := fun N x => by
    rw [abs_of_nonneg (hG0 N x)]
    exact ciSup_le fun j => hb _ _
  have hGlim : ∀ᵐ x ∂Q0, Tendsto (fun N => G N x) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (by linarith)
    refine ⟨N0, fun N hN => ?_⟩
    have h1 : G N x ≤ ε / 2 := ciSup_le fun j => by
      have := hN0 (j + N) (by omega)
      rw [Real.dist_eq] at this
      exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG0 N x)]
    linarith
  have hGint : Tendsto (fun N => ∫ x, G N x ∂Q0) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := Q0) (F := G) (f := fun _ => (0 : ℝ))
      (fun _ => 2 * C) (fun N => (hGm N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hGb N x) hGlim
    simpa using h
  have hF0lim := hQ F0 hF0 ⟨C, hC0⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (hGint.eventually_lt_const (show (0 : ℝ) < ε / 3 by linarith)).exists
  have h1 := (hQ (G N) (hGm N) ⟨2 * C, hGb N⟩).eventually_lt_const hN
  have h2 := Metric.tendsto_atTop.1 hF0lim (ε / 3) (by linarith)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N (max N1 N2), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn2 := hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hint : ∀ (g : X → ℝ), Measurable g → ∀ D : ℝ, (∀ x, |g x| ≤ D) → Integrable g (Q n) :=
    fun g hg D hD => Integrable.of_bound hg.aestronglyMeasurable D
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hD x)
  have h3 : |∫ x, F n x ∂Q n - ∫ x, F0 x ∂Q n| ≤ ∫ x, G N x ∂Q n := by
    rw [← integral_sub (hint _ (hF n) C (hC n)) (hint _ hF0 C hC0), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint _ (hGm N) _ (hGb N)) (ae_of_all _ fun x => ?_)
    have h4 := le_ciSup (hbdd N x) (n - N)
    have h5 : n - N + N = n := by omega
    simp only [h5] at h4
    rw [Real.norm_eq_abs]
    exact h4
  rw [Real.dist_eq] at hn2 ⊢
  have h6 := abs_sub_le (∫ x, F n x ∂Q n) (∫ x, F0 x ∂Q n) (∫ x, F0 x ∂Q0)
  linarith

/-- A conditional law, as an identity of joint laws. -/
theorem map_eq_of_given {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → A} {G : Ω → B} {K : A → Measure B}
    (h : Given P F G K) (κ : Kernel A B) [IsMarkovKernel κ] (hκ : ∀ᵐ a ∂P.map F, κ a = K a) :
    P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ κ := by
  have hF := h.1
  have hmm : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk h.2.1
  haveI : IsProbabilityMeasure (P.map (fun ω => (F ω, G ω))) :=
    (Measure.isProbabilityMeasure_map_iff hmm).2 ‹_›
  haveI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 ‹_›
  refine Measure.ext_prod fun {S T} hS hT => ?_
  rw [Measure.map_apply_of_aemeasurable hmm (hS.prod hT), Measure.compProd_apply_prod hS hT]
  refine (h.2.2.2.2 S T hS hT).trans ?_
  have hf : AEMeasurable (fun a => K a T) (P.map F) :=
    (Measure.measurable_coe hT).comp_aemeasurable h.2.2.1
  rw [← conj_setLIntegral_map hS hf hF]
  exact lintegral_congr_ae (ae_restrict_of_ae (hκ.mono fun a ha => by simp only [ha]))

/-- The converse of `map_eq_of_given`. -/
theorem given_of_map_eq {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → A} {G : Ω → B} {K : A → Measure B}
    (hF : Measurable F) (hG : Measurable G) (κ : Kernel A B) [IsMarkovKernel κ]
    (h : P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ κ) (hκ : ∀ᵐ a ∂P.map F, κ a = K a) :
    Given P F G K := by
  haveI : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 ‹_›
  refine ⟨hF.aemeasurable, hG.aemeasurable, κ.measurable.aemeasurable.congr hκ,
    hκ.mono fun a ha => by rw [← ha]; infer_instance, fun S T hS hT => ?_⟩
  have h1 : P {ω | F ω ∈ S ∧ G ω ∈ T} = P.map (fun ω => (F ω, G ω)) (S ×ˢ T) := by
    rw [Measure.map_apply (hF.prodMk hG) (hS.prod hT)]
    rfl
  have h2 : ∫⁻ a in S, κ a T ∂P.map F = ∫⁻ ω in F ⁻¹' S, κ (F ω) T ∂P :=
    setLIntegral_map hS (Kernel.measurable_coe κ hT) hF
  have h3 : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF.aemeasurable hκ
  rw [h1, h, Measure.compProd_apply_prod hS hT, h2]
  exact lintegral_congr_ae (ae_restrict_of_ae (h3.mono fun ω hω => by simp only [hω]))

/-- Stationarity from a joint law of the middle curve and the walks whose pair (shields, middle
curve) is the redraw coupling. -/
theorem stationary_of_joint {p : Profile} {k : ℝ} {μ : Measure Curve} {J : Measure (Curve × Walks)}
    (hJP : IsProbabilityMeasure J) (hfst : J.map Prod.fst = μ)
    (hGK : Given J Prod.fst Prod.snd (p.K k)) {ν : Measure Shields} (R : Kernel Shields Curve)
    [IsMarkovKernel R] [SFinite ν] (hR : ∀ᵐ S ∂ν, R S = p.redraw k S)
    (hmain : J.map (fun z => (shields z.2, z.1)) = ν ⊗ₘ R)
    (hmid : ∀ᵐ x ∂μ, p.isMiddle x) : p.stationary k μ := by
  have hsm : Measurable (fun z : Curve × Walks => shields z.2) :=
    measurable_shields.comp measurable_snd
  have hτm : Measurable (fun z : Curve × Walks => (shields z.2, z.1)) := hsm.prodMk measurable_fst
  have hν : J.map (fun z => shields z.2) = ν := by
    have h := congrArg (Measure.map Prod.fst) hmain
    rw [Measure.map_map measurable_fst hτm] at h
    exact h.trans (Measure.fst_compProd _ _)
  let κ' : Kernel (Curve × Walks) Curve := R.comap (fun z => shields z.2) hsm
  haveI : IsMarkovKernel κ' := by dsimp only [κ']; infer_instance
  let toUpd : (Curve × Walks) × Curve → Update := fun z => (z.1.1, z.1.2, z.2)
  have htoUpd : Measurable toUpd :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let J' : Measure Update := (J ⊗ₘ κ').map toUpd
  have hJ'P : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff (μ := J ⊗ₘ κ') htoUpd.aemeasurable).2 inferInstance
  have hm : Measurable (fun u : Update => (u.old, u.draws)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpair : J'.map (fun u : Update => (u.old, u.draws)) = J := by
    rw [Measure.map_map hm htoUpd]
    change (J ⊗ₘ κ').map Prod.fst = J
    exact Measure.fst_compProd _ _
  have hold : J'.map Update.old = μ := by
    have hcomp : Update.old = Prod.fst ∘ (fun u : Update => (u.old, u.draws)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hm, hpair, hfst]
  have hnew : Measurable Update.new := measurable_snd.comp measurable_snd
  have hG1 : Given J' Update.old Update.draws (p.K k) := by
    have hmap_old : J'.map Update.old = J.map Prod.fst := by rw [hold, hfst]
    refine ⟨measurable_fst.aemeasurable, (measurable_fst.comp measurable_snd).aemeasurable,
      hmap_old ▸ hGK.2.2.1, hmap_old ▸ hGK.2.2.2.1, fun A B hA hB => ?_⟩
    have hset : {u : Update | u.old ∈ A ∧ u.draws ∈ B} =
        (fun u : Update => (u.old, u.draws)) ⁻¹' {z : Curve × Walks | z.1 ∈ A ∧ z.2 ∈ B} := rfl
    have hsetM : MeasurableSet {z : Curve × Walks | z.1 ∈ A ∧ z.2 ∈ B} :=
      (measurable_fst hA).inter (measurable_snd hB)
    rw [hset, ← Measure.map_apply hm hsetM, hpair, hGK.2.2.2.2 A B hA hB]
    have hKm : AEMeasurable (fun x => p.K k x B) (J.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable hGK.2.2.1
    rw [← conj_setLIntegral_map hA hKm measurable_fst.aemeasurable, ← hmap_old]
    exact conj_setLIntegral_map hA (hmap_old ▸ hKm) measurable_fst.aemeasurable
  have hRJ : ∀ᵐ z ∂J, R (shields z.2) = p.redraw k (shields z.2) :=
    ae_of_ae_map hsm.aemeasurable (hν.symm ▸ hR)
  have hG2 : Given J' (fun u => (u.old, u.draws)) Update.new
      (fun xs => p.redraw k (shields xs.2)) := by
    have hκ'ae : ∀ᵐ xs ∂J, κ' xs = p.redraw k (shields xs.2) := hRJ
    have hκ'm : AEMeasurable (fun xs : Curve × Walks => p.redraw k (shields xs.2))
        (J'.map (fun u => (u.old, u.draws))) := by
      rw [hpair]
      exact κ'.measurable.aemeasurable.congr hκ'ae
    have hκ'p : ∀ᵐ xs ∂J'.map (fun u => (u.old, u.draws)),
        IsProbabilityMeasure (p.redraw k (shields xs.2)) := by
      rw [hpair]
      filter_upwards [hκ'ae] with xs hxs
      rw [← hxs]; exact inferInstance
    refine ⟨hm.aemeasurable, hnew.aemeasurable, hκ'm, hκ'p, fun A B hA hB => ?_⟩
    have hset : toUpd ⁻¹' {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} = A ×ˢ B := by
      ext ⟨⟨x, w⟩, y⟩; rfl
    have h1 : J' {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} = ∫⁻ xs in A, κ' xs B ∂J := by
      have hAB : MeasurableSet {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} :=
        (hm hA).inter (hnew hB)
      rw [show J' = (J ⊗ₘ κ').map toUpd from rfl,
        Measure.map_apply htoUpd hAB, hset, Measure.compProd_apply_prod hA hB]
    have h2 : ∫⁻ xs in A, κ' xs B ∂J = ∫⁻ xs in A, p.redraw k (shields xs.2) B ∂J :=
      lintegral_congr_ae (ae_restrict_of_ae (hκ'ae.mono fun xs h => by simp only [h]))
    have h3 : ∫⁻ xs in A, p.redraw k (shields xs.2) B ∂J =
        ∫⁻ u in (fun u : Update => (u.old, u.draws)) ⁻¹' A, p.redraw k (shields u.draws) B ∂J' := by
      rw [← hpair]
      have hfm : AEMeasurable (fun xs : Curve × Walks => p.redraw k (shields xs.2) B)
          (J'.map (fun u => (u.old, u.draws))) :=
        (Measure.measurable_coe hB).comp_aemeasurable hκ'm
      rw [conj_setLIntegral_map hA hfm hm.aemeasurable]
    rw [h1, h2, h3]
  have hJ'new : J'.map Update.new = μ := by
    refine Measure.ext fun B hB => ?_
    have h1 : J'.map Update.new B = (J ⊗ₘ κ') (univ ×ˢ B) := by
      rw [Measure.map_apply hnew hB, show J' = (J ⊗ₘ κ').map toUpd from rfl,
        Measure.map_apply htoUpd (hnew hB)]
      congr 1
      ext ⟨⟨x, w⟩, y⟩
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    have h2 : (J ⊗ₘ κ') (univ ×ˢ B) = ∫⁻ z, R (shields z.2) B ∂J := by
      rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
      rfl
    have h3 : ∫⁻ z, R (shields z.2) B ∂J = ∫⁻ S, R S B ∂ν := by
      rw [← hν, lintegral_map (Kernel.measurable_coe R hB) hsm]
    have h4 : ∫⁻ S, R S B ∂ν = (ν ⊗ₘ R) (univ ×ˢ B) := by
      rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
    have h5 : (ν ⊗ₘ R) (univ ×ˢ B) = μ B := by
      rw [← hmain, Measure.map_apply hτm (MeasurableSet.univ.prod hB), ← hfst,
        Measure.map_apply measurable_fst hB]
      congr 1
      ext z
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [h1, h2, h3, h4, h5]
  exact ⟨J', ⟨hJ'P, hold, hmid, hG1, hG2⟩, hJ'new⟩

/-! ### The induction step -/

/-- Number of strictly negative ends of one wall. -/
def negWall (u : Wall) : ℕ := (if u.bottom < 0 then 1 else 0) + (if u.top < 0 then 1 else 0)

theorem changeBottom_bottom (u : Wall) (a : ℝ) : (u.changeBottom a).bottom = -u.bottom := rfl

theorem changeBottom_top (u : Wall) (a : ℝ) : (u.changeBottom a).top = u.top := by
  rw [N8_2Wall.top_eq, N8_2Wall.top_eq]
  simp only [Wall.changeBottom, List.map_cons, List.sum_cons]
  ring

theorem changeTop_bottom (u : Wall) (b : ℝ) : (u.changeTop b).bottom = u.bottom := rfl

theorem negWall_changeBottom {u : Wall} (h : u.bottom < 0) (a : ℝ) :
    negWall (u.changeBottom a) < negWall u := by
  unfold negWall
  rw [changeBottom_bottom, changeBottom_top, if_neg (show ¬ -u.bottom < 0 by linarith), if_pos h]
  omega

theorem negWall_changeTop {u : Wall} (h : u.top < 0) (b : ℝ) :
    negWall (u.changeTop b) < negWall u := by
  unfold negWall
  rw [changeTop_bottom, N8_2Wall.changeTop_top, if_neg (show ¬ -u.top < 0 by linarith), if_pos h]
  omega

/-- Admissible cut positions, for any wall. -/
theorem exists_shrinking (p : Profile) (hp : p.valid) :
    ∃ a b : ℕ → Side → ℝ, p.shrinking a b := by
  have h : ∀ s : Side, ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ i, m ≤ (p.wall s).pos i ∧ (p.wall s).pos i ≤ M := by
    intro s
    let T : Finset ℝ := insert 1 (Finset.univ.image (p.wall s).pos)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have hmem : ∀ i, (p.wall s).pos i ∈ T := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    refine ⟨T.min' hT, T.max' hT, ?_, T.min'_le _ (T.max'_mem hT),
      fun i => ⟨T.min'_le _ (hmem i), T.le_max' _ (hmem i)⟩⟩
    rcases Finset.mem_insert.1 (T.min'_mem hT) with h1 | h1
    · rw [h1]
      exact one_pos
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      rw [← hi]
      exact (hp.1 s).2 i
  choose m M hm hmM hpos using h
  refine ⟨fun n s => m s / (n + 2), fun n s => M s * (n + 2), fun n s => ?_, fun s => ⟨?_, ?_⟩⟩
  · have hn : (2 : ℝ) ≤ n + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have hM : 0 < M s := (hm s).trans_le (hmM s)
    have h1 : m s / (n + 2) < m s := div_lt_self (hm s) (by linarith)
    have h2 : M s < M s * (n + 2) := lt_mul_of_one_lt_right hM (by linarith)
    exact ⟨div_pos (hm s) (by linarith), h1.trans_le ((hmM s).trans h2.le),
      fun i => ⟨h1.trans_le (hpos s i).1, (hpos s i).2.trans_lt h2⟩⟩
  · exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  · exact Tendsto.const_mul_atTop ((hm s).trans_le (hmM s))
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- Weak convergence on the left factor of a product. -/
theorem tendsto_integral_prod_left {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : ℕ → Measure X} {ν ρ : Measure X}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)))
    (Ψ : X × X →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, Ψ z ∂(μ n).prod ρ) atTop (𝓝 (∫ z, Ψ z ∂ν.prod ρ)) := by
  have h1 : ∀ (m : Measure X) [IsProbabilityMeasure m],
      ∫ z, Ψ z ∂m.prod ρ = ∫ y, ∫ x, Ψ (x, y) ∂m ∂ρ := fun m _ =>
    integral_prod_symm _ (Ψ.integrable _)
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Ψ‖) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · exact (Ψ.continuous.stronglyMeasurable.integral_prod_left' (μ := μ n)).aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (C := ‖Ψ‖)
      (ae_of_all _ fun x => Ψ.norm_coe_le_norm _)).trans ?_
    simp
  · exact hw (Ψ.compContinuous ⟨fun x => (x, y), by fun_prop⟩)

/-- Weak convergence on the right factor of a product. -/
theorem tendsto_integral_prod_right {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : ℕ → Measure X} {ν ρ : Measure X}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)))
    (Ψ : X × X →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, Ψ z ∂ρ.prod (μ n)) atTop (𝓝 (∫ z, Ψ z ∂ρ.prod ν)) := by
  have h1 : ∀ (m : Measure X) [IsProbabilityMeasure m],
      ∫ z, Ψ z ∂ρ.prod m = ∫ x, ∫ y, Ψ (x, y) ∂m ∂ρ := fun m _ =>
    integral_prod _ (Ψ.integrable _)
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Ψ‖) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (Ψ.continuous.stronglyMeasurable.integral_prod_right' (ν := μ n)).aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (C := ‖Ψ‖)
      (ae_of_all _ fun y => Ψ.norm_coe_le_norm _)).trans ?_
    simp
  · exact hw (Ψ.compContinuous ⟨fun y => (x, y), by fun_prop⟩)

/-- The passage to the limit for one cut: every profile of the cut sequence is good, one side of one
wall changes, and the shield law on that side converges. -/
theorem good_of_cut {k : ℝ} (hk : ordinary k) (hr : RedrawCont k) {p : Profile} (hp : p.valid)
    (hn : p.one = none) (s0 : Side) (q : ℕ → Profile) (hq : ∀ n, (q n).valid)
    (hqo : ∀ n, (q n).one = none) (hqr : ∀ n, (q n).r = p.r)
    (hsame : ∀ n s, s ≠ s0 → (q n).wall s = p.wall s) (hgood : ∀ n, Good k (q n))
    (hfin : p.finiteTilt k) (hset : Setwise atTop (fun n => (q n).Q k) (p.Q k))
    (hlim : ∀ M, Middle M → (p.wall s0).shieldLimit (fun n => (q n).wall s0) k s0 M) :
    Good k p := by
  have hQn : ∀ n, IsProbabilityMeasure ((q n).Q k) := by
    intro n
    obtain ⟨J, hJ, hfst, -, -⟩ := (hgood n).2.2
    haveI := hJ
    rw [← hfst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hJ
  have hQ : IsProbabilityMeasure (p.Q k) := by
    have h := hset (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ => by simp⟩
    have h1 : ∀ n, ∫ _, (1 : ℝ) ∂(q n).Q k = 1 := fun n => by
      haveI := hQn n
      simp
    simp only [h1] at h
    have h2 : ∫ _, (1 : ℝ) ∂p.Q k = 1 := tendsto_nhds_unique h tendsto_const_nhds
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h2
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h2⟩
  have hmidq : ∀ n (M : Curve), (q n).isMiddle M ↔ p.isMiddle M := fun n M => by
    unfold Profile.isMiddle Profile.avoids Profile.required
    rw [hqo n, hn]
  have hmid : ∀ᵐ M ∂p.Q k, p.isMiddle M := by
    have h := N7_2Pocket.ae_isMiddle_reference hk hp
    have h1 : p.Q k ≪ p.reference k := by
      unfold Profile.Q Profile.weighted IGBlueprint.normalize IGBlueprint.weight
      exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    exact h1.ae_le h
  have hmidn : ∀ n, ∀ᵐ M ∂(q n).Q k, p.isMiddle M := fun n => by
    have h := N7_2Pocket.ae_isMiddle_reference hk (hq n)
    have h1 : (q n).Q k ≪ (q n).reference k := by
      unfold Profile.Q Profile.weighted IGBlueprint.normalize IGBlueprint.weight
      exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    exact Filter.Eventually.mono (h1.ae_le h) fun M hM => (hmidq n M).1 hM
  -- one common measure for all the laws of the middle curve
  set m : Measure Curve := Measure.sum (fun o : Option ℕ => o.elim (p.Q k) (fun n => (q n).Q k))
    with hmdef
  have hmmid : ∀ᵐ M ∂m, p.isMiddle M := by
    refine Measure.ae_sum_iff.2 fun o => ?_
    cases o
    exacts [hmid, hmidn _]
  have hm0 : p.Q k ≪ m := Measure.absolutelyContinuous_of_le
    (Measure.le_sum (fun o : Option ℕ => o.elim (p.Q k) (fun n => (q n).Q k)) none)
  have hmn : ∀ n, (q n).Q k ≪ m := fun n => Measure.absolutelyContinuous_of_le
    (Measure.le_sum (fun o : Option ℕ => o.elim (p.Q k) (fun n => (q n).Q k)) (some n))
  have haemK : AEMeasurable (p.K k) m := conj_aemeasurable_K hk hp hn hmmid
  have haemKn : ∀ n, AEMeasurable ((q n).K k) m := fun n =>
    conj_aemeasurable_K hk (hq n) (hqo n) (hmmid.mono fun M hM => (hmidq n M).2 hM)
  have hKprob : ∀ (r : Profile), r.valid → r.one = none → ∀ M, r.isMiddle M →
      IsProbabilityMeasure (r.K k M) := by
    intro r hr1 hr2 M hM
    obtain ⟨e, P1, P2, -, -⟩ := conj_K hk hr1 hr2 hM
    haveI := P1
    haveI := P2
    rw [e]
    infer_instance
  obtain ⟨K0, hK0M, hK0⟩ := exists_markov_kernel_ae haemK (hmmid.mono fun M hM => hKprob p hp hn M hM)
  haveI := hK0M
  have hKn : ∀ n, ∃ K1 : Kernel Curve Walks, IsMarkovKernel K1 ∧ ∀ᵐ M ∂m, K1 M = (q n).K k M :=
    fun n => exists_markov_kernel_ae (haemKn n)
      (hmmid.mono fun M hM => hKprob (q n) (hq n) (hqo n) M ((hmidq n M).2 hM))
  choose K1 hK1M hK1 using hKn
  haveI := hK1M
  set J : Measure (Curve × Walks) := p.Q k ⊗ₘ K0 with hJ
  set Jn : ℕ → Measure (Curve × Walks) := fun n => (q n).Q k ⊗ₘ K1 n with hJn
  have hJP : IsProbabilityMeasure J := by rw [hJ]; infer_instance
  have hJnP : ∀ n, IsProbabilityMeasure (Jn n) := fun n => by
    haveI := hQn n
    rw [hJn]; infer_instance
  have hred : ∀ n, (q n).redraw k = p.redraw k := fun n => by
    funext S
    simp [Profile.redraw, Profile.redrawWeight, Profile.required, hqo n, hn]
  -- the map to (shields, middle curve)
  set τ : Curve × Walks → Shields × Curve := fun z => (shields z.2, z.1) with hτ
  have hτm : Measurable τ := (measurable_shields.comp measurable_snd).prodMk measurable_fst
  have hsm : Measurable (fun z : Curve × Walks => shields z.2) :=
    measurable_shields.comp measurable_snd
  -- the given conditional law of every cut profile, transported to `Jn`
  have hJngood : ∀ n, Given (Jn n) (fun z => shields z.2) Prod.fst (p.redraw k) := by
    intro n
    haveI := hQn n
    obtain ⟨J', hJ', hfst, hGK, hGR⟩ := (hgood n).2.2
    haveI := hJ'
    have h1 : J'.map (fun z => (z.1, z.2)) = J'.map Prod.fst ⊗ₘ K1 n :=
      map_eq_of_given hGK (K1 n) (by
        rw [hfst]
        exact (hmn n).ae_le (hK1 n))
    have h2 : J' = Jn n := by
      rw [hfst] at h1
      simpa [hJn] using h1
    rw [← hred n, ← h2]
    exact hGR
  -- safe shields
  have hsafe : ∀ (r : Profile), r.valid → r.one = none → ∀ (Q' : Measure Curve)
      [IsProbabilityMeasure Q'] (K' : Kernel Curve Walks) [IsMarkovKernel K'],
      (∀ᵐ M ∂Q', r.isMiddle M) → (∀ᵐ M ∂Q', K' M = r.K k M) →
      ∀ᵐ z ∂(Q' ⊗ₘ K'), SafeShields (shields z.2) := by
    intro r hr1 hr2 Q' _ K' _ h1 h2
    have h := conj_ae_safe hk hr1 hr2 h1 h2
    have h3 := (ae_map_iff measurable_shields.aemeasurable conj_measurableSet_safe).1 h
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurable_shields conj_measurableSet_safe)).1 h3
  have hsafeJ : ∀ᵐ z ∂J, SafeShields (shields z.2) :=
    hsafe p hp hn (p.Q k) K0 hmid (hm0.ae_le hK0)
  have hsafeJn : ∀ n, ∀ᵐ z ∂Jn n, SafeShields (shields z.2) := fun n => by
    haveI := hQn n
    exact hsafe (q n) (hq n) (hqo n) ((q n).Q k) (K1 n)
      ((hmidn n).mono fun M hM => (hmidq n M).2 hM) ((hmn n).ae_le (hK1 n))
  -- the joint law of (shields, middle curve) converges
  have hconv : ∀ Φ : Shields × Curve →ᵇ ℝ,
      Tendsto (fun n => ∫ x, Φ x ∂(Jn n).map τ) atTop (𝓝 (∫ x, Φ x ∂J.map τ)) := by
    intro Φ
    have hΦτ : Measurable (fun z => Φ (τ z)) := Φ.continuous.measurable.comp hτm
    have hΦb : ∀ x, |Φ x| ≤ ‖Φ‖ := fun x => by
      rw [← Real.norm_eq_abs]
      exact Φ.norm_coe_le_norm x
    have hrw : ∀ (Q' : Measure Curve) [IsProbabilityMeasure Q'] (K' : Kernel Curve Walks)
        [IsMarkovKernel K'], ∫ x, Φ x ∂(Q' ⊗ₘ K').map τ = ∫ M, ∫ W, Φ (shields W, M) ∂K' M ∂Q' := by
      intro Q' _ K' _
      rw [integral_map hτm.aemeasurable Φ.continuous.aestronglyMeasurable,
        Measure.integral_compProd]
      refine Integrable.of_bound hΦτ.aestronglyMeasurable ‖Φ‖ (ae_of_all _ fun z => ?_)
      exact Φ.norm_coe_le_norm _
    have hsmF : ∀ (K' : Kernel Curve Walks) [IsMarkovKernel K'],
        Measurable (fun M => ∫ W, Φ (shields W, M) ∂K' M) := by
      intro K' _
      have h : StronglyMeasurable (fun z : Curve × Walks => Φ (shields z.2, z.1)) :=
        hΦτ.stronglyMeasurable
      exact (h.integral_kernel_prod_right' (κ := K')).measurable
    have hbF : ∀ (K' : Kernel Curve Walks) [IsMarkovKernel K'] (M : Curve),
        |∫ W, Φ (shields W, M) ∂K' M| ≤ ‖Φ‖ := by
      intro K' _ M
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ‖Φ‖)
        (ae_of_all _ fun W => Φ.norm_coe_le_norm _)).trans ?_
      simp
    -- pointwise convergence for every good middle curve
    have hpt : ∀ᵐ M ∂m, Tendsto (fun n => ∫ W, Φ (shields W, M) ∂K1 n M) atTop
        (𝓝 (∫ W, Φ (shields W, M) ∂K0 M)) := by
      have hall : ∀ᵐ M ∂m, ∀ n, K1 n M = (q n).K k M := ae_all_iff.2 hK1
      filter_upwards [hmmid, hK0, hall] with M hM e0 en
      obtain ⟨-, -, hMid⟩ := conj_middle hn hM
      have hsh : Measurable shield := measurable_shield
      have hsplit : ∀ (a b : Measure WalkPair) [IsProbabilityMeasure a] [IsProbabilityMeasure b],
          ∫ W, Φ (shields W, M) ∂a.prod b =
            ∫ S, Φ (S, M) ∂(a.map shield).prod (b.map shield) := by
        intro a b _ _
        have h : (a.map shield).prod (b.map shield) = (a.prod b).map shields :=
          Measure.map_prod_map a b hsh hsh
        rw [h]
        exact (integral_map (f := fun S : Shields => Φ (S, M)) measurable_shields.aemeasurable
          (Φ.continuous.comp (by fun_prop : Continuous fun S : Shields => (S, M))
            ).aestronglyMeasurable).symm
      set Φ' : Shields →ᵇ ℝ := Φ.compContinuous ⟨fun S => (S, M), by fun_prop⟩ with hΦ'
      have hPr : ∀ (r : Profile), r.valid → r.one = none → r.isMiddle M → ∀ s : Side,
          IsProbabilityMeasure (shieldLaw k s (r.wall s) M) ∧
          r.K k M = (bufferedWalks k .left (r.wall .left) M).prod
            (bufferedWalks k .right (r.wall .right) M) ∧
          IsProbabilityMeasure (bufferedWalks k .left (r.wall .left) M) ∧
          IsProbabilityMeasure (bufferedWalks k .right (r.wall .right) M) := by
        intro r hr1 hr2 hrM s
        obtain ⟨e, P1, P2, -, -⟩ := conj_K hk hr1 hr2 hrM
        refine ⟨?_, e, P1, P2⟩
        cases s
        · exact (Measure.isProbabilityMeasure_map_iff hsh.aemeasurable).2 P1
        · exact (Measure.isProbabilityMeasure_map_iff hsh.aemeasurable).2 P2
      have hrn : ∀ n, (q n).isMiddle M := fun n => (hmidq n M).2 hM
      have hw := hlim M hMid
      have hweak : ∀ f : Curve →ᵇ ℝ,
          Tendsto (fun n => ∫ x, f x ∂shieldLaw k s0 ((q n).wall s0) M) atTop
            (𝓝 (∫ x, f x ∂shieldLaw k s0 (p.wall s0) M)) := by
        intro f
        refine hw f (fun x ε hε => ?_) ⟨‖f‖, fun x => ?_⟩
        · obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 f.continuous x ε hε
          refine ⟨δ, hδ, fun y hy => ?_⟩
          have h := hd y (by rw [dist_comm]; exact hy)
          rwa [Real.dist_eq, abs_sub_comm] at h
        · rw [← Real.norm_eq_abs]
          exact f.norm_coe_le_norm x
      rw [e0]
      simp only [en]
      obtain ⟨-, e, P1, P2⟩ := hPr p hp hn hM s0
      haveI := P1
      haveI := P2
      rw [e, hsplit]
      have eqn : ∀ n, ∫ W, Φ (shields W, M) ∂(q n).K k M =
          ∫ S, Φ' S ∂(shieldLaw k .left ((q n).wall .left) M).prod
            (shieldLaw k .right ((q n).wall .right) M) := by
        intro n
        obtain ⟨-, e, Q1, Q2⟩ := hPr (q n) (hq n) (hqo n) (hrn n) s0
        haveI := Q1
        haveI := Q2
        rw [e, hsplit]
        rfl
      simp only [eqn]
      haveI A1 : IsProbabilityMeasure (shieldLaw k .left (p.wall .left) M) :=
        (hPr p hp hn hM .left).1
      haveI A2 : IsProbabilityMeasure (shieldLaw k .right (p.wall .right) M) :=
        (hPr p hp hn hM .right).1
      cases s0
      · haveI : ∀ n, IsProbabilityMeasure (shieldLaw k .left ((q n).wall .left) M) :=
          fun n => (hPr (q n) (hq n) (hqo n) (hrn n) .left).1
        have e2 : ∀ n, (q n).wall .right = p.wall .right := fun n =>
          hsame n .right (by decide)
        simp only [e2]
        exact tendsto_integral_prod_left hweak Φ'
      · haveI : ∀ n, IsProbabilityMeasure (shieldLaw k .right ((q n).wall .right) M) :=
          fun n => (hPr (q n) (hq n) (hqo n) (hrn n) .right).1
        have e2 : ∀ n, (q n).wall .left = p.wall .left := fun n =>
          hsame n .left (by decide)
        simp only [e2]
        exact tendsto_integral_prod_right hweak Φ'
    have e1 : ∫ x, Φ x ∂J.map τ = ∫ M, ∫ W, Φ (shields W, M) ∂K0 M ∂p.Q k := hrw (p.Q k) K0
    have e2 : ∀ n, ∫ x, Φ x ∂(Jn n).map τ = ∫ M, ∫ W, Φ (shields W, M) ∂K1 n M ∂(q n).Q k := by
      intro n
      haveI := hQn n
      exact hrw ((q n).Q k) (K1 n)
    rw [e1]
    simp only [e2]
    exact tendsto_integral_setwise hset (fun n => hsmF (K1 n)) (hsmF K0)
      (fun n => hbF (K1 n)) (hbF K0) (hm0.ae_le hpt) (fun n => (hmn n).ae_le hpt)
  -- the redraw law as a kernel
  set ν : Measure Shields := J.map (fun z => shields z.2) with hν
  set νn : ℕ → Measure Shields := fun n => (Jn n).map (fun z => shields z.2) with hνn
  have hνP : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 hJP
  have hνnP : ∀ n, IsProbabilityMeasure (νn n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 (hJnP n)
  have hsafeν : ∀ᵐ S ∂ν, SafeShields S :=
    (ae_map_iff hsm.aemeasurable conj_measurableSet_safe).2 hsafeJ
  have hsafeνn : ∀ n, ∀ᵐ S ∂νn n, SafeShields S := fun n =>
    (ae_map_iff hsm.aemeasurable conj_measurableSet_safe).2 (hsafeJn n)
  have haemR : AEMeasurable (p.redraw k) ν := aemeasurable_redraw_twoWalls hk hp hsafeν
  obtain ⟨R, hRM, hR⟩ := exists_markov_kernel_ae haemR
    (hsafeν.mono fun S hS => conj_redraw_prob hk hn hS)
  haveI := hRM
  have hfsn : ∀ n, ((Jn n).map τ).map Prod.fst = νn n := fun n => by
    rw [Measure.map_map measurable_fst hτm]
    rfl
  have hfs : (J.map τ).map Prod.fst = ν := by
    rw [Measure.map_map measurable_fst hτm]
    rfl
  have hmain : J.map τ = ν ⊗ₘ R := by
    haveI : IsProbabilityMeasure (J.map τ) :=
      (Measure.isProbabilityMeasure_map_iff hτm.aemeasurable).2 hJP
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_
    have hΦb : ∀ x, |Φ x| ≤ ‖Φ‖ := fun x => by
      rw [← Real.norm_eq_abs]
      exact Φ.norm_coe_le_norm x
    set h : Shields → ℝ := fun S => ∫ c, Φ (S, c) ∂p.redraw k S with hh
    have hred_eq : p.redraw k =
        fun S => betweenLaw S.1 S.2 (adjLaw k (avoid k) (avoid k)) := by
      funext S
      have hw : ∀ s, p.redrawWeight k s = avoid k := fun s => by
        unfold Profile.redrawWeight
        exact if_pos (Or.inl hn)
      unfold Profile.redraw
      rw [hw, hw]
    have hhb : ∀ S, SafeShields S → |h S| ≤ ‖Φ‖ := by
      intro S hS
      haveI := conj_redraw_prob hk hn hS
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ‖Φ‖)
        (ae_of_all _ fun c => Φ.norm_coe_le_norm _)).trans ?_
      simp
    -- a bounded version of `h`
    set h' : Shields → ℝ := fun S => max (-‖Φ‖) (min ‖Φ‖ (h S)) with hh'
    have hh'b : ∀ S, |h' S| ≤ ‖Φ‖ := fun S =>
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith [norm_nonneg Φ]) (min_le_left _ _)⟩
    have hh'eq : ∀ S, SafeShields S → h' S = h S := by
      intro S hS
      have := abs_le.1 (hhb S hS)
      rw [hh']
      simp only
      rw [min_eq_right this.2, max_eq_right this.1]
    have hsmR : StronglyMeasurable (fun S => ∫ c, Φ (S, c) ∂ R S) :=
      (Φ.continuous.stronglyMeasurable).integral_kernel_prod_right' (κ := R)
    -- integrals of `Φ` against the cut laws
    have hcutid : ∀ n, ∫ x, Φ x ∂(Jn n).map τ = ∫ S, h S ∂νn n ∧ AEStronglyMeasurable h (νn n) := by
      intro n
      haveI := hQn n
      haveI := hJnP n
      haveI := hνnP n
      have haemRn : AEMeasurable (p.redraw k) (νn n) :=
        aemeasurable_redraw_twoWalls hk hp (hsafeνn n)
      obtain ⟨Rn, hRnM, hRn⟩ := exists_markov_kernel_ae haemRn
        ((hsafeνn n).mono fun S hS => conj_redraw_prob hk hn hS)
      haveI := hRnM
      have e1 : (Jn n).map τ = νn n ⊗ₘ Rn :=
        map_eq_of_given (hJngood n) Rn hRn
      have hae : (fun S => ∫ c, Φ (S, c) ∂ Rn S) =ᵐ[νn n] h :=
        hRn.mono fun S hS => by simp only [hh, hS]
      have hsmRn : StronglyMeasurable (fun S => ∫ c, Φ (S, c) ∂ Rn S) :=
        (Φ.continuous.stronglyMeasurable).integral_kernel_prod_right' (κ := Rn)
      refine ⟨?_, hsmRn.aestronglyMeasurable.congr hae⟩
      rw [e1, Measure.integral_compProd (Φ.integrable _)]
      exact integral_congr_ae hae
    have hfsweak : ∀ f : Shields →ᵇ ℝ,
        Tendsto (fun n => ∫ S, f S ∂νn n) atTop (𝓝 (∫ S, f S ∂ν)) := by
      intro f
      have h0 := hconv (f.compContinuous ⟨Prod.fst, continuous_fst⟩)
      have e : ∀ (m' : Measure (Shields × Curve)),
          ∫ x, (f.compContinuous ⟨Prod.fst, continuous_fst⟩) x ∂m' = ∫ S, f S ∂m'.map Prod.fst :=
        fun m' => (integral_map measurable_fst.aemeasurable
          f.continuous.aestronglyMeasurable).symm
      simp only [e, hfsn, hfs] at h0
      exact h0
    have hae' : ∀ n, h' =ᵐ[νn n] h := fun n => (hsafeνn n).mono hh'eq
    have hmeas' : ∀ n, AEStronglyMeasurable h' (νn n) := fun n =>
      (hcutid n).2.congr (hae' n).symm
    have hrel : Tendsto (fun n => ∫ S, h' S ∂νn n) atTop (𝓝 (∫ S, h' S ∂ν)) := by
      haveI := hνP
      haveI := hνnP
      refine tendsto_integral_of_relCont (G := {S | SafeShields S}) hsafeνn hsafeν hfsweak h'
        hh'b hmeas' (fun S hS ε hε => ?_)
      by_contra hcon
      have hseq : ∀ j : ℕ, ∃ y, SafeShields y ∧ dist S y < 1 / (j + 1) ∧ ε ≤ |h' S - h' y| := by
        intro j
        by_contra hj
        refine hcon ⟨1 / (j + 1), by positivity, fun y hy hd => ?_⟩
        exact lt_of_not_ge fun hge => hj ⟨y, hy, hd, hge⟩
      choose y hy hyd hyε using hseq
      have hyt : Tendsto y atTop (𝓝 S) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [dist_comm]
        exact (hyd j).le
      have hc := hr Φ Φ.continuous ⟨‖Φ‖, hΦb⟩ S y hS hy hyt
      have hc' : Tendsto (fun j => h' (y j)) atTop (𝓝 (h' S)) := by
        have e : ∀ T, SafeShields T →
            h' T = ∫ c, Φ (T, c) ∂betweenLaw T.1 T.2 (adjLaw k (avoid k) (avoid k)) := by
          intro T hT
          rw [hh'eq T hT, hh]
          simp only [hred_eq]
        rw [e S hS]
        exact hc.congr fun j => (e _ (hy j)).symm
      obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.1 hc' ε hε)
      have h1 := hj j le_rfl
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact absurd (hyε j) (not_le.2 h1)
    have hcut2 : Tendsto (fun n => ∫ x, Φ x ∂(Jn n).map τ) atTop (𝓝 (∫ S, h S ∂ν)) := by
      have e1 : (fun n => ∫ x, Φ x ∂(Jn n).map τ) = fun n => ∫ S, h' S ∂νn n := by
        funext n
        rw [(hcutid n).1]
        exact (integral_congr_ae (hae' n)).symm
      have e2 : ∫ S, h S ∂ν = ∫ S, h' S ∂ν :=
        (integral_congr_ae (hsafeν.mono hh'eq)).symm
      rw [e1, e2]
      exact hrel
    have hlim1 := tendsto_nhds_unique (hconv Φ) hcut2
    haveI := hνP
    rw [hlim1, Measure.integral_compProd (Φ.integrable _)]
    exact integral_congr_ae (hR.mono fun S hS => by simp only [hh, hS])
  -- assemble
  have hfstJ : J.map Prod.fst = p.Q k := by rw [hJ]; exact Measure.fst_compProd _ _
  have hGK : Given J Prod.fst Prod.snd (p.K k) := by
    refine given_of_map_eq measurable_fst measurable_snd K0 ?_ ?_
    · rw [hfstJ]
      simp only [Prod.mk.eta, Measure.map_id', hJ]
    · rw [hfstJ]
      exact hm0.ae_le hK0
  have hGR : Given J (shields ∘ Prod.snd) Prod.fst (p.redraw k) := by
    refine given_of_map_eq hsm measurable_fst R ?_ hR
    exact hmain
  exact ⟨hfin, stationary_of_joint hJP hfstJ hGK R hR hmain hmid, J, hJP, hfstJ, hGK, hGR⟩

/-- Removal of the negative ends, one at a time. -/
theorem removeOne_of {k : ℝ} (hk : ordinary k) (hb : Base k) (hc : CutLimit k)
    (hbot : BottomCut k) (htop : TopCut k) (hr : RedrawCont k) : AllGood k := by
  have key : ∀ N : ℕ, ∀ p : Profile, p.valid → p.one = none →
      negWall (p.wall .left) + negWall (p.wall .right) = N → Good k p := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro p hp hn hN
      by_cases hex : ∃ s, (p.wall s).bottom < 0 ∨ (p.wall s).top < 0
      swap
      · refine (hb p hp hn).2 fun s _ => ?_
        refine ⟨not_lt.1 fun h => hex ⟨s, Or.inl h⟩, not_lt.1 fun h => hex ⟨s, Or.inr h⟩⟩
      obtain ⟨s0, h0⟩ := hex
      obtain ⟨a, b, hab⟩ := exists_shrinking p hp
      -- cut exactly one negative end of the wall `s0`
      have step : ∀ (lo hi : Side → Bool), (∀ n, (partialCut p lo hi (a n) (b n)).valid) →
          (∀ n s, s ≠ s0 → (partialCut p lo hi (a n) (b n)).wall s = p.wall s) →
          (∀ n, negWall ((partialCut p lo hi (a n) (b n)).wall s0) < negWall (p.wall s0)) →
          (∀ M, Middle M → (p.wall s0).shieldLimit
            (fun n => (partialCut p lo hi (a n) (b n)).wall s0) k s0 M) → Good k p := by
        intro lo hi hv hsame hlt hlim
        have hg : ∀ n, Good k (partialCut p lo hi (a n) (b n)) := by
          intro n
          refine ih _ ?_ _ (hv n) hn rfl
          rw [← hN]
          have h1 := hlt n
          cases s0
          · rw [hsame n .right (by decide)]
            omega
          · rw [hsame n .left (by decide)]
            omega
        obtain ⟨hfin, hset⟩ := hc p hp hn lo hi a b hab hg
        exact good_of_cut hk hr hp hn s0 _ hv (fun _ => hn) (fun _ => rfl) hsame hg hfin hset hlim
      have hcuts : ∀ n, 0 < a n s0 ∧ a n s0 < b n s0 ∧
          ∀ i, a n s0 < (p.wall s0).pos i ∧ (p.wall s0).pos i < b n s0 := fun n => hab.1 n s0
      rcases h0 with h0 | h0
      · have hw : ∀ n s, (partialCut p (fun s => decide (s = s0)) (fun _ => false)
            (a n) (b n)).wall s = if s = s0 then (p.wall s0).changeBottom (a n s0)
              else p.wall s := by
          intro n s
          by_cases h : s = s0
          · subst h
            simp [partialCut, h0]
          · simp [partialCut, h]
        refine step (fun s => decide (s = s0)) (fun _ => false) (fun n => ⟨fun s => ?_, fun h => ?_⟩)
          (fun n s h => ?_) (fun n => ?_) (fun M hM => ?_)
        · rw [hw]
          split_ifs
          · exact N8_4.changeBottom_valid (hp.1 s0) (hcuts n).1 fun i => ((hcuts n).2.2 i).1
          · exact hp.1 s
        · exact absurd hn h
        · rw [hw, if_neg h]
        · rw [hw, if_pos rfl]
          exact negWall_changeBottom h0 _
        · simp only [hw, if_pos]
          exact hbot s0 (p.wall s0) (hp.1 s0) h0 M hM (fun n => a n s0)
            (fun n => ⟨(hcuts n).1, fun i => ((hcuts n).2.2 i).1⟩) (hab.2 s0).1
      · have hw : ∀ n s, (partialCut p (fun _ => false) (fun s => decide (s = s0))
            (a n) (b n)).wall s = if s = s0 then (p.wall s0).changeTop (b n s0)
              else p.wall s := by
          intro n s
          by_cases h : s = s0
          · subst h
            simp [partialCut, h0]
          · simp [partialCut, h]
        refine step (fun _ => false) (fun s => decide (s = s0)) (fun n => ⟨fun s => ?_, fun h => ?_⟩)
          (fun n s h => ?_) (fun n => ?_) (fun M hM => ?_)
        · rw [hw]
          split_ifs
          · exact N8_2Wall.changeTop_valid (hp.1 s0) ((hcuts n).1.trans (hcuts n).2.1)
              fun i => ((hcuts n).2.2 i).2
          · exact hp.1 s
        · exact absurd hn h
        · rw [hw, if_neg h]
        · rw [hw, if_pos rfl]
          exact negWall_changeTop h0 _
        · simp only [hw, if_pos]
          exact htop s0 (p.wall s0) (hp.1 s0) h0 M hM (fun n => b n s0)
            (fun n => ⟨(hcuts n).1.trans (hcuts n).2.1, fun i => ((hcuts n).2.2 i).2⟩)
            (hab.2 s0).2
  exact fun p hp hn => key _ p hp hn rfl

end IGBlueprint.Lib.N9_4
