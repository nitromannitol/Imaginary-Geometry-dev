import IGBlueprint.Lib.N34_2_AnglesGap
import IGBlueprint.Lib.N21_3PhaseUniform
import IGBlueprint.Lib.N21_3AngleLaw
import IGBlueprint.Lib.N20_0GapStationary
import Mathlib.Probability.Process.FiniteDimensionalLaws

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib N20_0 N21_3
open QuantumZipper.RS (CPath)

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; positivity⟩

/-- A two sided noise path with a phase which is uniform and independent of the future. -/
def NoiseSystem {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (N : ℝ → Ω → ℝ)
    (Ψ : ℝ → Ω → AddCircle fullTurn) : Prop :=
  (∀ t, Measurable (N t)) ∧ (∀ x, Continuous fun t => N t x) ∧ (∀ x, N 0 x = 0) ∧
  (∀ s, Measurable (Ψ s)) ∧
  (∀ s, IsPreBrownianReal (fun (t : ℝ≥0) x => N (s + t) x - N s x) P) ∧
  (∀ s, IndepFun (Ψ s) (fun x (t : ℝ≥0) => N (s + t) x - N s x) P) ∧
  ∀ s t, ∀ᵐ x ∂P, Ψ t x = Ψ s x +
    (((N t x - N s x - p.b * (t - s)) / (cc p + uu p) : ℝ) : AddCircle fullTurn)

theorem noiseSystem_uniform {Ω : Type} [MeasurableSpace Ω] {p : Seed} (hp : p.good)
    {J : Measure Ω} [IsProbabilityMeasure J] {N : ℝ → Ω → ℝ} {Ψ : ℝ → Ω → AddCircle fullTurn}
    (hS : NoiseSystem p J N Ψ) (s : ℝ) : J.map (Ψ s) = circleAngleLaw := by
  obtain ⟨hNm, -, -, hΨm, hbm, hind, hinc⟩ := hS
  haveI := circleAngleLaw_probability
  haveI : IsProbabilityMeasure (J.map (Ψ s)) :=
    (Measure.isProbabilityMeasure_map_iff (hΨm s).aemeasurable).2 inferInstance
  apply measure_eq_of_fourier
  intro k
  by_cases hk : k = 0
  · subst k
    simp [fourier_zero]
  rw [integral_fourier_circleAngleLaw k hk, integral_map (hΨm s).aemeasurable
    (fourier k).continuous.aestronglyMeasurable]
  let d := cc p + uu p
  have hd : 0 < d := dd_pos p hp
  let f := fun x => fourier k (Ψ s x)
  have hbound (n : ℕ) : ‖∫ x, f x ∂J‖ ≤ Real.exp (-((k : ℝ) / d) ^ 2 * (n : ℝ) / 2) := by
    let r := s - (n : ℝ)
    let B (x : Ω) := N s x - N r x
    let Z (x : Ω) := fourier k (Ψ r x)
    let W (x : Ω) := fourier k (((B x - p.b * n) / d : ℝ) : AddCircle fullTurn)
    have hB : HasLaw B (gaussianReal 0 (n : ℝ≥0)) J := by
      have h := (hbm r).hasLaw_eval (n : ℝ≥0)
      simpa only [r, NNReal.coe_natCast, sub_add_cancel] using h
    have hI : IndepFun Z W J := by
      have h := hind r
      have hm : Measurable (fun g : ℝ≥0 → ℝ =>
          fourier k (((g n - p.b * n) / d : ℝ) : AddCircle fullTurn)) :=
        (fourier k).continuous.measurable.comp (AddCircle.measurable_mk'.comp
          (((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (n : ℝ≥0)).sub_const
            (p.b * (n : ℝ))).div_const d))
      have hh := h.comp (fourier k).continuous.measurable hm
      simpa only [Function.comp_def, r, NNReal.coe_natCast, sub_add_cancel, Z, W, B] using hh
    have hZ : Measurable Z := (fourier k).continuous.measurable.comp (hΨm r)
    have hW : Measurable W := (fourier k).continuous.measurable.comp (AddCircle.measurable_mk'.comp
      ((((hNm s).sub (hNm r)).sub_const _).div_const d))
    have he : ∫ x, f x ∂J = ∫ x, Z x * W x ∂J := by
      apply integral_congr_ae
      filter_upwards [hinc r s] with x hx
      have hsr : s - r = (n : ℝ) := by unfold r; ring
      simp only [hsr] at hx
      rw [show f x = fourier k (Ψ s x) from rfl, hx]
      change fourier k (Ψ r x + (((B x - p.b * n) / d : ℝ) : AddCircle fullTurn)) =
        fourier k (Ψ r x) * fourier k (((B x - p.b * n) / d : ℝ) : AddCircle fullTurn)
      simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [he, hI.integral_fun_mul_eq_mul_integral hZ.aestronglyMeasurable hW.aestronglyMeasurable,
      norm_mul]
    have hZb : ‖∫ x, Z x ∂J‖ ≤ 1 := by
      simpa using (norm_integral_le_of_norm_le_const (μ := J) (C := 1) (f := Z)
        (ae_of_all _ fun x => by simp [Z, fourier_apply]))
    have hWb := norm_integral_fourier_gaussian hB k hd.ne' (p.b * n)
    change ‖∫ x, W x ∂J‖ = _ at hWb
    rw [hWb, NNReal.coe_natCast]
    exact (mul_le_mul_of_nonneg_right hZb (Real.exp_pos _).le).trans_eq (one_mul _)
  have hk' : (k : ℝ) / d ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 hk) hd.ne'
  have hc : 0 < ((k : ℝ) / d) ^ 2 / 2 := by positivity
  have ht : Tendsto (fun n : ℕ => Real.exp (-((k : ℝ) / d) ^ 2 * (n : ℝ) / 2)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (show -((k : ℝ) / d) ^ 2 / 2 < 0 by linarith))
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply]; congr 1 <;> ring
  exact norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall hbound)) (norm_nonneg _))

/-- Any two noise systems give the same law to the bilateral path and the angle at time zero. -/
theorem noiseSystem_law_eq {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {p : Seed}
    (hp : p.good) {J : Measure Ω₁} {K : Measure Ω₂} [IsProbabilityMeasure J]
    [IsProbabilityMeasure K] {N₁ : ℝ → Ω₁ → ℝ} {N₂ : ℝ → Ω₂ → ℝ}
    {Ψ₁ : ℝ → Ω₁ → AddCircle fullTurn} {Ψ₂ : ℝ → Ω₂ → AddCircle fullTurn}
    (h₁ : NoiseSystem p J N₁ Ψ₁) (h₂ : NoiseSystem p K N₂ Ψ₂)
    (hc₁ : ∀ x, Continuous fun t => N₁ t x) (hc₂ : ∀ x, Continuous fun t => N₂ t x) :
    J.map (fun x => (toBilateralPath N₁ hc₁ x, Ψ₁ 0 x)) =
      K.map (fun x => (toBilateralPath N₂ hc₂ x, Ψ₂ 0 x)) := by
  let A₁ (x : Ω₁) (t : ℝ) := (N₁ t x, Ψ₁ 0 x)
  let A₂ (x : Ω₂) (t : ℝ) := (N₂ t x, Ψ₂ 0 x)
  have hA₁ : Measurable A₁ := Measurable.of_eval fun t => (h₁.1 t).prodMk (h₁.2.2.2.1 0)
  have hA₂ : Measurable A₂ := Measurable.of_eval fun t => (h₂.1 t).prodMk (h₂.2.2.2.1 0)
  have hfinite (I : Finset ℝ) : J.map (fun x => I.restrict (A₁ x)) =
      K.map (fun x => I.restrict (A₂ x)) := by
    obtain ⟨b, hb⟩ := I.finite_toSet.bddBelow
    let s := min b 0
    have hs : s ≤ 0 := min_le_right _ _
    have hst (t : I) : s ≤ (t : ℝ) := (min_le_left _ _).trans (hb t.2)
    let R (z : AddCircle fullTurn × (ℝ≥0 → ℝ)) (t : I) :=
      (z.2 ((t : ℝ) - s).toNNReal - z.2 (-s).toNNReal,
        z.1 + (((z.2 (-s).toNNReal - p.b * (-s)) / (cc p + uu p) : ℝ) : AddCircle fullTurn))
    have hR : Measurable R := by
      apply Measurable.of_eval
      intro t
      have h1 := (measurable_pi_apply ((t : ℝ) - s).toNNReal).comp
        (measurable_snd : Measurable (Prod.snd : AddCircle fullTurn × (ℝ≥0 → ℝ) → _))
      have h2 := (measurable_pi_apply (-s).toNNReal).comp
        (measurable_snd : Measurable (Prod.snd : AddCircle fullTurn × (ℝ≥0 → ℝ) → _))
      exact (h1.sub h2).prodMk (measurable_fst.add (AddCircle.measurable_mk'.comp
        ((h2.sub_const _).div_const _)))
    have hread {Ω : Type} [MeasurableSpace Ω] (M : Measure Ω) [IsProbabilityMeasure M]
        (N : ℝ → Ω → ℝ) (Ψ : ℝ → Ω → AddCircle fullTurn) (hM : NoiseSystem p M N Ψ) :
        ∃ H : Ω → ℝ≥0 → ℝ, Measurable H ∧ IsPreBrownianReal (fun t x => H x t) M ∧
          M.map (fun x => I.restrict (fun t : ℝ => (N t x, Ψ 0 x))) =
            (circleAngleLaw.prod (M.map H)).map R := by
      have hunif := noiseSystem_uniform hp hM s
      obtain ⟨hNm, -, h0, hΨm, hbm, hind, hinc⟩ := hM
      let H (x : Ω) (t : ℝ≥0) := N (s + t) x - N s x
      have hH : Measurable H := Measurable.of_eval fun t => (hNm _).sub (hNm _)
      refine ⟨H, hH, hbm s, ?_⟩
      have he : (fun x => I.restrict (fun t : ℝ => (N t x, Ψ 0 x))) =ᵐ[M]
          R ∘ (fun x => (Ψ s x, H x)) := by
        filter_upwards [hinc s 0] with x hx
        funext t
        apply Prod.ext
        · simp only [R, H, Function.comp_apply, Finset.restrict]
          rw [Real.coe_toNNReal _ (sub_nonneg.2 (hst t)), Real.coe_toNNReal _ (neg_nonneg.2 hs),
            show s + ((t : ℝ) - s) = (t : ℝ) by ring, show s + -s = 0 by ring, h0]
          ring
        · simp only [R, H, Function.comp_apply, Finset.restrict]
          rw [Real.coe_toNNReal _ (neg_nonneg.2 hs), show s + -s = 0 by ring]
          simpa only [zero_sub, h0] using hx
      rw [Measure.map_congr he, ← Measure.map_map hR ((hΨm s).prodMk hH)]
      rw [(hind s).map_prod_eq_prod_map_map (hΨm s).aemeasurable hH.aemeasurable, hunif]
    obtain ⟨H₁, hH₁, hb₁, he₁⟩ := hread J N₁ Ψ₁ h₁
    obtain ⟨H₂, hH₂, hb₂, he₂⟩ := hread K N₂ Ψ₂ h₂
    have hnoise : J.map H₁ = K.map H₂ := by
      have hf (I : Finset ℝ≥0) : J.map (fun x => I.restrict (H₁ x)) =
          K.map (fun x => I.restrict (H₂ x)) :=
        (hb₁.hasLaw I).map_eq.trans (hb₂.hasLaw I).map_eq.symm
      have p1 := ProbabilityTheory.isProjectiveLimit_map (P := J) (X := fun t x => H₁ x t)
        hH₁.aemeasurable
      have p2 := ProbabilityTheory.isProjectiveLimit_map (P := K) (X := fun t x => H₂ x t)
        hH₂.aemeasurable
      simp_rw [hf] at p1
      exact p1.unique p2
    change J.map (fun x => I.restrict (fun t : ℝ => (N₁ t x, Ψ₁ 0 x))) =
      K.map (fun x => I.restrict (fun t : ℝ => (N₂ t x, Ψ₂ 0 x)))
    rw [he₁, he₂, hnoise]
  have hLimJ := ProbabilityTheory.isProjectiveLimit_map (P := J) (X := fun t x => A₁ x t)
    hA₁.aemeasurable
  have hLimK := ProbabilityTheory.isProjectiveLimit_map (P := K) (X := fun t x => A₂ x t)
    hA₂.aemeasurable
  simp_rw [hfinite] at hLimJ
  have heq : J.map A₁ = K.map A₂ := hLimJ.unique hLimK
  let r (z : ℝ → ℝ × AddCircle fullTurn) := (fun t => (z t).1, (z 0).2)
  have hr : Measurable r := (Measurable.of_eval fun t => (measurable_pi_apply t).fst).prodMk
    (measurable_pi_apply 0).snd
  have hraw := congrArg (Measure.map r) heq
  rw [Measure.map_map hr hA₁, Measure.map_map hr hA₂] at hraw
  let T₁ (x : Ω₁) := (toBilateralPath N₁ hc₁ x, Ψ₁ 0 x)
  let T₂ (x : Ω₂) := (toBilateralPath N₂ hc₂ x, Ψ₂ 0 x)
  let S (z : BilateralPath × AddCircle fullTurn) := (z.1.1, z.2)
  have hT₁ : Measurable T₁ := (measurable_toBilateralPath h₁.1 hc₁).prodMk (h₁.2.2.2.1 0)
  have hT₂ : Measurable T₂ := (measurable_toBilateralPath h₂.1 hc₂).prodMk (h₂.2.2.2.1 0)
  have hS : Measurable S := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hSgen : MeasurableSpace.comap S (inferInstance : MeasurableSpace ((ℝ → ℝ) × AddCircle fullTurn))
      = (inferInstance : MeasurableSpace (BilateralPath × AddCircle fullTurn)) := by
    change MeasurableSpace.comap (Prod.map (Subtype.val : BilateralPath → (ℝ → ℝ))
      (id : AddCircle fullTurn → AddCircle fullTurn)) _ = _
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
    rfl
  change J.map T₁ = K.map T₂
  ext U hU
  have hU' : MeasurableSet[MeasurableSpace.comap S inferInstance] U := by rw [hSgen]; exact hU
  obtain ⟨V, hV, rfl⟩ := hU'
  rw [← Measure.map_apply hS hV, ← Measure.map_apply hS hV,
    Measure.map_map hS hT₁, Measure.map_map hS hT₂]
  change J.map (r ∘ A₁) V = K.map (r ∘ A₂) V
  rw [hraw]

/-- The angle data of one side: restarts at every time are radial with the current gap. -/
def SideData {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (U X : Ω → ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂P, Continuous (U x) ∧ Continuous (X x)) ∧
  ∀ s : ℝ, ∃ (Z : Type) (_ : MeasurableSpace Z) (F : Ω → Z) (R : Ω → Radial) (θ χ : Z → ℝ),
    Measurable θ ∧ Measurable χ ∧
    Given P F R (fun z => radial p.q (p.b / Real.sqrt p.q)
      (CircleWord.reciprocal (θ z) (θ z - χ z) p.ρ)) ∧
    ∀ᵐ x ∂P, χ (F x) ∈ Icc (0 : ℝ) (2 * π) ∧ χ (F x) = X x s ∧
      (θ (F x) : AddCircle fullTurn) = ((-U x s : ℝ) : AddCircle fullTurn) ∧
      ∀ t : ℝ≥0, (R x).W t - (R x).W 0 = -(U x (s + t) - U x s) ∧
        (R x).V 0 t - (R x).V 0 0 = -(U x (s + t) - U x s) - (X x (s + t) - X x s)

/-- A measurable continuous version of a process with almost surely continuous paths. -/
theorem measurable_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ → ℝ}
    (hc : ∀ᵐ x ∂P, Continuous (f x)) (hm : ∀ t, AEMeasurable (fun x => f x t) P) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ x ∂P, x ∈ G) ∧ (∀ x ∈ G, Continuous (f x)) ∧
      ∀ t, Measurable fun x => if x ∈ G then f x t else 0 := by
  have h : ∀ᵐ x ∂P, Continuous (f x) ∧ ∀ q : ℚ, f x q = (hm q).mk _ x :=
    hc.and (ae_all_iff.2 fun q : ℚ => (hm q).ae_eq_mk)
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hG : ∀ x ∈ Mᶜ, Continuous (f x) ∧ ∀ q : ℚ, f x q = (hm q).mk _ x := by
    intro x hx
    by_contra hcon
    exact hx (hM hcon)
  refine ⟨Mᶜ, hMm.compl, ?_, fun x hx => (hG x hx).1, fun t => ?_⟩
  · exact measure_eq_zero_iff_ae_notMem.1 hM0
  have hseq : ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 t) := by
    have hmem : t ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast t
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
    choose q hq using hu
    exact ⟨q, by simpa only [hq] using hlim⟩
  obtain ⟨q, hq⟩ := hseq
  refine measurable_of_tendsto_metrizable
    (f := fun n x => if x ∈ Mᶜ then (hm (q n)).mk _ x else 0)
    (fun n => Measurable.ite hMm.compl (hm (q n)).measurable_mk measurable_const) ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : x ∈ Mᶜ
  · simp only [if_pos hx]
    refine (((hG x hx).1.tendsto t).comp hq).congr fun n => ?_
    exact (hG x hx).2 (q n)
  · simp only [if_neg hx]
    exact tendsto_const_nhds

/-- The side data build a noise system which reads back the two angle processes. -/
theorem sideData_system {Ω : Type} [MeasurableSpace Ω] {p : Seed} (hp : p.good)
    {P : Measure Ω} [IsProbabilityMeasure P] {U X : Ω → ℝ → ℝ} (h : SideData p P U X) :
    ∃ (N : ℝ → Ω → ℝ) (Ψ : ℝ → Ω → AddCircle fullTurn) (hc : ∀ x, Continuous fun t => N t x),
      NoiseSystem p P N Ψ ∧ ∀ᵐ x ∂P,
        (angleRead p (toBilateralPath N hc x, Ψ 0 x)).1 =
          (fun t => fracTurn (U x 0) + U x t - U x 0) ∧
        entranceGap p.q p.ρ p.μ bilateralCoordinate (toBilateralPath N hc x) = X x := by
  have hq : 0 < p.q := hp.1
  have hρ : -2 < p.ρ := hp.2
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hρ2 : p.ρ + 2 ≠ 0 := by linarith
  set μd := p.b / Real.sqrt p.q with hμd
  have hμ : p.μ = -μd := by
    rw [hμd]
    unfold Seed.μ
    ring
  have hqμ : p.q * μd = Real.sqrt p.q * p.b := by
    rw [hμd]
    have h2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.le
    rw [mul_div_assoc', div_eq_iff hsq.ne']
    linear_combination (-p.b) * h2
  have hcont := h.1
  choose Z mZ F R θ χ hθ hχ hG hae using h.2
  -- the radial processes and their noise
  have hfacts (s : ℝ) := given_radial_gap (μ := μd) hq hρ (hθ s) (hχ s) (hG s)
    ((hae s).mono fun x hx => hx.1)
  have hXm (t : ℝ) : AEMeasurable (fun x => X x t) P :=
    ((hχ t).comp_aemeasurable (hG t).1).congr ((hae t).mono fun x hx => hx.2.1)
  have hRW (s : ℝ) (t : ℝ≥0) : AEMeasurable (fun x => (R s x).W t - (R s x).W 0) P :=
    ((RadTransfer.measurable_W t).sub (RadTransfer.measurable_W 0)).comp_aemeasurable (hG s).2.1
  have hDm (t : ℝ) : AEMeasurable (fun x => U x t - U x 0) P := by
    rcases le_total 0 t with ht | ht
    · refine (hRW 0 t.toNNReal).neg.congr ?_
      filter_upwards [hae 0] with x hx
      have h1 := (hx.2.2.2 t.toNNReal).1
      rw [Real.coe_toNNReal t ht, zero_add] at h1
      rw [Pi.neg_apply, h1, neg_neg]
    · refine (hRW t (-t).toNNReal).congr ?_
      filter_upwards [hae t] with x hx
      have h1 := (hx.2.2.2 (-t).toNNReal).1
      rw [Real.coe_toNNReal (-t) (neg_nonneg.2 ht), add_neg_cancel] at h1
      rw [h1]
      ring
  obtain ⟨G₁, hG₁m, hG₁, hG₁c, hG₁v⟩ := measurable_version (f := X) (hcont.mono fun x hx => hx.2) hXm
  obtain ⟨G₂, hG₂m, hG₂, hG₂c, hG₂v⟩ := measurable_version (f := fun x t => U x t - U x 0)
    (hcont.mono fun x hx => hx.1.sub continuous_const) hDm
  have hA : AEMeasurable (fun x => ((U x 0 : ℝ) : AddCircle fullTurn)) P := by
    refine ((AddCircle.measurable_mk'.comp (hθ 0)).comp_aemeasurable (hG 0).1).neg.congr ?_
    filter_upwards [hae 0] with x hx
    have h1 := hx.2.2.1
    change -((θ 0 (F 0 x) : ℝ) : AddCircle fullTurn) = _
    rw [h1, AddCircle.coe_neg, neg_neg]
  let A := hA.mk _
  let Gs := G₁ ∩ G₂
  have hGs : MeasurableSet Gs := hG₁m.inter hG₂m
  have hGsae : ∀ᵐ x ∂P, x ∈ Gs := by
    filter_upwards [hG₁, hG₂] with x h1 h2
    exact ⟨h1, h2⟩
  let Xg (x : Ω) (t : ℝ) := if x ∈ Gs then X x t else 0
  let Dg (x : Ω) (t : ℝ) := if x ∈ Gs then U x t - U x 0 else 0
  have hXgm (t : ℝ) : Measurable fun x => Xg x t := by
    have he : (fun x => Xg x t) = fun x => if x ∈ G₂ then (if x ∈ G₁ then X x t else 0) else 0 := by
      funext x
      by_cases h1 : x ∈ G₁ <;> by_cases h2 : x ∈ G₂ <;> simp [Xg, Gs, h1, h2]
    rw [he]
    exact Measurable.ite hG₂m (hG₁v t) measurable_const
  have hDgm (t : ℝ) : Measurable fun x => Dg x t := by
    have he : (fun x => Dg x t) =
        fun x => if x ∈ G₁ then (if x ∈ G₂ then U x t - U x 0 else 0) else 0 := by
      funext x
      by_cases h1 : x ∈ G₁ <;> by_cases h2 : x ∈ G₂ <;> simp [Dg, Gs, h1, h2]
    rw [he]
    exact Measurable.ite hG₁m (hG₂v t) measurable_const
  have hXgc (x : Ω) : Continuous (Xg x) := by
    by_cases hx : x ∈ Gs
    · have he : Xg x = X x := funext fun t => if_pos hx
      rw [he]
      exact hG₁c x hx.1
    · have he : Xg x = fun _ => 0 := funext fun t => if_neg hx
      rw [he]
      exact continuous_const
  have hDgc (x : Ω) : Continuous (Dg x) := by
    by_cases hx : x ∈ Gs
    · have he : Dg x = fun t => U x t - U x 0 := funext fun t => if_pos hx
      rw [he]
      exact hG₂c x hx.2
    · have he : Dg x = fun _ => 0 := funext fun t => if_neg hx
      rw [he]
      exact continuous_const
  have hDg0 (x : Ω) : Dg x 0 = 0 := by simp [Dg]
  let N (t : ℝ) (x : Ω) : ℝ :=
    (Dg x t + p.ρ / 2 * (Dg x t + (Xg x t - Xg x 0))) / Real.sqrt p.q + p.b * t
  let Ψ (s : ℝ) (x : Ω) : AddCircle fullTurn :=
    A x + ((Dg x s + p.ρ / (p.ρ + 2) * Xg x s : ℝ) : AddCircle fullTurn)
  have hNm (t : ℝ) : Measurable (N t) :=
    (((hDgm t).add (((hDgm t).add ((hXgm t).sub (hXgm 0))).const_mul _)).div_const _).add_const _
  have hNc (x : Ω) : Continuous fun t => N t x := by
    have h1 := hDgc x
    have h2 := hXgc x
    simp only [N]
    fun_prop
  have hN0 (x : Ω) : N 0 x = 0 := by simp [N, hDg0]
  have hΨm (s : ℝ) : Measurable (Ψ s) :=
    hA.measurable_mk.add (AddCircle.measurable_mk'.comp ((hDgm s).add ((hXgm s).const_mul _)))
  -- what holds on the good set
  have hbase : ∀ᵐ x ∂P, x ∈ Gs ∧ A x = ((U x 0 : ℝ) : AddCircle fullTurn) := by
    filter_upwards [hGsae, hA.ae_eq_mk] with x h1 h2
    exact ⟨h1, h2.symm⟩
  have hΨv (s : ℝ) : ∀ᵐ x ∂P, Ψ s x =
      ((U x s + p.ρ / (p.ρ + 2) * X x s : ℝ) : AddCircle fullTurn) := by
    filter_upwards [hbase] with x hx
    have h1 : Dg x s = U x s - U x 0 := if_pos hx.1
    have h2 : Xg x s = X x s := if_pos hx.1
    simp only [Ψ, hx.2, h1, h2]
    rw [← AddCircle.coe_add]
    congr 1
    ring
  have hfut (s : ℝ) : ∀ᵐ x ∂P, ∀ t : ℝ≥0, N (s + t) x - N s x = (noisePath p.q p.ρ μd (R s x)).1 t := by
    filter_upwards [hGsae, hae s, (hfacts s).2.2] with x hx hx2 hx3 t
    have hD (u : ℝ) : Dg x u = U x u - U x 0 := if_pos hx
    have hXv (u : ℝ) : Xg x u = X x u := if_pos hx
    have h1 := hx2.2.2.2 t
    rw [hx3.2.2.1 t]
    unfold radNoise
    rw [h1.1, h1.2]
    simp only [N, hD, hXv]
    rw [show p.q * μd * (t : ℝ) = Real.sqrt p.q * p.b * t by rw [hqμ]]
    field_simp
    ring
  refine ⟨N, Ψ, hNc, ⟨hNm, hNc, hN0, hΨm, fun s => ?_, fun s => ?_, fun s t => ?_⟩, ?_⟩
  · constructor
    intro I
    have hm : Measurable fun x => I.restrict (fun t : ℝ≥0 => N (s + t) x - N s x) :=
      Measurable.of_eval fun t => (hNm _).sub (hNm _)
    refine ⟨hm.aemeasurable, ?_⟩
    refine (Measure.map_congr ?_).trans ((hfacts s).2.1.hasLaw I).map_eq
    filter_upwards [hfut s] with x hx
    funext t
    exact hx t
  · have hind := (hfacts s).1
    have hg : Measurable fun z => ((-θ s z + p.ρ / (p.ρ + 2) * χ s z : ℝ) : AddCircle fullTurn) :=
      AddCircle.measurable_mk'.comp ((hθ s).neg.add ((hχ s).const_mul _))
    have hev : Measurable fun (f : CPath) (t : ℝ≥0) => f.1 t := measurable_subtype_coe
    refine (hind.comp hg hev).congr ?_ ?_
    · filter_upwards [hΨv s, hae s] with x h1 h2
      rw [h1]
      change ((-θ s (F s x) + p.ρ / (p.ρ + 2) * χ s (F s x) : ℝ) : AddCircle fullTurn) = _
      rw [h2.2.1, AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, h2.2.2.1,
        AddCircle.coe_neg, neg_neg]
    · filter_upwards [hfut s] with x hx
      funext t
      exact (hx t).symm
  · filter_upwards [hbase] with x hx
    have hD (u : ℝ) : Dg x u = U x u - U x 0 := if_pos hx.1
    have hXv (u : ℝ) : Xg x u = X x u := if_pos hx.1
    have he : (N t x - N s x - p.b * (t - s)) / (cc p + uu p) =
        (Dg x t + p.ρ / (p.ρ + 2) * Xg x t) - (Dg x s + p.ρ / (p.ρ + 2) * Xg x s) := by
      rw [div_eq_iff (dd_pos p hp).ne']
      simp only [N, cc, uu]
      field_simp
      ring
    simp only [Ψ, he]
    rw [add_assoc, ← AddCircle.coe_add, add_sub_cancel]
  · have hgapn : ∀ᵐ x ∂P, ∀ n : ℕ, GapEq p.q p.ρ p.μ
        (fun t : ℝ≥0 => -(N (-(n : ℝ) + t) x - N (-(n : ℝ)) x))
        (fun t : ℝ≥0 => Xg x (-(n : ℝ) + t)) := by
      refine ae_all_iff.2 fun n => ?_
      filter_upwards [hGsae, hae (-(n : ℝ)), (hfacts (-(n : ℝ))).2.2, hfut (-(n : ℝ))]
        with x hx h2 h3 h4
      have hXv (u : ℝ) : Xg x u = X x u := if_pos hx
      have hB : (fun t : ℝ≥0 => -(N (-(n : ℝ) + t) x - N (-(n : ℝ)) x)) =
          radNoise p.q p.ρ μd (R (-(n : ℝ)) x) := by
        funext t
        rw [h4 t, h3.2.2.1 t, neg_neg]
      have hXeq : (fun t : ℝ≥0 => Xg x (-(n : ℝ) + t)) =
          fun t => (R (-(n : ℝ)) x).W t - (R (-(n : ℝ)) x).V 0 t := by
        funext t
        have h5 := h2.2.2.2 t
        have h6 := h3.1
        have h7 := h3.2.1
        have h8 := h2.2.1
        rw [hXv]
        linarith [h5.1, h5.2]
      rw [hB, hXeq, hμ]
      exact h3.2.2.2.2.2
    have hB (n : ℕ) : IsBrownianReal (entranceIncrement N n) P := by
      constructor
      · constructor
        intro I
        have hm : Measurable fun x => I.restrict (fun t : ℝ≥0 => entranceIncrement N n t x) :=
          Measurable.of_eval fun t => (hNm _).sub (hNm _)
        refine ⟨hm.aemeasurable, ?_⟩
        refine (Measure.map_congr ?_).trans ((hfacts (-(n : ℝ))).2.1.hasLaw I).map_eq
        filter_upwards [hfut (-(n : ℝ))] with x hx
        funext t
        exact hx t
      · refine ae_of_all _ fun x => ?_
        have h1 := hNc x
        unfold entranceIncrement
        fun_prop
    filter_upwards [hbase, hgapn,
      ae_entranceGapApprox_family (q := p.q) (μ := p.μ) hρ hNm hNc hB,
      ae_entranceGap_uniform (q := p.q) (μ := p.μ) hρ hNm hNc hB] with x hx hgap hFam hConv
    have hD (u : ℝ) : Dg x u = U x u - U x 0 := if_pos hx.1
    have hXv (u : ℝ) : Xg x u = X x u := if_pos hx.1
    have hY : GapPullbackFamily p.q p.ρ p.μ (fun r => -N r x) (fun _ => Xg x) := by
      apply gapPullbackFamily_of_starts
      intro n
      convert hgap n using 1
      funext t
      ring
    have hgapX : entranceGap p.q p.ρ p.μ bilateralCoordinate (toBilateralPath N hNc x) = X x := by
      rw [entranceGap_toBilateralPath]
      have h1 : Xg x = entranceGap p.q p.ρ p.μ N x :=
        (gapPullback_unique hρ hFam hY
          (fun t => (hConv.2.2 t).tendsto_at (mem_Ici.2 le_rfl))
          (fun _ => tendsto_const_nhds)).symm
      rw [← h1]
      exact funext hXv
    refine ⟨?_, hgapX⟩
    set z := (toBilateralPath N hNc x, Ψ 0 x) with hz
    have hGc (t : ℝ) : p.ρ / (p.ρ + 2) * gapRead p z.1 t = p.ρ / (p.ρ + 2) * X x t := by
      by_cases hr : p.ρ = 0
      · simp [hr]
      · change p.ρ / (p.ρ + 2) * gapRead p (toBilateralPath N hNc x) t = _
        unfold gapRead
        rw [if_neg hr, hgapX]
    have hraw (t : ℝ) : rawLift p z t = phaseAngle z.2 + (N t x - p.b * t) / (cc p + uu p) -
        p.ρ / (p.ρ + 2) * X x t := by
      unfold rawLift
      rw [hGc]
      rfl
    have hfrac (t : ℝ) : (N t x - p.b * t) / (cc p + uu p) =
        U x t - U x 0 + p.ρ / (p.ρ + 2) * (X x t - X x 0) := by
      rw [div_eq_iff (dd_pos p hp).ne']
      simp only [N, cc, uu, hD, hXv]
      field_simp
      ring
    have hsub (t : ℝ) : rawLift p z t - rawLift p z 0 = U x t - U x 0 := by
      rw [hraw, hraw, hfrac, hfrac]
      ring
    have hcircle : (rawLift p z 0 : AddCircle fullTurn) = ((U x 0 : ℝ) : AddCircle fullTurn) := by
      have h1 : (phaseAngle z.2 : AddCircle fullTurn) =
          A x + ((p.ρ / (p.ρ + 2) * X x 0 : ℝ) : AddCircle fullTurn) := by
        rw [phaseAngle_coe]
        simp only [hz, Ψ, hDg0, hXv, zero_add]
      rw [hraw, hfrac, sub_self, sub_self, mul_zero, add_zero, add_zero, AddCircle.coe_sub, h1,
        hx.2, add_sub_cancel_right]
    have hf : fracTurn (rawLift p z 0) = fracTurn (U x 0) := by
      have hcis := congrArg circlePhase hcircle
      simp only [circlePhase_coe] at hcis
      unfold fracTurn
      rw [hcis]
    funext t
    change fracTurn (rawLift p z 0) + rawLift p z t - rawLift p z 0 = _
    rw [hf, add_sub_assoc, hsub]
    ring

/-- Two sides with radial restarts have the same joint law of the angle processes. -/
theorem sideData_law_eq {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {p : Seed}
    (hp : p.good) {J : Measure Ω₁} {K : Measure Ω₂} [IsProbabilityMeasure J]
    [IsProbabilityMeasure K] {U₁ X₁ : Ω₁ → ℝ → ℝ} {U₂ X₂ : Ω₂ → ℝ → ℝ}
    (h₁ : SideData p J U₁ X₁) (h₂ : SideData p K U₂ X₂) :
    AEMeasurable (fun x => (fun t => fracTurn (U₁ x 0) + U₁ x t - U₁ x 0, X₁ x)) J ∧
    J.map (fun x => (fun t => fracTurn (U₁ x 0) + U₁ x t - U₁ x 0, X₁ x)) =
      K.map (fun x => (fun t => fracTurn (U₂ x 0) + U₂ x t - U₂ x 0, X₂ x)) := by
  obtain ⟨N₁, Ψ₁, hc₁, hS₁, hr₁⟩ := sideData_system hp h₁
  obtain ⟨N₂, Ψ₂, hc₂, hS₂, hr₂⟩ := sideData_system hp h₂
  let rd (z : BilateralPath × AddCircle fullTurn) :=
    ((angleRead p z).1, entranceGap p.q p.ρ p.μ bilateralCoordinate z.1)
  have hrd : Measurable rd := (measurable_angleRead p hp).fst.prodMk
    ((measurable_entranceGap hp.2 measurable_bilateralCoordinate (fun b => b.2)).comp
      measurable_fst)
  have hT₁ : Measurable fun x => (toBilateralPath N₁ hc₁ x, Ψ₁ 0 x) :=
    (measurable_toBilateralPath hS₁.1 hc₁).prodMk (hS₁.2.2.2.1 0)
  have hT₂ : Measurable fun x => (toBilateralPath N₂ hc₂ x, Ψ₂ 0 x) :=
    (measurable_toBilateralPath hS₂.1 hc₂).prodMk (hS₂.2.2.2.1 0)
  have he₁ : (fun x => (fun t => fracTurn (U₁ x 0) + U₁ x t - U₁ x 0, X₁ x)) =ᵐ[J]
      rd ∘ fun x => (toBilateralPath N₁ hc₁ x, Ψ₁ 0 x) := by
    filter_upwards [hr₁] with x hx
    exact Prod.ext hx.1.symm hx.2.symm
  have he₂ : (fun x => (fun t => fracTurn (U₂ x 0) + U₂ x t - U₂ x 0, X₂ x)) =ᵐ[K]
      rd ∘ fun x => (toBilateralPath N₂ hc₂ x, Ψ₂ 0 x) := by
    filter_upwards [hr₂] with x hx
    exact Prod.ext hx.1.symm hx.2.symm
  refine ⟨(hrd.comp hT₁).aemeasurable.congr he₁.symm, ?_⟩
  rw [Measure.map_congr he₁, Measure.map_congr he₂, ← Measure.map_map hrd hT₁,
    ← Measure.map_map hrd hT₂, noiseSystem_law_eq hp hS₁ hS₂ hc₁ hc₂]

end IGBlueprint.Lib.N34_2
