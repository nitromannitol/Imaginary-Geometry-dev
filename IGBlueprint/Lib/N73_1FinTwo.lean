import IGBlueprint.Lib.N73_1FinSw
import IGBlueprint.S73ChangesData
import IGBlueprint.Lib.N21_1Life

/-! The two-switch laws: parameters change at time `-n` and change back at time
`n`. These are the laws of the statement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 QuantumZipper.RS

/-! ### More on conditional laws -/

section
variable {Ω Ω' X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]

theorem given_map_right {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {k : X → Measure Y} (h : Given P F G k)
    {φ : Y → Z} (hφ : Measurable φ) : Given P F (φ ∘ G) (fun x => (k x).map φ) := by
  refine ⟨h.1, hφ.comp_aemeasurable h.2.1, (Measure.measurable_map φ hφ).comp_aemeasurable h.2.2.1, ?_, ?_⟩
  · exact h.2.2.2.1.mono fun x hx => prob_map hφ.aemeasurable
  · intro A B hA hB
    refine (h.2.2.2.2 A (φ ⁻¹' B) hA (hφ hB)).trans ?_
    simp only [Measure.map_apply hφ hB]

theorem given_pull {P : Measure Ω} {f : Ω → Ω'} (hf : AEMeasurable f P) {F : Ω' → X} {G : Ω' → Y}
    {k : X → Measure Y} (h : Given (P.map f) F G k) : Given P (F ∘ f) (G ∘ f) k := by
  let Fm := h.1.mk F
  let Gm := h.2.1.mk G
  have hFm : Measurable Fm := h.1.measurable_mk
  have hGm : Measurable Gm := h.2.1.measurable_mk
  have h' : Given (P.map f) Fm Gm k := RMk.given_congr h h.1.ae_eq_mk h.2.1.ae_eq_mk
  have heF : F ∘ f =ᵐ[P] Fm ∘ f := ae_of_ae_map hf h.1.ae_eq_mk
  have heG : G ∘ f =ᵐ[P] Gm ∘ f := ae_of_ae_map hf h.2.1.ae_eq_mk
  have hm : (P.map f).map Fm = P.map (Fm ∘ f) := AEMeasurable.map_map_of_aemeasurable hFm.aemeasurable hf
  refine RMk.given_congr (F := Fm ∘ f) (G := Gm ∘ f) ?_ heF.symm heG.symm
  refine ⟨hFm.comp_aemeasurable hf, hGm.comp_aemeasurable hf, hm ▸ h'.2.2.1, hm ▸ h'.2.2.2.1, ?_⟩
  intro A B hA hB
  have h1 := h'.2.2.2.2 A B hA hB
  change (P.map f) (Fm ⁻¹' A ∩ Gm ⁻¹' B) = _ at h1
  rw [Measure.map_apply_of_aemeasurable hf ((hFm hA).inter (hGm hB))] at h1
  refine Eq.trans h1 ?_
  have hkm : AEMeasurable (fun x => k x B) ((P.map f).map Fm) :=
    (Measure.measurable_coe hB).comp_aemeasurable h'.2.2.1
  have e1 : ∫⁻ ω in Fm ⁻¹' A, k (Fm ω) B ∂P.map f = ∫⁻ ω, (Fm ⁻¹' A).indicator (fun ω => k (Fm ω) B) ω ∂P.map f :=
    (lintegral_indicator (hFm hA) _).symm
  have e2 : ∫⁻ ω in (Fm ∘ f) ⁻¹' A, k ((Fm ∘ f) ω) B ∂P =
      ∫⁻ ω, ((Fm ∘ f) ⁻¹' A).indicator (fun ω => k ((Fm ∘ f) ω) B) ω ∂P :=
    (lintegral_indicator₀ ((hFm.comp_aemeasurable hf).nullMeasurableSet_preimage hA) _).symm
  rw [e1, e2, lintegral_map' (AEMeasurable.indicator (f := fun ω => k (Fm ω) B) (hkm.comp_measurable hFm) (hFm hA)) hf]
  rfl

end

theorem measurable_radialPast (t : ℝ≥0) : Measurable fun r : Radial => r.past t := by
  refine (Measurable.of_eval fun s => RadTransfer.measurable_W _).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun s => RadTransfer.measurable_V i _).prodMk ?_)
  exact Measurable.ite (measurableSet_le N21_1.measurable_life measurable_const)
    N21_1.measurable_life measurable_const

/-- The future given the whole past, from the frozen restart property. -/
theorem given_past_of_restart {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure PlaneRay}
    [IsProbabilityMeasure P] (hg : ∀ᵐ a ∂P, a.generated) {u : ℝ}
    (h : PlaneRestart q ρ μ P (fun _ => u)) :
    Given P (fun a => a.past u) (fun a => a.inward u) (fun p => fut q ρ μ (stP u p)) := by
  refine given_push h (g := fun z : PlaneRecord => z.2.1)
    (measurable_fst.comp measurable_snd) (EventuallyEq.refl _ _) ((measurable_fut hq hρ).comp (measurable_stP u))
    (fun _ => fut_prob hq hρ _) ?_
  filter_upwards [hg] with a ha
  change fut q ρ μ (stP u (a.past u)) = radial q (-μ) (a.initial ρ u)
  rw [stP_past a le_rfl, fut_radial hq hρ (mem_Icc_of_generated ha u), initial_eq]

theorem inward_past_join (e a : PlaneRay) {s u : ℝ} (hu : u ≤ s) :
    ((join e s a).inward u).past (s - u).toNNReal = (e.inward u).past (s - u).toNNReal := by
  have hs : ((s - u).toNNReal : ℝ) = s - u := Real.coe_toNNReal _ (sub_nonneg.2 hu)
  have hU (t : ℝ≥0) : (join e s a).U (u + ((min (s - u).toNNReal t : ℝ≥0) : ℝ)) = e.U (u + ((min (s - u).toNNReal t : ℝ≥0) : ℝ)) := by
    refine joinU_of_le _ _ ?_
    have : ((min (s - u).toNNReal t : ℝ≥0) : ℝ) ≤ s - u :=
      (NNReal.coe_le_coe.2 (min_le_left _ _)).trans hs.le
    linarith
  have hX (t : ℝ≥0) : (join e s a).X (u + ((min (s - u).toNNReal t : ℝ≥0) : ℝ)) = e.X (u + ((min (s - u).toNNReal t : ℝ≥0) : ℝ)) := by
    refine joinX_of_le _ _ ?_
    have : ((min (s - u).toNNReal t : ℝ≥0) : ℝ) ≤ s - u :=
      (NNReal.coe_le_coe.2 (min_le_left _ _)).trans hs.le
    linarith
  have hU0 : (join e s a).U u = e.U u := joinU_of_le _ _ hu
  have hw : (join e s a).w u = e.w u := by unfold PlaneRay.w; rw [hU0]
  unfold Radial.past PlaneRay.inward
  simp only [hU, hX, hw, hU0]

/-! ### The laws -/

variable {q ρ₀ μ₀ ρ₁ μ₁ : ℝ} {K₀ K₁ : Kernel (ℂ × ℝ) PlaneRay}

/-- Both parameter choices, with their disintegrations. -/
structure Data (q ρ₀ μ₀ ρ₁ μ₁ : ℝ) (K₀ K₁ : Kernel (ℂ × ℝ) PlaneRay) : Prop where
  hq : 0 < q
  h₀ : -2 < ρ₀
  h₁ : -2 < ρ₁
  m₀ : IsMarkovKernel K₀
  m₁ : IsMarkovKernel K₁
  d₀ : Disint (wpLaw q ρ₀ μ₀) (st 0) K₀
  d₁ : Disint (wpLaw q ρ₁ μ₁) (st 0) K₁
  s₀ : StdKer K₀
  s₁ : StdKer K₁
  i₀ : StdIm (wpLaw q ρ₀ μ₀)
  i₁ : StdIm (wpLaw q ρ₁ μ₁)

theorem exists_data {q ρ₀ ρ₁ : ℝ} (μ₀ μ₁ : ℝ) (hq : 0 < q) (h₀ : -2 < ρ₀) (h₁ : -2 < ρ₁) :
    ∃ K₀ K₁, Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁ := by
  obtain ⟨K₀, a₀, b₀, c₀, e₀⟩ := exists_disint μ₀ hq h₀
  obtain ⟨K₁, a₁, b₁, c₁, e₁⟩ := exists_disint μ₁ hq h₁
  exact ⟨K₀, K₁, hq, h₀, h₁, a₀, a₁, b₀, b₁, c₀, c₁, e₀, e₁⟩

theorem Data.symm (D : Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁) : Data q ρ₁ μ₁ ρ₀ μ₀ K₁ K₀ :=
  ⟨D.hq, D.h₁, D.h₀, D.m₁, D.m₀, D.d₁, D.d₀, D.s₁, D.s₀, D.i₁, D.i₀⟩

/-- One switch at time `s` starting from the stationary ray: law of the pair of
the old ray and the continuing ray. -/
def one (P : Measure PlaneRay) (K : Kernel (ℂ × ℝ) PlaneRay) (s : ℝ) : Measure (PlaneRay × PlaneRay) :=
  mix P K (measurable_st s)

/-- Two switches: the law of the old ray, the middle one, and the last one. -/
def two (P : Measure PlaneRay) (K₁ K₀ : Kernel (ℂ × ℝ) PlaneRay) (n : ℕ) :
    Measure ((PlaneRay × PlaneRay) × PlaneRay) :=
  mix (one P K₁ (-(n : ℝ))) K₀ (ζ := fun x => st (2 * n) x.2) ((measurable_st _).comp measurable_snd)

/-- The ray after two switches. -/
def ray2 (n : ℕ) (x : (PlaneRay × PlaneRay) × PlaneRay) : PlaneRay :=
  join (join x.1.1 (-(n : ℝ)) x.1.2) n x.2

/-- The switched law of the statement. -/
def sw (q ρ₀ μ₀ : ℝ) (K₁ K₀ : Kernel (ℂ × ℝ) PlaneRay) (n : ℕ) : Measure PlaneRay :=
  (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map (ray2 n)

namespace Data
variable (D : Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁)
include D

theorem p₀ : IsProbabilityMeasure (wpLaw q ρ₀ μ₀) := wp_prob D.hq D.h₀
theorem p₁ : IsProbabilityMeasure (wpLaw q ρ₁ μ₁) := wp_prob D.hq D.h₁

theorem swit_one (s : ℝ) : letI := D.p₀; letI := D.m₁
    Swit (wpLaw q ρ₀ μ₀) id (st s) s q ρ₁ μ₁ K₁ := by
  letI := D.p₀; letI := D.m₁
  exact ⟨D.hq, D.h₁, D.d₁, aemeasurable_id, wp_gen D.hq D.h₀, measurable_st s, ae_of_all _ fun _ => rfl,
    wp_state_ac D.hq D.h₀ D.h₁ s 0⟩

theorem one_prob (s : ℝ) : IsProbabilityMeasure (one (wpLaw q ρ₀ μ₀) K₁ s) := by
  letI := D.p₀; letI := D.m₁
  unfold one; infer_instance

theorem swit_two (n : ℕ) : letI := D.one_prob (-(n : ℝ)); letI := D.m₀
    Swit (one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))) (cj id (-(n : ℝ))) (fun x => st (2 * n) x.2) n q ρ₀ μ₀ K₀ := by
  letI := D.p₀; letI := D.p₁; letI := D.m₁; letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  have H := D.swit_one (-(n : ℝ))
  have hm : Measurable fun x : PlaneRay × PlaneRay => st (2 * n) x.2 := (measurable_st _).comp measurable_snd
  refine ⟨D.hq, D.h₀, D.d₀, H.aemeasurable_join, H.ae_join, hm, ?_, ?_⟩
  · filter_upwards [H.ae_good] with x ⟨_, _, h3⟩
    have := st_join h3 (show (0 : ℝ) ≤ 2 * n by positivity)
    rw [show -(n : ℝ) + 2 * n = n by ring] at this
    exact this.symm
  · have h1 : (one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map (fun x => st (2 * n) x.2) =
        ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd).map (st (2 * n)) :=
      (Measure.map_map (measurable_st _) measurable_snd).symm
    rw [h1]
    refine Measure.AbsolutelyContinuous.trans ?_ (wp_state_ac (μ := μ₁) D.hq D.h₁ D.h₀ (2 * n) 0)
    exact (H.hK.ac_snd (measurable_st 0) H.hac).map (measurable_st _)

theorem one_std (s : ℝ) : StdIm (one (wpLaw q ρ₀ μ₀) K₁ s) := D.i₀.mix D.s₁ _

theorem two_std (n : ℕ) : StdIm (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) := (D.one_std _).mix D.s₀ _

theorem two_prob (n : ℕ) : IsProbabilityMeasure (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) := by
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  unfold two; infer_instance

theorem aemeasurable_ray2 (n : ℕ) : AEMeasurable (ray2 n) (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) := by
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  exact (D.swit_two n).aemeasurable_join

theorem two_fst (n : ℕ) : (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map Prod.fst = one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ)) := by
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  exact mix_fst

theorem one_fst (s : ℝ) : (one (wpLaw q ρ₀ μ₀) K₁ s).map Prod.fst = wpLaw q ρ₀ μ₀ := by
  letI := D.p₀; letI := D.m₁
  exact mix_fst

/-- The law with two switches has all the required properties. -/
theorem switched (n : ℕ) : switchedPlaneLaw q ρ₀ μ₀ ρ₁ μ₁ n (sw q ρ₀ μ₀ K₁ K₀ n) := by
  letI := D.p₀; letI := D.m₁; letI := D.one_prob (-(n : ℝ)); letI := D.m₀; letI := D.two_prob n
  have H1 := D.swit_one (-(n : ℝ))
  have H2 := D.swit_two n
  let T := two (wpLaw q ρ₀ μ₀) K₁ K₀ n
  have hRm := D.aemeasurable_ray2 n
  let R := hRm.mk
  have hR : Measurable R := hRm.measurable_mk
  have hRe : ray2 n =ᵐ[T] R := hRm.ae_eq_mk
  have hsw : sw q ρ₀ μ₀ K₁ K₀ n = T.map R := Measure.map_congr hRe
  have hpast : ∀ᵐ x ∂T, ∀ u ≤ (n : ℝ), (ray2 n x).past u = (join x.1.1 (-(n : ℝ)) x.1.2).past u := H2.ae_past
  have hgen : ∀ᵐ x ∂T, (ray2 n x).generated ∧ Continuous (ray2 n x).X := H2.ae_join
  have hgenP : ∀ᵐ e ∂sw q ρ₀ μ₀ K₁ K₀ n, e ∈ planeCont := by
    rw [hsw]
    refine (ae_map_iff hR.aemeasurable measurableSet_planeCont).2 ?_
    filter_upwards [hgen, hRe] with x h1 h2
    rw [← h2]
    exact ⟨continuous_of_generated h1.1, h1.2⟩
  have hgenG : ∀ᵐ e ∂sw q ρ₀ μ₀ K₁ K₀ n, e.generated :=
    ae_map_ray (D.two_std n) hRm (hgen.mono fun x h => ⟨continuous_of_generated h.1, h.2⟩)
      (hgen.mono fun _ h => h.1)
  refine ⟨prob_map hRm, hgenG, ?_, ?_, ?_⟩
  · refine ⟨(measurable_past _).aemeasurable, ?_⟩
    have hnn : -(n : ℝ) ≤ n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    unfold sw
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_past _).aemeasurable hRm]
    have h1 : ∀ᵐ x ∂T, (ray2 n x).past (-(n : ℝ)) = x.1.1.past (-(n : ℝ)) := by
      have h2 : ∀ᵐ x ∂T, ∀ u ≤ -(n : ℝ), (join x.1.1 (-(n : ℝ)) x.1.2).past u = x.1.1.past u :=
        ae_fst (K := K₀) (hζ := H2.hζ) H1.ae_past
      filter_upwards [hpast, h2] with x h3 h4
      exact (h3 _ hnn).trans (h4 _ le_rfl)
    refine (Measure.map_congr h1).trans ?_
    have h3 : (fun x : (PlaneRay × PlaneRay) × PlaneRay => x.1.1.past (-(n : ℝ))) =
        (fun a : PlaneRay => a.past (-(n : ℝ))) ∘ Prod.fst ∘ Prod.fst := rfl
    rw [h3, ← Measure.map_map (measurable_past _) (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, D.two_fst, D.one_fst]
  · intro u hu
    have hJ : IsProbabilityMeasure ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map (cj id (-(n : ℝ)))) :=
      prob_map H1.aemeasurable_join
    let τ := ((n : ℝ) - u).toNNReal
    let k (b : PastP) := (fut q ρ₁ μ₁ (stP u b)).map fun r => r.past τ
    have hk : Measurable k := (Measure.measurable_map _ (measurable_radialPast τ)).comp
      ((measurable_fut D.hq D.h₁).comp (measurable_stP u))
    have h1g : ∀ᵐ e ∂(one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map (cj id (-(n : ℝ))), e.generated :=
      ae_map_ray (D.one_std _) H1.aemeasurable_join
        (H1.ae_join.mono fun x h => ⟨continuous_of_generated h.1, h.2⟩) (H1.ae_join.mono fun _ h => h.1)
    have g1 := given_map_right (given_past_of_restart D.hq D.h₁ h1g (H1.restart hu.1)) (measurable_radialPast τ)
    have g2 := given_pull H1.aemeasurable_join g1
    have g3 : Given T (fun x => (join x.1.1 (-(n : ℝ)) x.1.2).past u)
        (fun x => ((join x.1.1 (-(n : ℝ)) x.1.2).inward u).past τ) k := by
      have g3' : Given (T.map Prod.fst) ((fun e : PlaneRay => e.past u) ∘ cj id (-(n : ℝ)))
          ((fun e : PlaneRay => (e.inward u).past τ) ∘ cj id (-(n : ℝ))) k := by
        rw [show T.map Prod.fst = _ from D.two_fst n]
        exact g2
      exact given_pull measurable_fst.aemeasurable g3'
    have g4 : Given T ((fun e : PlaneRay => e.past u) ∘ R) ((fun e : PlaneRay => (e.inward u).past τ) ∘ R) k := by
      refine RMk.given_congr g3 ?_ ?_
      · filter_upwards [hpast, hRe] with x h3 h4
        change _ = (R x).past u
        rw [← h4]
        exact (h3 u hu.2.le).symm
      · filter_upwards [hRe] with x h4
        change _ = ((R x).inward u).past τ
        rw [← h4]
        exact (inward_past_join _ _ hu.2.le).symm
    have hI : AEMeasurable (fun e : PlaneRay => e.inward u) (T.map R) :=
      aemeasurable_plane_inward (hsw ▸ hgenP) (s := fun _ => u) aemeasurable_const
    have g5 := given_map_of_comp hR (measurable_past u).aemeasurable
      ((measurable_radialPast τ).comp_aemeasurable hI) hk g4
    rw [hsw]
    refine given_kernel_congr g5 ?_
    have hS : MeasurableSet {b : PastP | (stP u b).2 ∈ Icc 0 (2 * π)} :=
      (measurable_snd.comp (measurable_stP u)) measurableSet_Icc
    have hL : ∀ᵐ b ∂(T.map R).map (fun e => e.past u), (stP u b).2 ∈ Icc 0 (2 * π) := by
      refine (ae_map_iff (measurable_past u).aemeasurable hS).2 ?_
      rw [← hsw]
      filter_upwards [hgenG] with e he
      rw [stP_past e le_rfl]
      exact mem_Icc_of_generated he u
    filter_upwards [hL] with b hb
    change (fut q ρ₁ μ₁ (stP u b)).map _ = _
    rw [fut_radial D.hq D.h₁ hb]
    rfl
  · intro u hu
    exact H2.restart hu

end Data

end IGBlueprint.Lib.N73_1Fin
