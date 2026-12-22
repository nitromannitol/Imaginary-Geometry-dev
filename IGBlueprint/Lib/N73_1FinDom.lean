import IGBlueprint.Lib.N73_1FinReg
import IGBlueprint.Lib.N73_1FinAs

/-! Uniform domination for the two-switch laws. Seen from the middle, the middle
ray is dominated by its stationary law. Seen from either switch, the rays near
that switch are dominated by a fixed law with one switch. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 RadSew

theorem st_viewedAt (s : ℝ) (e : PlaneRay) : st 0 (e.viewedAt s) = st s e := by
  unfold st
  rw [viewedAt_cis]
  simp [PlaneRay.viewedAt]

theorem mix_map_left {Ω Ω' Z A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Z]
    [MeasurableSpace A] (ν : Measure Ω) [IsProbabilityMeasure ν] (K : Kernel Z A) [IsMarkovKernel K]
    {f : Ω → Ω'} (hf : Measurable f) {g : Ω' → Z} (hg : Measurable g) {ζ : Ω → Z} (hζ : Measurable ζ)
    (h : ∀ ω, ζ ω = g (f ω)) : (mix ν K hζ).map (Prod.map f id) = mix (ν.map f) K hg := by
  haveI : IsProbabilityMeasure (ν.map f) := prob_map hf.aemeasurable
  have hm : Measurable (Prod.map f (id : A → A)) := hf.prodMap measurable_id
  ext S hS
  rw [Measure.map_apply hm hS, mix_apply (hm hS), mix_apply hS, lintegral_map ?_ hf]
  · refine lintegral_congr fun ω => ?_
    rw [h ω]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left (κ := K.comap g hg) hS

/-- The law with one switch at time zero. -/
def jl (P : Measure PlaneRay) (K : Kernel (ℂ × ℝ) PlaneRay) : Measure PlaneRay := (one P K 0).map (cj id 0)

variable {q ρ₀ μ₀ ρ₁ μ₁ : ℝ} {K₀ K₁ : Kernel (ℂ × ℝ) PlaneRay}

namespace Data
variable (D : Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁)
include D

theorem jl_prob : IsProbabilityMeasure (jl (wpLaw q ρ₀ μ₀) K₁) := by
  letI := D.p₀; letI := D.m₁; letI := D.one_prob 0
  exact prob_map (D.swit_one 0).aemeasurable_join

theorem view_map (s : ℝ) : (one (wpLaw q ρ₀ μ₀) K₁ s).map (Prod.map (fun e => e.viewedAt s) id) =
    one (wpLaw q ρ₀ μ₀) K₁ 0 := by
  letI := D.p₀; letI := D.m₁
  have h := mix_map_left (wpLaw q ρ₀ μ₀) K₁ (N24_5.measurable_viewedAt s) (measurable_st 0) (measurable_st s)
    fun e => (st_viewedAt s e).symm
  have hs : (wpLaw q ρ₀ μ₀).map (fun e => e.viewedAt s) = wpLaw q ρ₀ μ₀ := ((wp_law μ₀ D.hq D.h₀).2.2 s).1
  unfold one
  rw [h]
  simp only [hs]

theorem one_view_ae (s : ℝ) : ∀ᵐ x ∂one (wpLaw q ρ₀ μ₀) K₁ s,
    (join x.1 s x.2).viewedAt s = cj id 0 (Prod.map (fun e : PlaneRay => e.viewedAt s) id x) := by
  letI := D.p₀; letI := D.m₁
  filter_upwards [(D.swit_one s).ae_good] with x ⟨h1, h2, h3⟩
  exact join_viewedAt h1.1 h2.1 h3

theorem one_view_aemeasurable (s : ℝ) : AEMeasurable (fun x : PlaneRay × PlaneRay => (join x.1 s x.2).viewedAt s)
    (one (wpLaw q ρ₀ μ₀) K₁ s) := by
  letI := D.p₀; letI := D.m₁
  exact (N24_5.measurable_viewedAt s).comp_aemeasurable (D.swit_one s).aemeasurable_join

/-- Seen from the switch, the law does not depend on the switching time. -/
theorem one_view (s : ℝ) : (one (wpLaw q ρ₀ μ₀) K₁ s).map (fun x => (join x.1 s x.2).viewedAt s) =
    jl (wpLaw q ρ₀ μ₀) K₁ := by
  letI := D.p₀; letI := D.m₁
  have hV : Measurable (Prod.map (fun e : PlaneRay => e.viewedAt s) (id : PlaneRay → PlaneRay)) :=
    (N24_5.measurable_viewedAt s).prodMap measurable_id
  have hJ : AEMeasurable (cj id 0) ((one (wpLaw q ρ₀ μ₀) K₁ s).map (Prod.map (fun e => e.viewedAt s) id)) := by
    rw [D.view_map]; exact (D.swit_one 0).aemeasurable_join
  rw [Measure.map_congr (D.one_view_ae s)]
  have h := AEMeasurable.map_map_of_aemeasurable hJ hV.aemeasurable
  rw [D.view_map] at h
  exact h.symm

theorem snd_dom {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ s : ℝ,
    Dom c ε ((one (wpLaw q ρ₀ μ₀) K₁ s).map Prod.snd) (wpLaw q ρ₁ μ₁) := by
  letI := D.p₀; letI := D.p₁; letI := D.m₁
  haveI : IsProbabilityMeasure ((wpLaw q ρ₀ μ₀).map (st 0)) := prob_map (measurable_st 0).aemeasurable
  haveI : IsProbabilityMeasure ((wpLaw q ρ₁ μ₁).map (st 0)) := prob_map (measurable_st 0).aemeasurable
  obtain ⟨c, hc, h⟩ := exists_dom (wp_state_ac (μ := μ₀) (μ' := μ₁) D.hq D.h₀ D.h₁ 0 0) hε
  refine ⟨c, hc, fun s => (D.swit_one s).hK.dom_snd (measurable_st 0) ?_⟩
  rw [wp_state D.hq D.h₀, ← wp_state D.hq D.h₀ 0]
  exact h

/-- The pair of the middle and the last ray. -/
theorem pair_law (n : ℕ) : letI := D.one_prob (-(n : ℝ)); letI := D.m₀
    (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map (Prod.map Prod.snd id) =
      mix ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) K₀ (measurable_st (2 * n)) := by
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  exact mix_map_left _ K₀ measurable_snd (measurable_st (2 * n)) _ fun _ => rfl

theorem pair_dom {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ n : ℕ,
    Dom c ε ((two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map (Prod.map Prod.snd id)) (one (wpLaw q ρ₁ μ₁) K₀ (2 * n)) := by
  obtain ⟨c, hc, h⟩ := D.snd_dom hε
  refine ⟨c, hc, fun n => ?_⟩
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀; letI := D.p₁
  haveI : IsProbabilityMeasure ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) :=
    prob_map measurable_snd.aemeasurable
  rw [D.pair_law n]
  exact (h _).compProd _

/-- The middle ray, seen from the middle. -/
theorem udom_mid : UDom (fun n => two (wpLaw q ρ₀ μ₀) K₁ K₀ n)
    (fun n x => x.1.2.viewedAt n) (wpLaw q ρ₁ μ₁) := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := D.snd_dom hε
  refine ⟨c, hc, fun n g hg hg1 => ?_⟩
  have hV := N24_5.measurable_viewedAt (n : ℝ)
  have hs : (wpLaw q ρ₁ μ₁).map (fun e => e.viewedAt n) = wpLaw q ρ₁ μ₁ := ((wp_law μ₁ D.hq D.h₁).2.2 n).1
  have h1 := (h (-(n : ℝ))).lintegral (f := fun a => g (a.viewedAt n)) fun a => hg1 _
  have h2 : ∫⁻ a, g (a.viewedAt n) ∂wpLaw q ρ₁ μ₁ = ∫⁻ a, g a ∂wpLaw q ρ₁ μ₁ := by
    conv_rhs => rw [← hs]
    exact (lintegral_map hg hV).symm
  have h3 : ∫⁻ a, g (a.viewedAt n) ∂(one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd =
      ∫⁻ x, g (x.1.2.viewedAt n) ∂two (wpLaw q ρ₀ μ₀) K₁ K₀ n := by
    have e1 := lintegral_map (μ := one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))) (f := fun a : PlaneRay => g (a.viewedAt n))
      (hg.comp hV) (g := Prod.snd) measurable_snd
    rw [e1, ← D.two_fst n]
    exact lintegral_map (f := fun y : PlaneRay × PlaneRay => g (y.2.viewedAt n))
      ((hg.comp hV).comp measurable_snd) measurable_fst
  rw [h2, h3] at h1
  exact h1

theorem swit_pair (n : ℕ) : letI := D.one_prob (-(n : ℝ)); letI := D.m₀
    haveI : IsProbabilityMeasure ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) :=
      prob_map measurable_snd.aemeasurable
    Swit ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) id (st (2 * n)) (2 * n) q ρ₀ μ₀ K₀ := by
  letI := D.p₀; letI := D.p₁; letI := D.m₁; letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  haveI : IsProbabilityMeasure ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) :=
    prob_map measurable_snd.aemeasurable
  have H := D.swit_one (-(n : ℝ))
  have hac : (one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd ≪ wpLaw q ρ₁ μ₁ :=
    H.hK.ac_snd (measurable_st 0) H.hac
  exact ⟨D.hq, D.h₀, D.d₀, aemeasurable_id, hac.ae_le (wp_gen D.hq D.h₁), measurable_st _, ae_of_all _ fun _ => rfl,
    (hac.map (measurable_st _)).trans (wp_state_ac (μ := μ₁) D.hq D.h₁ D.h₀ (2 * n) 0)⟩

theorem in_aemeasurable (n : ℕ) : AEMeasurable
    (fun x : (PlaneRay × PlaneRay) × PlaneRay => (join x.1.2 (2 * n) x.2).viewedAt (2 * n))
    (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) := by
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  haveI : IsProbabilityMeasure ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) :=
    prob_map measurable_snd.aemeasurable
  have h1 := (N24_5.measurable_viewedAt (2 * n)).comp_aemeasurable (D.swit_pair n).aemeasurable_join
  have h2 : AEMeasurable (fun y : PlaneRay × PlaneRay => (join y.1 (2 * n) y.2).viewedAt (2 * n))
      ((two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map (Prod.map Prod.snd id)) := by rw [D.pair_law n]; exact h1
  exact h2.comp_measurable (measurable_snd.prodMap measurable_id)

/-- The rays near the last switch, seen from it. -/
theorem udom_in : UDom (fun n => two (wpLaw q ρ₀ μ₀) K₁ K₀ n)
    (fun n x => (join x.1.2 (2 * n) x.2).viewedAt (2 * n)) (jl (wpLaw q ρ₁ μ₁) K₀) := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := D.pair_dom hε
  refine ⟨c, hc, fun n g hg hg1 => ?_⟩
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  haveI : IsProbabilityMeasure ((one (wpLaw q ρ₀ μ₀) K₁ (-(n : ℝ))).map Prod.snd) :=
    prob_map measurable_snd.aemeasurable
  have h1 := (N24_5.measurable_viewedAt (2 * n)).comp_aemeasurable (D.swit_pair n).aemeasurable_join
  have h2 : AEMeasurable (fun y : PlaneRay × PlaneRay => (join y.1 (2 * n) y.2).viewedAt (2 * n))
      ((two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map (Prod.map Prod.snd id)) := by rw [D.pair_law n]; exact h1
  have h3 := (h n).lintegral (f := fun y => g ((join y.1 (2 * n) y.2).viewedAt (2 * n))) fun y => hg1 _
  rw [← D.symm.one_view (2 * n), lintegral_map' hg.aemeasurable (D.symm.one_view_aemeasurable _)]
  have h4 := lintegral_map' (f := fun y : PlaneRay × PlaneRay => g ((join y.1 (2 * n) y.2).viewedAt (2 * n)))
    (hg.comp_aemeasurable h2) (measurable_snd.prodMap measurable_id).aemeasurable
  rw [h4] at h3
  exact h3

/-- The rays near the first switch, seen from it. -/
theorem out_law (n : ℕ) : (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map
    (fun x => (join x.1.1 (-(n : ℝ)) x.1.2).viewedAt (-(n : ℝ))) = jl (wpLaw q ρ₀ μ₀) K₁ := by
  rw [← D.one_view (-(n : ℝ)), ← D.two_fst n]
  have h := D.one_view_aemeasurable (-(n : ℝ))
  rw [← D.two_fst n] at h
  exact (AEMeasurable.map_map_of_aemeasurable h measurable_fst.aemeasurable).symm

theorem out_aemeasurable (n : ℕ) : AEMeasurable
    (fun x : (PlaneRay × PlaneRay) × PlaneRay => (join x.1.1 (-(n : ℝ)) x.1.2).viewedAt (-(n : ℝ)))
    (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) := by
  have h := D.one_view_aemeasurable (-(n : ℝ))
  rw [← D.two_fst n] at h
  exact h.comp_measurable measurable_fst

theorem udom_out : UDom (fun n => two (wpLaw q ρ₀ μ₀) K₁ K₀ n)
    (fun n x => (join x.1.1 (-(n : ℝ)) x.1.2).viewedAt (-(n : ℝ))) (jl (wpLaw q ρ₀ μ₀) K₁) := by
  intro ε hε
  refine ⟨1, ENNReal.one_ne_top, fun n g hg _ => ?_⟩
  rw [one_mul, ← D.out_law n, lintegral_map' hg.aemeasurable (D.out_aemeasurable n)]
  exact le_self_add

end Data

end IGBlueprint.Lib.N73_1Fin
