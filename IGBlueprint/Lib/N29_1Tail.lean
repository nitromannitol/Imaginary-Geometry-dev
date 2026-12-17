import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N29_1Dyadic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

private theorem ae_zero_of_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) (hinv : μ.map T = μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (hb : ∀ x, g x ≤ 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => g (T^[n] x)) atTop (𝓝 0) → g x = 0 := by
  let A := {x | Tendsto (fun n : ℕ => g (T^[n] x)) atTop (𝓝 0)}
  have hA : MeasurableSet A := measurableSet_tendsto _ fun n => hg.comp (hT.iterate n)
  have heA : T ⁻¹' A = A := by
    ext x
    change Tendsto (fun n : ℕ => g (T^[n] (T x))) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => g (T^[n] x)) atTop (𝓝 0)
    simpa only [Function.iterate_succ_apply] using
      (tendsto_add_atTop_iff_nat (f := fun n => g (T^[n] x)) (l := 𝓝 0) 1)
  have hrest : (μ.restrict A).map T = μ.restrict A := by
    rw [← heA, ← Measure.restrict_map hT hA, hinv, heA]
  have hiter (n : ℕ) : (μ.restrict A).map T^[n] = μ.restrict A := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ, ← Measure.map_map (hT.iterate n) hT, hrest, ih]
  have hlim : ∀ᵐ x ∂(μ.restrict A), Tendsto (fun n : ℕ => g (T^[n] x)) atTop (𝓝 0) :=
    ae_restrict_mem hA
  exact (ae_restrict_iff' hA).1 (N24_5.ae_zero_of_invariant hT hiter hg hb hlim)

/-- Under an invariant pair law, any common directed tail already gives the same entire path.
The tail event is included through the measurable event of vanishing distance under dilation. -/
theorem ae_path_eq_of_common_tail {μ : Measure (PlaneRay × PlaneRay)} [IsFiniteMeasure μ]
    (hInv : μ.map (Prod.map dyadicRay dyadicRay) = μ) :
    ∀ᵐ x ∂μ, x.1.generated → x.2.generated → Tendsto x.1.η atTop (Bornology.cobounded ℂ) →
      Tendsto x.2.η atTop (Bornology.cobounded ℂ) → N24_5.STail x.1.path x.2.path →
      x.1.path = x.2.path ∧ x.1.η = x.2.η := by
  let T : PlaneRay × PlaneRay → PlaneRay × PlaneRay := Prod.map dyadicRay dyadicRay
  let g : PlaneRay × PlaneRay → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (min 1 (dist (N24_5.pathM x.1) (N24_5.pathM x.2)))
  have hR : Measurable dyadicRay := N24_5.measurable_viewedAt _
  have hT : Measurable T := (hR.comp measurable_fst).prodMk (hR.comp measurable_snd)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_const.min
    ((N24_5.measurable_pathM.comp measurable_fst).dist (N24_5.measurable_pathM.comp measurable_snd)))
  have hb (x : PlaneRay × PlaneRay) : g x ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hiter (n : ℕ) (x : PlaneRay × PlaneRay) : T^[n] x =
      (N24_5.dRay^[n] x.1, N24_5.dRay^[n] x.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  filter_upwards [ae_zero_of_limit hT hInv hg hb] with x hzero
  intro h₁ h₂ ht₁ ht₂ htail
  have hval (n : ℕ) : g (T^[n] x) =
      ENNReal.ofReal (min 1 (Curve.fd (N24_5.dRay^[n] x.1).path (N24_5.dRay^[n] x.2).path)) := by
    unfold g
    rw [hiter, ← N24_5.path_eq_pathM (N24_5.mem_regSet (N24_5.dRay_iter_generated h₁ n)
      (N24_5.dRay_iter_transient ht₁ n)),
      ← N24_5.path_eq_pathM (N24_5.mem_regSet (N24_5.dRay_iter_generated h₂ n)
      (N24_5.dRay_iter_transient ht₂ n)), CurveBorel.dist_eq_fd]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).min (N24_5.shrinkProp _ _ h₁ h₂ ht₁ ht₂ htail)
  rw [min_eq_right zero_le_one] at hlim
  have h0 := hzero (by simpa only [hval, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  have he : x.1.path = x.2.path := by
    rw [N24_5.path_eq_pathM (N24_5.mem_regSet h₁ ht₁), N24_5.path_eq_pathM (N24_5.mem_regSet h₂ ht₂)]
    change ENNReal.ofReal (min 1 (dist (N24_5.pathM x.1) (N24_5.pathM x.2))) = 0 at h0
    rw [ENNReal.ofReal_eq_zero, min_le_iff] at h0
    exact dist_le_zero.1 (h0.resolve_left (by norm_num))
  exact ⟨he, N24_5.eta_eq_of_path h₁ h₂ ht₁ ht₂ he⟩

/-- Two rays recovered from one reduced field at different angle constants agree everywhere
whenever they share a directed tail, under the entrance-law invariance. -/
theorem ae_normalized_pair_eq_of_common_tail {p : Seed} (hp : p.good)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (d : ℝ)
    (hgood : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    ∀ᵐ y ∂wpField p.r, N24_5.STail (F y).path (F (y.raise d)).path →
      (F y).path = (F (y.raise d)).path ∧ (F y).η = (F (y.raise d)).η := by
  let Y := fun y : WPField p.r => (F y, F (y.raise d))
  let μ := (wpField p.r).map Y
  have hm : Measurable Y := hF.1.prodMk (hF.1.comp (measurable_modField_raise (N21_2.seed_r_pos hp) d))
  have hW : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI : IsProbabilityMeasure (wpField p.r) := hW.1
  haveI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hD : Measurable dyadicRay := N24_5.measurable_viewedAt _
  have hinv : μ.map (Prod.map dyadicRay dyadicRay) = μ := by
    change ((wpField p.r).map Y).map (Prod.map dyadicRay dyadicRay) = μ
    rw [Measure.map_map (hD.prodMap hD) hm]
    exact (hasLawOn_dyadic_ray_pair hp hF hInv d).2
  have hgood₀ : ∀ᵐ y ∂wpField p.r, (F y).generated ∧
      Tendsto (F y).η atTop (Bornology.cobounded ℂ) := by
    have hE : ∀ᵐ x ∂entrance p, x.1.generated ∧ Tendsto x.1.η atTop (Bornology.cobounded ℂ) := by
      refine ae_of_ae_map (p := fun e : PlaneRay =>
        e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ)) measurable_fst.aemeasurable ?_
      rwa [N24_5.map_fst_entrance hp]
    rw [entrance_eq_map hp hF] at hE
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hE
  have hgood₁ : ∀ᵐ y ∂wpField p.r, (F (y.raise d)).generated ∧
      Tendsto (F (y.raise d)).η atTop (Bornology.cobounded ℂ) := by
    refine ae_of_ae_map (p := fun y : WPField p.r =>
      (F y).generated ∧ Tendsto (F y).η atTop (Bornology.cobounded ℂ))
      (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable ?_
    rwa [wpField_map_raise hp d]
  have hpair := ae_of_ae_map hm.aemeasurable (ae_path_eq_of_common_tail hinv)
  filter_upwards [hgood₀, hgood₁, hpair] with y h₀ h₁ h
  exact h h₀.1 h₁.1 h₀.2 h₁.2

end IGBlueprint.Lib.N29_1
