import Mathlib

/-!
# A Polish code for a configuration of points

`exists_code`: on a standard Borel space, the measures carried by countably many given sets, each of
finite mass, are told apart by a measurable map into a Polish space.

`exists_matching`: two indexed families with the same counting measure, each with distinct first
coordinates, are the same family up to a bijection of the indices.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N76_4Code

abbrev Code := (ℕ → ℝ≥0∞) × (ℕ × ℚ → ℝ≥0∞)

theorem exists_code {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] (W : ℕ → Set Z)
    (hW : ∀ k, MeasurableSet (W k)) :
    ∃ κ : Measure Z → Code, Measurable κ ∧ ∀ μ ν : Measure Z, (∀ k, μ (W k) < ⊤) →
      μ (⋃ k, W k)ᶜ = 0 → ν (⋃ k, W k)ᶜ = 0 → κ μ = κ ν → μ = ν := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Z
  have hm : ∀ q : ℚ, MeasurableSet (e ⁻¹' Iic (q : ℝ)) := fun q => he.measurable measurableSet_Iic
  refine ⟨fun μ => (fun k => μ (W k), fun p => μ (e ⁻¹' Iic (p.2 : ℝ) ∩ W p.1)), ?_, ?_⟩
  · exact (measurable_pi_iff.2 fun k => Measure.measurable_coe (hW k)).prodMk
      (measurable_pi_iff.2 fun p => Measure.measurable_coe ((hm p.2).inter (hW p.1)))
  intro μ ν hfin hμ hν h
  have h1 : ∀ k, μ (W k) = ν (W k) := fun k => congrFun (Prod.ext_iff.1 h).1 k
  have h2 : ∀ k (q : ℚ), μ (e ⁻¹' Iic (q : ℝ) ∩ W k) = ν (e ⁻¹' Iic (q : ℝ) ∩ W k) :=
    fun k q => congrFun (Prod.ext_iff.1 h).2 (k, q)
  have hk : ∀ k, μ.restrict (W k) = ν.restrict (W k) := by
    intro k
    haveI : IsFiniteMeasure (μ.restrict (W k)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hfin k⟩
    have hmap : (μ.restrict (W k)).map e = (ν.restrict (W k)).map e := by
      refine ext_of_generate_finite (⋃ q : ℚ, {Iic (q : ℝ)})
        (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
        Real.isPiSystem_Iic_rat (fun s hs => ?_) ?_
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hs
        rw [mem_singleton_iff] at hq
        subst hq
        rw [Measure.map_apply he.measurable measurableSet_Iic,
          Measure.map_apply he.measurable measurableSet_Iic,
          Measure.restrict_apply (hm q), Measure.restrict_apply (hm q), h2]
      · rw [Measure.map_apply he.measurable MeasurableSet.univ,
          Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ, h1]
    have := congrArg (Measure.comap e) hmap
    rwa [he.comap_map, he.comap_map] at this
  have hU := Measure.restrict_iUnion_congr.2 hk
  have full : ∀ κ : Measure Z, κ (⋃ k, W k)ᶜ = 0 → κ.restrict (⋃ k, W k) = κ := fun κ h =>
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h)
  rwa [full μ hμ, full ν hν] at hU

/-- The counting measure of the points `z n`, `n ∈ I`. -/
def counting {Z : Type*} [MeasurableSpace Z] (z : ℕ → Z) (I : Set ℕ) [DecidablePred (· ∈ I)] :
    Measure Z :=
  Measure.sum fun n => if n ∈ I then Measure.dirac (z n) else 0

theorem exists_matching {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (t : Z → ℝ) (z z' : ℕ → Z) (I I' : Set ℕ) [DecidablePred (· ∈ I)] [DecidablePred (· ∈ I')]
    (hz : InjOn (fun n => t (z n)) I) (hz' : InjOn (fun n => t (z' n)) I')
    (h : counting z I = counting z' I') : ∃ e : I ≃ I', ∀ n : I, z' (e n) = z n := by
  have mem : ∀ (w : ℕ → Z) (J : Set ℕ) [DecidablePred (· ∈ J)] (p : Z),
      counting w J {p} ≠ 0 ↔ ∃ n ∈ J, w n = p := by
    intro w J _ p
    unfold counting
    rw [Measure.sum_apply _ (measurableSet_singleton p), Ne, ENNReal.tsum_eq_zero, not_forall]
    refine exists_congr fun n => ?_
    by_cases hn : n ∈ J
    · rw [if_pos hn, Measure.dirac_apply' _ (measurableSet_singleton p)]
      by_cases e : w n = p
      · simp [e, hn]
      · simp [e]
    · simp [hn]
  have fwd : ∀ n : I, ∃ m : I', z' m = z n := by
    intro n
    have : counting z' I' {z n} ≠ 0 := h ▸ (mem z I (z n)).2 ⟨n, n.2, rfl⟩
    obtain ⟨m, hm, e⟩ := (mem z' I' (z n)).1 this
    exact ⟨⟨m, hm⟩, e⟩
  have bwd : ∀ m : I', ∃ n : I, z n = z' m := by
    intro m
    have : counting z I {z' m} ≠ 0 := h.symm ▸ (mem z' I' (z' m)).2 ⟨m, m.2, rfl⟩
    obtain ⟨n, hn, e⟩ := (mem z I (z' m)).1 this
    exact ⟨⟨n, hn⟩, e⟩
  choose f hf using fwd
  choose g hg using bwd
  refine ⟨⟨f, g, fun n => ?_, fun m => ?_⟩, hf⟩
  · exact Subtype.ext (hz (g (f n)).2 n.2 (by dsimp only; rw [hg, hf]))
  · exact Subtype.ext (hz' (f (g m)).2 m.2 (by dsimp only; rw [hf, hg]))

end IGBlueprint.Lib.N76_4Code
