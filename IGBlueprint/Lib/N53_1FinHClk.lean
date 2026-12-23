import IGBlueprint.Lib.N53_1FinHTai

/-!
# Node 53.1, `HitStep`: the positive bank of an arc

`exists_clock`: the positive half line runs through the arc from its start to its end. `exists_incr`: a clock which rises has a place where it rises.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (slit_spec slit_real pt_val contAt_value)

/-- The curve `e` is the arc of the path `u` over `[t₁, t₂]`. -/
structure Arc (e : Curve) (u : ℝ → ℂ) (t₁ t₂ : ℝ) : Prop where
  lt : t₁ < t₂
  cont : ContinuousOn u (Icc t₁ t₂)
  inj : InjOn u (Icc t₁ t₂)
  simple : e.Simple
  tr : e.trace = pt '' (u '' Icc t₁ t₂)
  st : e.start = pt (u t₁)
  fi : e.finish = pt (u t₂)

variable {e : Curve} {u : ℝ → ℂ} {t₁ t₂ : ℝ}

theorem Arc.off (A : Arc e u t₁ t₂) : pole ∉ e.trace := by
  rw [A.tr]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h

/-- **The clock of the positive bank.** -/
theorem exists_clock (A : Arc e u t₁ t₂) : ∃ k : ℝ → ℝ, Continuous k ∧ (∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ e.slitChart (pt x) = pt (u (k x))) ∧
    k 0 = t₁ ∧ Tendsto k atTop (𝓝 t₂) := by
  obtain ⟨hE, h0, h1, -⟩ := slit_spec A.simple A.off
  have hcp : IsCompact e.trace := by rw [A.tr]; exact ((isCompact_Icc.image_of_continuousOn A.cont).image OnePoint.continuous_coe)
  have hcl : ∀ x : ℝ, pt x ∈ closure half := fun x => N46_2Fin.pt_mem_closure (by simp)
  have hf : Continuous fun x : ℝ => e.slitChart (pt x) :=
    hE.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hcl
  have hmem : ∀ x : ℝ, e.slitChart (pt x) ∈ e.trace := by
    have h2 : ∀ x : ℝ, e.slitChart (pt x) ∈ e.trace ∨ e.slitChart (pt x) = pole := fun x => by
      by_cases h : e.slitChart (pt x) = pole
      · exact Or.inr h
      · exact Or.inl (not_not.1 (slit_real hE h))
    have c1 : IsClosed {x : ℝ | e.slitChart (pt x) ∈ e.trace} := hcp.isClosed.preimage hf
    have c2 : IsOpen {x : ℝ | e.slitChart (pt x) ∈ e.trace} := by
      have h3 : {x : ℝ | e.slitChart (pt x) ∈ e.trace} = {x : ℝ | e.slitChart (pt x) = pole}ᶜ := by
        ext x
        exact ⟨fun h h' => A.off (h' ▸ h), fun h => (h2 x).resolve_right h⟩
      rw [h3]
      exact (isClosed_singleton.preimage hf).isOpen_compl
    have h4 : {x : ℝ | e.slitChart (pt x) ∈ e.trace} = univ := IsClopen.eq_univ ⟨c1, c2⟩ ⟨0, by
      show e.slitChart (pt ((0 : ℝ) : ℂ)) ∈ e.trace
      rw [Complex.ofReal_zero, h0, A.st, A.tr]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl, A.lt.le⟩)⟩
    exact fun x => h4.symm.subset (mem_univ x)
  let φ : Icc t₁ t₂ → e.trace := fun t => ⟨pt (u t), by rw [A.tr]; exact mem_image_of_mem _ (mem_image_of_mem _ t.2)⟩
  have hφc : Continuous φ := (OnePoint.continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 A.cont)).subtype_mk _
  have hφb : Function.Bijective φ := by
    constructor
    · intro s t h
      exact Subtype.ext (A.inj s.2 t.2 (OnePoint.coe_injective (congrArg Subtype.val h)))
    · rintro ⟨y, hy⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := A.tr.subset hy
      exact ⟨⟨t, ht⟩, rfl⟩
  let E := hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)
  let k : ℝ → ℝ := fun x => E.symm ⟨_, hmem x⟩
  have hk : ∀ x, pt (u (k x)) = e.slitChart (pt x) := fun x => congrArg Subtype.val (E.apply_symm_apply ⟨_, hmem x⟩)
  have hEs : ∀ t : Icc t₁ t₂, ∀ y : e.trace, y.1 = pt (u t) → (E.symm y : ℝ) = t := fun t y h => by
    have : y = E t := Subtype.ext h
    rw [this, E.symm_apply_apply]
  refine ⟨k, continuous_subtype_val.comp (E.symm.continuous.comp (hf.subtype_mk _)), fun x => ⟨(E.symm _).2, (hk x).symm⟩, ?_, ?_⟩
  · exact hEs ⟨t₁, le_rfl, A.lt.le⟩ _ (by show e.slitChart (pt ((0 : ℝ) : ℂ)) = _; rw [Complex.ofReal_zero, h0, A.st])
  · have h5 : Tendsto (fun x : ℝ => e.slitChart (pt x)) atTop (𝓝 e.finish) := by
      rw [← h1]
      refine (hE.2 pole N4_5.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hcl⟩)
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_abs_atTop_atTop
    have hfm : e.finish ∈ e.trace := by rw [A.fi, A.tr]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨A.lt.le, le_rfl⟩)
    have h6 : Tendsto (fun x : ℝ => (⟨_, hmem x⟩ : e.trace)) atTop (𝓝 ⟨e.finish, hfm⟩) := tendsto_subtype_rng.2 h5
    have h7 := (continuous_subtype_val.tendsto _).comp ((E.symm.continuous.tendsto _).comp h6)
    rwa [hEs ⟨t₂, A.lt.le, le_rfl⟩ ⟨e.finish, hfm⟩ A.fi] at h7

/-- **A clock which rises has a place where it does not fall.** -/
theorem exists_incr {k : ℝ → ℝ} (hk : Continuous k) (h0 : k 0 = t₁) (h1 : Tendsto k atTop (𝓝 t₂)) {p q : ℝ} (hp : t₁ ≤ p) (hpq : p < q) (hq : q ≤ t₂) :
    ∃ x > 0, k x ∈ Ioo p q ∧ ∀ ε > 0, ∃ y ∈ Ioo x (x + ε), k x < k y := by
  set m := (p + q) / 2 with hm
  obtain ⟨β, h2, h3⟩ := ((h1.eventually (lt_mem_nhds (show m < t₂ by linarith))).and (eventually_gt_atTop 0)).exists
  set S := {x ∈ Icc 0 β | k x ≤ m} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le hk continuous_const)
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, h3.le⟩, by rw [h0]; linarith⟩
  obtain ⟨x, hxS, hmax⟩ := hSc.exists_isGreatest ⟨0, h0S⟩
  have hxβ : x < β := lt_of_le_of_ne hxS.1.2 fun h => by have := hxS.2; rw [h] at this; linarith
  have hlate : ∀ y ∈ Ioc x β, m < k y := fun y hy => by
    by_contra h
    exact absurd (hmax ⟨⟨hxS.1.1.trans hy.1.le, hy.2⟩, not_lt.1 h⟩) (not_le.2 hy.1)
  have hxm : k x = m := by
    refine le_antisymm hxS.2 ?_
    have h4 : Tendsto k (𝓝[>] x) (𝓝 (k x)) := (hk.tendsto x).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioc_mem_nhdsGT hxβ] with y hy using (hlate y hy).le
  refine ⟨x, lt_of_le_of_ne hxS.1.1 fun h => ?_, by rw [hxm]; constructor <;> linarith, fun ε hε => ?_⟩
  · rw [← h, h0] at hxm; linarith
  · refine ⟨x + min ε (β - x) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : 0 < min ε (β - x) := lt_min hε (sub_pos.2 hxβ)
      linarith
    · have : min ε (β - x) ≤ ε := min_le_left _ _
      have : 0 < min ε (β - x) := lt_min hε (sub_pos.2 hxβ)
      linarith [min_le_left ε (β - x)]
    · rw [hxm]
      have h5 : 0 < min ε (β - x) := lt_min hε (sub_pos.2 hxβ)
      exact hlate _ ⟨by linarith, by linarith [min_le_right ε (β - x)]⟩

end IGBlueprint.Lib.N53_1Fin
