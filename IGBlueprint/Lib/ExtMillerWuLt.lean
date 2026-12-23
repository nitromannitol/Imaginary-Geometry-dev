import IGBlueprint.Lib.ExtMillerWuUg

/-!
# Miller–Wu, intersection dimension: a pocket is visited later than at an interior point of its arc
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {F : ℂ → ℂ} {D : Set ℂ} {τ : ℝ}

theorem Smp.closed (S : Smp W η) : IsClosed (η '' Ici 0) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (S.inf.eventually_gt_atTop (‖z‖ + 1))
  have h1 : η '' Ici 0 ⊆ η '' Icc 0 (max T 0) ∪ {w | ‖z‖ + 1 ≤ ‖w‖} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t (max T 0) with h | h
    · exact Or.inl ⟨t, ⟨ht, h⟩, rfl⟩
    · exact Or.inr (hT t ((le_max_left _ _).trans h)).le
  have h2 := closure_mono h1 hz
  rw [((S.cl (le_max_right T 0)).union (isClosed_le continuous_const continuous_norm)).closure_eq] at h2
  rcases h2 with h2 | h2
  · exact image_mono Icc_subset_Ici_self h2
  · have : ‖z‖ + 1 ≤ ‖z‖ := h2
    linarith

/-- **A later point on the boundary of the component.** -/
theorem Pk.exists_later (K : Pk η F D) (S : Smp W η) {y : ℝ} (hy : F y ∈ QuantumZipper.H) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (he : η t₀ = F y) : ∃ t, t₀ < t ∧ η t ∈ QuantumZipper.H ∧ η t ∈ closure D := by
  by_contra hcon
  have hcR : Continuous fun s : ℝ => F s := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    exact ((K.cont s (of_mem_Hbar s)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Complex.continuous_ofReal.continuousAt, Eventually.of_forall fun s => of_mem_Hbar s⟩))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.preimage hcR) y hy
  have hT : ∀ s ∈ ball y ε, ∃ t ∈ Icc 0 t₀, η t = F s := fun s hs => by
    obtain ⟨t, h1, h2⟩ := K.on_trace S.closed (hb hs)
    refine ⟨t, ⟨h1, ?_⟩, h2⟩
    by_contra h3
    exact hcon ⟨t, not_le.1 h3, h2 ▸ hb hs, h2 ▸ K.F_cl (of_mem_Hbar s)⟩
  choose! T hT1 hT2 using hT
  -- the time is a continuous function of the point
  have hTc : ContinuousOn T (ball y ε) := by
    intro s hs
    have hcl : IsClosed (Icc (0:ℝ) t₀) := isClosed_Icc
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have h1 : ∀ᶠ q in (𝒰 : Filter ℝ), q ∈ ball y ε := h𝒰 self_mem_nhdsWithin
    obtain ⟨l, hl, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map T) (le_principal_iff.2 (h1.mono fun q hq => hT1 q hq))
    have h2 : Tendsto (fun q => η (T q)) (𝒰 : Filter ℝ) (𝓝 (η l)) :=
      (S.tr.2.1 l hl.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, h1.mono fun q hq => (hT1 q hq).1⟩)
    have h3 : Tendsto (fun q : ℝ => F q) (𝒰 : Filter ℝ) (𝓝 (F s)) :=
      hcR.continuousAt.tendsto.mono_left (h𝒰.trans nhdsWithin_le_nhds)
    have h4 : η l = F s := tendsto_nhds_unique (h2.congr' (h1.mono fun q hq => hT2 q hq)) h3
    have h5 : l = T s := S.inj hl.1 (hT1 s hs).1 (h4.trans (hT2 s hs).symm)
    rw [← h5]; exact hlim
  have hTi : InjOn T (ball y ε) := fun s hs t ht h => by
    have h1 := (hT2 s hs).symm.trans ((congrArg η h).trans (hT2 t ht))
    exact_mod_cast K.inj (of_mem_Hbar s) (of_mem_Hbar t) h1
  have hyB : y ∈ ball y ε := mem_ball_self hε
  have hT0 : T y = t₀ := S.inj (hT1 y hyB).1 ht₀ ((hT2 y hyB).trans he.symm)
  have m1 : y - ε / 2 ∈ ball y ε := by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have m2 : y + ε / 2 ∈ ball y ε := by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  rw [Real.ball_eq_Ioo] at hTc hTi m1 m2 hyB
  rcases hTc.strictMonoOn_of_injOn_Ioo (by linarith) hTi with h | h
  · have := h hyB m2 (by linarith)
    rw [hT0] at this
    exact absurd (hT1 _ (by rw [Real.ball_eq_Ioo]; exact m2)).2 (not_le.2 this)
  · have := h m1 hyB (by linarith)
    rw [hT0] at this
    exact absurd (hT1 _ (by rw [Real.ball_eq_Ioo]; exact m1)).2 (not_le.2 this)

end IGBlueprint.Lib.ExtMillerWu
