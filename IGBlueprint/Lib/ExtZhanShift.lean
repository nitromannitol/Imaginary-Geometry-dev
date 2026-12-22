import IGBlueprint.Lib.ExtZhanFun
import InteractingSLE.Spec.ZhanGT4.A1RefCDProduct

/-! # Restarting the flow; a measurable set of good paths -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper QuantumZipper.RS InteractingSLE

namespace IGBlueprint.Lib.ExtZhan

section Path

variable {W W' : ℝ → ℝ} {ι : Type} [Fintype ι] {t s : ℝ}

theorem X_shift (h : Alive W) (hc : Continuous W') (ht : 0 ≤ t)
    (hW : ∀ s, 0 ≤ s → W' s = W (t + s) - W t) {x : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    X W' (X W x t) s = X W x (t + s) := by
  have hsol : IsForwardSol W' ((X W x t : ℝ) : ℂ) s (fun r => ((X W x (t + r) : ℝ) : ℂ)) := by
    have hmap : MapsTo (fun r => t + r) (Icc 0 s) (Ici 0) := fun r hr => add_nonneg ht hr.1
    refine ⟨Complex.continuous_ofReal.comp_continuousOn
      ((h.contOn hx).comp (by fun_prop) hmap), fun r hr => ⟨?_, ?_⟩⟩
    · exact Complex.ofReal_ne_zero.2 (h.X_pos hx (add_nonneg ht hr.1)).ne'
    · have hq : ContinuousOn (fun s => 2 / X W x s) (Ici 0) := by simpa using h.contOn_div hx 2 1
      have h1 := h.X_eq hx (add_nonneg ht hr.1)
      have h2 := h.X_eq hx ht
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_Ici hq le_rfl ht) (intervalIntegrable_of_Ici hq ht (add_nonneg ht hr.1))
      have h4 : (∫ s in (0 : ℝ)..r, 2 / X W x (t + s)) = ∫ s in t..(t + r), 2 / X W x s := by
        have := intervalIntegral.integral_comp_add_left (a := 0) (b := r) (fun s => 2 / X W x s) t
        simpa using this
      have h5 : (∫ s in (0 : ℝ)..r, (2 : ℂ) / ((X W x (t + s) : ℝ) : ℂ)) =
          ((∫ s in (0 : ℝ)..r, 2 / X W x (t + s) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun s _ => by push_cast; rfl
      rw [h5, h4, hW r hr.1]
      have h6 : X W x (t + r) = X W x t - (W (t + r) - W t) + ∫ s in t..(t + r), 2 / X W x s := by linarith
      change ((X W x (t + r) : ℝ) : ℂ) = _
      rw [h6]; push_cast; ring
  have := InteractingSLE.fwdMap_eq_of_isForwardSol hc hsol ⟨hs, le_rfl⟩
  unfold X at this ⊢
  rw [this]; simp

omit [Fintype ι] in
theorem Xv_shift (h : Alive W) (hc : Continuous W') (ht : 0 ≤ t)
    (hW : ∀ s, 0 ≤ s → W' s = W (t + s) - W t) {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hs : 0 ≤ s) :
    Xv W' (Xv W x t) s = Xv W x (t + s) := funext fun i => X_shift h hc ht hW (hx i) hs

theorem acc_shift (h : Alive W) (hc : Continuous W') (ht : 0 ≤ t)
    (hW : ∀ s, 0 ≤ s → W' s = W (t + s) - W t) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) (hs : 0 ≤ s) :
    acc W x R (t + s) = acc W x R t + acc W' (Xv W x t) R s := by
  have hq := h.contOn_comp hx hR
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Ici hq le_rfl ht) (intervalIntegrable_of_Ici hq ht (add_nonneg ht hs))
  have h4 : (∫ r in (0 : ℝ)..s, R (Xv W x (t + r))) = ∫ r in t..(t + s), R (Xv W x r) := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := s) (fun s => R (Xv W x s)) t
    simpa using this
  have h5 : acc W' (Xv W x t) R s = ∫ r in (0 : ℝ)..s, R (Xv W x (t + r)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    simp only [Xv_shift h hc ht hW hx hr.1]
  rw [h5, h4]; exact h3.symm

omit [Fintype ι] in
/-- Strictly ordered configurations stay in `Cfg`. -/
theorem Ord_subset_Cfg {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) : Ord x ⊆ Cfg a b := fun _ hy =>
  ⟨hy.1 a, hy.2 _ _ hx.2.1, fun i h1 h2 => ⟨hy.2 _ _ (hx.2.2 i h1 h2).1, hy.2 _ _ (hx.2.2 i h1 h2).2⟩⟩

omit [Fintype ι] in
theorem Alive.Xv_mem_Cfg (h : Alive W) {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) (ht : 0 ≤ t) :
    Xv W x t ∈ Cfg a b := Ord_subset_Cfg hx (h.Xv_mem_Ord (Cfg.pos hx) ht)

theorem Lam_shift (h : Alive W) (hT : Tame W) (h' : Alive W') (hT' : Tame W') (ht : 0 ≤ t)
    (hW : ∀ s, 0 ≤ s → W' s = W (t + s) - W t) (m : ι → ι → ℝ) {a b : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) : Lam W m x = acc W x (lamR m) t + Lam W' m (Xv W x t) := by
  have h1 := (tendsto_acc h hT m hx).comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  have h2 := (tendsto_acc h' hT' m (h.Xv_mem_Cfg hx ht)).const_add (acc W x (lamR m) t)
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact acc_shift h h'.cont ht hW (Cfg.pos hx) (contOn_lamR m) hs

end Path

variable {κ : ℝ}

theorem drive_cont {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (B · ω)) :
    Continuous (drive κ B ω) := continuous_const.mul (hc.comp continuous_real_toNNReal)

/-- **A measurable set of good paths of full measure.** -/
theorem exists_goodset (hκ : 0 < κ) (hκ4 : κ < 4) {μ : Measure CPath} [IsProbabilityMeasure μ]
    (hμ : IsBrownianReal canonBM μ) : ∃ G : Set CPath, MeasurableSet G ∧ μ Gᶜ = 0 ∧
      (∀ c ∈ G, Alive (drive κ canonBM c) ∧ Tame (drive κ canonBM c)) ∧
      ∃ 𝓕, TFrame κ (μ.comap (Subtype.val : G → CPath)) 𝓕 (fun t (ω : G) => canonBM t ω) := by
  have h1 : ∀ᵐ c ∂μ, Alive (drive κ canonBM c) := by
    filter_upwards [ae_real_alive hμ hκ hκ4.le, hμ.eval_zero_ae_eq_zero] with c hc h0
    exact ⟨drive_cont c.2, by simp [drive, h0], fun x hx T hT => hc x hx.ne' T hT⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  set G0 := Nᶜ with hG0
  have hG0m : MeasurableSet G0 := hNm.compl
  have hG01 : μ G0ᶜ = 0 := by rwa [hG0, compl_compl]
  have hal : ∀ c ∈ G0, Alive (drive κ canonBM c) := fun c hc => by
    by_contra h; exact hc (hN h)
  have hf := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural hμ measurable_canonBM
  have hr := restrict_bm hf hG0m hG01
  have fr : Frame κ (μ.comap (Subtype.val : G0 → CPath)) _ (fun t (ω : G0) => canonBM t ω) :=
    ⟨hr, fun ω => ω.1.2, fun ω => hal ω.1 ω.2⟩
  obtain ⟨N', hN', hN'm, hN'0⟩ := exists_measurable_superset_of_null (ae_iff.1 (fr.ae_tame hκ hκ4))
  have he := MeasurableEmbedding.subtype_coe hG0m
  rw [he.comap_apply] at hN'0
  have hGm : MeasurableSet (G0 \ (Subtype.val '' N')) := hG0m.diff (he.measurableSet_image.2 hN'm)
  have hG1 : μ (G0 \ (Subtype.val '' N'))ᶜ = 0 := ?_
  have hgood : ∀ c ∈ G0 \ (Subtype.val '' N'), Alive (drive κ canonBM c) ∧ Tame (drive κ canonBM c) :=
    fun c hc => ⟨hal c hc.1, ?_⟩
  · exact ⟨_, hGm, hG1, hgood, _, ⟨⟨restrict_bm hf hGm hG1, fun ω => ω.1.2, fun ω => (hgood ω.1 ω.2).1⟩,
      fun ω => (hgood ω.1 ω.2).2⟩⟩
  · by_contra h
    exact hc.2 ⟨⟨c, hc.1⟩, hN' h, rfl⟩
  · refine measure_mono_null (t := N ∪ Subtype.val '' N') (fun c hc => ?_) (measure_union_null hN0 hN'0)
    by_cases h : c ∈ N
    · exact Or.inl h
    · exact Or.inr (by by_contra h2; exact hc ⟨h, h2⟩)

end IGBlueprint.Lib.ExtZhan
