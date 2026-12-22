import IGBlueprint.Lib.ExtZhanTame
import InteractingSLE.Spec.ZhanGT4.A1DualComap

/-! # Frames all of whose paths are controlled on the whole time axis -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open InteractingSLE (IsFilteredBrownianReal)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ}

theorem Frame.measurable_L2 (fr : Frame κ P 𝓕 B) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => L2 (drive κ B ω) u v t := by
  have h := fr.measurable_acc (pair_pos hu hv) (contOn_rate2 1 0 0 0) t
  have e : (fun ω => L2 (drive κ B ω) u v t) =
      fun ω => acc (drive κ B ω) ![u, v] (rate2 1 0 0 0) t := by
    funext ω; rw [(fr.alive ω).acc_rate2 hu hv t.coe_nonneg]; ring
  rw [e]; exact h

theorem Frame.measurable_In (fr : Frame κ P 𝓕 B) {u : ℝ} (hu : 0 < u) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => In (drive κ B ω) u t := by
  have h := fr.measurable_acc (pair_pos hu hu) (contOn_rate2 0 1 0 0) t
  have e : (fun ω => In (drive κ B ω) u t) =
      fun ω => acc (drive κ B ω) ![u, u] (rate2 0 1 0 0) t := by
    funext ω; rw [(fr.alive ω).acc_rate2 hu hu t.coe_nonneg]; ring
  rw [e]; exact h

theorem Alive.contOn_L2 {W : ℝ → ℝ} (h : Alive W) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ContinuousOn (L2 W u v) (Ici 0) := Alive.contOn_primitive (h.contOn_l2 hu hv)

theorem Frame.Zm_props (fr : Frame κ P 𝓕 B) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m j η : ℝ) :
    (∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => Zm (drive κ B ω) u v m j η t) ∧
    ∀ ω, Continuous fun t : ℝ≥0 => Zm (drive κ B ω) u v m j η t := by
  constructor
  · intro t
    have h1 := fr.measurable_L2 hu hv t
    have h2 := fr.measurable_In hv t
    have h3 := fr.measurable_In hu t
    have h4 := fr.measurable_X hu t
    exact Real.measurable_exp.comp ((((h1.const_mul m).neg).add
      (((h2.const_sub _).sub h4.log).const_mul j)).add (h3.const_mul η))
  · intro ω
    have h := fr.alive ω
    have h1 := continuous_nn (h.contOn_L2 hu hv)
    have h2 := continuous_nn (h.contOn_In hv)
    have h3 := continuous_nn (h.contOn_In hu)
    have h4 := (continuous_nn (h.contOn hu)).log fun t => (h.X_pos hu t.coe_nonneg).ne'
    exact Real.continuous_exp.comp ((((h1.const_mul m).neg).add
      (((continuous_const.sub h2).sub h4).const_mul j)).add (h3.const_mul η))

/-- One pair of points is controlled almost surely. -/
theorem Frame.ae_pair (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) {u v : ℝ} (hu : 0 < u)
    (huv : u < v) : ∀ᵐ ω ∂P, ∃ S η : ℝ, 0 < S ∧ 0 < η ∧ ∀ t : ℝ, 0 ≤ t →
      D (drive κ B ω) v t / X (drive κ B ω) u t ≤ S * Real.exp (-(η * In (drive κ B ω) u t)) ∧
        L2 (drive κ B ω) u v t ≤ S := by
  have hv := hu.trans huv
  have h8 : 1 < 8 / κ - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ hκ]; linarith
  obtain ⟨M, hM, η, hη, C, hC, hmas⟩ := master (κ := κ) hκ (j := 1) (β := 1) one_pos h8 le_rfl
  obtain ⟨C', hC', ε, hε, hen⟩ := energy hκ hκ4
  obtain ⟨p1, p2⟩ := fr.Zm_props hu hv M 1 η
  have hm := measurable_supr (fun t => (p1 t).mono (𝓕.le t) le_rfl) p2
  have hfin1 : ∀ᵐ ω ∂P, supr (fun (t : ℝ≥0) ω => Zm (drive κ B ω) u v M 1 η t) ω < ⊤ :=
    ae_lt_top hm ((hmas M le_rfl fr hu huv).trans_lt ENNReal.ofReal_lt_top).ne
  have hL : ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (L2 (drive κ B ω) u v (n : ℝ≥0))) ∂P ≤
      ENNReal.ofReal (C' * (v / u) ^ ε) := by
    rw [lintegral_iSup (fun n => ((fr.measurable_L2 hu hv _).mono (𝓕.le _) le_rfl).ennreal_ofReal)]
    · exact iSup_le fun n => hen fr hu huv n
    · intro n k hnk ω
      exact ENNReal.ofReal_le_ofReal (L2_mono_time (fr.alive ω) hu hv (NNReal.coe_nonneg _)
        (by exact_mod_cast hnk))
  have hfin2 : ∀ᵐ ω ∂P, (⨆ n : ℕ, ENNReal.ofReal (L2 (drive κ B ω) u v (n : ℝ≥0))) < ⊤ :=
    ae_lt_top (Measurable.iSup fun n =>
      ((fr.measurable_L2 hu hv _).mono (𝓕.le _) le_rfl).ennreal_ofReal)
      (hL.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hfin1, hfin2] with ω h1 h2
  have h := fr.alive ω
  set Q := (⨆ n : ℕ, ENNReal.ofReal (L2 (drive κ B ω) u v (n : ℝ≥0))).toReal
  have hQ : ∀ t : ℝ, 0 ≤ t → L2 (drive κ B ω) u v t ≤ Q := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine (L2_mono_time h hu hv ht (by simpa using hn : t ≤ ((n : ℝ≥0) : ℝ))).trans ?_
    exact (ENNReal.ofReal_le_iff_le_toReal h2.ne).1
      (le_iSup (fun n : ℕ => ENNReal.ofReal (L2 (drive κ B ω) u v (n : ℝ≥0))) n)
  set Z := (supr (fun (t : ℝ≥0) ω => Zm (drive κ B ω) u v M 1 η t) ω).toReal
  have hZ : ∀ t : ℝ, 0 ≤ t → Zm (drive κ B ω) u v M 1 η t ≤ Z := fun t ht =>
    (ENNReal.ofReal_le_iff_le_toReal h1.ne).1
      (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Zm (drive κ B ω) u v M 1 η s)) ⟨t, ht⟩)
  have hd : 0 < v - u := by linarith
  refine ⟨max 1 (max Q (Z * Real.exp (M * Q) / (v - u))), η, lt_max_of_lt_left one_pos, hη,
    fun t ht => ⟨?_, (hQ t ht).trans (le_max_of_le_right (le_max_left _ _))⟩⟩
  have hX := h.X_pos hu ht
  have e : D (drive κ B ω) v t / X (drive κ B ω) u t = Zm (drive κ B ω) u v M 1 η t *
      Real.exp (M * L2 (drive κ B ω) u v t) / (v - u) *
        Real.exp (-(η * In (drive κ B ω) u t)) := by
    have e1 : (v - u) * Real.exp (-In (drive κ B ω) v t) / X (drive κ B ω) u t =
        Real.exp (Real.log (v - u) + -In (drive κ B ω) v t - Real.log (X (drive κ B ω) u t)) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hd, Real.exp_log hX]
    have e0 : Zm (drive κ B ω) u v M 1 η t * Real.exp (M * L2 (drive κ B ω) u v t) *
        Real.exp (-(η * In (drive κ B ω) u t)) =
        (v - u) * Real.exp (-In (drive κ B ω) v t) / X (drive κ B ω) u t := by
      rw [e1, Zm, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [D_eq, div_mul_eq_mul_div, e0]
    field_simp
  rw [e]
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_of_le_right (le_max_right _ _)))
    (Real.exp_pos _).le
  gcongr
  · exact hZ t ht
  · exact hQ t ht

/-- **Almost surely the flow is controlled on the whole time axis.** -/
theorem Frame.ae_tame (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) :
    ∀ᵐ ω ∂P, Tame (drive κ B ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ p : ℚ × ℚ, 0 < (p.1 : ℝ) → (p.1 : ℝ) < p.2 → ∃ S η : ℝ, 0 < S ∧ 0 < η ∧
      ∀ t : ℝ, 0 ≤ t → D (drive κ B ω) p.2 t / X (drive κ B ω) p.1 t ≤
        S * Real.exp (-(η * In (drive κ B ω) p.1 t)) ∧ L2 (drive κ B ω) p.1 p.2 t ≤ S := by
    rw [ae_all_iff]
    intro p
    by_cases h : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < p.2
    · filter_upwards [fr.ae_pair hκ hκ4 h.1 h.2] with ω hω _ _ using hω
    · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [h1] with ω hω u v hu huv
  obtain ⟨u', hu'0, hu'⟩ := exists_rat_btwn hu
  obtain ⟨v', hv', -⟩ := exists_rat_btwn (lt_add_one v)
  obtain ⟨S, η, hS, hη, hb⟩ := hω (u', v') hu'0 (hu'.trans (huv.trans hv'))
  have h := fr.alive ω
  refine ⟨S, η, hS, hη, fun t ht => ⟨?_, ?_⟩⟩
  · refine (div_le_div₀ D_pos.le (h.D_mono (hu.trans huv) hv'.le ht) (h.X_pos hu'0 ht)
      (h.X_le hu'0 hu'.le ht)).trans ((hb t ht).1.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hS.le
    exact mul_le_mul_of_nonneg_left (h.In_anti hu'0 hu'.le ht) hη.le
  · exact (h.L2_mono hu'0 hu'.le huv.le hv'.le ht).trans (hb t ht).2

/-- A frame all of whose paths are controlled on the whole time axis. -/
structure TFrame {Ω : Type*} {mΩ : MeasurableSpace Ω} (κ : ℝ) (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) : Prop extends Frame κ P 𝓕 B where
  tame : ∀ ω, Tame (drive κ B ω)

/-- Restriction of a filtered Brownian motion to a measurable set of full measure. -/
theorem restrict_bm (hB : IsFilteredBrownianReal 𝓕 B P) {G : Set Ω} (hG : MeasurableSet G)
    (hG1 : P Gᶜ = 0) :
    IsFilteredBrownianReal (InteractingSLE.Coupling.filtrationComap 𝓕 (measurable_subtype_coe (p := (· ∈ G))))
      (fun t (ω : G) => B t ω) (P.comap (Subtype.val : G → Ω)) := by
  refine InteractingSLE.ZhanGT4.A1Dual.isFilteredBrownianReal_comap measurable_subtype_coe ?_ hB
  rw [(MeasurableEmbedding.subtype_coe hG).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (by simpa [mem_ae_iff] using hG1)

end IGBlueprint.Lib.ExtZhan
