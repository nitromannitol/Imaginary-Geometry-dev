import IGBlueprint.Lib.N5_4FinPt
import InteractingSLE.Spec.Exist.StagedLaw2Flow
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow

/-!
# Node 5.4, unforced launch: stability of the flow in the driver

If a point is alive on `[0, T]` for the driver `U` and stays at distance `≥ 4δ` from the origin of
the chart, it is alive for every driver `W` uniformly close to `U`, and the two trajectories are
close (`transfer`). This holds for points of the closed half-plane with constants that depend only
on `δ` and `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv extIccPath)
open InteractingSLE.Exist.StagedLaw (solSet isClosed_solSet)

/-- The comparison error. -/
def cmpErr (δ T a ε : ℝ) : ℝ := (a + ε) * Real.exp (2 / δ ^ 2 * T) + ε

/-- **A priori comparison** of two trajectories, one of them away from the origin. -/
theorem near_of_sol {U W : ℝ → ℝ} {z z' : ℂ} {T s δ ε : ℝ} {u v : ℝ → ℂ}
    (hu : IsForwardSol U z T u) (hv : IsForwardSol W z' s v) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hδ : 0 < δ) (hl : ∀ t ∈ Icc (0 : ℝ) T, 4 * δ ≤ ‖u t‖)
    (hε : ∀ t ∈ Icc (0 : ℝ) T, |U t - W t| ≤ ε) (hεδ : ε ≤ δ)
    (he : cmpErr δ T ‖z - z'‖ ε < 2 * δ) :
    ∀ t ∈ Icc (0 : ℝ) s, ‖u t - v t‖ ≤ cmpErr δ T ‖z - z'‖ ε := by
  set e := cmpErr δ T ‖z - z'‖ ε with hedef
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 ⟨le_rfl, hs.trans hsT⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨t₂, ht₂, hgt⟩ := hcon
  set e' := min ‖u t₂ - v t₂‖ ((e + 2 * δ) / 2) with he'
  have h1 : e < e' := lt_min hgt (by linarith)
  have h2 : e' < 2 * δ := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Icc 0 t₂ ⊆ Icc 0 T := Icc_subset_Icc_right (ht₂.2.trans hsT)
  have hgc : ContinuousOn (fun t => ‖u t - v t‖) (Icc 0 t₂) :=
    ((hu.1.mono hsub).sub (hv.1.mono (Icc_subset_Icc_right ht₂.2))).norm
  set A := Icc 0 t₂ ∩ (fun t => ‖u t - v t‖) ⁻¹' Ici e' with hA
  have hAc : IsClosed A := hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty :=
    ⟨t₂, ⟨ht₂.1, le_rfl⟩, show e' ≤ ‖u t₂ - v t₂‖ from min_le_left _ _⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have ht₁ := hAc.csInf_mem hAne hAb
  set t₁ := sInf A with ht₁def
  have hlow : ∀ t ∈ Ico 0 t₁, ‖u t - v t‖ < e' := fun t ht => by
    by_contra hc
    exact absurd (csInf_le hAb ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, not_lt.1 hc⟩) (not_le.2 ht.2)
  have hle : ∀ t ∈ Icc 0 t₁, ‖u t - v t‖ ≤ e' := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact (hlow t ⟨ht.1, h⟩).le
    rcases ht₁.1.1.eq_or_lt with h0 | h0
    · -- `t₁ = 0`
      have e0 : t = 0 := by rw [h]; exact h0.symm
      have hu0 := (hu.2 0 ⟨le_rfl, hs.trans hsT⟩).2
      have hv0 := (hv.2 0 ⟨le_rfl, hs⟩).2
      rw [intervalIntegral.integral_same, add_zero] at hu0 hv0
      rw [e0, hu0, hv0]
      have h3 := hε 0 ⟨le_rfl, hs.trans hsT⟩
      have h4 : ‖(z - U 0 : ℂ) - (z' - W 0)‖ ≤ ‖z - z'‖ + ε := by
        rw [show (z - U 0 : ℂ) - (z' - W 0) = (z - z') - ((U 0 - W 0 : ℝ) : ℂ) by push_cast; ring]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_real, Real.norm_eq_abs]
        linarith
      refine h4.trans (le_trans ?_ h1.le)
      have h5 : 1 ≤ Real.exp (2 / δ ^ 2 * T) :=
        Real.one_le_exp (mul_nonneg (by positivity) (hs.trans hsT))
      rw [hedef, cmpErr]
      nlinarith [norm_nonneg (z - z')]
    · rw [h]
      have hc : ContinuousWithinAt (fun t => ‖u t - v t‖) (Ico 0 t₁) t₁ :=
        (hgc t₁ ht₁.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₁.1.2))
      have hcl : t₁ ∈ closure (Ico 0 t₁) := by
        rw [closure_Ico h0.ne]; exact ⟨h0.le, le_rfl⟩
      have : (𝓝[Ico 0 t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun x hx => (hlow x hx).le)
  have ht₁T : t₁ ≤ T := ht₁.1.2.trans (ht₂.2.trans hsT)
  have h3 := InteractingSLE.Exist.StagedLaw.norm_sub_le_of_isForwardSol_two (T := t₁) (δ := δ) (ε := ε)
    (QuantumZipper.isForwardSol_restrict hu ht₁.1.1 ht₁T)
    (QuantumZipper.isForwardSol_restrict hv ht₁.1.1 (ht₁.1.2.trans ht₂.2)) hδ
    (fun t ht => by linarith [hl t ⟨ht.1, ht.2.trans ht₁T⟩])
    (fun t ht => by
      have a1 := hl t ⟨ht.1, ht.2.trans ht₁T⟩
      have a2 := hle t ht
      have a3 := norm_sub_norm_le (u t) (v t)
      linarith)
    (fun t ht => hε t ⟨ht.1, ht.2.trans ht₁T⟩) hεδ t₁ ⟨ht₁.1.1, le_rfl⟩
  have h4 : e' ≤ ‖u t₁ - v t₁‖ := ht₁.2
  have h5 : Real.exp (2 / δ ^ 2 * t₁) ≤ Real.exp (2 / δ ^ 2 * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht₁T (by positivity))
  have h6 : (‖z - z'‖ + ε) * Real.exp (2 / δ ^ 2 * t₁) + ε ≤ e := by
    rw [hedef, cmpErr]
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ‖z - z'‖ + ε by positivity)
    linarith
  linarith

/-- The restriction of a continuous driver to `[0, T]`. -/
def resC (T : ℝ) {W : ℝ → ℝ} (hW : Continuous W) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => W t, hW.comp continuous_subtype_val⟩

theorem sol_resC {T : ℝ} (hT : 0 ≤ T) {W : ℝ → ℝ} (hW : Continuous W) {z : ℂ} {u : ℝ → ℂ} :
    IsForwardSol (extIccPath hT (resC T hW)) z T u ↔ IsForwardSol W z T u := by
  unfold QuantumZipper.IsForwardSol
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [QuantumZipper.extIccPath_of_mem hT _ ht]
  rfl

theorem cmpErr_mono {δ T a ε ε' : ℝ} (h : ε ≤ ε') : cmpErr δ T a ε ≤ cmpErr δ T a ε' := by
  unfold cmpErr
  have := mul_le_mul_of_nonneg_right (show a + ε ≤ a + ε' by linarith)
    (Real.exp_pos (2 / δ ^ 2 * T)).le
  linarith

/-- Points of `ℍ` near a robustly alive point are alive for close drivers. -/
theorem alive_H {U W : ℝ → ℝ} (hU : Continuous U) (hW : Continuous W) {z z' : ℂ} {T δ ε : ℝ}
    {u : ℝ → ℂ} (hu : IsForwardSol U z T u) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hl : ∀ t ∈ Icc (0 : ℝ) T, 4 * δ ≤ ‖u t‖) (hε : ∀ t ∈ Icc (0 : ℝ) T, |U t - W t| ≤ ε)
    (hεδ : ε ≤ δ) (he : cmpErr δ T ‖z - z'‖ ε < 2 * δ) (hz' : z' ∈ H) : Alive W z' T := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 ⟨le_rfl, hT⟩)
  -- the straight homotopy of drivers
  set X : ℝ → ℝ → ℝ := fun θ t => U t + θ * (W t - U t) with hX
  have hXc : ∀ θ, Continuous (X θ) := fun θ => by simp only [hX]; fun_prop
  have hXU : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |U t - X θ t| ≤ ε := fun θ hθ t ht => by
    simp only [hX]
    rw [show U t - (U t + θ * (W t - U t)) = θ * (U t - W t) by ring, abs_mul, abs_of_nonneg hθ.1]
    nlinarith [hε t ht, abs_nonneg (U t - W t), hθ.1, hθ.2]
  set g : ℝ → C(Icc (0 : ℝ) T, ℝ) := fun θ => resC T hU + θ • (resC T hW - resC T hU) with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hgX : ∀ θ, g θ = resC T (hXc θ) := fun θ => by
    ext t; simp [hg, resC, hX]
  have hset : ∀ θ ∈ Icc (0 : ℝ) 1, (Alive (X θ) z' T ↔ (g θ, z') ∈ solSet hT (2 * δ)) := by
    intro θ hθ
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_, fun t ht => ?_⟩
      · show IsForwardSol (extIccPath hT (g θ)) z' T v
        rw [hgX]; exact (sol_resC hT (hXc θ)).2 hv
      · have a1 := near_of_sol hu hv hT le_rfl hδ hl (hXU θ hθ) hεδ he t ht
        have a2 := norm_sub_norm_le (u t) (v t)
        linarith [hl t ht]
    · rintro ⟨v, hv, -⟩
      change IsForwardSol (extIccPath hT (g θ)) z' T v at hv
      rw [hgX] at hv
      exact ⟨v, (sol_resC hT (hXc θ)).1 hv⟩
  have hcl : IsClosed ({θ | (g θ, z') ∈ solSet hT (2 * δ)} ∩ Icc 0 1) :=
    ((isClosed_solSet hT (show 0 < 2 * δ by linarith)).preimage
      (hgc.prodMk continuous_const)).inter isClosed_Icc
  have h0 : (0 : ℝ) ∈ {θ | (g θ, z') ∈ solSet hT (2 * δ)} := by
    refine (hset 0 ⟨le_rfl, zero_le_one⟩).1 ?_
    have hX0 : X 0 = U := by funext t; simp [hX]
    rw [hX0]
    refine InteractingSLE.ZhanGT4.exists_isForwardSol_near hU hu (δ := 2 * δ) (by linarith)
      (fun r hr => by linarith [hl r hr]) ?_
    have a1 : Real.exp (2 / (2 * δ) ^ 2 * T) ≤ Real.exp (2 / δ ^ 2 * T) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hT)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg δ])
    rw [norm_sub_rev]
    refine lt_of_le_of_lt ?_ he
    unfold cmpErr
    have a2 := mul_le_mul_of_nonneg_left a1 (norm_nonneg (z - z'))
    have a3 := mul_nonneg hε0 (Real.exp_pos (2 / δ ^ 2 * T)).le
    nlinarith
  have hall := hcl.Icc_subset_of_forall_exists_gt h0 (fun θ hθ θ₂ hθ₂ => by
    have hθI : θ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hθ.2
    obtain ⟨v, hv⟩ := (hset θ hθI).2 hθ.1
    have hpos : 0 < (fwdMap (X θ) T z').im := by
      rw [QuantumZipper.fwdMap_eq (hXc θ) hz' hv ⟨hT, le_rfl⟩]
      exact (QuantumZipper.im_isForwardSol_le (hXc θ) hz' hv).2 T ⟨hT, le_rfl⟩
    set m := (fwdMap (X θ) T z').im with hm
    set E := Real.exp (8 * T / m ^ 2) with hE
    have hE0 : 0 < E := Real.exp_pos _
    set d := m / (4 * E * (ε + 1)) with hd
    have hd0 : 0 < d := by positivity
    have hθlt : θ < min (min θ₂ 1) (θ + d) := lt_min (lt_min hθ₂ hθ.2.2) (by linarith)
    set θ' := min (min θ₂ 1) (θ + d) with hθ'
    have hθ'1 : θ' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hθ'd : θ' - θ ≤ d := by linarith [min_le_right (min θ₂ 1) (θ + d)]
    refine ⟨θ', ?_, hθlt, (min_le_left _ _).trans (min_le_left _ _)⟩
    refine (hset θ' ⟨hθI.1.trans hθlt.le, hθ'1⟩).1 ?_
    refine (QuantumZipper.fwdMap_driver_stability (hXc θ) (hXc θ') hz' (ε := d * (ε + 1)) hT
      ⟨v, hv⟩ (fun r hr => ?_) ?_).1
    · simp only [hX]
      rw [show U r + θ * (W r - U r) - (U r + θ' * (W r - U r)) = (θ' - θ) * (U r - W r) by ring,
        abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul hθ'd (by linarith [hε r hr]) (abs_nonneg _) hd0.le
    · show d * (ε + 1) * E < m / 2
      have : d * (ε + 1) * E = m / 4 := by rw [hd]; field_simp
      rw [this]; linarith)
  have h1 := (hset 1 ⟨zero_le_one, le_rfl⟩).2 (hall ⟨zero_le_one, le_rfl⟩)
  have hX1 : X 1 = W := by funext t; simp [hX]
  rwa [hX1] at h1

/-- **Stability of the flow in the driver** on the closed half-plane. -/
theorem transfer {U W : ℝ → ℝ} (hU : Continuous U) (hW : Continuous W) {z : ℂ} {T δ ε : ℝ}
    {u : ℝ → ℂ} (hz : 0 ≤ z.im) (hu : IsForwardSol U z T u) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hl : ∀ t ∈ Icc (0 : ℝ) T, 4 * δ ≤ ‖u t‖) (hε : ∀ t ∈ Icc (0 : ℝ) T, |U t - W t| ≤ ε)
    (hεδ : ε ≤ δ) (he : cmpErr δ T 0 ε < 2 * δ) :
    ∃ v, IsForwardSol W z T v ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖u t - v t‖ ≤ cmpErr δ T 0 ε := by
  have he' : cmpErr δ T ‖z - z‖ ε < 2 * δ := by rwa [sub_self, norm_zero]
  have hal : Alive W z T := by
    set zn : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I with hzn
    have hlim : Tendsto zn atTop (𝓝 z) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
        have := (continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.mul_const I
      have h2 := (tendsto_const_nhds (x := z)).add h1
      rwa [add_zero] at h2
    have hznH : ∀ n, zn n ∈ H := fun n => by
      show 0 < (zn n).im
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      simp only [hzn, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith
    have hev : ∀ᶠ n in atTop, cmpErr δ T ‖z - zn n‖ ε < 2 * δ := by
      have hc : Continuous fun w : ℂ => cmpErr δ T ‖z - w‖ ε := by
        unfold cmpErr; fun_prop
      exact ((hc.tendsto z).comp hlim).eventually (gt_mem_nhds he')
    have hmem : ∀ᶠ n in atTop, (resC T hW, zn n) ∈ solSet hT (2 * δ) := by
      filter_upwards [hev] with n hn
      obtain ⟨v, hv⟩ := alive_H hU hW hu hT hδ hl hε hεδ hn (hznH n)
      refine ⟨v, (sol_resC hT hW).2 hv, fun t ht => ?_⟩
      have a1 := near_of_sol hu hv hT le_rfl hδ hl hε hεδ hn t ht
      have a2 := norm_sub_norm_le (u t) (v t)
      linarith [hl t ht]
    have hfin : (resC T hW, z) ∈ solSet hT (2 * δ) :=
      (isClosed_solSet hT (show 0 < 2 * δ by linarith)).mem_of_tendsto
        (tendsto_const_nhds.prodMk_nhds hlim) hmem
    obtain ⟨v, hv, -⟩ := hfin
    exact ⟨v, (sol_resC hT hW).1 hv⟩
  obtain ⟨v, hv⟩ := hal
  refine ⟨v, hv, fun t ht => ?_⟩
  have := near_of_sol hu hv hT le_rfl hδ hl hε hεδ he' t ht
  rwa [sub_self, norm_zero] at this

end IGBlueprint.Lib.N5_4Fin
