import IGBlueprint.Lib.N3_2OriginalRemoteGap
import IGBlueprint.Lib.N3_2ZhanDensity

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- All three inputs of the extended one-coordinate density factor
are bounded above and uniformly away from zero before choosing the
one-force sample. The upper estimates are the native hull-disc
driver, seed and real mapping-out bounds. -/
theorem exists_original_factor_parameters {K : Set ℂ} (hK : IsHPHull K)
    {p q r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hpK : Disjoint (ball (p:ℂ) r) K) (hqK : Disjoint (ball (q:ℂ) d) K)
    (hpq : p≠q) (Tm : ℝ) :
    ∃ l L : ℝ,0<l ∧ l≤L ∧
      ∀ {W V : ℝ→ℝ} {T : ℝ},Continuous W→0≤T→T≤Tm→
        ((W 0:ℝ):ℂ)∈closure K→fwdHull W T⊆K→IsSeedCoordinate W V T→
        (W 0<q ∧ q<p ∨ p<q ∧ q<W 0)→
        ∃ u : ℝ→ℂ,IsForwardSol W (p:ℂ) T u ∧
          ∀ t∈Icc 0 T,
          |W t-((u t).re+W t)|∈Icc l L ∧
          |V t-((u t).re+W t)|∈Icc l L ∧
          (deriv (fwdMap W t) p).re∈Icc l L := by
  obtain ⟨μ,β,γ,hμ,hβ,hγ,hlo⟩ := exists_original_one_seed_remote_gap hK hr hd hpK hqK hpq Tm
  obtain ⟨R,hR,hKR⟩ := exists_closedBall_of_isBounded hK.2.1
  let l := min 1 (min μ (min β γ))
  let L := 1+|p|+12*R
  have hl : 0<l := lt_min one_pos (lt_min hμ (lt_min hβ hγ))
  have hL : 1≤L := by dsimp [L];nlinarith [abs_nonneg p]
  refine ⟨l,L,hl,(min_le_left _ _).trans hL,?_⟩
  intro W V T hW hT hTm hW0 hsub hV hord
  obtain ⟨u,hu,hlow⟩ := hlo hW hT hTm hW0 hsub hV hord
  have hWT : |W 0|≤R := by
    have h := closure_minimal hKR isClosed_closedBall hW0
    simpa [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs] using h
  refine ⟨u,hu,?_⟩
  intro t ht
  have hKt := ((fwdHull_mono).1 ht.2).trans (hsub.trans hKR)
  have hu' := QuantumZipper.isForwardSol_restrict hu ht.1 ht.2
  have hP := (Complex.abs_re_le_norm (u t+W t-(0:ℝ))).trans
    (norm_sol_add_sub_le hW ht.1 (c:=0) hR hKt hu')
  simp only [Complex.ofReal_zero,sub_zero,Complex.add_re,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs] at hP
  have hWb : |W t|≤7*R := by simpa using
    abs_driver_sub_le hW hT (c:=0) hR (hsub.trans hKR) (by simpa using hWT) ht
  have hVb := hV.abs_le_of_hull_subset_ball hW hT hR (hsub.trans hKR) hWT ht
  obtain ⟨hμt,hDt,hβt,hγt⟩ := hlow t ht
  have habs : |W t-((u t).re+W t)|=|(u t).re| := by
    rw [show W t-((u t).re+W t)= -(u t).re by ring,abs_neg]
  have hlβ : l≤β := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlγ : l≤γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlμ : l≤μ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨⟨by rw [habs];exact hlβ.trans hβt,?_⟩,⟨hlγ.trans hγt,?_⟩,⟨hlμ.trans hμt,hDt.trans hL⟩⟩
  · calc
      |W t-((u t).re+W t)|≤|W t|+|((u t).re+W t)| := by simpa [sub_eq_add_neg] using abs_add_le (W t) (-((u t).re+W t))
      _≤L := by dsimp [L];linarith
  · calc
      |V t-((u t).re+W t)|≤|V t|+|((u t).re+W t)| := by simpa [sub_eq_add_neg] using abs_add_le (V t) (-((u t).re+W t))
      _≤L := by dsimp [L];linarith

/-- Compact bounds for the positive one-factor on its genuine
three-dimensional parameter rectangle. -/
theorem intermediate_one_factor_ext_compact_bounds (k ρ : ℝ) {l L : ℝ}
    (hl : 0<l) (hL : l≤L) :
    ∃ a b : ℝ,0<a ∧ ∀ x y d : ℝ,x∈Icc l L→y∈Icc l L→d∈Icc l L→
      a≤intermediateOneFactorExt k ρ x y d ∧ intermediateOneFactorExt k ρ x y d≤b := by
  let K : Set (ℝ×ℝ×ℝ) := Icc l L×ˢ(Icc l L×ˢIcc l L)
  let F (v : ℝ×ℝ×ℝ) := intermediateOneFactorExt k ρ v.1 v.2.1 v.2.2
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKn : K.Nonempty := ⟨(l,l,l),⟨le_rfl,hL⟩,⟨le_rfl,hL⟩,⟨le_rfl,hL⟩⟩
  have hF : ContinuousOn F K := by
    unfold F intermediateOneFactorExt
    have h1 : ContinuousOn (fun v : ℝ×ℝ×ℝ=>v.1^(-(k-6-ρ)/k)) K :=
      continuous_fst.continuousOn.rpow_const (fun v hv=>Or.inl (hl.trans_le hv.1.1).ne')
    have h2 : ContinuousOn (fun v : ℝ×ℝ×ℝ=>v.2.1^(-ρ*(k-6-ρ)/(2*k))) K :=
      (continuous_fst.comp continuous_snd).continuousOn.rpow_const
        (fun v hv=>Or.inl (hl.trans_le hv.2.1.1).ne')
    have h3 : ContinuousOn (fun v : ℝ×ℝ×ℝ=>v.2.2^((ρ+2)*(k-6-ρ)/(4*k))) K :=
      (continuous_snd.comp continuous_snd).continuousOn.rpow_const
        (fun v hv=>Or.inl (hl.trans_le hv.2.2.1).ne')
    exact (h1.mul h2).mul h3
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hKn hF
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn hKn hF
  have hpos : 0<F x := by
    unfold F intermediateOneFactorExt
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hl.trans_le hx.1.1) _)
      (Real.rpow_pos_of_pos (hl.trans_le hx.2.1.1) _)) (Real.rpow_pos_of_pos (hl.trans_le hx.2.2.1) _)
  exact ⟨F x,F y,hpos,fun u v d hu hv hd=>⟨hmin ⟨hu,hv,hd⟩,hmax ⟨hu,hv,hd⟩⟩⟩

end IGBlueprint.Lib.N3_2
