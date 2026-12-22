import IGBlueprint.Lib.N27_4_DiskCode
import IGBlueprint.Lib.N27_4_CoverDefs
import IGBlueprint.Lib.N27_4_DiskAtlas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem live_of_patch {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin}
    (j : LocalRecSpec p) {W : Set ℂ} (hw : IsPreconnected W) (hsub : W ⊆ j.D.ball)
    (hpole : rotPole j.D (pythUnit j.u) ∈ closure W)
    (hmiss : (∀ z ∈ W, z ∉ (fun v => value ((Ψ w).1.run v)) '' Icc 0 1 ∪ (fun v => value ((Ψ w).2.run v)) '' Icc 0 (localRec_tRec Ψ j w))) :
    MapsTo (diskCode j) W (H \ fillH (localRec_Kpre Ψ j w)) := by
  have hrad : 0 < (j.D.rad : ℝ) := j.hDv.1
  have hδ : 0 < (j.D.δ : ℝ) := j.hDv.2.1
  have hu : ‖pythUnit j.u‖ = 1 := norm_pythUnit j.u
  have hcode := disk_code j
  set K : Set ℂ := localRec_Kpre Ψ j w with hK
  have hKc : IsClosed K := (localRec_Kpre_isCompact (Ψ := Ψ) j w).isClosed
  set S : Set ℂ := diskCode j '' W with hS
  have hne_pole : ∀ z ∈ j.D.ball, z ≠ rotPole j.D (pythUnit j.u) := by
    intro z hz h
    have h1 : dist (rotPole j.D (pythUnit j.u)) j.D.center < (j.D.rad : ℝ) := h ▸ hz
    rw [rotPole, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, mul_one,
      Complex.norm_ratCast, abs_of_pos hrad] at h1
    exact lt_irrefl _ h1
  have hSH : S ⊆ H \ K := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hcode.2.1.mapsTo (hsub hz), fun hmem => ?_⟩
    obtain ⟨y, ⟨c, ⟨⟨y', hy', hce⟩, htr⟩, hcy⟩, he⟩ := hmem
    have hyy : y' = y := by rw [← hcy, ← hce]; rfl
    subst hyy
    have hyp : y' ≠ rotPole j.D (pythUnit j.u) := by
      intro h
      exact hy'.2 (by rw [h]; exact mem_ball_self hδ)
    have h1 := rotMobiusHToDisk_rotMobiusDiskToH j.hDv hu (hne_pole z (hsub hz))
    have h2 := rotMobiusHToDisk_rotMobiusDiskToH j.hDv hu hyp
    have h3 : y' = z := by
      rw [← h2, he]; exact h1
    subst h3
    refine hmiss y' hz ?_
    rw [← hce] at htr
    rcases htr with ⟨v, hv, hve⟩ | ⟨v, hv, hve⟩
    · exact Or.inl ⟨v, hv, by change value ((Ψ w).1.run v) = y'; rw [hve]; rfl⟩
    · exact Or.inr ⟨v, hv, by change value ((Ψ w).2.run v) = y'; rw [hve]; rfl⟩
  have hSpc : IsPreconnected S := hw.image _ (hcode.1.continuousOn.mono hsub)
  have hSub : ¬ Bornology.IsBounded S := by
    intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    set wn : ℂ → ℂ := fun z =>
      (rotToNorth j.D (pythUnit j.u) z - j.D.center) / (((j.D.rad : ℝ) : ℂ) * Complex.I) with hwn
    have hwnc : Continuous wn := by
      rw [hwn]; unfold rotToNorth; fun_prop
    have hcl : IsClosed {z | ‖1 + wn z‖ ≤ M * ‖1 - wn z‖} :=
      isClosed_le (continuous_norm.comp (continuous_const.add hwnc))
        (continuous_const.mul (continuous_norm.comp (continuous_const.sub hwnc)))
    have hWs : W ⊆ {z | ‖1 + wn z‖ ≤ M * ‖1 - wn z‖} := by
      intro z hz
      have h1 := hM (mem_image_of_mem (diskCode j) hz)
      rw [mem_closedBall_zero_iff] at h1
      have h2 : diskCode j z = Complex.I * ((1 + wn z) / (1 - wn z)) := by
        simp only [diskCode, rotMobiusDiskToH, mobiusDiskToH, hwn, Complex.ofReal_ratCast]
      have h3 : ‖wn z‖ < 1 := by
        rw [hwn]
        simp only
        rw [norm_div, norm_rotToNorth_sub j.D hu, norm_mul, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_of_nonneg hrad.le, div_lt_one hrad, ← dist_eq_norm]
        exact hsub hz
      have h4 : 0 < ‖1 - wn z‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro h
        rw [← h, norm_one] at h3
        exact lt_irrefl _ h3
      rw [h2, norm_mul, Complex.norm_I, one_mul, norm_div, div_le_iff₀ h4] at h1
      exact h1
    have h5 := closure_minimal hWs hcl hpole
    have h6 : wn (rotPole j.D (pythUnit j.u)) = 1 := by
      rw [hwn]
      simp only
      rw [rotToNorth_pole j.D hu, SepDisk.northPole, add_sub_cancel_left,
        Complex.ofReal_ratCast]
      refine div_self (mul_ne_zero ?_ Complex.I_ne_zero)
      rw [← Complex.ofReal_ratCast]; exact Complex.ofReal_ne_zero.2 hrad.ne'
    rw [mem_setOf_eq, h6, sub_self, norm_zero, mul_zero] at h5
    norm_num at h5
  intro z hz
  have hzS : diskCode j z ∈ S := mem_image_of_mem _ hz
  refine ⟨(hSH hzS).1, fun hf => ?_⟩
  have h1 := hf.2
  rw [hKc.closure_eq] at h1
  rcases h1 with h1 | h1
  · exact (hSH hzS).2 h1
  · exact hSub (h1.subset (hSpc.subset_connectedComponentIn hzS hSH))

end IGBlueprint.Lib.N27_4
