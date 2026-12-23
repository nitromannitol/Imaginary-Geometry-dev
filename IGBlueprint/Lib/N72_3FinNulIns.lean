import IGBlueprint.Lib.N72_3FinNulZip
import IGBlueprint.Lib.N72_3FinNulSum
import IGBlueprint.Lib.N37_4FinBnkRadA
import IGBlueprint.Lib.N23_1FinFold
import IGBlueprint.Lib.N38_6FinBack

/-!
# Node 72.3, `NullStep`: a split point inside the disc

`rise`: after the time of a split point inside the disc the path does not touch the circle of the inverse map for a short time. `ins_gap`: the backward
curve of the split point is a gap which follows the flow and opens at an end. `ins_zn`: so at a short time later its value is a value of `Zn`.
`null_fwd`: the flow carries null sets to null sets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib RadSew IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin

variable {W : Angle} {w g g' : ℝ → ℝ} {s s' τ T : ℝ}

theorem bd_trace (hA : AllGen W) (s : ℝ≥0) (x : ℝ) : radialInv W s (cis x) ∈ traceSet W s := by
  have hcl : cis x ∈ closure D := N20_2.mem_closure_D (norm_cis x)
  have hD : cis x ∉ D := fun h => by
    have := mem_ball_zero_iff.1 h
    rw [norm_cis] at this; exact lt_irrefl _ this
  exact frontier_subset_traceSet (hA.gen0 s) hA.tip0.continuousOn
    ⟨N37_4Fin.rad_cl hA s hcl, fun h => N37_4Fin.rad_off hA s hcl hD (interior_subset h)⟩

/-- The tip, read at an earlier time. -/
theorem tip_back (hA : AllGen W) {u T : ℝ≥0} (huT : u ≤ T) {y x : ℝ} (h : coverStep W u T y = (x : ℂ)) :
    radialInv W T (cis y) = radialInv W u (cis x) := by
  have h1 := coverInv_step hA huT (z := (y : ℂ)) (by simp)
  have e : ∀ (t : ℝ≥0) (x : ℝ), Complex.exp (Complex.I * radialCoverInv W t x) = radialInv W t (cis x) := fun t x => by
    rw [(N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.1 _ (by simp), cis_eq_exp]
  rw [← e, ← e, h1, h]

theorem tip_cis (W : Angle) (t : ℝ≥0) (k : ℤ) : radialInv W t (cis (W t + 2 * π * k)) = radialTip W t := by
  have : cis (W t + 2 * π * k) = cis (W t) := by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    push_cast; ring
  rw [this]; rfl

/-- **After the time of a split point inside the disc the path stays off the circle of the inverse map for a short time.** -/
theorem rise (hA : AllGen W) {q s t T : ℝ≥0} (hqs : q < s) (hst : s < t) (htT : t < T) (hc : radialTip W s ∉ circle)
    (hu : ∀ u ≤ T, radialTip W u = radialTip W s → u = s) (hsep : ∀ u ∈ Ico q s, ∀ v ∈ Ioc s t, radialTip W u ≠ radialTip W v) :
    ∃ v > s, v ≤ t ∧ ∀ σ : ℝ≥0, s < σ → σ ≤ v → 0 < (coverStep W s σ (W σ)).im := by
  have hz : radialTip W s ∉ traceSet W q := by
    rintro (h | ⟨u, hu', h⟩)
    · exact hc h
    · exact absurd (hu u (hu'.2.trans (hqs.le.trans (hst.le.trans htT.le))) h) (hu'.2.trans_lt hqs).ne
  have hn : ∀ᶠ σ in 𝓝 s, radialTip W σ ∈ (traceSet W q)ᶜ :=
    hA.tip0.continuousAt.eventually_mem ((isClosed_traceSet hA.tip0.continuousOn).isOpen_compl.mem_nhds hz)
  obtain ⟨v, hv, hvn⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((hn.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hst))
  refine ⟨v, hv, (hvn ⟨hv, le_rfl⟩).2.2, fun σ h1 h2 => ?_⟩
  obtain ⟨h3, -, h4⟩ := hvn ⟨h1, h2⟩
  refine lt_of_le_of_ne (coverStep_im hA (by simp)) fun h0 => ?_
  have h5 : coverStep W s σ (W σ) = ((coverStep W s σ (W σ)).re : ℂ) := Complex.ext (by simp) (by simpa using h0.symm)
  have h6 : radialTip W σ = _ := tip_back hA h1.le h5
  have h7 := bd_trace hA s (coverStep W s σ (W σ)).re
  rw [← h6] at h7
  rcases h7 with h7 | ⟨u, hu', h7⟩
  · exact h3 (Or.inl h7)
  · rcases lt_or_ge u q with h8 | h8
    · exact h3 (Or.inr ⟨u, ⟨zero_le, h8.le⟩, h7⟩)
    · rcases hu'.2.eq_or_lt with h9 | h9
      · rw [h9] at h7
        exact h1.ne' (hu σ (h4.trans htT.le) h7.symm)
      · exact hsep u ⟨h8, h9⟩ σ ⟨h1, h4⟩ h7

/-- **The backward curve of a split point inside the disc.** -/
theorem ins_gap (hA : AllGen W) {T : ℝ≥0} {y : ℝ} (hy : y - W T ∈ Ioo 0 (2 * π)) {s : ℝ≥0} (hsT : s < T) (hs : radialTip W s = radialInv W T (cis y))
    (hc : radialTip W s ∉ circle) (hu : ∀ u ≤ T, radialTip W u = radialTip W s → u = s) :
    Gu (nz W) s T (cg W T y) ∧ (cg W T y s = 0 ∨ cg W T y s = 2 * π) := by
  have hof : ∀ u ≤ T, ¬ Off W T y u → u = s := fun u huT h => by
    unfold Off at h
    push Not at h
    obtain ⟨k, hk⟩ := h
    refine hu u huT ?_
    rw [hs, tip_back hA huT hk, tip_cis]
  have h1 : ∀ u : ℝ≥0, s < u → u ≤ T → Off W T y u := fun u h1 h2 => by
    by_contra h; exact h1.ne' (hof u h2 h)
  have hG := gu_of_free hA hy h1
  refine ⟨hG, ?_⟩
  have hs' : (s : ℝ) < T := NNReal.coe_lt_coe.2 hsT
  have hcl : cg W T y s ∈ Icc 0 (2 * π) := by
    have : (𝓝[Ioo (s : ℝ) T] (s : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hs']; infer_instance
    exact isClosed_Icc.mem_of_tendsto (((hG.1 s ⟨le_rfl, hs'.le⟩).mono Ioo_subset_Icc_self).tendsto)
      (eventually_mem_nhdsWithin.mono fun u hu => Ioo_subset_Icc_self (hG.2.1 u ⟨hu.1, hu.2.le⟩))
  have him := free_real hA h1 s le_rfl hsT.le
  by_contra! hne
  have hin : cg W T y s ∈ Ioo 0 (2 * π) := ⟨lt_of_le_of_ne hcl.1 hne.1.symm, lt_of_le_of_ne hcl.2 hne.2⟩
  have hoff : Off W T y s := fun k hk => by
    have h5 : cg W T y s = 2 * π * k := by unfold cg; rw [Real.toNNReal_coe, hk, Complex.ofReal_re]; ring
    rw [h5] at hin
    have h6 : (0 : ℝ) < k := by have := hin.1; have := Real.pi_pos; by_contra! h; nlinarith
    have h7 : (k : ℝ) < 1 := by have := hin.2; have := Real.pi_pos; by_contra! h; nlinarith
    have h8 : 0 < k := by exact_mod_cast h6
    have h9 : k < 1 := by exact_mod_cast h7
    omega
  -- no meeting at all, so the value is on the circle
  have h2 : ∀ u : ℝ≥0, u ≤ T → Off W T y u := fun u huT => by
    by_contra h; exact h (hof u huT h ▸ hoff)
  have h3 : (coverStep W 0 T y).im = 0 := free_real hA (s := 0) (fun u _ => h2 u) 0 le_rfl zero_le
  have h4 : coverStep W 0 T y = ((coverStep W 0 T y).re : ℂ) := Complex.ext (by simp) (by simpa using h3)
  have h5 := tip_back hA (zero_le (a := T)) h4
  have h6 := bd_trace hA 0 (coverStep W 0 T y).re
  rw [← h5, ← hs] at h6
  rcases h6 with h6 | ⟨u, hu', h6⟩
  · exact hc h6
  · have h7 : u = 0 := le_antisymm hu'.2 hu'.1
    have h8 := hu u (hu'.2.trans zero_le) h6
    rw [h7] at h8
    refine hc ?_
    rw [← h8, N38_6Fin.tip_zero hA]
    exact mem_sphere_zero_iff_norm.2 (norm_cis _)

end IGBlueprint.Lib.N72_3Fin
