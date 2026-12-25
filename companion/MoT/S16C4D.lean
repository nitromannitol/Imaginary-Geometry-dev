import MoT.S16C4A
import MoT.S08S1A

/-!
# Piece 16.C4, part D: the ray is clocked by its line

`PlaneRay.path` has the clock `s ↦ log (s / (1 - s))` of the compactified line, and `Curve.run` differs from it by an increasing change of time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S16C4

open MoT.S13C0 (OnceDense)

/-- The path of a good ray is clocked by its line. -/
theorem clocked_path {e : PlaneRay} (h : N37_4Fin.Ln e) (hX : ∀ q : ℚ, e.X q ∈ Ioo 0 (2 * π)) : ∃ θ, Clocked e.tipLog e.path θ := by
  have hF : Continuous (N24_5.pathF e) := N24_5.continuous_pathF (N24_5.mem_regSet h.fine.gen (S12R4.tendsto_ray h))
  have hmid : ∀ s ∈ Ioo (0 : ℝ) 1, N24_5.pathF e s = pt (e.η (N29_5Fin.lt s)) := fun s hs => by
    unfold N24_5.pathF
    rw [ite_eq_right (not_le.2 hs.1), ite_eq_left hs.2]; rfl
  obtain ⟨χ, hχ⟩ := N28_4.run_param_of_noPause hF.continuousOn fun x y hxy hc => by
    have hxy' : (x : ℝ) < y := hxy
    obtain ⟨a, ha1, ha2⟩ := exists_between hxy'
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    have hA : a ∈ Ioo (0 : ℝ) 1 := ⟨x.2.1.trans_lt ha1, ha2.trans_le y.2.2⟩
    have hB : b ∈ Ioo (0 : ℝ) 1 := ⟨hA.1.trans hb1, hb2.trans_le y.2.2⟩
    obtain ⟨t, ht, hu⟩ := S08S1.once_dense_ray h hX (N29_5Fin.lt_strictMono hA hB hb1)
    obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt t
    have r1 := (N29_5Fin.lt_strictMono.lt_iff_lt hA hr).1 ht.1
    have r2 := (N29_5Fin.lt_strictMono.lt_iff_lt hr hB).1 ht.2
    have h1 : N24_5.pathF e a = N24_5.pathF e x := hc ⟨a, Ioo_subset_Icc_self hA⟩ ⟨ha1.le, ha2.le⟩
    have h2 : N24_5.pathF e r = N24_5.pathF e x := hc ⟨r, Ioo_subset_Icc_self hr⟩ ⟨(ha1.trans r1).le, (r2.trans hb2).le⟩
    have h3 := h1.trans h2.symm
    rw [hmid a hA, hmid r hr] at h3
    exact ht.1.ne (hu _ (OnePoint.coe_injective h3))
  have h0 : χ.symm 0 = 0 := χ.symm.map_bot
  have h1 : χ.symm 1 = 1 := χ.symm.map_top
  refine ⟨fun s => (χ.symm (projIcc 0 1 zero_le_one s) : ℝ), h.fine.line, h.below,
    continuous_subtype_val.comp (χ.symm.continuous.comp continuous_projIcc), fun s hs t ht hst => ?_, ?_, ?_, fun s hs => ?_⟩
  · show ((χ.symm _ : unitInterval) : ℝ) < (χ.symm _ : unitInterval)
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    exact χ.symm.lt_iff_lt.2 hst
  · show ((χ.symm _ : unitInterval) : ℝ) = 0
    rw [projIcc_left]; exact congrArg Subtype.val h0
  · show ((χ.symm _ : unitInterval) : ℝ) = 1
    rw [projIcc_right]; exact congrArg Subtype.val h1
  · show e.path.run (χ.symm _ : unitInterval) = _
    rw [projIcc_of_mem _ hs]
    refine (hχ _).trans ?_
    rw [χ.apply_symm_apply]
    show N24_5.pathF e s = _
    rcases N29_5Fin.Icc_cases hs with rfl | rfl | h2
    · rw [N29_5Fin.lineArc_zero, proj_neg]; unfold N24_5.pathF; simp
    · rw [N29_5Fin.lineArc_one, proj_one]; unfold N24_5.pathF; norm_num
    · rw [hmid s h2, proj_arc_mid h2, h.fine.exp]

/-- Almost surely whole-plane `SLE_k(w-2)` is clocked by a line below its translate, and points visited once are dense in time. -/
theorem ae_clocked {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ c ∂wpTrace k (w - 2) 0, (∃ L θ, Clocked L c θ) ∧ OnceDense c := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have h1 := S08C.ae_ln hp hk
  have h2 := N24_5.planeLaw_rayLaw hp
  rw [show (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at h1 h2
  have h2' : PlaneLaw k (w - 2) 0 (wpLaw k (w - 2) 0) := by simpa [Seed.μ] using h2
  have := h2'.1
  have h3 : ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ q : ℚ, a.X q ∈ Ioo 0 (2 * π) :=
    ae_all_iff.2 fun q => N28_1Fin.ae_interior hk0 (by linarith) h2' q
  have h := N76_7Fin.ae_path (S := {e : PlaneRay | ∃ L θ, Clocked L e.path θ}) (P := wpLaw k (w - 2) 0) (by
    filter_upwards [h1, h3, h2'.2.1] with e he hX hg
    exact ⟨⟨_, clocked_path he hX⟩, ⟨he.fine.gen, S12R4.tendsto_ray he⟩, hg.2.1⟩)
  have h4 := S08S1.onceDense_wp hk0 hk hw
  unfold wpTrace at h4 ⊢
  filter_upwards [h, h4] with c ⟨e, he, hec⟩ hc
  exact ⟨hec ▸ he, hc⟩

end MoT.S16C4
