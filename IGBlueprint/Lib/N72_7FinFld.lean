import IGBlueprint.Lib.N72_7FinFldBnd
import IGBlueprint.Lib.N72_5FinWlk
import IGBlueprint.Lib.N72_3FinRnn
import IGBlueprint.Lib.N72_3FinNulDefs
import IGBlueprint.Lib.N49_3FinMrk
import IGBlueprint.Lib.N72_8FinSrtBan

/-!
# Node 72.7: `DenseStep`

The profile `prz` of 72.8 has the mark `c` at the driver and a closing of weight 0. `free_le`: while a point of the circle is free the path is before the collision of
this profile. `walkStep` of 72.5 gives bands of the lifted past at a dense set of times before the collision, and `thru_of` makes `Thru` of them. This is a property of
the driver only, so it passes to the path with the mark `c` alone (`to_path`, `drop_four`; the end is an ADAPTED COPY of the end of `banks_zero` of 72.8).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fld

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_3Fin (Fit rad T Sol Sound ae_all ae_marks all_offset gap_i0 gap_i1 i0 i1 marginal to_path hK0 used72)
open IGBlueprint.Lib.N72_7Fin.Flk (Free Thru Dense DenseStep)
open IGBlueprint.Lib.N72_8Fin.Srt (prz prz_c prz_good prz_word mk4 rc0 rc0_legal drop_four)

variable {p : ConeProfile} {r : Radial} {s t : ℝ≥0} {φ : ℝ}

/-- A free point was free before. -/
theorem free_anti (hst : s ≤ t) (h : Free r t φ) : Free r s φ :=
  ⟨closure_mono (N20_2.radialDomain_anti hst) h.1, fun ⟨u, hu, e⟩ => h.2 ⟨u, ⟨hu.1, hu.2.trans hst⟩, e⟩⟩

/-- **While a point of the circle is free the path is before the collision.** -/
theorem free_le (hp : Fit p) : ∀ᵐ r ∂rad p, ∀ t φ, Free r t φ → t ≤ T p r := by
  have h0 := ae_all used72 hp
  filter_upwards [h0, ae_marks hp (h0.mono fun r h => h.2.life)] with r ⟨hs, hd⟩ hm t φ hφ
  obtain ⟨B, hrun⟩ := hs.run
  have hg : ∀ i, r.gap (N72_3Fin.markedWord p) i = fun t => r.V i.val t - r.W t := fun i => funext fun t => by
    unfold Radial.gap; rw [all_offset, add_zero]
  have hv : ∀ i, r.V i.val 0 = (N72_3Fin.markedWord p).gap i := fun i => by
    have := hs.gap_init i
    rw [hg] at this; simp only [hs.init.1, sub_zero] at this; exact this
  have hM : N49_3Fin.Marks2 r.W (r.V (i0 p).val) (r.V (i1 p).val) := by
    refine ⟨hs.contV _, hs.contV _, ?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [hv, gap_i0, hs.init.1]
    · rw [hv, gap_i1, hs.init.1]; unfold fullTurn; ring
    · have := hrun.mono (i0 p) (i1 p) t (Nat.zero_le _); rw [hg, hg] at this; linarith
    · have := (hrun.mem (i0 p) t).1; rw [hg] at this; linarith
    · have := (hrun.mem (i1 p) t).2; rw [hg] at this; linarith
    · have := (hm (i0 p) t).1; rwa [hg] at this
    · have := (hm (i1 p) t).1; rwa [hg] at this
    · rw [(hm (i0 p) t).2, hg, hs.init.2]
    · rw [(hm (i1 p) t).2, hg, hs.init.2]
  have he : r.V (i0 p).val (T p r) = r.V (i1 p).val (T p r) := by
    have key : r.gap (N72_3Fin.markedWord p) (i0 p) (T p r) = r.gap (N72_3Fin.markedWord p) (i1 p) (T p r) := by
      rcases hd.time with h | h
      · exact (h _).trans (h _).symm
      · exact (h _).trans (h _).symm
    rw [hg, hg] at key; exact sub_left_injective key
  by_contra hlt
  have h1 := free_anti (not_le.1 hlt).le hφ
  exact N49_3Fin.endStep _ _ _ hd.gen hM _ he (r.W 0 + 2 * π * φ) ⟨fun u hu e => h1.2 ⟨u, ⟨bot_le, hu⟩, e⟩, h1.1⟩

/-- The property, of the driver only. -/
def Den (W : Angle) : Prop := ∀ (φ : ℝ) (s t : ℝ≥0), s < t → Free ⟨W, 0, 0⟩ t φ → ∃ v ∈ Ioo s t, Thru ⟨W, 0, 0⟩ v

theorem den_rad (h42 : N72_2Fin.Open42_2L) (hp : Fit p) : ∀ᵐ r ∂rad p, Den r.W := by
  refine to_path hp (A := fun r => Den r.W) ?_
  have h1 := N72_5Fin.walkStep h42 p hp (fun _ _ => univ) fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _
  have h2 : ∀ᵐ x ∂N72_3Fin.markedLaw p, (∀ t φ, Free x.1 t φ → t ≤ T p x.1) ∧ Sound p x.1 := by
    have h3 := (free_le hp).and ((ae_all used72 hp).mono fun _ h => h.2)
    rw [← marginal hp] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [h1, h2] with x hx ⟨hF, hd⟩ φ s t hst hφ
  obtain ⟨v, hv, X, W, hX, hE, -⟩ := hx s t hst (hF t φ hφ)
  exact ⟨v, hv, thru_of (r := x.1) ⟨hd.life, hd.valid, hd.zero, hd.cont⟩ hd.gen hd.seed hX hE (free_anti hv.2.le hφ)⟩

theorem prz_fit {K b c : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) : Fit (prz K b c) := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  refine ⟨prz_good hK hc, ?_, by rw [prz_c hK]; exact h2⟩
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  unfold ConeProfile.a₀
  rw [N72_3Fin.period_eq (show 0 < (prz K b c).K from hK0)]
  show (K - 4) * lam K / 2 ≤ (c + 2) * lam K
  unfold crit at h1
  nlinarith

/-- **Before a point of the circle is cut off, the times at which the lifted past has no dead end are dense.** -/
theorem denseStep (h42 : N72_2Fin.Open42_2L) : DenseStep := by
  intro _ K c μ hK h1 h2
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have hs : √K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
  have hp := prz_fit (b := μ * √K) hK h1 h2
  have h3 := den_rad h42 hp
  have hl := N72_2Fin.marked_legal hp.1 (by rw [prz_c hK]; exact hc)
  have e1 : -(prz K (μ * √K) c).b / √(prz K (μ * √K) c).K = μ := by
    show - -(μ * √K) / √K = μ
    rw [neg_neg, mul_div_cancel_right₀ _ hs]
  unfold rad at h3
  rw [e1, show (prz K (μ * √K) c).K = K from rfl, show N72_3Fin.markedWord (prz K (μ * √K) c) = mk4 c from prz_word hK] at h3
  rw [prz_word hK] at hl
  have h4 := drop_four hK0 hl hc h3
  have hd0 : ∀ i, (rc0 c).gap i = 0 := fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    show (0 - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - 0 = 0; push_cast; ring
  have ht : (rc0 c).total = c := N72_0Fin.Vis.one_total _ _ _
  have ho : N35_2Fin.ow (rc0 c) = .one 0 0 c := by unfold N35_2Fin.ow; rw [ht]; rfl
  have hc' : -2 < (rc0 c).total := by rw [ht]; exact hc
  have h6 := N35_2Fin.radial_ow_map (b := μ * √K) hK0 (rc0_legal hc).1 hd0 hc'
  rw [ho, mul_div_cancel_right₀ _ hs] at h6
  rw [h6] at h4
  have h5 := N35_2Fin.ae_ow (b := μ * √K) (d := rc0 c) hK0 hc'
  rw [ho, mul_div_cancel_right₀ _ hs] at h5
  filter_upwards [ae_of_ae_map (N35_2Fin.measurable_fus _).aemeasurable h4, h5] with r a1 a2 φ _ s t hst hφ
  rw [N35_2Fin.fus_eq _ a2.2] at a1
  exact a1 φ s t hst hφ

end IGBlueprint.Lib.N72_7Fin.Fld
