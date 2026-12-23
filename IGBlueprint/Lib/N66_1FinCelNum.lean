import IGBlueprint.Lib.N47_2FinLawInh
import IGBlueprint.Lib.N47_2FinSliPer
import IGBlueprint.Lib.N59_1FinTrkCln

/-!
# Node 66.1, the cells: two lemmas on the line

`frontier_fin`: an open set of positive numbers has finitely many boundary points if finitely many of its components end inside.
`side_of_reading`, `bd_of_reading`: a flow line of the colour `s` runs along the line only on the side `s`, and the outward data of a branching word are there in the range of
the data of a cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value)

/-- The right ends of the components of `J` in `(0, ∞)`. -/
def ends (J : Set ℝ) : Set ℝ := {e | 0 < e ∧ e ∉ J ∧ ∃ a, 0 ≤ a ∧ a < e ∧ Ioo a e ⊆ J}

theorem comp_end {J : Set ℝ} (hJ : IsOpen J) {x z : ℝ} (hx : x ∈ J) (h0 : 0 < x) (hxz : x < z) (hz : z ∉ J) : ∃ e ∈ ends J, x < e ∧ e ≤ z := by
  set S : Set ℝ := Icc x z ∩ Jᶜ
  have hS : IsClosed S := isClosed_Icc.inter hJ.isClosed_compl
  have hne : S.Nonempty := ⟨z, ⟨hxz.le, le_rfl⟩, hz⟩
  have hbd : BddBelow S := ⟨x, fun y hy => hy.1.1⟩
  have h1 := hS.csInf_mem hne hbd
  have h2 : x < sInf S := lt_of_le_of_ne h1.1.1 fun e => h1.2 (e ▸ hx)
  refine ⟨sInf S, ⟨h0.trans h2, h1.2, x, h0.le, h2, fun y hy => ?_⟩, h2, h1.1.2⟩
  by_contra hn
  exact absurd (csInf_le hbd ⟨⟨hy.1.le, hy.2.le.trans h1.1.2⟩, hn⟩) (not_le.2 hy.2)

theorem frontier_fin {J : Set ℝ} (hJ : IsOpen J) (hE : (ends J).Finite) : (frontier J ∩ Ioi 0).Finite := by
  have h1 : ((frontier J ∩ Ioi 0) \ ends J).Finite := by
    set N := (frontier J ∩ Ioi 0) \ ends J
    have hnot : ∀ x ∈ N, x ∉ J := fun x hx h => hx.1.1.2 (by rwa [hJ.interior_eq])
    have key : ∀ x ∈ N, ∀ z ∈ N, x < z → ∃ e ∈ ends J, x < e ∧ e < z := fun x hx z hz hxz => by
      have h2 : ({e ∈ ends J | e < x}).Finite := hE.subset fun _ h => h.1
      have h3 : {e ∈ ends J | e < x}ᶜ ∩ Iio z ∩ Ioi 0 ∈ 𝓝 x :=
        inter_mem (inter_mem (h2.isClosed.isOpen_compl.mem_nhds fun h => lt_irrefl _ h.2) (Iio_mem_nhds hxz)) (Ioi_mem_nhds hx.1.2)
      obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhds_iff.1 h3
      rw [Real.ball_eq_Ioo] at h4
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hx.1.1.1 δ hδ
      rw [Real.dist_eq, abs_lt] at hyd
      have hy4 := h4 (show y ∈ Ioo (x - δ) (x + δ) from ⟨by linarith [hyd.2], by linarith [hyd.1]⟩)
      rcases lt_trichotomy y x with h | h | h
      · obtain ⟨e, he, h5, h6⟩ := comp_end hJ hy hy4.2 h (hnot x hx)
        have h7 : e < x := lt_of_le_of_ne h6 fun h => hx.2 (h ▸ he)
        exact absurd ⟨he, h7⟩ (h4 (show e ∈ Ioo (x - δ) (x + δ) from ⟨by linarith [hyd.2], by linarith⟩)).1.1
      · exact absurd (h ▸ hy) (hnot x hx)
      · obtain ⟨e, he, h5, h6⟩ := comp_end hJ hy hy4.2 hy4.1.2 (hnot z hz)
        exact ⟨e, he, h.trans h5, lt_of_le_of_ne h6 fun h => hz.2 (h ▸ he)⟩
    have hfin : ∀ x : ℝ, ({e ∈ ends J | e < x}).Finite := fun x => hE.subset fun _ h => h.1
    refine Set.Finite.of_finite_image (f := fun x => ({e ∈ ends J | e < x}).ncard) ((finite_Iic (ends J).ncard).subset ?_) ?_
    · rintro _ ⟨x, -, rfl⟩
      exact ncard_le_ncard (fun _ h => h.1) hE
    · refine StrictMonoOn.injOn fun x hx z hz hxz => ?_
      obtain ⟨e, he, h2, h3⟩ := key x hx z hz hxz
      refine ncard_lt_ncard ⟨fun a ha => ⟨ha.1, ha.2.trans hxz⟩, fun h => ?_⟩ (hfin z)
      exact absurd (h ⟨he, h3⟩).2 (not_lt.2 h2.le)
  exact (h1.union hE).subset fun x hx => (em (x ∈ ends J)).elim Or.inr fun h => Or.inl ⟨hx, h⟩

/-! ### The reading -/

variable {K : ℝ} {w : Word} {s σ : Side} {y : ℝ}

theorem outer_abs (hK : 4 < K) (hw : w.branching K) (hy : y ∉ (w.outerSteps K).changes) : |(w.outerSteps K).value y| < lam K * (K / 2 - 1) := by
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  have h0 : y ≠ 0 := fun e => hy (by rw [e]; exact Finset.mem_insert_self _ _)
  obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or h0
  have h1 := N47_2Fin.outer_value (K := K) hw.1.1 hs hy
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  have h3 := hw.1.2 s.opp |y|⁻¹ (inv_nonneg.2 (abs_nonneg _))
  have h4 := hw.2 s.opp |y|⁻¹ (inv_nonneg.2 (abs_nonneg _))
  have h5 : |(w.outerSteps K).value y| = |s.sign * (w.outerSteps K).value y| := by cases s <;> simp [Side.sign]
  rw [h5, h1, h2, abs_lt]
  unfold crit
  constructor <;> nlinarith

/-- **The side and the range from the reading.** -/
theorem bd_of_reading (hK : 4 < K) (hw : w.branching K) (hy : y ∉ (w.outerSteps K).changes)
    (h : (clean (w.outerSteps K)).reading (dual K) s.θ σ y ≤ -2) :
    σ = s ∧ -(lam K * (crit K + 3)) < s.sign * (w.outerSteps K).value y ∧ s.sign * (w.outerSteps K).value y ≤ -lam K := by
  obtain ⟨c1, c2, c3⟩ := N47_2Fin.consts hK
  have hd : dual K * K = 16 := by unfold dual; field_simp
  have h1 := outer_abs hK hw hy
  unfold Steps.reading at h
  rw [clean_value (N47_2FinLaw.outer_valid K w) hy] at h
  set v := (w.outerSteps K).value y
  have h2 : σ.sign * (v + s.θ * chi (dual K)) ≤ -lam (dual K) := by
    have h3 : σ.sign * (v + s.θ * chi (dual K)) / lam (dual K) ≤ -1 := by linarith
    rwa [div_le_iff₀ c3, neg_one_mul] at h3
  have h4 : s.θ * chi (dual K) = -s.sign * ((2 - dual K / 2) * lam (dual K) / 2) := by rw [← c2]; unfold Side.θ; ring
  have h5 : lam K * (K / 2 - 1) = lam (dual K) * (2 - dual K / 4) := by rw [c1]; linear_combination (lam (dual K) / 8) * hd
  have h6 : lam K * (crit K + 3) = lam K * (K / 2 - 1) := by unfold crit; ring
  rw [h4] at h2
  rw [h5, abs_lt] at h1
  rw [h6, h5]
  cases s <;> cases σ <;> simp only [Side.sign] at h2 ⊢
  · exact ⟨trivial, by linarith [h1.2], by rw [c1]; nlinarith⟩
  · exfalso; nlinarith [h1.1]
  · exfalso; nlinarith [h1.2]
  · exact ⟨trivial, by linarith [h1.1], by rw [c1]; nlinarith⟩

end IGBlueprint.Lib.N66_1Fin
