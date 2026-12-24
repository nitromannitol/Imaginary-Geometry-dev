import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N72_4FinCst
import IGBlueprint.Lib.N72_4FinVizSqr
import IGBlueprint.Lib.N4_1Refl

/-!
# Node 72.4, part 6: the inverse chart at the corner

`Slt Ψ ρ`: `Ψ` maps the closed half disc of radius `ρ` at `0`, up to its flat side, into the closed half plane; it is real on `[-ρ, 0]`, the positive side may go into
the open half plane. `Slt.flt`: the image `V` of the open half disc is a window with the flat side `J = (Ψ(-ρ), Ψ 0)`. `Slt.inv`: the inverse `Θ` is a coordinate there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib

/-- The chart at the corner. -/
structure Slt (Ψ : ℂ → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : ContinuousOn Ψ {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ}
  inj : InjOn Ψ {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ}
  diff : DifferentiableOn ℂ Ψ {z | 0 < z.im ∧ ‖z‖ < ρ}
  up : ∀ z, 0 < z.im → ‖z‖ < ρ → 0 < (Ψ z).im
  real : ∀ s ∈ Icc (-ρ) 0, (Ψ ((s:ℝ):ℂ)).im = 0
  lt : (Ψ ((-ρ:ℝ):ℂ)).re < (Ψ ((0:ℝ):ℂ)).re

/-- The half disc with the left part of its diameter. -/
def cut (ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < ρ ∧ (z.im = 0 → z.re < 0)}

theorem cut_cases {ρ : ℝ} {z : ℂ} (hz : z ∈ cut ρ) : (0 < z.im ∧ ‖z‖ < ρ) ∨ ∃ s ∈ Ioo (-ρ) 0, z = ((s:ℝ):ℂ) := by
  rcases hz.1.lt_or_eq with h | h
  · exact .inl ⟨h, hz.2.1⟩
  · have e := real_of_im h.symm
    refine .inr ⟨z.re, ⟨?_, hz.2.2 h.symm⟩, e⟩
    have h1 := hz.2.1
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (abs_lt.1 h1).1

theorem real_cut {ρ s : ℝ} (hs : s ∈ Ioo (-ρ) 0) : ((s:ℝ):ℂ) ∈ cut ρ :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hs.1, by linarith [hs.1, hs.2]⟩, fun _ => by simpa using hs.2⟩

namespace Slt
variable {Ψ : ℂ → ℂ} {ρ : ℝ} (h : Slt Ψ ρ)
include h

omit h in
theorem cs : cut ρ ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ} := fun _ hz => ⟨hz.1, hz.2.1.le⟩

theorem rs {s : ℝ} (hs : s ∈ Icc (-ρ) 0) : ((s:ℝ):ℂ) ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ ρ} :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hs.1, by linarith [hs.2, h.pos]⟩⟩

theorem eq_re {s : ℝ} (hs : s ∈ Icc (-ρ) 0) : Ψ ((s:ℝ):ℂ) = (((Ψ ((s:ℝ):ℂ)).re : ℝ) : ℂ) := real_of_im (h.real s hs)

theorem mono : StrictMonoOn (fun s : ℝ => (Ψ ((s:ℝ):ℂ)).re) (Icc (-ρ) 0) := by
  have hc : ContinuousOn (fun s : ℝ => (Ψ ((s:ℝ):ℂ)).re) (Icc (-ρ) 0) :=
    Complex.continuous_re.comp_continuousOn (h.cont.comp Complex.continuous_ofReal.continuousOn fun s hs => h.rs hs)
  have hi : InjOn (fun s : ℝ => (Ψ ((s:ℝ):ℂ)).re) (Icc (-ρ) 0) := fun s hs t ht e => by
    have e' : (Ψ ((s:ℝ):ℂ)).re = (Ψ ((t:ℝ):ℂ)).re := e
    exact Complex.ofReal_injective (h.inj (h.rs hs) (h.rs ht) (by rw [h.eq_re hs, h.eq_re ht, e']))
  have h0 := h.pos
  refine (hc.strictMonoOn_of_injOn_Icc' (by linarith) hi).resolve_right fun h1 => ?_
  exact absurd h.lt (not_lt.2 (h1 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)).le)

/-- The flat side is the image of the left part of the diameter. -/
theorem side : (fun s : ℝ => (Ψ ((s:ℝ):ℂ)).re) '' Ioo (-ρ) 0 = Ioo (Ψ ((-ρ:ℝ):ℂ)).re (Ψ ((0:ℝ):ℂ)).re := by
  have h0 := h.pos
  have hc : ContinuousOn (fun s : ℝ => (Ψ ((s:ℝ):ℂ)).re) (Icc (-ρ) 0) :=
    Complex.continuous_re.comp_continuousOn (h.cont.comp Complex.continuous_ofReal.continuousOn fun s hs => h.rs hs)
  refine Subset.antisymm ?_ (intermediate_value_Ioo (by linarith) hc)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨h.mono ⟨le_rfl, by linarith⟩ ⟨hs.1.le, hs.2.le⟩ hs.1, h.mono ⟨hs.1.le, hs.2.le⟩ ⟨by linarith, le_rfl⟩ hs.2⟩

omit h in
theorem open_half : IsOpen {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_norm continuous_const)

omit h in
theorem hs : {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ} := fun _ hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩

/-- The image window. -/
theorem exists_win : ∃ V : Window, points V = Ψ '' {z | 0 < z.im ∧ ‖z‖ < ρ} :=
  ⟨⟨_, QuantumZipper.CA.isOpen_image_of_injOn' open_half h.diff (h.inj.mono hs)⟩, rfl⟩

/-- **The chart is open up to the flat side.** -/
theorem nbd {z₀ : ℂ} (hz₀ : z₀ ∈ cut ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set ℂ, IsOpen O ∧ Ψ z₀ ∈ O ∧ ∀ w ∈ O, 0 ≤ w.im → ∃ z ∈ cut ρ, z ∈ ball z₀ ε ∧ Ψ z = w := by
  rcases cut_cases hz₀ with hV | ⟨s, hs, rfl⟩
  · refine ⟨Ψ '' ({z | 0 < z.im ∧ ‖z‖ < ρ} ∩ ball z₀ ε), QuantumZipper.CA.isOpen_image_of_injOn' (open_half.inter isOpen_ball)
      (h.diff.mono inter_subset_left) ((h.inj.mono hs).mono inter_subset_left), ⟨z₀, ⟨hV, mem_ball_self hε⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ -
    exact ⟨z, ⟨le_of_lt hz.1.1, hz.1.2, fun h0 => absurd h0 (ne_of_gt hz.1.1)⟩, hz.2, rfl⟩
  · set δ := min ε (min (s + ρ) (-s)) with hδ
    have hδ0 : 0 < δ := lt_min hε (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
    have d1 : δ ≤ s + ρ := (min_le_right _ _).trans (min_le_left _ _)
    have d2 : δ ≤ -s := (min_le_right _ _).trans (min_le_right _ _)
    have hB : ∀ z ∈ ball (s:ℂ) δ, ‖z‖ < ρ ∧ z.re < 0 := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz
      constructor
      · have h1 := norm_sub_norm_le z (s:ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hs.2] at h1
        linarith
      · have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (z - s))
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        linarith
    have hr : ∀ z ∈ ball (s:ℂ) δ, z.im = 0 → (Ψ z).im = 0 := fun z hz hi => by
      obtain ⟨h1, h2⟩ := hB z hz
      rw [real_of_im hi] at h1 ⊢
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      exact h.real _ ⟨(abs_lt.1 h1).1.le, h2.le⟩
    have hu : ∀ z ∈ ball (s:ℂ) δ, 0 < z.im → 0 < (Ψ z).im := fun z hz hi => h.up z hi (hB z hz).1
    have hsub : ball (s:ℂ) δ ∩ {z | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ} := fun z hz => ⟨hz.2, (hB z hz.1).1.le⟩
    obtain ⟨g, h2, h3, h4⟩ := N4_1.reflection_conj Ψ s δ hδ0 (h.cont.mono hsub) (h.diff.mono fun z hz => ⟨hz.2, (hB z hz.1).1⟩) hr
    have hgi := N4_1.injOn_reflection hu hr (h.inj.mono hsub) h3 h4
    refine ⟨g '' ball (s:ℂ) δ, QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball h2 hgi, ⟨s, mem_ball_self hδ0, h3 _ (mem_ball_self hδ0) (by simp)⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hi
    have hz0 : 0 ≤ z.im := by
      by_contra hn
      exact absurd (N4_1.im_neg_of_lower hu h4 hz (not_le.1 hn)) (not_lt.2 hi)
    exact ⟨z, ⟨hz0, (hB z hz).1, fun _ => (hB z hz).2⟩, ball_subset_ball (min_le_left _ _) hz, (h3 z hz hz0).symm⟩

variable {V : Window} (hV : points V = Ψ '' {z | 0 < z.im ∧ ‖z‖ < ρ})
include hV

theorem dJ_eq : dJ V (Ioo (Ψ ((-ρ:ℝ):ℂ)).re (Ψ ((0:ℝ):ℂ)).re) = Ψ '' cut ρ := by
  unfold dJ
  rw [hV, ← h.side]
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · exact image_mono fun z hz => ⟨le_of_lt hz.1, hz.2, fun h0 => absurd h0 (ne_of_gt hz.1)⟩
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨_, real_cut hs, h.eq_re ⟨hs.1.le, hs.2.le⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases cut_cases hz with h1 | ⟨s, hs, rfl⟩
    · exact .inl ⟨z, h1, rfl⟩
    · exact .inr ⟨_, ⟨s, hs, rfl⟩, (h.eq_re ⟨hs.1.le, hs.2.le⟩).symm⟩

/-- **The window has a flat side.** -/
theorem flt : Flt V (Ioo (Ψ ((-ρ:ℝ):ℂ)).re (Ψ ((0:ℝ):ℂ)).re) where
  op := isOpen_Ioo
  conn := ordConnected_Ioo
  up := by rw [hV]; rintro _ ⟨z, hz, rfl⟩; exact h.up z hz.1 hz.2
  nbd := fun y hy => by
    rw [h.dJ_eq hV]
    have hm : ((y:ℝ):ℂ) ∈ Ψ '' cut ρ := by rw [← h.dJ_eq hV]; exact .inr ⟨y, hy, rfl⟩
    obtain ⟨z₀, hz₀, e⟩ := hm
    obtain ⟨O, h1, h2, h3⟩ := h.nbd hz₀ one_pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.mem_nhds (e ▸ h2)), self_mem_nhdsWithin] with w hw hw'
    obtain ⟨z, hz, -, e'⟩ := h3 w hw hw'
    exact ⟨z, hz, e'⟩
  chart := by
    obtain ⟨κ, k1, k2, k3, k4⟩ := exists_cut
    have hb1 : ∀ {z}, z ∈ hbc 0 1 ↔ 0 ≤ z.im ∧ z ∈ ball (0:ℂ) 1 := fun {z} => by
      rw [mem_ball_zero_iff]; show _ ∧ ‖z - ((0:ℝ):ℂ)‖ < 1 ↔ _; rw [Complex.ofReal_zero, sub_zero]
    have hb2 : ∀ {z}, z ∈ points (hb 0 1) ↔ 0 < z.im ∧ z ∈ ball (0:ℂ) 1 := fun {z} => by
      rw [mem_hb, Complex.ofReal_zero, sub_zero, mem_ball_zero_iff]
    have h0 := h.pos
    have hin : ∀ {z}, z ∈ ball (0:ℂ) 1 → (ρ:ℂ) * κ z ∈ {q : ℂ | ‖q‖ < ρ ∧ (q.im = 0 → q.re < 0)} := fun {z} hz => by
      obtain ⟨h1, h2⟩ := k4 ▸ mem_image_of_mem κ hz
      rw [mem_ball_zero_iff] at h1
      refine ⟨?_, fun h3 => ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]; nlinarith
      · rw [Complex.im_ofReal_mul] at h3
        rw [Complex.re_ofReal_mul]
        exact mul_neg_of_pos_of_neg h0 (h2 ((mul_eq_zero.1 h3).resolve_left h0.ne'))
    have him : ∀ {z}, z ∈ ball (0:ℂ) 1 → ∃ c > 0, ((ρ:ℂ) * κ z).im = c * z.im := fun {z} hz => by
      obtain ⟨c, hc, h1⟩ := k3 z hz
      exact ⟨ρ * c, by positivity, by rw [Complex.im_ofReal_mul, h1]; ring⟩
    have hsj : ∀ {q : ℂ}, ‖q‖ < ρ → (q.im = 0 → q.re < 0) → ∃ z ∈ ball (0:ℂ) 1, (ρ:ℂ) * κ z = q := fun {q} h1 h2 => by
      have hq : q / ρ ∈ κ '' ball 0 1 := by
        rw [k4]
        refine ⟨?_, fun h3 => ?_⟩
        · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_lt_one h0]; exact h1
        · rw [Complex.div_ofReal_im] at h3
          rw [Complex.div_ofReal_re]
          exact div_neg_of_neg_of_pos (h2 ((div_eq_zero_iff.1 h3).resolve_right h0.ne')) h0
      obtain ⟨z, hz, e⟩ := hq
      exact ⟨z, hz, by rw [e, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]⟩
    have hmc : ∀ z ∈ hbc 0 1, (ρ:ℂ) * κ z ∈ cut ρ := fun z hz => by
      obtain ⟨h1, h2⟩ := hb1.1 hz
      obtain ⟨c, hc, h3⟩ := him h2
      exact ⟨by rw [h3]; positivity, (hin h2).1, (hin h2).2⟩
    have hmo : ∀ z ∈ points (hb 0 1), (ρ:ℂ) * κ z ∈ {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} := fun z hz => by
      obtain ⟨h1, h2⟩ := hb2.1 hz
      obtain ⟨c, hc, h3⟩ := him h2
      exact ⟨by rw [h3]; exact mul_pos hc h1, (hin h2).1⟩
    refine ⟨fun z => Ψ (ρ * κ z), ?_, ?_, ?_, ?_, ?_⟩
    · exact (h.cont.mono cs).comp (continuousOn_const.mul (k1.continuousOn.mono fun z hz => (hb1.1 hz).2)) hmc
    · intro z hz z' hz' e
      exact k2 (hb1.1 hz).2 (hb1.1 hz').2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') (h.inj (cs (hmc z hz)) (cs (hmc z' hz')) e))
    · exact h.diff.comp ((k1.mono fun z hz => (hb2.1 hz).2).const_mul _) hmo
    · rw [hV]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hmo z hz, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨z, hz, e⟩ := hsj hq.2 fun h1 => absurd h1 (ne_of_gt hq.1)
        obtain ⟨c, hc, h3⟩ := him hz
        refine ⟨z, hb2.2 ⟨?_, hz⟩, by show Ψ _ = _; rw [e]⟩
        have h4 : 0 < q.im := hq.1
        rw [← e, h3] at h4
        exact pos_of_mul_pos_right h4 hc.le
    · rw [← h.side]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        have hz : ((s:ℝ):ℂ) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
        obtain ⟨c, hc, h3⟩ := him hz
        rw [Complex.ofReal_im, mul_zero] at h3
        rcases cut_cases (hmc _ (hb1.2 ⟨by simp, hz⟩)) with h4 | ⟨t, ht, e⟩
        · exact absurd h3 (ne_of_gt h4.1)
        · exact ⟨_, ⟨t, ht, rfl⟩, by show _ = Ψ _; rw [e]; exact (h.eq_re ⟨ht.1.le, ht.2.le⟩).symm⟩
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        obtain ⟨-, h1, h2⟩ := real_cut ht
        obtain ⟨z, hz, e⟩ := hsj h1 h2
        obtain ⟨c, hc, h3⟩ := him hz
        rw [e, Complex.ofReal_im] at h3
        have h4 := (mul_eq_zero.1 h3.symm).resolve_left hc.ne'
        have h5 := real_of_im h4
        rw [h5] at hz e
        refine ⟨_, ⟨z.re, ?_, rfl⟩, by show Ψ _ = _; rw [e]; exact h.eq_re ⟨ht.1.le, ht.2.le⟩⟩
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
        exact abs_lt.1 hz

/-- **The inverse chart.** -/
theorem inv : ∃ Θ : ℂ → ℂ, (∀ z ∈ cut ρ, Θ (Ψ z) = z) ∧ ContinuousOn Θ (Ψ '' cut ρ) ∧ DifferentiableOn ℂ Θ (points V) := by
  have hinj : InjOn Ψ (cut ρ) := h.inj.mono cs
  set Θ := Function.invFunOn Ψ (cut ρ) with hΘ
  have e : ∀ z ∈ cut ρ, Θ (Ψ z) = z := fun z hz => hinj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  refine ⟨Θ, e, ?_, ?_⟩
  · rintro _ ⟨z₀, hz₀, rfl⟩
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    obtain ⟨O, h1, h2, h3⟩ := h.nbd hz₀ hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), self_mem_nhdsWithin] with w hw hw'
    obtain ⟨z', hz', rfl⟩ := hw'
    have h4 : 0 ≤ (Ψ z').im := by
      rcases cut_cases hz' with h5 | ⟨s, hs, rfl⟩
      · exact (h.up _ h5.1 h5.2).le
      · exact (h.real s ⟨hs.1.le, hs.2.le⟩).ge
    obtain ⟨z, hz, h5, h6⟩ := h3 _ hw h4
    rw [e z' hz', e z₀ hz₀, ← hinj hz hz' h6]
    exact h5
  · rw [hV]
    refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm open_half h.diff (h.inj.mono hs)).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [e z ⟨le_of_lt hz.1, hz.2, fun h0 => absurd h0 (ne_of_gt hz.1)⟩]
    exact (QuantumZipper.CA.univalentOPH_symm_apply_apply open_half h.diff (h.inj.mono hs) hz).symm

end Slt

end IGBlueprint.Lib.N72_4Fin.Mg
