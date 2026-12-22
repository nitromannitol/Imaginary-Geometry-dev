import IGBlueprint.Lib.N27_6FinFld
import IGBlueprint.Lib.N6_4FinCorr

/-!
# Node 27.6: the chordal field in a chart which is flat at the origin

`flat_field`: the field of a word with one force point at the origin, read by a conformal map of a half-disk which is flat and
fixes the origin, is comparable with the field itself on the smaller half-disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall

theorem halfDisk_ball {R t : ℝ} (ht : t ∈ Ioo (-R) R) : 𝓝[halfDisk R] (t : ℂ) = 𝓝[H] (t : ℂ) := by
  refine nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_))
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht

theorem real_ball {R t : ℝ} : t ∈ Ioo (-R) R ↔ (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) R := by
  rw [Complex.ofReal_zero, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; rfl

theorem closure_hCap (r : ℝ) : closure (points (hCap r)) ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ r} := by
  show closure (interior (halfDisk r)) ⊆ _
  rw [(isOpen_halfDisk r).interior_eq]
  refine closure_minimal (fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), (mem_ball_zero_iff.1 hz.2).le⟩) ?_
  exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)

theorem hCap_pts (r : ℝ) : points (hCap r) = halfDisk r := (isOpen_halfDisk r).interior_eq

/-- The map reads real points with sign. -/
theorem flat_sign {ψ : ℂ → ℂ} {R : ℝ} (h : FlatAt ψ 0 R) (h0 : ψ 0 = 0) {t : ℝ} (ht : t ∈ Ioo (-R) R) :
    ψ t = ((ψ t).re : ℂ) ∧ (0 < t → 0 < (ψ t).re) ∧ (t < 0 → (ψ t).re < 0) := by
  have hr : ∀ s ∈ Ioo (-R) R, ψ s = ((ψ s).re : ℂ) := fun s hs =>
    Complex.ext rfl (h.real s (real_ball.1 hs) (Complex.ofReal_im s))
  have hd : ∀ s ∈ Ioo (-R) R, HasDerivAt (fun s : ℝ => (ψ s).re) (deriv ψ s).re s := fun s hs => by
    have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (real_ball.1 hs))).hasDerivAt
    exact h1.real_of_complex
  have hm : StrictMonoOn (fun s : ℝ => (ψ s).re) (Ioo (-R) R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hd s hs).deriv]; exact (h.pos s (real_ball.1 hs)).2
  have hR : 0 < R := by linarith [ht.1, ht.2]
  have h00 : (fun s : ℝ => (ψ s).re) 0 = 0 := by simp [h0]
  have hz : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  refine ⟨hr t ht, fun h1 => ?_, fun h1 => ?_⟩
  · have := hm hz ht h1; rwa [h00] at this
  · have := hm ht hz h1; rwa [h00] at this

theorem one_ordered (s : Side) (ρ : ℝ) : (Word.one s 0 ρ).ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases s <;> simp [Word.one, Side.select, Word.xL, Word.xR] <;>
    first | exact Subsingleton.monotone _ | exact Subsingleton.antitone _ | (intro i; exact i.elim0) | skip

theorem one_mark {s : Side} {ρ x : ℝ} (hx : x ≠ 0) : x ∉ (Word.one s 0 ρ).marks := by
  intro h
  cases s <;> rcases h with h | ⟨i, h⟩ | ⟨i, h⟩ <;>
    first
    | exact hx h
    | exact i.elim0
    | (have hi : i = ⟨0, by simp [Word.one, Side.select]⟩ :=
        Fin.ext (by have := i.2; simp [Word.one, Side.select] at this; omega)
       rw [hi] at h; exact hx (by simpa [Word.one, Side.select, Word.xL, Word.xR] using h.symm))

/-- The heights on each side are constant. -/
theorem one_const {s : Side} {ρ k x y : ℝ} (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :
    (Word.one s 0 ρ).heights k x = (Word.one s 0 ρ).heights k y := by
  have hL : ∀ (i : Fin (Word.one s 0 ρ).left.length), (Word.one s 0 ρ).xL i = 0 := fun i => by
    cases s
    · have hi : i = ⟨0, by simp [Word.one, Side.select]⟩ :=
        Fin.ext (by have := i.2; simp [Word.one, Side.select] at this; omega)
      rw [hi]; simp [Word.one, Side.select, Word.xL]
    · exact i.elim0
  have hR : ∀ (i : Fin (Word.one s 0 ρ).right.length), (Word.one s 0 ρ).xR i = 0 := fun i => by
    cases s
    · exact i.elim0
    · have hi : i = ⟨0, by simp [Word.one, Side.select]⟩ :=
        Fin.ext (by have := i.2; simp [Word.one, Side.select] at this; omega)
      rw [hi]; simp [Word.one, Side.select, Word.xR]
  unfold Word.heights InteractingSLE.forceBoundaryData
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 h2.le)]
    simp only [hR, h1.le, h2.le]
  · rw [ite_eq_left h1, ite_eq_left h2]
    simp only [hL, h1, h2, h1.le, h2.le]

/-- **The field in a flat chart.** -/
theorem flat_field {k ρ R : ℝ} (s : Side) (hR : 2 < R) {ψ : ℂ → ℂ} {β : ℂ → ℝ} (hψ : FlatAt ψ 0 R) (h0 : ψ 0 = 0)
    (hβ : Lift (halfDisk R) ψ β) (hβ0 : ∀ t ∈ Ioo (-R) R, Tendsto β (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent (((Word.one s 0 ρ).field k).map (pullAdd (hCap 2) ψ fun z => -chi k * β z))
      (((Word.one s 0 ρ).field k).map (restrictField (hCap 2))) := by
  set w := Word.one s 0 ρ with hw
  have hR0 : 0 < R := by linarith
  have hO : points (hCap R) = halfDisk R := hCap_pts R
  have hsub : halfDisk R ⊆ ball ((0 : ℝ) : ℂ) R := fun z hz => by rw [Complex.ofReal_zero]; exact hz.2
  have hd : DifferentiableOn ℂ ψ (halfDisk R) := hψ.diff.mono hsub
  have hm : MapsTo ψ (halfDisk R) H := fun z hz => hψ.up z (hsub hz) hz.1
  let C : Corridor := ⟨hCap R, hCap 2, 1, -1, ψ, β⟩
  have hcon : ∀ x : ℝ, x ∈ C.contacts → |x| ≤ 2 := fun x hx => by
    have := (closure_hCap 2 hx).2
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hint : ∀ x : ℝ, |x| < 2 → x ∈ interior C.contacts := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    show (y : ℂ) ∈ closure (points (hCap 2))
    rw [hCap_pts]
    have h1 : (y : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hy
    rw [halfDisk, inter_comm]
    exact isOpen_ball.inter_closure ⟨h1, N27_1Fin.real_closure_H y⟩
  have hreg : ∀ r : ℝ, 0 < r → IsRegion (points (hCap r)) := fun r hr => by
    rw [hCap_pts]; exact ⟨(halfDisk_simply hr).1, (halfDisk_simply hr).2.1⟩
  have hfit : C.fits hWin := by
    refine ⟨N6_4Fin.greenian_hWin, hreg R hR0, ?_, hreg 2 two_pos, ?_, ?_, ?_, ?_, hint 1 (by norm_num),
      hint (-1) (by norm_num), ?_, ?_, ?_, ?_, fun x hx => ⟨R - 2, by linarith, ?_, fun t ht K hK hKc => ?_⟩⟩
    · show points (hCap R) ⊆ H
      rw [hO]; exact inter_subset_left
    · exact (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_closure fun z hz =>
        mem_closedBall_zero_iff.2 (closure_hCap 2 hz).2
    · rintro z ⟨h1, h2⟩
      show z ∈ points (hCap R)
      rw [hO]; exact ⟨h2, mem_ball_zero_iff.2 ((closure_hCap 2 h1).2.trans_lt hR)⟩
    · show points (hCap 2) ⊆ points (hCap R)
      rw [hO, hCap_pts]; exact fun z hz => ⟨hz.1, ball_subset_ball hR.le hz.2⟩
    · show (1 : ℝ) ≠ -1
      norm_num
    · show DifferentiableOn ℂ ψ (points (hCap R)); rw [hO]; exact hd
    · show InjOn ψ (points (hCap R)); rw [hO]; exact hψ.inj.mono hsub
    · show MapsTo ψ (points (hCap R)) H; rw [hO]; exact hm
    · show Lift (points (hCap R)) ψ β; rw [hO]; exact hβ
    · rintro z ⟨h1, h2⟩
      show z ∈ points (hCap R)
      rw [hO]
      refine ⟨h2, mem_ball_zero_iff.2 ?_⟩
      have h3 := mem_ball_iff_norm.1 h1
      have h4 : ‖(x : ℂ)‖ ≤ 2 := by rw [Complex.norm_real]; exact hcon x hx
      have := norm_le_norm_add_norm_sub' z (x : ℂ)
      linarith
    · have hxa := abs_le.1 (hcon x hx)
      have ht' : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : ContinuousAt ψ t := hψ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (real_ball.1 ht'))
      have h2 : ψ t ∉ K := fun h => by
        have h3 : 0 < (ψ t).im := hK h
        rw [hψ.real t (real_ball.1 ht') (Complex.ofReal_im t)] at h3; exact lt_irrefl _ h3
      exact (h1.tendsto.eventually (hKc.isClosed.isOpen_compl.mem_nhds h2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨hmh, ⟨B, hB⟩, hml⟩ := mean_ext w k
  have hharm : Harmonic (halfDisk R) fun z => -chi k * β z :=
    InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi k) (N4_1.harmonicOnNhd_lift (isOpen_halfDisk R) hd hβ)
  have hdif : InnerProductSpace.HarmonicOnNhd (fun z => w.mean k (ψ z) + -chi k * β z - w.mean k z) (halfDisk R) := by
    intro z hz
    have h1 := N4_1.harmonicAt_comp (hmh (ψ z) (hm hz)) (hd.analyticAt ((isOpen_halfDisk R).mem_nhds hz))
    exact (h1.add (hharm z hz)).sub (hmh z hz.1)
  have key := HarmRemovable.tendsto_zero_of_finite (x := 0) (ρ := R) (finite_singleton (0 : ℝ))
    (u := fun z => w.mean k (ψ z) + -chi k * β z - w.mean k z)
    (by rw [Complex.ofReal_zero, inter_comm]; exact hdif) (fun t ht _ => ?_) fun t ht ht0 => ?_
  · refine comparison_add (C := C) (w := w) (q := k) hfit hmh (by show Harmonic (points (hCap R)) _; rw [hO]; exact hharm)
      fun x hx => ⟨R - 2, by linarith, fun t ht => key t ?_⟩
    have hxa := abs_le.1 (hcon x hx)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · obtain rfl : t = 0 := ht
    have h1 := (hβ0 0 ⟨by linarith, hR0⟩).eventually (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min δ R, lt_min hδ hR0, B + |chi k| + B, fun z hz => ?_⟩
    have hzR : z ∈ halfDisk R := ⟨hz.2, by
      have := ball_subset_ball (min_le_right δ R) hz.1; rwa [Complex.ofReal_zero] at this⟩
    have h3 : |β z| < 1 := by
      have := h2 ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
      simpa [Real.dist_eq] using this
    have h4 : |-chi k * β z| ≤ |chi k| := by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) h3.le
    have h5 := abs_sub (w.mean k (ψ z) + -chi k * β z) (w.mean k z)
    have h6 := abs_add_le (w.mean k (ψ z)) (-chi k * β z)
    linarith [hB _ (hm hzR), hB z hz.2]
  · have ht' : t ∈ Ioo (-R) R := by simpa using ht
    have ht0' : t ≠ 0 := ht0
    obtain ⟨a1, a2, a3⟩ := flat_sign hψ h0 ht'
    have hne : (ψ t).re ≠ 0 := by
      rcases lt_or_gt_of_ne ht0' with h | h
      · exact (a3 h).ne
      · exact (a2 h).ne'
    have h1 : Tendsto ψ (𝓝[H] (t : ℂ)) (𝓝[H] ((ψ t).re : ℂ)) := by
      rw [← halfDisk_ball ht']
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hm hz⟩
      rw [← a1]
      exact (hψ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (real_ball.1 ht'))).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 := (hml _ (one_mark (s := s) (ρ := ρ) hne)).comp h1
    have h3 := hml _ (one_mark (s := s) (ρ := ρ) ht0')
    have h4 := (h2.add ((hβ0 t ht').const_mul (-chi k))).sub h3
    have h5 : (Word.one s 0 ρ).heights k (ψ t).re = (Word.one s 0 ρ).heights k t := one_const (by
      rcases lt_or_gt_of_ne ht0' with h | h
      · exact Or.inr ⟨a3 h, h⟩
      · exact Or.inl ⟨a2 h, h⟩)
    unfold Word.heights at h5
    rw [← hw] at h5
    rw [h5, mul_zero, add_zero, sub_self] at h4
    exact h4

end IGBlueprint.Lib.N27_6Fin
