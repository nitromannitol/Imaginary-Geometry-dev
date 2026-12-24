import IGBlueprint.Lib.N78_MvpSit
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N42_4FinStr

/-!
# Node 78.1, `PathSidesStep`: a run along the path in capacity times

`Tme`: the points of a boundary interval are points of the path at the times `θ`. `fwd_frame`, `bwd_frame`: seen from the tip at the time of an inner
point, the earlier points of the run lie on the hidden interval left (forward) or right (backward) of the tip. `fwd_val`, `bwd_val`: one value along the run.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N78_Kmv (drv)
open QuantumZipper (fwdHull fwdMap logDerivFwd)

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {φ : ℂ → ℂ} {A : ℂ → ℝ} {s t : ℝ} {T : ℝ≥0} {θ : ℝ → ℝ≥0}

/-- The points over `(s, t)` are the points of the path at the times `θ`; in the half plane at a dense set. -/
structure Tme (a : Stage) (φ : ℂ → ℂ) (θ : ℝ → ℝ≥0) (s t : ℝ) : Prop where
  lt : ∀ x ∈ Ioo s t, (θ x : ℝ≥0∞) < a.life
  val : ∀ x ∈ Ioo s t, φ x = a.η (θ x)
  dense : ∀ u v, s ≤ u → u < v → v ≤ t → ∃ x ∈ Ioo u v, a.η (θ x) ∈ H

theorem Tme.sub (h : Tme a φ θ s t) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) : Tme a φ θ s' t' :=
  ⟨fun x hx => h.lt x (Ioo_subset_Ioo hs ht hx), fun x hx => h.val x (Ioo_subset_Ioo hs ht hx), fun u v h1 h2 h3 => h.dense u v (hs.trans h1) h2 (h3.trans ht)⟩

/-- **The capacity times of a run.** -/
theorem times (hR : Reg w a) (hl : 0 < a.life) {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ioo s t))
    (h : ∀ x ∈ Ioo s t, τ x ∈ Icc (0 : ℝ) 1 ∧ pt (φ x) = a.path.run (τ x)) :
    (StrictMonoOn τ (Ioo s t) → ∃ θ, Tme a φ θ s t ∧ StrictMonoOn θ (Ioo s t)) ∧
    (StrictAntiOn τ (Ioo s t) → ∃ θ, Tme a φ θ s t ∧ StrictAntiOn θ (Ioo s t)) := by
  obtain ⟨κ, R, hrun⟩ := N62_8Fin.stage_clock hR hl 0
  have key : (∀ x ∈ Ioo s t, τ x < 1) → InjOn τ (Ioo s t) → Tme a φ (fun x => κ (τ x)) s t := fun h1 hi => by
    refine ⟨fun x hx => R.lt _ ⟨(h x hx).1.1, h1 x hx⟩, fun x hx => OnePoint.coe_injective ((h x hx).2.trans (hrun _ ⟨(h x hx).1.1, h1 x hx⟩)), ?_⟩
    intro u v hu huv hv
    obtain ⟨u', h2, h3⟩ := exists_between huv
    obtain ⟨v', h4, h5⟩ := exists_between h3
    have hu' : u' ∈ Ioo s t := ⟨hu.trans_lt h2, h3.trans_le hv⟩
    have hv' : v' ∈ Ioo s t := ⟨hu.trans_lt (h2.trans h4), h5.trans_le hv⟩
    have hsub : uIcc (τ u') (τ v') ⊆ τ '' Ioo u v := by
      refine (intermediate_value_uIcc (hc.mono ?_)).trans (image_mono ?_)
      · rw [uIcc_of_le h4.le]; exact Icc_subset_Ioo hu'.1 hv'.2
      · rw [uIcc_of_le h4.le]; exact Icc_subset_Ioo h2 h5
    have hα : min (τ u') (τ v') ∈ Ico (0 : ℝ) 1 := ⟨le_min (h _ hu').1.1 (h _ hv').1.1, (min_le_left _ _).trans_lt (h1 _ hu')⟩
    have hβ : max (τ u') (τ v') ∈ Ico (0 : ℝ) 1 := ⟨(h _ hu').1.1.trans (le_max_left _ _), max_lt (h1 _ hu') (h1 _ hv')⟩
    have hab : min (τ u') (τ v') < max (τ u') (τ v') := min_lt_max.2 fun e => h4.ne (hi hu' hv' e)
    obtain ⟨r, hr, hr'⟩ := N42_4Fin.strand_int hR (R.mono hα hβ hab) (R.lt _ hβ).le
    obtain ⟨ρ, hρ, rfl⟩ := R.surj r ((ENNReal.coe_lt_coe.2 hr.2).trans (R.lt _ hβ))
    obtain ⟨x, hx, rfl⟩ := hsub (show ρ ∈ uIcc (τ u') (τ v') from ⟨((R.mono.lt_iff_lt hα hρ).1 hr.1).le, ((R.mono.lt_iff_lt hρ hβ).1 hr.2).le⟩)
    exact ⟨x, hx, hr'⟩
  constructor
  · intro hm
    have h1 : ∀ x ∈ Ioo s t, τ x < 1 := fun x hx => by
      obtain ⟨y, h2, h3⟩ := exists_between hx.2
      exact (hm hx ⟨hx.1.trans h2, h3⟩ h2).trans_le (h y ⟨hx.1.trans h2, h3⟩).1.2
    exact ⟨_, key h1 hm.injOn, fun x hx y hy hxy => R.mono ⟨(h x hx).1.1, h1 x hx⟩ ⟨(h y hy).1.1, h1 y hy⟩ (hm hx hy hxy)⟩
  · intro hm
    have h1 : ∀ x ∈ Ioo s t, τ x < 1 := fun x hx => by
      obtain ⟨y, h2, h3⟩ := exists_between hx.1
      exact (hm ⟨h2, h3.trans hx.2⟩ hx h3).trans_le (h y ⟨h2, h3.trans hx.2⟩).1.2
    exact ⟨_, key h1 hm.injOn, fun x hx y hy hxy => R.mono ⟨(h y hy).1.1, h1 y hy⟩ ⟨(h x hx).1.1, h1 x hx⟩ (hm hx hy hxy)⟩

/-! ### The place of the images -/

/-- The real map near a boundary point at which `mu` has a limit. -/
theorem near_end {x₀ c : ℝ} (h : Tendsto (mu a T φ) (𝓝[H] (x₀ : ℂ)) (𝓝 (c : ℂ))) {u v : ℝ} {m : ℝ → ℝ}
    (hm : ∀ x ∈ Ioo u v, Tendsto (mu a T φ) (𝓝[H] (x : ℂ)) (𝓝[H] ((m x : ℝ) : ℂ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Ioo u v, |x - x₀| < δ → |m x - c| ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 h ε hε
  refine ⟨δ, hδ, fun x hx hd => ?_⟩
  have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  have h2 := (((hm x hx).mono_right nhdsWithin_le_nhds).sub_const (c : ℂ)).norm
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  refine le_of_tendsto h2 ?_
  have h3 : (x : ℂ) ∈ ball (x₀ : ℂ) δ := by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h3)] with y h4 h5
  have h6 := h1 h4 h5
  rw [dist_eq_norm] at h6
  exact h6.le

/-- The inverse at the image of a boundary point. -/
theorem zip_bdry (E : Env k w a G) (C : Ch a φ A s t) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {u v : ℝ}
    {m : ℝ → ℝ} {n : ℤ} (F : Fr a T φ A u v m n) {x : ℝ} (hx : x ∈ Ioo u v) (hx' : x ∈ Ioo s t) : N27_4Fin.zipMap a T (m x) = φ x := by
  have : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  exact (zip_at E.reg hT0 hT.le (l := 𝓝[H] (x : ℂ)) (f := φ) (by filter_upwards [self_mem_nhdsWithin] with y hy using mem_out E C hal hy) (C.lim hx')
    ((F.lim x hx).mono_right nhdsWithin_le_nhds)).2

theorem tip_lim (E : Env k w a G) (C : Ch a φ A s t) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) (hal : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T) {x : ℝ}
    (hx : x ∈ Ioo s t) (he : φ x = a.η T) : Tendsto (mu a T φ) (𝓝[H] (x : ℂ)) (𝓝 ((0 : ℝ) : ℂ)) := by
  rw [Complex.ofReal_zero]
  exact (tip_zero E.reg hT0 hT.le).comp (tendsto_nhdsWithin_iff.2 ⟨he ▸ C.lim hx, by filter_upwards [self_mem_nhdsWithin] with y hy using mem_out E C hal hy⟩)

/-- What is seen at the time `T`: the component is alive and the images lie in `(p, q)`. -/
structure View (a : Stage) (φ : ℂ → ℂ) (A : ℂ → ℝ) (T : ℝ≥0) (u v p q : ℝ) (m : ℝ → ℝ) (n : ℤ) : Prop where
  lt : (T : ℝ≥0∞) < a.life
  alive : ∀ u ∈ H, φ u ∉ fwdHull (drv a) T
  fr : Fr a T φ A u v m n
  mem : ∀ x ∈ Ioo u v, m x ∈ Ioo p q

/-- **A run forward, seen from an inner point.** -/
theorem fwd_frame (E : Env k w a G) (C : Ch a φ A s t) (hθ : Tme a φ θ s t) (hm : StrictMonoOn θ (Ioo s t)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo s t) :
    ∃ m n, View a φ A (θ x₀) s x₀ (bL (drv a) (θ x₀)) 0 m n := by
  have hT := hθ.lt x₀ hx₀
  obtain ⟨x', h1, h2⟩ := hθ.dense x₀ t hx₀.1.le hx₀.2 le_rfl
  have hx' : x' ∈ Ioo s t := ⟨hx₀.1.trans h1.1, h1.2⟩
  have hal := alive E C hx' (hm hx₀ hx' h1.1) (hθ.lt x' hx') (hθ.val x' hx') h2
  have hT0 : 0 < θ x₀ := by
    obtain ⟨y, h3, h4⟩ := exists_between hx₀.1
    exact bot_le.trans_lt (hm ⟨h3, h4.trans hx₀.2⟩ hx₀ h4)
  have hsub : Ioo s x₀ ⊆ Ioo s t := Ioo_subset_Ioo le_rfl hx₀.2.le
  obtain ⟨m, n, F⟩ := frame E C hT hal hx₀.1 hsub fun x hx => .inr ⟨θ x, (hm (hsub hx) hx₀ hx.2).le, hθ.val x (hsub hx)⟩
  refine ⟨m, n, hT, hal, F, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨y, h3, h4⟩ := hθ.dense s x le_rfl hx.1 (hx.2.le.trans hx₀.2.le)
    have hy : y ∈ Ioo s x₀ := ⟨h3.1, h3.2.trans hx.2⟩
    refine lt_of_le_of_lt (not_lt.1 fun h5 => ?_) (F.mono hy hx h3.2)
    have h6 := far_left E.reg hT0 hT.le h5
    rw [zip_bdry E C hT0 hT hal F hy (hsub hy), hθ.val y (hsub hy)] at h6
    exact (show 0 < (a.η (θ y)).im from h4).ne' h6
  · by_contra! h3
    obtain ⟨x₁, h4, h5⟩ := exists_between hx.2
    have hx₁ : x₁ ∈ Ioo s x₀ := ⟨hx.1.trans h4, h5⟩
    have h6 : 0 < m x₁ := h3.trans_lt (F.mono hx hx₁ h4)
    obtain ⟨δ, hδ, h7⟩ := near_end (tip_lim E C hT0 hT hal hx₀ (hθ.val x₀ hx₀)) F.lim (half_pos h6)
    obtain ⟨y, h8, h9⟩ := exists_between (max_lt h5 (sub_lt_self x₀ hδ))
    have hy1 := (le_max_left _ _).trans_lt h8
    have hy2 := (le_max_right _ _).trans_lt h8
    have hy : y ∈ Ioo s x₀ := ⟨hx₁.1.trans hy1, h9⟩
    have h10 := (abs_le.1 (h7 y hy (by rw [abs_lt]; constructor <;> linarith))).2
    have h11 := F.mono hx₁ hy hy1
    linarith

/-- **A run backward, seen from an inner point.** -/
theorem bwd_frame (E : Env k w a G) (C : Ch a φ A s t) (hθ : Tme a φ θ s t) (hm : StrictAntiOn θ (Ioo s t)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo s t) :
    ∃ m n, View a φ A (θ x₀) x₀ t 0 (bR (drv a) (θ x₀)) m n := by
  have hT := hθ.lt x₀ hx₀
  obtain ⟨x', h1, h2⟩ := hθ.dense s x₀ le_rfl hx₀.1 hx₀.2.le
  have hx' : x' ∈ Ioo s t := ⟨h1.1, h1.2.trans hx₀.2⟩
  have hal := alive E C hx' (hm hx' hx₀ h1.2) (hθ.lt x' hx') (hθ.val x' hx') h2
  have hT0 : 0 < θ x₀ := by
    obtain ⟨y, h3, h4⟩ := exists_between hx₀.2
    exact bot_le.trans_lt (hm hx₀ ⟨hx₀.1.trans h3, h4⟩ h3)
  have hsub : Ioo x₀ t ⊆ Ioo s t := Ioo_subset_Ioo hx₀.1.le le_rfl
  obtain ⟨m, n, F⟩ := frame E C hT hal hx₀.2 hsub fun x hx => .inr ⟨θ x, (hm hx₀ (hsub hx) hx.1).le, hθ.val x (hsub hx)⟩
  refine ⟨m, n, hT, hal, F, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra! h3
    obtain ⟨x₁, h4, h5⟩ := exists_between hx.1
    have hx₁ : x₁ ∈ Ioo x₀ t := ⟨h4, h5.trans hx.2⟩
    have h6 : m x₁ < 0 := (F.mono hx₁ hx h5).trans_le h3
    obtain ⟨δ, hδ, h7⟩ := near_end (tip_lim E C hT0 hT hal hx₀ (hθ.val x₀ hx₀)) F.lim (half_pos (neg_pos.2 h6))
    obtain ⟨y, h8, h9⟩ := exists_between (lt_min h4 (lt_add_of_pos_right x₀ hδ))
    have hy1 := h9.trans_le (min_le_left _ _)
    have hy2 := h9.trans_le (min_le_right _ _)
    have hy : y ∈ Ioo x₀ t := ⟨h8, hy1.trans hx₁.2⟩
    have h10 := (abs_le.1 (h7 y hy (by rw [abs_lt]; constructor <;> linarith))).1
    have h11 := F.mono hy hx₁ hy1
    linarith
  · obtain ⟨y, h3, h4⟩ := hθ.dense x t (hx₀.1.le.trans hx.1.le) hx.2 le_rfl
    have hy : y ∈ Ioo x₀ t := ⟨hx.1.trans h3.1, h3.2⟩
    refine lt_of_lt_of_le (F.mono hx hy h3.1) (not_lt.1 fun h5 => ?_)
    have h6 := far_right E.reg hT0 hT.le h5
    rw [zip_bdry E C hT0 hT hal F hy (hsub hy), hθ.val y (hsub hy)] at h6
    exact (show 0 < (a.η (θ y)).im from h4).ne' h6

/-! ### The values -/

theorem View.left (E : Env k w a G) (C : Ch a φ A s t) {u v : ℝ} {m : ℝ → ℝ} {n : ℤ} (V : View a φ A T u v (bL (drv a) T) 0 m n) :
    HasVal k G φ A u v (-lam k - 2 * π * chi k * (n : ℝ)) := fun x hx => by
  have h := value E C V.lt V.alive V.fr hx (θ := π) (.inr ⟨rfl, (V.mem x hx).2, (V.mem x hx).1⟩)
  rwa [show lam k * (1 - 2 * π / π) = -lam k by field_simp [Real.pi_ne_zero]; ring] at h

theorem View.right (E : Env k w a G) (C : Ch a φ A s t) {u v : ℝ} {m : ℝ → ℝ} {n : ℤ} (V : View a φ A T u v 0 (bR (drv a) T) m n) :
    HasVal k G φ A u v (lam k - 2 * π * chi k * (n : ℝ)) := fun x hx => by
  have h := value E C V.lt V.alive V.fr hx (θ := 0) (.inl ⟨rfl, (V.mem x hx).1, (V.mem x hx).2⟩)
  rwa [mul_zero, zero_div, sub_zero, mul_one] at h

/-- **One value along a run forward.** -/
theorem fwd_val (E : Env k w a G) (C : Ch a φ A s t) (hθ : Tme a φ θ s t) (hm : StrictMonoOn θ (Ioo s t)) (hst : s < t) :
    ∃ n : ℤ, HasVal k G φ A s t (-lam k - 2 * π * chi k * (n : ℝ)) := by
  obtain ⟨c, h1, h2⟩ := exists_between hst
  obtain ⟨x₁, h3, h4⟩ := exists_between h2
  obtain ⟨m, n, V⟩ := fwd_frame E C hθ hm (x₀ := x₁) ⟨h1.trans h3, h4⟩
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨x₀, h5, h6⟩ := exists_between (max_lt hx.2 h2)
  have h7 := (le_max_left _ _).trans_lt h5
  have h8 := (le_max_right _ _).trans_lt h5
  obtain ⟨m', n', V'⟩ := fwd_frame E C hθ hm (x₀ := x₀) ⟨hx.1.trans h7, h6⟩
  have : (𝓝[H] (c : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real c
  rw [tendsto_nhds_unique (V.left E C c ⟨h1, h3⟩) (V'.left E C c ⟨h1, h8⟩)]
  exact V'.left E C x ⟨hx.1, h7⟩

/-- **One value along a run backward.** -/
theorem bwd_val (E : Env k w a G) (C : Ch a φ A s t) (hθ : Tme a φ θ s t) (hm : StrictAntiOn θ (Ioo s t)) (hst : s < t) :
    ∃ n : ℤ, HasVal k G φ A s t (lam k - 2 * π * chi k * (n : ℝ)) := by
  obtain ⟨c, h1, h2⟩ := exists_between hst
  obtain ⟨x₁, h3, h4⟩ := exists_between h1
  obtain ⟨m, n, V⟩ := bwd_frame E C hθ hm (x₀ := x₁) ⟨h3, h4.trans h2⟩
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨x₀, h5, h6⟩ := exists_between (lt_min hx.1 h1)
  have h7 := h6.trans_le (min_le_left _ _)
  have h8 := h6.trans_le (min_le_right _ _)
  obtain ⟨m', n', V'⟩ := bwd_frame E C hθ hm (x₀ := x₀) ⟨h5, h7.trans hx.2⟩
  have : (𝓝[H] (c : ℂ)).NeBot := InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real c
  rw [tendsto_nhds_unique (V.right E C c ⟨h4, h2⟩) (V'.right E C c ⟨h8, h2⟩)]
  exact V'.right E C x ⟨h7, hx.2⟩

end IGBlueprint.Lib.N78_Mvp
