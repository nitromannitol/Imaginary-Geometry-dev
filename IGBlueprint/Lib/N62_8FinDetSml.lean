import IGBlueprint.Lib.N62_8FinDetFil
import IGBlueprint.Lib.N62_8FinDetArr
import IGBlueprint.Lib.N36_1FinTurn
import IGBlueprint.Lib.N4_1Mean

/-!
# Node 62.8: the choice of the window for `CutStep`

`Small`: the closed half disc of radius `r'` at the contact sees only times of the two passages near the contact.
`exists_small`: it exists. `Back`: a cap with image in the window, read in the coordinate of the receiver. `exists_back`: it exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin

variable {k θ q t x₀ s' t' s₀ r₁ r' : ℝ} {U : Window} {S : Set Sample} {h : Fld U} {w : Word} {X : Stage} {g : HField}
  {d : Receiver} {A C : Passage} {L : ℂ → ℂ → ℝ} {ρ σ : ℝ → ℝ}

structure Small (X : Stage) (d : Receiver) (A C : Passage) (x₀ s' s₀ r₁ : ℝ) (ρ σ : ℝ → ℝ) (r' : ℝ) : Prop where
  pos : 0 < r'
  lt : r' < r₁
  late : ∀ z ∈ lid r', ∀ u ∈ C.I, C.pos u = seat d x₀ z → σ s₀ < u
  old : ∀ x : ℝ, |x| ≤ r' → ∀ u ∈ A.I, u ≤ s' → A.pos u = seat d x₀ x → u = ρ x
  off : ∀ r ∈ Icc 0 s₀, ∀ z ∈ lid r', stand X r ≠ (x₀ : ℂ) + z

theorem exists_small (hG : StageGood k S w X g) (hP : Picture k θ h w X g d q A C t x₀ s' t') (hS : Seat d A U x₀ s' r₁ L ρ)
    (hs₀ : s₀ ∈ Ico 0 t) (hσ : σ s₀ < t') : ∃ r', Small X d A C x₀ s' s₀ r₁ ρ σ r' := by
  have hr₁ := hS.chart.pos
  obtain ⟨e, he, e1, -, e3, -⟩ := hP.fresh.1.1
  obtain ⟨ε₁, hε₁, h1⟩ := N36_1Fin.far hP.fresh.2.1 hσ
  obtain ⟨ε₂, hε₂, h2⟩ := N36_1Fin.far hP.fresh.1 (show s' - e < s' by linarith)
  have hs0 := seat_zero hS
  -- the seat is close to the contact
  obtain ⟨δ₁, hδ₁, k1⟩ : ∃ δ > 0, ∀ z ∈ base r₁, ‖z‖ < δ → dist (seat d x₀ z) (A.pos s') < min ε₁ ε₂ := by
    have h3 := hS.chart.cont 0 ⟨le_rfl, by rwa [norm_zero]⟩
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 h3 _ (lt_min hε₁ hε₂)
    exact ⟨δ, hδ, fun z hz hzd => by have := h4 hz (by rwa [dist_zero_right]); rwa [hs0] at this⟩
  obtain ⟨δ₂, hδ₂, k2⟩ : ∃ δ > 0, ∀ x ∈ Ioo (-r₁) r₁, |x| < δ → |ρ x - s'| < e := by
    have h3 := hS.chart.time 0 ⟨by linarith, hr₁⟩
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 h3 _ he
    exact ⟨δ, hδ, fun x hx hxd => by
      have := h4 hx (by rwa [Real.dist_eq, sub_zero]); rwa [Real.dist_eq, hS.chart.at_] at this⟩
  obtain ⟨δ₃, hδ₃, k3⟩ : ∃ δ > 0, ∀ r ∈ Icc 0 s₀, δ ≤ dist (stand X r) x₀ := by
    have h01 : Icc 0 s₀ ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt (hs₀.2.trans hP.time.2)⟩
    have h3 : IsClosed (stand X '' Icc 0 s₀) := (isCompact_Icc.image_of_continuousOn ((stand_cont hG).mono h01)).isClosed
    have h4 : stand X t = (x₀ : ℂ) := by unfold stand; rw [hP.at_]; rfl
    obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 h3.isOpen_compl (x₀ : ℂ) fun ⟨r, hr, hx⟩ => by
      have h6 := stand_inj hG (h01 hr) ⟨hP.time.1.le, hP.time.2⟩ (hx.trans h4.symm)
      have := hr.2.trans_lt hs₀.2
      rw [h6] at this
      exact lt_irrefl _ this
    exact ⟨δ, hδ, fun r hr => not_lt.1 fun hn => h5 (mem_ball.2 hn) ⟨r, hr, rfl⟩⟩
  set r' := min (min r₁ δ₁) (min δ₂ δ₃) / 2 with hr'
  have hm : 0 < min (min r₁ δ₁) (min δ₂ δ₃) := lt_min (lt_min hr₁ hδ₁) (lt_min hδ₂ hδ₃)
  have h0 : 0 < r' := half_pos hm
  have hlt := half_lt_self hm
  have a1 : r' < r₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : r' < δ₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : r' < δ₂ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : r' < δ₃ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r', h0, a1, fun z hz u hu he => ?_, fun x hx u hu hus he' => ?_, fun r hr z hz he => ?_⟩
  · by_contra hn
    have h3 := k1 z (lid_base a1 hz) (hz.2.trans_lt a2)
    have h4 := h1 u hu (not_lt.1 hn)
    rw [he, ← hP.fresh.2.2] at h4
    exact absurd (h3.trans_le (min_le_left _ _)) (not_lt.2 h4)
  · have hxl : (x : ℂ) ∈ lid r' := ⟨by simp, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
    have hxI : x ∈ Ioo (-r₁) r₁ := abs_lt.1 (hx.trans_lt a1)
    have h3 := k1 _ (lid_base a1 hxl) (hxl.2.trans_lt a2)
    have h5 : s' - e < u := by
      by_contra hn
      have h4 := h2 u hu (not_lt.1 hn)
      rw [he'] at h4
      exact absurd (h3.trans_le (min_le_right _ _)) (not_lt.2 h4)
    have h6 := abs_lt.1 (k2 x hxI (hx.trans_lt a3))
    exact e3 ⟨h5.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [he', (hS.chart.mem x hxI).2])
  · have h3 := k3 r hr
    rw [he, dist_eq_norm, add_sub_cancel_left] at h3
    exact absurd (hz.2.trans_lt a4) (not_lt.2 h3)

/-- The cap `f` read in the half disc: `f = seat ∘ P`. -/
structure Back (d : Receiver) (x₀ r' : ℝ) (f P : ℂ → ℂ) : Prop where
  mem : ∀ z ∈ closure (halfDisk 2), P z ∈ lid r'
  eq : ∀ z ∈ closure (halfDisk 2), seat d x₀ (P z) = f z
  cont : ContinuousOn P (closure (halfDisk 2))
  diff : DifferentiableOn ℂ P (halfDisk 2)
  up : MapsTo P (halfDisk 2) (halfDisk r')

theorem exists_back (hS : Seat d A U x₀ s' r₁ L ρ) (hr : r' < r₁) {f : ℂ → ℂ} (hc : ContinuousOn f (closure (halfDisk 2)))
    (hd : DifferentiableOn ℂ f (halfDisk 2)) (hf : f '' halfDisk 2 ⊆ seat d x₀ '' halfDisk r') : ∃ P, Back d x₀ r' f P := by
  have hK := lid_compact r'
  have hsc : ContinuousOn (seat d x₀) (lid r') := hS.chart.cont.mono (lid_base hr)
  have hsi : InjOn (seat d x₀) (lid r') := hS.chart.inj.mono (lid_base hr)
  have hcl : MapsTo f (closure (halfDisk 2)) (seat d x₀ '' lid r') := by
    have h1 : closure (f '' halfDisk 2) ⊆ seat d x₀ '' lid r' :=
      closure_minimal (hf.trans (image_mono (half_lid r'))) (hK.image_of_continuousOn hsc).isClosed
    exact fun z hz => h1 (hc.image_closure ⟨z, hz, rfl⟩)
  have hinv := N29_5Fin.continuousOn_invFunOn hK hsc hsi
  have hmem : ∀ z ∈ closure (halfDisk 2), Function.invFunOn (seat d x₀) (lid r') (f z) ∈ lid r' ∧
      seat d x₀ (Function.invFunOn (seat d x₀) (lid r') (f z)) = f z := fun z hz =>
    ⟨Function.invFunOn_mem (hcl hz), Function.invFunOn_eq (hcl hz)⟩
  have hsub : halfDisk r' ⊆ halfDisk r₁ := fun z hz => ⟨hz.1, ball_subset_ball hr.le hz.2⟩
  have hup : ∀ z ∈ halfDisk 2, Function.invFunOn (seat d x₀) (lid r') (f z) ∈ halfDisk r' := fun z hz => by
    obtain ⟨v, hv, he⟩ := hf ⟨z, hz, rfl⟩
    have h1 := hmem z (subset_closure hz)
    rwa [hsi h1.1 (half_lid _ hv) (h1.2.trans he.symm)]
  refine ⟨fun z => Function.invFunOn (seat d x₀) (lid r') (f z), fun z hz => (hmem z hz).1, fun z hz => (hmem z hz).2,
    hinv.comp hc hcl, fun z hz => ?_, hup⟩
  have ho := N26_2.isOpen_halfDisk r'
  have hdiff := hS.chart.diff.mono hsub
  have hi' : InjOn (seat d x₀) (halfDisk r') := hsi.mono (half_lid r')
  obtain ⟨v, hv, he⟩ := hf ⟨z, hz, rfl⟩
  have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn ho hdiff hi' hv
  rw [he] at h1
  have h2 : Function.invFunOn (seat d x₀) (lid r') =ᶠ[𝓝 (f z)] Function.invFunOn (seat d x₀) (halfDisk r') := by
    filter_upwards [(seat_open hS hr.le).mem_nhds (hf ⟨z, hz, rfl⟩)] with y hy
    have h3 : y ∈ seat d x₀ '' lid r' := image_mono (half_lid r') hy
    exact hsi (Function.invFunOn_mem h3) (half_lid _ (Function.invFunOn_mem hy))
      ((Function.invFunOn_eq h3).trans (Function.invFunOn_eq hy).symm)
  exact ((h1.congr_of_eventuallyEq h2).comp z
    (hd.differentiableAt ((N26_2.isOpen_halfDisk 2).mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt

/-- The times of the wall in a half disc form a neighbourhood. -/
theorem wall_nhds (hS : Seat d A U x₀ s' r₁ L ρ) : ρ '' Ioo (-r₁) r₁ ∈ 𝓝 s' := by
  have hr₁ := hS.chart.pos
  set m := r₁ / 2 with hm
  have h1 : Icc (-m) m ⊆ Ioo (-r₁) r₁ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm0 : 0 < m := half_pos hr₁
  have a1 := hS.chart.mono (h1 ⟨le_rfl, by linarith⟩) (h1 ⟨by linarith, hm0.le⟩) (show -m < 0 by linarith)
  have a2 := hS.chart.mono (h1 ⟨by linarith, hm0.le⟩) (h1 ⟨by linarith, le_rfl⟩) hm0
  simp only [hS.chart.at_] at a1 a2
  have h2 : uIcc (ρ (-m)) (ρ m) ⊆ ρ '' Ioo (-r₁) r₁ := by
    refine (intermediate_value_uIcc (hS.chart.time.mono ?_)).trans (image_mono ?_) <;>
    · rw [uIcc_of_le (by linarith)]; exact h1
  refine mem_of_superset ?_ h2
  revert a1 a2
  cases d.s <;> simp only [Side.sign, Side.opp] <;> intro a1 a2
  · rw [uIcc_of_ge (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  · rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)

/-- A small half disc avoids the marks. -/
theorem marks_off (hx : x₀ ∉ w.marks) : ∃ R > 0, ∀ y ∈ w.marks, R ≤ |y - x₀| := by
  obtain ⟨R, hR, h1⟩ := Metric.isOpen_iff.1 (N4_1.marks_finite w).isClosed.isOpen_compl x₀ hx
  exact ⟨R, hR, fun y hy => not_lt.1 fun hn => h1 (by rwa [mem_ball, Real.dist_eq]) hy⟩

end IGBlueprint.Lib.N62_8Fin
