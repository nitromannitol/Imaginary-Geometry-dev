import IGBlueprint.Lib.N27_6FinClk

/-!
# Node 27.6: the flank of the sector on the ray

`Flk`: the clock `ω` of the flank, from the landing backwards: at distance `w` from the landing the flank is the ray at the time `ω w`.
`exists_flk` constructs it from `WallCollar.sector`. `turn_zero`: the turning at the landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall Rig nst mem_H
open IGBlueprint.Lib.N28_2Fin (isOpen_alive)

/-- The clock of the flank. -/
structure Flk (W : WallCollar) (U : Window) (γ : Ray) (j : ℤ) (e : Side) (R : ℝ) (f : ℂ → ℂ) (ω : ℝ → ℝ) : Prop where
  anti : StrictAntiOn ω (Ioo 0 R)
  cont : ContinuousOn ω (Ioo 0 R)
  alive : ∀ w ∈ Ioo 0 R, ω w ∈ Alive U γ
  mem : ∀ w ∈ Ioo 0 R, f ((e.sign * w : ℝ) : ℂ) ∈ halfDisk W.r
  pos : ∀ w ∈ Ioo 0 R, f ((e.sign * w : ℝ) : ℂ) = W.inv (posAt U γ (ω w))
  val : ∀ w ∈ Ioo 0 R, W.f (f ((e.sign * w : ℝ) : ℂ)) = posAt U γ (ω w)
  near : ∀ δ > 0, ∃ T ∈ Alive U γ, ∀ t ∈ Alive U γ, T < t → ∃ w ∈ Ioo 0 δ, w < R ∧ ω w = t
  log : ∀ w ∈ Ioo 0 R, W.branch (f ((e.sign * w : ℝ) : ℂ)) = (lg U γ (ω w)).im + j * fullTurn

theorem sign_abs (e : Side) {w : ℝ} : |e.sign * w| = |w| := by cases e <;> simp [Side.sign]

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]

theorem sign_ray (e : Side) {w : ℝ} (hw : 0 < w) : e.sign * w ∈ e.ray := by
  show 0 < e.sign * (e.sign * w)
  rw [← mul_assoc, sign_sq, one_mul]; exact hw

theorem ray_abs {e : Side} {y : ℝ} (hy : y ∈ e.ray) : y = e.sign * |y| ∧ 0 < |y| := by
  have h : 0 < e.sign * y := hy
  cases e
  · simp only [Side.sign, neg_mul, one_mul, neg_pos] at h ⊢
    rw [abs_of_neg h]; constructor <;> linarith
  · simp only [Side.sign, one_mul] at h ⊢
    rw [abs_of_pos h]; exact ⟨rfl, h⟩

section
variable {p : Seed} {U : Window} {m : ℂ → ℝ} {W : WallCollar} {γ : Ray} {j : ℤ} {x : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}

theorem lg_cont (h : N28_2Fin.Fine U γ) : ContinuousOn (lg U γ) (Alive U γ) := (h.logArc 0).cont

theorem lg_exp (h : N28_2Fin.Fine U γ) {t : ℝ} (ht : t ∈ Alive U γ) : Complex.exp (lg U γ t) = posAt U γ t := by
  unfold lg
  rw [Function.comp_apply, N29_1.exp_deck, h.walks.exp_logPath ht (h.ne_zero ht)]

theorem late_nebot (h : N28_2Fin.Fine U γ) {t : ℝ} (ht : t ∈ Alive U γ) : (late (Alive U γ)).NeBot :=
  N43_2Fin.neBot_late ⟨t, ht⟩ (isOpen_alive h.walks)

theorem exists_flk (hW : W.good p U m) (hN : N28_2Fin.Fine U γ) (hl : W.lands U p γ j x) (hS : W.sector U p γ j x e S α) :
    ∃ ω, Flk W U γ j e S.r S.f ω := by
  obtain ⟨hr, -, -, hSi, hSc, hS0, -, -, -, -, s, hs, ⟨-, hfi, -⟩, him, hval⟩ := hS
  obtain ⟨-, -, hlim, hlog⟩ := hl
  rw [arm_I] at hs him hval hlim hlog
  have hrp : 0 < S.r := by linarith
  have hat : ∀ t, Ray.atPoint U 0 γ t = posAt U γ t := fun t => by
    show (Ray.atClock (around U 0) γ t).η t + 0 = _
    rw [N25_6Fin.around_zero, add_zero]; rfl
  have hval' : ∀ t ∈ Alive U γ, s < t → W.inv (posAt U γ t) ∈ halfDisk W.r ∧ W.f (W.inv (posAt U γ t)) = posAt U γ t :=
    fun t ht hst => by
      have := hval t ht hst
      rwa [arm_pos hN ht, hat] at this
  have ho := isOpen_alive hN.walks
  set J := Alive U γ ∩ Ioi s with hJ
  have hJo : IsOpen J := ho.inter isOpen_Ioi
  have hJc : J.OrdConnected := N25_6Fin.ordConnected_alive.inter ordConnected_Ioi
  set β : ℝ → ℂ := fun t => W.inv (posAt U γ t) with hβ
  set σ : ℝ → ℂ := fun w => S.f ((e.sign * w : ℝ) : ℂ) with hσ
  have hNB := late_nebot hN hs
  have hbot : ∀ t ∈ Alive U γ, ∃ u ∈ Alive U γ, t < u := fun t ht => by
    obtain ⟨u, hu⟩ := (hNB.nonempty_of_mem (N25_6Fin.late_mem ht)); exact ⟨u, hu.1, hu.2⟩
  obtain ⟨t₀, ht₀, hst₀⟩ := hbot s hs
  have hlateJ : late J = late (Alive U γ) := by
    ext A
    rw [N43_2Fin.mem_late (show J.Nonempty from ⟨t₀, ht₀, hst₀⟩), N43_2Fin.mem_late ⟨s, hs⟩]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha.1, fun u hu => h ⟨⟨hu.1, lt_trans (show s < a from ha.2) hu.2⟩, hu.2⟩⟩
    · rintro ⟨a, ha, h⟩
      have h1 : max a t₀ ∈ J := by
        refine ⟨?_, lt_of_lt_of_le hst₀ (le_max_right _ _)⟩
        rcases le_total a t₀ with h2 | h2
        · rw [max_eq_right h2]; exact ht₀
        · rw [max_eq_left h2]; exact ha
      exact ⟨_, h1, fun u hu => h ⟨hu.1.1, lt_of_le_of_lt (le_max_left a t₀) (show max a t₀ < u from hu.2)⟩⟩
  have hβc : ContinuousOn β J := by
    have h1 : ContinuousOn (posAt U γ) J := fun t ht => (hN.walks.continuousAt_pos ht.1).continuousWithinAt
    exact (continuousOn_winv hW.1).comp h1 fun t ht => ⟨_, (hval' t ht.1 ht.2).1, (hval' t ht.1 ht.2).2⟩
  have hβi : InjOn β J := fun t ht u hu h => by
    have h1 : posAt U γ t = posAt U γ u := by
      rw [← (hval' t ht.1 ht.2).2, ← (hval' u hu.1 hu.2).2]
      exact congrArg W.f h
    have hE : ∀ v ∈ J, v ∈ {t | s ≤ t ∧ Ray.live (around U 0) γ t} := fun v hv =>
      ⟨le_of_lt hv.2, by rw [N25_6Fin.around_zero]; exact hv.1⟩
    exact hfi (hE t ht) (hE u hu) (by rw [hat, hat, h1])
  have hmap : ∀ w ∈ Icc 0 S.r, ((e.sign * w : ℝ) : ℂ) ∈ closure (halfDisk S.r) := fun w hw => by
    rcases hw.2.eq_or_lt with h | h
    · -- the end point
      have h1 : Tendsto (fun v : ℝ => ((e.sign * v : ℝ) : ℂ)) (𝓝[<] w) (𝓝 ((e.sign * w : ℝ) : ℂ)) :=
        ((by fun_prop : Continuous fun v : ℝ => ((e.sign * v : ℝ) : ℂ)).tendsto w).mono_left nhdsWithin_le_nhds
      refine isClosed_closure.mem_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < w by rw [h]; exact hrp)] with v hv
      exact real_mem (by rw [sign_abs, abs_of_pos hv.1]; linarith [hv.2])
    · exact real_mem (by rw [sign_abs, abs_of_nonneg hw.1]; exact h)
  have hσc : ContinuousOn σ (Icc 0 S.r) := hSc.comp (by fun_prop) hmap
  have hσi : InjOn σ (Icc 0 S.r) := fun u hu v hv h => by
    have h1 := Complex.ofReal_injective (hSi (hmap u hu) (hmap v hv) h)
    have h2 : e.sign * (e.sign * u) = e.sign * (e.sign * v) := by rw [h1]
    rwa [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul] at h2
  have himJ : β '' J = σ '' Ioo 0 S.r := by
    have h1 : β '' J = (W.arm U p γ j).pos '' J := image_congr fun t ht => (arm_pos hN ht.1).symm
    rw [h1, ← him]
    ext z
    constructor
    · rintro ⟨_, ⟨y, ⟨hy, hyr⟩, rfl⟩, rfl⟩
      obtain ⟨h2, h3⟩ := ray_abs hy
      exact ⟨|y|, ⟨h3, hyr⟩, by show S.f ((e.sign * |y| : ℝ) : ℂ) = _; rw [← h2]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨e.sign * w, ⟨sign_ray e hw.1, by rw [sign_abs, abs_of_pos hw.1]; exact hw.2⟩, rfl⟩, rfl⟩
  have hNB' : (late J).NeBot := by rw [hlateJ]; exact hNB
  have hσ0 : σ 0 = x := by show S.f ((e.sign * 0 : ℝ) : ℂ) = x; rw [mul_zero, Complex.ofReal_zero, hS0]
  have hlim' : Tendsto β (late J) (𝓝 (σ 0)) := by
    rw [hlateJ, hσ0]
    refine hlim.congr' ?_
    filter_upwards [N25_6Fin.late_mem hs] with t ht using arm_pos hN ht.1
  obtain ⟨ω, h1, h2, h3, h4, h5⟩ := flank_clock hJo hJc hβc hβi hσc hσi himJ hrp (fun t ht => N25_6Fin.late_mem ht) hlim'
  have hmem : ∀ w ∈ Ioo 0 S.r, S.f ((e.sign * w : ℝ) : ℂ) ∈ halfDisk W.r := fun w hw => by
    have h6 := (h3 w hw).2
    show σ w ∈ _
    rw [← h6]; exact (hval' _ (h3 w hw).1.1 (h3 w hw).1.2).1
  have hvl : ∀ w ∈ Ioo 0 S.r, W.f (S.f ((e.sign * w : ℝ) : ℂ)) = posAt U γ (ω w) := fun w hw => by
    have h6 := (h3 w hw).2
    show W.f (σ w) = _
    rw [← h6]; exact (hval' _ (h3 w hw).1.1 (h3 w hw).1.2).2
  refine ⟨ω, h1, h2, fun w hw => (h3 w hw).1.1, hmem, fun w hw => (h3 w hw).2.symm, hvl, fun δ hδ => ?_, ?_⟩
  · obtain ⟨T, hT, h6⟩ := h5 δ hδ
    exact ⟨T, hT.1, fun t ht hlt => h6 t ⟨ht, lt_trans (show s < T from hT.2) hlt⟩ hlt⟩
  · -- the branch
    have hlc : ContinuousOn (fun w => (lg U γ (ω w)).im + j * fullTurn) (Ioo 0 S.r) :=
      (Complex.continuous_im.comp_continuousOn ((lg_cont hN).comp h2 fun w hw => (h3 w hw).1.1)).add continuousOn_const
    have hbc : ContinuousOn (fun w => W.branch (S.f ((e.sign * w : ℝ) : ℂ))) (Ioo 0 S.r) :=
      hW.2.2.2.2.1.comp (hσc.mono Ioo_subset_Icc_self) hmem
    have hba : ∀ w ∈ Ioo 0 S.r, ArgOf (W.branch (S.f ((e.sign * w : ℝ) : ℂ))) (posAt U γ (ω w)) := fun w hw => by
      rw [← hvl w hw]; exact hW.2.2.2.2.2.1 _ (hmem w hw)
    have hla : ∀ w ∈ Ioo 0 S.r, ArgOf ((lg U γ (ω w)).im + j * fullTurn) (posAt U γ (ω w)) := fun w hw => by
      rw [N29_1.argOf_add_int_mul, ← lg_exp hN (h3 w hw).1.1]; exact N29_1.argOf_exp_im _
    obtain ⟨T, hT, h6⟩ := h5 S.r hrp
    obtain ⟨t, ⟨⟨-, h7⟩, h8⟩⟩ := (hlog.and (N25_6Fin.late_mem hT.1)).exists
    obtain ⟨w₀, hw₀, -, h9⟩ := h6 t ⟨h8.1, lt_trans (show s < T from hT.2) h8.2⟩ h8.2
    intro w hw
    have h10 := N27_4Fin.lift_diff isPreconnected_Ioo hbc hlc hba hla hw hw₀
    have h11 : W.branch (S.f ((e.sign * w₀ : ℝ) : ℂ)) = (lg U γ (ω w₀)).im + j * fullTurn := by
      have h12 : S.f ((e.sign * w₀ : ℝ) : ℂ) = (W.arm U p γ j).pos t := by
        rw [arm_pos hN h8.1, ← h9]; exact (h3 w₀ hw₀).2.symm
      rw [h12, ← h7, N25_6Fin.around_zero, h9]
      unfold lg
      simp only [Function.comp_apply, deck, Complex.add_im, Int.cast_zero]
      simp
      ring
    rw [h11, sub_self] at h10
    linarith

/-- **The turning at the landing.** -/
theorem turn_zero (hS : W.sector U p γ j x e S α) {y : ℂ} (hy : y ∈ closure (halfDisk S.r)) (hy0 : y ≠ 0) :
    S.turn 0 y = (S.f y - x).arg - y.arg := by
  obtain ⟨hr, -, hT, hSi, hSc, hS0, -, hSm, -, hw, -⟩ := hS
  have hrp : 0 < S.r := by linarith
  set K := closure (halfDisk S.r) with hK
  have h0 : (0 : ℂ) ∈ K := by simpa using real_mem (r := S.r) (t := 0) (by simpa using hrp)
  have hKi : ∀ z ∈ K, 0 ≤ z.im := fun z hz => (closure_hCap S.r (by rwa [hCap_pts])).1
  have hfi : ∀ z ∈ K, 0 ≤ (S.f z).im := fun z hz => by
    have h1 : S.f z ∈ closure (halfDisk W.r) := closure_mono hSm.image_subset (hSc.image_closure ⟨z, hz, rfl⟩)
    exact (closure_hCap W.r (by rwa [hCap_pts])).1
  have hsub : halfDisk S.r ⊆ K \ {0} := fun z hz => ⟨subset_closure hz, fun h => by
    have h1 : 0 < z.im := hz.1
    rw [show z = 0 from h] at h1; simp at h1⟩
  have hpre : IsPreconnected (K \ {(0 : ℂ)}) :=
    (halfDisk_simply hrp).2.1.isPreconnected.subset_closure hsub sdiff_subset
  have hne : ∀ z ∈ K \ {(0 : ℂ)}, S.f z - x ≠ 0 := fun z hz h => hz.2 (hSi hz.1 h0 (by rw [hS0]; exact sub_eq_zero.1 h))
  have h1 : ∀ {a b : ℂ}, a ∈ K \ {(0 : ℂ)} → b ∈ K \ {(0 : ℂ)} → S.turn 0 a - ((S.f a - x).arg - a.arg) =
      S.turn 0 b - ((S.f b - x).arg - b.arg) := fun ha hb => N27_4Fin.lift_diff hpre (a := fun z => S.turn 0 z) (b := fun z => (S.f z - x).arg - z.arg)
    (G := fun z => (S.f z - S.f 0) / (z - 0))
    (hT.1.comp (f := fun z : ℂ => ((0 : ℂ), z)) (by fun_prop) fun z hz => ⟨h0, hz.1, Ne.symm hz.2⟩)
    ((N29_7Fin.contOn_arg.comp ((hSc.mono sdiff_subset).sub continuousOn_const) fun z hz =>
      ⟨by simpa using hfi z hz.1, hne z hz⟩).sub (N29_7Fin.contOn_arg.comp continuousOn_id fun z hz => ⟨hKi z hz.1, hz.2⟩))
    (fun z hz => (hT.2 0 h0 z hz.1 (Ne.symm hz.2)).1)
    (fun z hz => by
      rw [hS0, sub_zero]
      exact N29_7Fin.argOf_div (N29_7Fin.argOf_principal (hne z hz)) (N29_7Fin.argOf_principal hz.2)) ha hb
  -- one point of the wall
  set y₀ : ℝ := e.opp.sign * (S.r / 2) with hy₀
  have hyr : |y₀| < S.r := by rw [hy₀, sign_abs, abs_of_pos (by linarith)]; linarith
  have hy₀0 : (y₀ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; intro h
    have := sign_abs e.opp (w := S.r / 2)
    rw [← hy₀, h, abs_zero, abs_of_pos (by linarith)] at this; linarith
  have hyK : (y₀ : ℂ) ∈ K \ {(0 : ℂ)} := ⟨real_mem hyr, hy₀0⟩
  obtain ⟨-, -, h2⟩ := hw y₀ (sign_ray e.opp (by linarith)) hyr
  have h3 := (hT.2 0 h0 y₀ hyK.1 (Ne.symm hy₀0)).1
  rw [h2] at h3
  have h4 := h3.2
  rw [show cis 0 = 1 by simp [cis], mul_one, hS0, sub_zero] at h4
  have h5 : 0 < ‖(S.f y₀ - x) / (y₀ : ℂ)‖ := by
    have := norm_pos_iff.2 h3.1
    rwa [hS0, sub_zero] at this
  have h6 : S.f y₀ - x = (‖(S.f y₀ - x) / (y₀ : ℂ)‖ : ℂ) * y₀ := by rw [← h4]; field_simp
  have h7 := h1 (show y ∈ K \ {(0 : ℂ)} from ⟨hy, hy0⟩) hyK
  rw [h2, h6, Complex.arg_real_mul _ h5, sub_self, sub_zero] at h7
  linarith

end

end IGBlueprint.Lib.N27_6Fin
