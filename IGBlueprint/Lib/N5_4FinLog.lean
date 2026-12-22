import IGBlueprint.Lib.N5_4FinArg
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Node 5.4, unforced launch: the pocket collapses to one point at its own scale

As the time `s` tends to the landing, the angles of the pocket tend to zero (`Slit.arg_le`). The
logarithm of the centered map is holomorphic in the symmetric pocket with imaginary part the angle,
so by Borel–Carathéodory on disks and connectedness of the pocket, its increments tend to zero
locally uniformly: `f_s z / f_s x* → 1` uniformly on compact subsets of the pocket (`Slit.pocket_tendsto`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)

/-- The centered map is holomorphic near every alive point. -/
theorem Alive.differentiableAt {W : ℝ → ℝ} (hW : Continuous W) {z : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : Alive W z s) : DifferentiableAt ℂ (fwdMap W s) z := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨δ, hδ, hl⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol hs hv
  exact (InteractingSLE.ZhanGT4.differentiableOn_fwdMap_aliveDisc hW hv hδ hl
    ⟨hs, le_rfl⟩).differentiableAt
    (ball_mem_nhds _ (InteractingSLE.ZhanGT4.aliveRad_pos hδ))

theorem Alive.fwdMap_conj {W : ℝ → ℝ} (hW : Continuous W) {z : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : Alive W z s) : fwdMap W s (conj z) = conj (fwdMap W s z) := by
  obtain ⟨v, hv⟩ := h
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨hs, le_rfl⟩,
    InteractingSLE.fwdMap_eq_of_isForwardSol hW (InteractingSLE.isForwardSol_conj hv) ⟨hs, le_rfl⟩]

namespace Slit

variable {U : ℝ → ℝ} {τ x₀ : ℝ} {η : ℝ → ℂ} {D : Set ℂ} (S : Slit U τ η x₀ D)
include S

theorem map_real_pos {x s : ℝ} (hx : x ∈ Ioo 0 x₀) (hs : s ∈ Ico 0 τ) :
    0 < (fwdMap U s x).re ∧ fwdMap U s x = ((fwdMap U s x).re : ℂ) := by
  obtain ⟨v, hv⟩ := S.alive_pocket ((S.hDreal x).2 hx) hs
  exact ⟨InteractingSLE.re_fwdMap_pos S.hU S.hU0 hx.1 hv ⟨hs.1, le_rfl⟩,
    InteractingSLE.fwdMap_eq_ofReal_re S.hU hv ⟨hs.1, le_rfl⟩⟩

theorem map_H {z : ℂ} (hz : z ∈ D) (hzH : z ∈ H) {s : ℝ} (hs : s ∈ Ico 0 τ) : fwdMap U s z ∈ H :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap S.hU hs.1 ⟨hzH, S.notMem_hull hz hs⟩

/-- Points of the pocket are in the upper half-plane, real, or mirror images. -/
theorem cases_pocket {z : ℂ} (hz : z ∈ D) :
    z ∈ H ∨ (∃ x ∈ Ioo 0 x₀, z = (x : ℂ)) ∨ conj z ∈ D ∩ H := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · refine Or.inr (Or.inr ⟨S.hDconj z hz, ?_⟩)
    show 0 < (conj z).im
    rw [conj_im]; linarith
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    exact Or.inr (Or.inl ⟨z.re, (S.hDreal _).1 (e ▸ hz), e⟩)
  · exact Or.inl h

theorem map_slitPlane {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : s ∈ Ico 0 τ) :
    fwdMap U s z ∈ slitPlane := by
  rcases S.cases_pocket hz with h | ⟨x, hx, rfl⟩ | h
  · exact Or.inr (ne_of_gt (S.map_H hz h hs))
  · exact Or.inl (S.map_real_pos hx hs).1
  · have h1 : 0 < (fwdMap U s (conj z)).im := S.map_H h.1 h.2 hs
    rw [(S.alive_pocket hz hs).fwdMap_conj S.hU hs.1, conj_im] at h1
    exact Or.inr (by linarith)

theorem abs_arg_le {s δ R : ℝ} (hs : s ∈ Ico 0 τ) (hδ : 0 < δ) (hδR : δ < R)
    (hδη : ∀ t ∈ Icc s τ, ‖η t - x₀‖ < δ) (hR : ∀ z ∈ D, ‖z - x₀‖ ≤ R) :
    ∀ z ∈ D, |arg (fwdMap U s z)| ≤
      Real.pi / Real.log (R / δ) * (Real.log R - Real.log ‖z - x₀‖) := by
  have key := S.arg_le hs hδ hδR hδη hR
  have hL : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).2 hδR)
  intro z hz
  rcases S.cases_pocket hz with h | ⟨x, hx, rfl⟩ | h
  · rw [abs_of_nonneg (arg_nonneg_iff.2 (show 0 ≤ (fwdMap U s z).im from
      (show 0 < (fwdMap U s z).im from S.map_H hz h hs).le))]
    exact key z ⟨hz, h⟩
  · obtain ⟨h1, h2⟩ := S.map_real_pos hx hs
    rw [h2, arg_ofReal_of_nonneg h1.le, abs_zero]
    refine mul_nonneg (div_pos Real.pi_pos hL).le (sub_nonneg.2 (Real.log_le_log ?_ (hR _ hz)))
    exact norm_pos_iff.2 (sub_ne_zero.2 fun e => S.notMem_x₀ (e ▸ hz))
  · have h1 := key _ h
    have h2 : arg (fwdMap U s (conj z)) = -arg (fwdMap U s z) := by
      rw [(S.alive_pocket hz hs).fwdMap_conj S.hU hs.1, arg_conj,
        ite_eq_right (slitPlane_arg_ne_pi (S.map_slitPlane hz hs))]
    have h3 : ‖conj z - (x₀ : ℂ)‖ = ‖z - x₀‖ := by
      rw [← Complex.norm_conj (z - x₀), map_sub, conj_ofReal]
    rw [h2, h3] at h1
    have h4 : 0 ≤ arg (fwdMap U s (conj z)) := arg_nonneg_iff.2
      (show 0 < (fwdMap U s (conj z)).im from S.map_H h.1 h.2 hs).le
    rw [h2] at h4
    rw [abs_of_nonpos (by linarith)]
    exact h1

theorem ev_mem : ∀ᶠ s in 𝓝[<] τ, s ∈ Ico 0 τ := by
  filter_upwards [Ioo_mem_nhdsLT S.hτ] with s hs using ⟨hs.1.le, hs.2⟩

/-- Near the landing, the angles are small off a neighborhood of the landing point. -/
theorem ev_arg {m : ℝ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] τ, ∀ z ∈ D, m ≤ ‖z - x₀‖ → |arg (fwdMap U s z)| ≤ ε := by
  obtain ⟨R, hR1, hR⟩ : ∃ R > 1, ∀ z ∈ D, ‖z - x₀‖ ≤ R := by
    obtain ⟨R, hR⟩ := S.hDb.subset_closedBall (x₀ : ℂ)
    exact ⟨max R 2, by simp, fun z hz => ((dist_eq z x₀) ▸ mem_closedBall.1 (hR hz)).trans
      (le_max_left _ _)⟩
  set A := max (Real.log R - Real.log m) 0 with hA
  -- choose `δ` with `π A / log (R/δ) ≤ ε`
  obtain ⟨δ, hδ, hδR, hδε⟩ : ∃ δ > 0, δ < R ∧ Real.pi / Real.log (R / δ) * A ≤ ε := by
    set B := Real.pi * A / ε + 1 with hB
    have hB0 : 0 < B := by positivity
    refine ⟨R * Real.exp (-B), by positivity, ?_, ?_⟩
    · have : Real.exp (-B) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      nlinarith
    · have e : Real.log (R / (R * Real.exp (-B))) = B := by
        rw [div_mul_eq_div_div, div_self (by linarith), Real.log_div one_ne_zero
          (Real.exp_pos _).ne', Real.log_one, Real.log_exp]; ring
      rw [e, div_mul_eq_mul_div, div_le_iff₀ hB0, hB]
      have : ε * (Real.pi * A / ε + 1) = Real.pi * A + ε := by field_simp
      rw [this]; linarith
  have hc : ContinuousWithinAt η (Icc 0 τ) τ := S.cont τ ⟨S.hτ.le, le_rfl⟩
  obtain ⟨r, hr, hrη⟩ := Metric.continuousWithinAt_iff.1 hc δ hδ
  filter_upwards [S.ev_mem, Ioo_mem_nhdsLT (show τ - r < τ by linarith)] with s hs hsr z hz hzm
  have hδη : ∀ t ∈ Icc s τ, ‖η t - x₀‖ < δ := fun t ht => by
    have := hrη ⟨hs.1.trans ht.1, ht.2⟩ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, hsr.1])
    rwa [dist_eq, S.one] at this
  refine (S.abs_arg_le hs hδ hδR hδη hR z hz).trans (le_trans ?_ hδε)
  have hL : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).2 hδR)
  refine mul_le_mul_of_nonneg_left ?_ (div_pos Real.pi_pos hL).le
  have := Real.log_le_log hm hzm
  exact (by linarith : _ ≤ Real.log R - Real.log m).trans (le_max_left _ _)

/-- Local oscillation of the logarithm. -/
theorem ev_osc {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall z₀ r ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] τ, ∀ z ∈ closedBall z₀ (r / 2),
      ‖log (fwdMap U s z) - log (fwdMap U s z₀)‖ ≤ ε := by
  obtain ⟨m, hm, hmz⟩ : ∃ m > 0, ∀ z ∈ closedBall z₀ r, m ≤ ‖z - x₀‖ := by
    have hx : (x₀ : ℂ) ∉ closedBall z₀ r := fun h => S.notMem_x₀ (hsub h)
    obtain ⟨m, hm, hd⟩ := Metric.isOpen_iff.1 isClosed_closedBall.isOpen_compl _ hx
    refine ⟨m, hm, fun z hz => not_lt.1 fun h => hd (by rwa [mem_ball, dist_eq]) hz⟩
  filter_upwards [S.ev_mem, S.ev_arg hm (show 0 < ε / 4 by linarith)] with s hs harg z hz
  set F : ℂ → ℂ := fun w => -I * (log (fwdMap U s (z₀ + w)) - log (fwdMap U s z₀)) with hF
  have hmem : ∀ w ∈ ball (0 : ℂ) r, z₀ + w ∈ closedBall z₀ r := fun w hw => by
    rw [mem_closedBall, dist_eq, add_sub_cancel_left]; exact (mem_ball_zero_iff.1 hw).le
  have hFd : DifferentiableOn ℂ F (ball 0 r) := by
    intro w hw
    have hD := hsub (hmem w hw)
    have h1 : DifferentiableAt ℂ (fun w => fwdMap U s (z₀ + w)) w :=
      DifferentiableAt.comp w (f := fun w => z₀ + w)
        ((S.alive_pocket hD hs).differentiableAt S.hU hs.1) (by fun_prop)
    exact (((h1.clog (S.map_slitPlane hD hs)).sub_const _).const_mul _).differentiableWithinAt
  have hz₀ : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr.le
  have hFre : MapsTo F (ball 0 r) {z | z.re ≤ ε / 2} := by
    intro w hw
    have h1 := harg _ (hsub (hmem w hw)) (hmz _ (hmem w hw))
    have h2 := harg _ (hsub hz₀) (hmz _ hz₀)
    have e : (F w).re = arg (fwdMap U s (z₀ + w)) - arg (fwdMap U s z₀) := by
      simp [hF, Complex.log_im]
    show (F w).re ≤ ε / 2
    rw [e]
    have := (abs_le.1 h1).2
    have := (abs_le.1 h2).1
    linarith
  have hzr : ‖z - z₀‖ ≤ r / 2 := by rw [← dist_eq]; exact hz
  have h0 : F 0 = 0 := by simp [hF]
  have h := Complex.borelCaratheodory_zero (show 0 < ε / 2 by linarith) hFd hFre hr
    (z := z - z₀) (mem_ball_zero_iff.2 (by linarith)) h0
  have e : ‖F (z - z₀)‖ = ‖log (fwdMap U s z) - log (fwdMap U s z₀)‖ := by
    simp [hF]
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (z - z₀)]

/-- **Uniform convergence of the logarithmic increments on compact subsets of the pocket.** -/
theorem ev_log {x : ℝ} (hx : x ∈ Ioo 0 x₀) {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ D) :
    ∀ ε > 0, ∀ᶠ s in 𝓝[<] τ, ∀ z ∈ C, ‖log (fwdMap U s z) - log (fwdMap U s x)‖ ≤ ε := by
  have hball : ∀ z ∈ D, ∃ r > 0, closedBall z r ⊆ D := fun z hz =>
    Metric.nhds_basis_closedBall.mem_iff.1 (S.hDo.mem_nhds hz)
  set A : Set ℂ := {z ∈ D | ∀ ε > 0, ∀ᶠ s in 𝓝[<] τ,
    ‖log (fwdMap U s z) - log (fwdMap U s x)‖ ≤ ε} with hA
  have hxD := (S.hDreal x).2 hx
  have hstep : ∀ z₀ r, 0 < r → closedBall z₀ r ⊆ D → ∀ z ∈ closedBall z₀ (r / 2),
      (z ∈ A ↔ z₀ ∈ A) := by
    intro z₀ r hr hsub z hz
    have hzD : z ∈ D := hsub (closedBall_subset_closedBall (by linarith) hz)
    have hz₀D : z₀ ∈ D := hsub (mem_closedBall_self hr.le)
    constructor
    · rintro ⟨-, h⟩
      refine ⟨hz₀D, fun ε hε => ?_⟩
      filter_upwards [h (ε / 2) (by linarith), S.ev_osc hr hsub (show 0 < ε / 2 by linarith)]
        with s h1 h2
      have h3 := h2 z hz
      rw [norm_sub_rev] at h3
      calc _ ≤ ‖log (fwdMap U s z₀) - log (fwdMap U s z)‖ + ‖log (fwdMap U s z) -
            log (fwdMap U s x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε := by linarith
    · rintro ⟨-, h⟩
      refine ⟨hzD, fun ε hε => ?_⟩
      filter_upwards [h (ε / 2) (by linarith), S.ev_osc hr hsub (show 0 < ε / 2 by linarith)]
        with s h1 h2
      have h3 := h2 z hz
      calc _ ≤ ‖log (fwdMap U s z) - log (fwdMap U s z₀)‖ + ‖log (fwdMap U s z₀) -
            log (fwdMap U s x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε := by linarith
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨r, hr, hsub⟩ := hball z hz.1
    exact mem_of_superset (closedBall_mem_nhds z (show 0 < r / 2 by linarith))
      fun w hw => (hstep z r hr hsub w hw).2 hz
  have hDA : D ⊆ A := by
    refine S.hDc.subset_of_closure_inter_subset hAo
      ⟨x, hxD, hxD, fun ε hε => Eventually.of_forall fun s => by simp [hε.le]⟩ ?_
    rintro w ⟨hwA, hwD⟩
    obtain ⟨r, hr, hsub⟩ := hball w hwD
    obtain ⟨z, hz, hzA⟩ := _root_.mem_closure_iff.1 hwA (ball w (r / 2)) isOpen_ball
      (mem_ball_self (by linarith))
    exact (hstep w r hr hsub z (ball_subset_closedBall hz)).1 hzA
  refine hC.induction_on (p := fun K => ∀ ε > 0, ∀ᶠ s in 𝓝[<] τ, ∀ z ∈ K,
    ‖log (fwdMap U s z) - log (fwdMap U s x)‖ ≤ ε) ?_ ?_ ?_ ?_
  · exact fun ε _ => Eventually.of_forall fun s z hz => absurd hz (notMem_empty z)
  · exact fun K K' hKK h ε hε => (h ε hε).mono fun s hs z hz => hs z (hKK hz)
  · exact fun K K' h h' ε hε => ((h ε hε).and (h' ε hε)).mono fun s hs z hz =>
      hz.elim (hs.1 z) (hs.2 z)
  · intro z₀ hz₀
    obtain ⟨r, hr, hsub⟩ := hball z₀ (hCD hz₀)
    refine ⟨closedBall z₀ (r / 2), mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds _ (by linarith)), fun ε hε => ?_⟩
    filter_upwards [(hDA (hCD hz₀)).2 (ε / 2) (by linarith),
      S.ev_osc hr hsub (show 0 < ε / 2 by linarith)] with s h1 h2 z hz
    calc _ ≤ ‖log (fwdMap U s z) - log (fwdMap U s z₀)‖ + ‖log (fwdMap U s z₀) -
          log (fwdMap U s x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε := by linarith [h2 z hz]

/-- **The pocket collapses at its own scale**: `f_s z / f_s x → 1` uniformly on compact subsets. -/
theorem pocket_tendsto {x : ℝ} (hx : x ∈ Ioo 0 x₀) {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ D)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[<] τ, ∀ z ∈ C,
      ‖fwdMap U s z - fwdMap U s x‖ ≤ ε * (fwdMap U s x).re := by
  filter_upwards [S.ev_mem, S.ev_log hx hC hCD (min (ε / 2) 1) (by positivity)] with s hs h z hz
  obtain ⟨h1, h2⟩ := S.map_real_pos hx hs
  have hx0 : fwdMap U s x ≠ 0 := by rw [h2]; exact_mod_cast h1.ne'
  have hz0 : fwdMap U s z ≠ 0 := slitPlane_ne_zero (S.map_slitPlane (hCD hz) hs)
  set a := log (fwdMap U s z) - log (fwdMap U s x) with ha
  have h3 : fwdMap U s z - fwdMap U s x = (exp a - 1) * fwdMap U s x := by
    rw [ha, exp_sub, exp_log hz0, exp_log hx0]; field_simp
  have h4 : ‖exp a - 1‖ ≤ 2 * ‖a‖ :=
    Complex.norm_exp_sub_one_le ((h z hz).trans (min_le_right _ _))
  have h5 : ‖fwdMap U s x‖ = (fwdMap U s x).re := by
    conv_lhs => rw [h2]
    rw [norm_real, Real.norm_eq_abs, abs_of_pos h1]
  rw [h3, norm_mul, h5]
  refine mul_le_mul_of_nonneg_right (h4.trans ?_) h1.le
  have := (h z hz).trans (min_le_left _ _)
  linarith

end Slit

end IGBlueprint.Lib.N5_4Fin
