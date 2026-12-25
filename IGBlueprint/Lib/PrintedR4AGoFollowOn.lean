import IGBlueprint.Lib.PrintedR4AGoLift

/-!
# A line follows a path which has a limit

A line which has a germ of a path at one time follows the path as long as the path is locally a
line, and it reaches the limit of the path at a finite time of its own.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- **The line follows the path up to the time `S`.** -/
theorem follow_on {y : ℝ → ℂ} {y₀ : ℂ} (hR : Reg hk hG F φ w h y₀ y) {Λ : ℝ → ℂ}
    (hΛ : Continuous Λ) {r₀ S q₀ : ℝ} (hr : r₀ < S) (hq₀ : 0 < q₀)
    (hgm : Germ (fun m => exp (Λ m)) (fun m => exp (y m)) r₀ q₀) (hlog : y q₀ = Λ r₀)
    (hfl : ∀ r ∈ Ioo r₀ S, ∃ y' : ℝ → ℂ, ∃ q : ℝ, Fl hk hG F φ w p h y' q ∧
      Germ (fun m => exp (Λ m)) (fun m => exp (y' m)) r q ∧ y' q = Λ r)
    (hmem : ∀ r ∈ Icc r₀ S, exp (Λ r) ∈ points U) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc r₀ S) ∧ StrictMonoOn σ (Icc r₀ S) ∧ 0 < σ r₀ ∧
      ∀ r ∈ Icc r₀ S, y (σ r) = Λ r := by
  obtain ⟨ε, hε, σ, hσ0, hσ⟩ := hgm
  -- the logarithms agree near the first time
  have hJ : Icc (r₀ - ε) (r₀ + ε) ∈ 𝓝 r₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hcσ : ContinuousAt σ r₀ := hσ.cont.continuousAt hJ
  have hnear : ∀ᶠ m in 𝓝 r₀, y (σ m) = Λ m := by
    have h2 : ∀ᶠ m in 𝓝 r₀, y (σ m) - Λ m ∈ Metric.ball (0 : ℂ) 1 := by
      refine ((hR.cont.continuousAt.comp hcσ).sub hΛ.continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds ?_)
      show y (σ r₀) - Λ r₀ ∈ Metric.ball (0 : ℂ) 1
      rw [hσ0, hlog, sub_self]
      exact Metric.mem_ball_self one_pos
    filter_upwards [h2, hJ] with m hm hmJ
    have he : exp (y (σ m)) = exp (Λ m) := hσ.pos m hmJ
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h3 : ‖y (σ m) - Λ m‖ < 1 := mem_ball_zero_iff.1 hm
      have h4 : y (σ m) - Λ m = n * (2 * π * Complex.I) := by rw [hn]; ring
      rw [h4, norm_mul, Complex.norm_intCast] at h3
      have h5 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
      rw [h5] at h3
      nlinarith [Real.pi_gt_three]
    rw [hn, hn0]; simp
  obtain ⟨δ, hδ, hδn⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  rw [Real.closedBall_eq_Icc] at hδn
  -- the path: the line, then the given path
  set B : ℝ := q₀ + (S - r₀) with hB
  set x : ℝ → ℂ := fun q => if q ≤ q₀ then y q else Λ (r₀ + (q - q₀)) with hx
  have hxl : ∀ q ≤ q₀, x q = y q := fun q hq => ite_eq_left hq
  have hxr : ∀ q, q₀ ≤ q → x q = Λ (r₀ + (q - q₀)) := fun q hq => by
    rcases hq.eq_or_lt with rfl | hlt
    · rw [hxl q₀ le_rfl, sub_self, add_zero]; exact hlog
    · exact ite_eq_right (not_le.2 hlt)
  have hq₀B : q₀ < B := by rw [hB]; linarith
  have hmemI : ∀ q ∈ Icc q₀ B, r₀ + (q - q₀) ∈ Icc r₀ S := fun q hq => by
    rw [hB] at hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hxc : ContinuousOn x (Icc 0 B) := by
    have h1 : ContinuousOn x (Icc 0 q₀) := hR.cont.continuousOn.congr fun q hq => hxl q hq.2
    have h2 : ContinuousOn x (Icc q₀ B) :=
      (hΛ.comp (show Continuous fun q : ℝ => r₀ + (q - q₀) by fun_prop)).continuousOn.congr
        fun q hq => hxr q hq.1
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hq₀.le hq₀B.le] at h3
  have hGl : ∀ q < q₀, Germ (fun m => exp (x m)) (fun m => exp (y m)) q q := by
    intro q hq
    refine ⟨(q₀ - q) / 2, by linarith, id, rfl, continuousOn_id, strictMonoOn_id, fun m hm => ?_⟩
    show exp (y m) = exp (x m)
    rw [hxl m (by linarith [hm.2])]
  have hfx : ∀ q ∈ Ioo 0 B, Fl hk hG F φ w p h x q := by
    intro q hq
    rcases lt_trichotomy q q₀ with hlt | heq | hgt
    · exact fl_of_germ (hR.fl q hq.1) (hGl q hlt) (hxl q hlt.le)
    · rw [heq]
      refine fl_of_germ (hR.fl q₀ hq₀) ?_ (hxl q₀ le_rfl)
      set τ : ℝ → ℝ := fun m => if m ≤ q₀ then m else σ (r₀ + (m - q₀)) with hτ
      have hτl : ∀ m ≤ q₀, τ m = m := fun m hm => ite_eq_left hm
      have hτr : ∀ m, q₀ ≤ m → τ m = σ (r₀ + (m - q₀)) := fun m hm => by
        rcases hm.eq_or_lt with rfl | hlt
        · rw [hτl q₀ le_rfl, sub_self, add_zero, hσ0]
        · exact ite_eq_right (not_le.2 hlt)
      set d : ℝ := min δ ε with hd
      have hd0 : 0 < d := lt_min hδ hε
      have hdδ : d ≤ δ := min_le_left _ _
      have hdε : d ≤ ε := min_le_right _ _
      have hin : ∀ m ∈ Icc q₀ (q₀ + d), r₀ + (m - q₀) ∈ Icc (r₀ - ε) (r₀ + ε) := fun m hm =>
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hτc : ContinuousOn τ (Icc (q₀ - d) (q₀ + d)) := by
        have h1 : ContinuousOn τ (Icc (q₀ - d) q₀) :=
          continuousOn_id.congr fun m hm => hτl m hm.2
        have h2 : ContinuousOn τ (Icc q₀ (q₀ + d)) := by
          refine (hσ.cont.comp (Continuous.continuousOn (by fun_prop)) hin).congr fun m hm => ?_
          exact hτr m hm.1
        have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h3
      have hτm : StrictMonoOn τ (Icc (q₀ - d) (q₀ + d)) := by
        have h1 : StrictMonoOn τ (Icc (q₀ - d) q₀) := fun m hm n hn hmn => by
          rw [hτl m hm.2, hτl n hn.2]; exact hmn
        have h2 : StrictMonoOn τ (Icc q₀ (q₀ + d)) := fun m hm n hn hmn => by
          rw [hτr m hm.1, hτr n hn.1]
          exact hσ.mono (hin m hm) (hin n hn) (by linarith)
        have h3 := h1.union h2 (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
        rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h3
      refine ⟨d, hd0, τ, hτl q₀ le_rfl, hτc, hτm, fun m hm => ?_⟩
      show exp (y (τ m)) = exp (x m)
      rcases le_total m q₀ with hm1 | hm1
      · rw [hτl m hm1, hxl m hm1]
      · have h6 : r₀ + (m - q₀) ∈ Icc (r₀ - δ) (r₀ + δ) :=
          ⟨by linarith, by linarith [hm.2]⟩
        rw [hτr m hm1, hxr m hm1, hδn h6]
    · have hr' : r₀ + (q - q₀) ∈ Ioo r₀ S := by
        have h2 := hq.2
        rw [hB] at h2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨y', q', hfl', hgj, hlj⟩ := hfl _ hr'
      have h1 : Germ (fun m => exp (x m)) (fun m => exp (Λ m)) q (r₀ + (q - q₀)) := by
        refine ⟨(q - q₀) / 2, by linarith, fun m => r₀ + (m - q₀), rfl,
          Continuous.continuousOn (by fun_prop), fun m _ n _ hmn => by
            show r₀ + (m - q₀) < r₀ + (n - q₀)
            linarith, fun m hm => ?_⟩
        show exp (Λ (r₀ + (m - q₀))) = exp (x m)
        rw [hxr m (by linarith [hm.1])]
      exact fl_of_germ hfl' (h1.trans hgj) ((hxr q hgt.le).trans hlj.symm)
  have hnl : ∀ r ∈ Icc 0 B, ¬Tendsto (fun r => exp (y r)) atTop (𝓝 (exp (x r))) := by
    intro r hr'
    refine hR.nolim _ ⟨?_, Complex.exp_ne_zero _⟩
    rcases le_or_gt r q₀ with hle | hgt
    · rw [hxl r hle]; exact hR.mem r
    · rw [hxr r hgt.le]; exact hmem _ (hmemI r ⟨hgt.le, hr'.2⟩)
  have hσ₀ : Fol (fun r => exp (x r)) (fun r => exp (y r)) 0 q₀ id :=
    ⟨continuousOn_id, strictMonoOn_id, fun r hr' => by
      show exp (y r) = exp (x r)
      rw [hxl r hr'.2]⟩
  obtain ⟨ψ, hψ0, hψ⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (p := p)
    (h := h) hxc hR.cont (hxl 0 hq₀.le) hfx hR.fl hnl hq₀ hq₀B.le (σ₀ := id) rfl hσ₀
  have h0B : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, (hq₀.trans hq₀B).le⟩
  have hsame : EqOn (fun r => y (ψ r)) x (Icc 0 B) :=
    log_eqOn isPreconnected_Icc (hR.cont.comp_continuousOn hψ.cont) hxc hψ.pos (a := 0) h0B
      (by show y (ψ 0) = x 0; rw [hψ0, hxl 0 hq₀.le])
  -- the logarithms agree on the first piece, so the clock there is near `id`
  have hmaps : MapsTo (fun r => q₀ + (r - r₀)) (Icc r₀ S) (Icc q₀ B) := fun r hr' => by
    rw [hB]; exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  have hsub : Icc q₀ B ⊆ Icc 0 B := Icc_subset_Icc hq₀.le le_rfl
  have hval : ∀ r ∈ Icc r₀ S, y (ψ (q₀ + (r - r₀))) = Λ r := fun r hr' => by
    have h1 := hmaps hr'
    refine (hsame (hsub h1)).trans ?_
    rw [hxr _ h1.1]
    congr 1
    ring
  have hψc : ContinuousOn (fun r => ψ (q₀ + (r - r₀))) (Icc r₀ S) :=
    (hψ.cont.mono hsub).comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hψm : StrictMonoOn (fun r => ψ (q₀ + (r - r₀))) (Icc r₀ S) := fun a ha b hb hab =>
    hψ.mono (hsub (hmaps ha)) (hsub (hmaps hb)) (by linarith)
  refine ⟨_, hψc, hψm, ?_, hval⟩
  have h1 : (q₀ : ℝ) ∈ Icc 0 B := ⟨hq₀.le, hq₀B.le⟩
  have h2 := hψ.mono h0B h1 hq₀
  rw [hψ0] at h2
  show 0 < ψ (q₀ + (r₀ - r₀))
  rwa [sub_self, add_zero]

end IGBlueprint.PrintedIV.R4A
