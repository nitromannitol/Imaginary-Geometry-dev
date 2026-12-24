import IGBlueprint.Lib.N79_1FsePla
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 79.1, second line: rays of the disc field run along short rays from any dense family

`ae_along`: the merging `ae_merge`, read off the canonical representative of the plane field on a disc. `ae_disc`: the same for the rays of a field of the disc with the
argument in one branch, since its law modulo constants is absolutely continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fse

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ForP IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle
open IGBlueprint.Lib.N28_4Fin (Nice Ridge ln sd pos plaw good)
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N79_1RadialRay (argAt)

variable {q : ℝ} {a z : ℂ} {d f : ℝ}

/-- A curve in the disc of centre `a` and radius `d` runs, near each inner time, along short curves `S i c δ η ε` from the points `Z i`. -/
def Along (R : Curve) (a : ℂ) (d f : ℝ) (Z : ℕ → ℂ) (S : ℕ → ℂ → ℚ → ℚ → ℚ → Curve) : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) 1, ∃ x ∈ closedBall a d, R.run p = pt x ∧ ∀ N ∈ 𝓝 x, ∃ (i : ℕ) (c : ℂ) (δ η ε : ℚ) (u v : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧
    ball c (ε : ℝ) ⊆ N ∩ ball a f ∧ Z i ∈ ball c (δ : ℝ) ∧ 0 ≤ u ∧ u < p ∧ p < v ∧ v ≤ 1 ∧ (R.part u v).subarc (S i c δ η ε)

theorem ratPoint_ratC {c : ℂ} (h : ratPoint c) : ∃ k : ℚ × ℚ, c = ratC k := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨(x, y), by apply Complex.ext <;> simp [ratC]⟩

/-- A part of a stopped ray inside a window of time is a piece of the window. -/
theorem part_window {e : PlaneRay} (hR : Ridge (pos e z) z) {R : Curve} {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ioc 0 1)) (hm : StrictMonoOn τ (Ioc 0 1))
    (hr : ∀ c ∈ Ioc (0 : ℝ) 1, R.run c = pt (pos e z (τ c))) {u v r t : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) (h1 : r ≤ τ u) (h2 : τ v ≤ t) :
    (R.part u v).subarc (Curve.ofFun fun s => pt (pos e z (r + (t - r) * s))) := by
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, huv.le.trans hv⟩
  have hv' : v ∈ Ioc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
  have hAB : τ u < τ v := hm hu' hv' huv
  have hrt : 0 < t - r := by linarith
  have hd : 0 < τ v - τ u := sub_pos.2 hAB
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, u + (v - u) * s ∈ Icc u v := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hsub : Icc u v ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨hu.trans_le hs.1, hs.2.trans hv⟩
  have hF : Continuous fun s : ℝ => pt (pos e z (r + (t - r) * s)) := OnePoint.continuous_coe.comp (hR.cont.comp (by fun_prop : Continuous fun s : ℝ => r + (t - r) * s))
  have hg : Continuous fun s : ℝ => pt (pos e z (τ u + (τ v - τ u) * s)) :=
    OnePoint.continuous_coe.comp (hR.cont.comp (by fun_prop : Continuous fun s : ℝ => τ u + (τ v - τ u) * s))
  have hw := N79_1SubarcKit.ofFun_window_subarc hF.continuousOn (α := (τ u - r) / (t - r)) (β := (τ v - r) / (t - r)) (div_nonneg (by linarith) hrt.le)
    (div_le_div_of_nonneg_right (by linarith) hrt.le) ((div_le_one hrt).2 (by linarith))
  have e1 : (fun s : ℝ => pt (pos e z (r + (t - r) * ((τ u - r) / (t - r) + ((τ v - r) / (t - r) - (τ u - r) / (t - r)) * s)))) =
      fun s => pt (pos e z (τ u + (τ v - τ u) * s)) := by
    funext s; congr 2; field_simp; ring
  rw [e1] at hw
  have hτc : ContinuousOn τ (Icc u v) := hc.mono hsub
  have hk : N62_7Fin.Clk fun s => (τ (u + (v - u) * s) - τ u) / (τ v - τ u) := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · have := hm.monotoneOn (hsub (hin x hx)) (hsub (hin y hy)) (by nlinarith)
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    · have k1 := hm.monotoneOn hu' (hsub (hin x hx)) (hin x hx).1
      have k2 := hm.monotoneOn (hsub (hin x hx)) hv' (hin x hx).2
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · obtain ⟨x, hx, e2⟩ := intermediate_value_Icc huv.le hτc (show τ u + (τ v - τ u) * y ∈ Icc (τ u) (τ v) from ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩)
      have hvu : 0 < v - u := sub_pos.2 huv
      refine ⟨(x - u) / (v - u), ⟨div_nonneg (by linarith [hx.1]) hvu.le, (div_le_one hvu).2 (by linarith [hx.2])⟩, ?_⟩
      show (τ (u + (v - u) * ((x - u) / (v - u))) - τ u) / (τ v - τ u) = y
      rw [mul_div_cancel₀ _ hvu.ne', add_sub_cancel, e2, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  have e3 : R.part u v = Curve.ofFun fun s => pt (pos e z (τ u + (τ v - τ u) * s)) := by
    refine N62_7Fin.ofFun_reparam hg.continuousOn hk fun s hs => ?_
    show pt (pos e z (τ u + (τ v - τ u) * ((τ (u + (v - u) * s) - τ u) / (τ v - τ u)))) = R.run (u + (v - u) * s)
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, hr _ (hsub (hin s hs))]
  rw [e3]; exact hw

/-- **The merging, read off the field on a disc.** -/
theorem ae_along (hq : flowing q) (hG : PlaneGraph (sd q)) {F : WPField (sd q).r → PlaneRay} (hF : PlaneVersion (sd q) F) {Z : ℕ → ℂ} (hZ : DenseRange Z)
    (hz : z ∈ ball a d) (hdf : d < f) :
    ∀ᵐ h ∂plaw (sd q), Along (read hq hG 0 a z d f (code (sd q).r (win (ball a f)) h)) a d f Z
      fun i c δ η _ => read hq hG 0 c (Z i) δ η (code (sd q).r (win (ball a f)) h) := by
  have hpt : ∀ (x : ℂ) (r : ℝ), points (win (ball x r)) = ball x r := N79_1.points_disc
  have hXne : (points (win (ball a f))).Nonempty := ⟨z, by rw [hpt]; exact ball_subset_ball hdf.le hz⟩
  have h2 : ∀ᵐ h ∂plaw (sd q), ∀ (i : ℕ) (k : ℚ × ℚ) (δ η : ℚ), Z i ∈ ball (ratC k) (δ : ℝ) → (δ : ℝ) < η → ball (ratC k) (η : ℝ) ⊆ ball a f →
      read hq hG 0 (ratC k) (Z i) δ η (code (sd q).r (win (ball a f)) h) =
        seen (N28_4Fin.ray F 0 (Z i) h) (Z i) ((N28_4Fin.ray F 0 (Z i) h).exitTime (around (win (ball (ratC k) (δ : ℝ))) (Z i))) := by
    simp only [ae_all_iff]
    intro i k δ η k1 k2 k3
    exact ae_read_plane hq hG hF 0 0 (zero_mul _) k1 k2 hXne (by change points _ ⊆ points _; rw [hpt, hpt]; exact k3)
  filter_upwards [ae_merge hq hG hF hZ z, ae_read_plane hq hG hF 0 0 (zero_mul _) hz hdf hXne le_rfl, h2, N28_4Fin.ae_ray hq hF 0 z] with h x1 x2 x3 hn p hp
  rw [x2]
  set e := N28_4Fin.ray F 0 z h with he
  set R := seen e z (e.exitTime (around (win (ball a d)) z)) with hRd
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, (R.part 0 1).run s = R.run s := fun s hs => by rw [N1_1.part_run R h1I hs, one_mul]
  obtain ⟨τ, t1, t2, t3⟩ := seen_part (hn.ridge z) (e.exitTime (around (win (ball a d)) z)) le_rfl zero_lt_one le_rfl
  have t3' : ∀ c ∈ Ioc (0 : ℝ) 1, R.run c = pt (pos e z (τ c)) := fun c hc => (hrun c ⟨hc.1.le, hc.2⟩).symm.trans (t3 c hc).1
  have hpI : p ∈ Ioc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hz0 : (0 : ℂ) ∈ ball (a - z) d := by rw [mem_ball_iff_norm] at hz ⊢; simpa [norm_sub_rev] using hz
  have hmem : pos e z (τ p) ∈ closedBall a d := by
    have h1 := seen_mem (hn.ridge z) hz0 le_rfl zero_lt_one le_rfl p ⟨hp.1.le, hp.2.le⟩
    rw [← N79_1.around_disc, ← hRd, hrun p ⟨hp.1.le, hp.2.le⟩, t3' p hpI] at h1
    obtain ⟨y, hy, hy'⟩ := h1
    rwa [← OnePoint.coe_injective hy']
  refine ⟨_, hmem, t3' p hpI, fun N hN => ?_⟩
  have hN' : N ∩ ball a f ∈ 𝓝 (ln F 0 z h (τ p)) := inter_mem hN (isOpen_ball.mem_nhds (closedBall_subset_ball hdf hmem))
  obtain ⟨i, c, δ, η, ε, r, t, k1, k2, k3, k4, k5, k6, k7, k8⟩ := x1 (τ p) _ hN'
  have hc : ContinuousAt τ p := t1.continuousAt (Ioc_mem_nhds hp.1 hp.2)
  obtain ⟨ν, hν, hν'⟩ := Metric.eventually_nhds_iff.1 ((hc.eventually (Ioo_mem_nhds k6 k7)).and (Ioo_mem_nhds hp.1 hp.2))
  have q1 := hν' (y := p - ν / 2) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hν)]; exact half_lt_self hν)
  have q2 := hν' (y := p + ν / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hν)]; exact half_lt_self hν)
  have hηε : (η : ℝ) ≤ ε := by exact_mod_cast k3.le
  obtain ⟨k, rfl⟩ := ratPoint_ratC k1
  refine ⟨i, ratC k, δ, η, ε, p - ν / 2, p + ν / 2, k1, k2, k3, k4, k5, q1.2.1.le, by linarith, by linarith, q2.2.2.le, ?_⟩
  dsimp only
  rw [x3 i k δ η k5 (by exact_mod_cast k2) (((ball_subset_ball hηε).trans k4).trans inter_subset_right)]
  exact N63_1Fin.subarc_trans (part_window (hn.ridge z) t1 t2 t3' q1.2.1 (by linarith) q2.2.2.le q1.1.1.le q2.1.2.le) k8

/-! ### The rays of the field of the disc -/

theorem harmonic_argAt (s β : ℝ) {S : Set ℂ} (hS : IsOpen S) (h : ∀ ζ ∈ S, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) : Harmonic S fun ζ => s * argAt β ζ := by
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => Complex.log (ζ * Complex.exp (-(β : ℂ) * Complex.I))) S :=
    DifferentiableOn.clog (by fun_prop) fun ζ hζ => Or.inl (h ζ hζ)
  have h1 := harmonic_branch hS hd (-s) (s * β)
  have e : (fun ζ => s * argAt β ζ) = fun ζ : ℂ => -(-s) * (Complex.log (ζ * Complex.exp (-(β : ℂ) * Complex.I))).im + s * β := by
    funext ζ; unfold argAt; rw [Complex.log_im]; ring
  rw [e]; exact h1

theorem zb_disk : LQGMetric.ZBAdmissible dWin := zb_of_subset_ball one_pos (by rw [N21_1Pair.points_diskWin]; rfl)

/-- A ray of the disc field is read off the field on a larger disc. -/
theorem ae_ray_read (hq : flowing q) (hG : PlaneGraph (sd q)) (s β : ℝ) {M : ℂ → ℝ} (hM : Harmonic (points dWin) M) {ε : ℝ} (hfε : f < ε) (hD : ball a ε ⊆ D)
    (hβ : ∀ ζ ∈ ball a ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) {a' z' : ℂ} {d' f' ε' : ℝ} (hz : z' ∈ ball a' d') (h1 : d' < f') (h2 : f' < ε')
    (hf : ball a' f' ⊆ ball a f) (hε : ball a' ε' ⊆ ball a ε) :
    ∀ᵐ φ ∂gffLaw dWin M, N79_1RadialRay.ray q s β (win (ball a' d')) (win (ball a' f')) (win (ball a' ε')) z' φ =
      read hq hG 0 a' z' d' f' (code (sd q).r (win (ball a f)) (pullAdd (win (ball a ε)) id (fun ζ => s * argAt β ζ) φ)) := by
  have hpt : ∀ (x : ℂ) (r : ℝ), points (win (ball x r)) = ball x r := N79_1.points_disc
  have hr := r_pos hq
  have hOne : (points (win (ball a' f'))).Nonempty := ⟨z', by rw [hpt]; exact ball_subset_ball h1.le hz⟩
  have hOX : win (ball a' f') ≤ win (ball a f) := by change points _ ⊆ points _; rw [hpt, hpt]; exact hf
  have hXB : win (ball a f) ≤ win (ball a ε) := by change points _ ⊆ points _; rw [hpt, hpt]; exact ball_subset_ball hfε.le
  have hh := harmonic_argAt s β isOpen_ball hβ
  have hmaps : MapsTo id (ball a ε) (points dWin) := fun y hy => by rw [N21_1Pair.points_diskWin]; exact hD hy
  have hmv := moved_ac hq 0 zb_disk hM hz h1 h2 (φ := id) differentiableOn_id (injOn_id _) (hmaps.mono_left hε) (β := fun ζ => s * argAt β ζ) fun x hx => hh x (hε hx)
  have hex : ∃ F0, Reads q (win (ball a' d')) (win (ball a' f')) (win (ball a' ε')) z' F0 := by
    obtain ⟨F0, hF0m, -, hF0⟩ := N79_1.ray_member_of_planeGraph q hq hG a' z' hz h1 h2
    exact ⟨F0, hF0m, hF0⟩
  have hRa := ae_of_ae_map hmv.1 (hmv.2.ae_le (ae_reads hq hG hz h1 h2 (Classical.epsilon_spec hex)))
  filter_upwards [hRa] with φ hφ
  have hres : restrictField (win (ball a' f')) (pullAdd (win (ball a ε)) id (fun ζ => s * argAt β ζ) φ) = pullAdd (win (ball a' f')) id (fun ζ => s * argAt β ζ) φ :=
    N21_2.restrictField_pullAdd (hOX.trans hXB) (by rw [hpt]; exact differentiableOn_id) (by rw [hpt]; exact injOn_id _) (by rw [hpt]; exact hmaps)
      (by rw [hpt]; exact N25_2.continuousOn_of_harmonic hh) φ
  unfold N79_1RadialRay.ray N79_1Angle.read
  rw [reduce_move_code hr 0 (hOne.mono hOX) hOne hOX hXB, hres, ← hφ]
  rfl

/-- **The merging for the rays of the field of the disc.** -/
theorem ae_disc (hq : flowing q) (hG : PlaneGraph (sd q)) {Z : ℕ → ℂ} (hZ : DenseRange Z) (s β : ℝ) {M : ℂ → ℝ} (hM : Harmonic (points dWin) M) (hz : z ∈ ball a d)
    (hdf : d < f) {ε : ℝ} (hfε : f < ε) (hD : ball a ε ⊆ D) (hβ : ∀ ζ ∈ ball a ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) :
    ∀ᵐ φ ∂gffLaw dWin M, Along (N79_1RadialRay.ray q s β (win (ball a d)) (win (ball a f)) (win (ball a ε)) z φ) a d f Z
      fun i c δ η ε' => N79_1RadialRay.ray q s β (win (ball c (δ : ℝ))) (win (ball c (η : ℝ))) (win (ball c (ε' : ℝ))) (Z i) φ := by
  have hpt : ∀ (x : ℂ) (r : ℝ), points (win (ball x r)) = ball x r := N79_1.points_disc
  have hr := r_pos hq
  have hd0 : 0 < d := pos_of_mem_ball hz
  have hf0 : 0 < f := hd0.trans hdf
  have hXne : (points (win (ball a f))).Nonempty := ⟨z, by rw [hpt]; exact ball_subset_ball hdf.le hz⟩
  obtain ⟨g, hfg, hgε⟩ := exists_between hfε
  have hh := harmonic_argAt s β isOpen_ball hβ
  have hmaps : MapsTo id (ball a ε) (points dWin) := fun y hy => by rw [N21_1Pair.points_diskWin]; exact hD hy
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (sd q) F :=
    ⟨_, ((N28_4Fin.n28_3_of (@N27_5Closed.n27_5) (@N28_2Proof.n28_2) q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1).choose_spec⟩
  have hred := red_ac (sd q) (good hq) rfl zb_disk (B := win (ball a ε)) (X := win (ball a f)) (X'' := win (ball a g)) (m := M) (β := fun ζ => s * argAt β ζ) (φ := id)
    (zb_of_subset_ball one_pos (by rw [hpt]; exact hD)) hM (N79_1.disc_compactly a hf0 hfg) (N79_1.disc_compactly a (hf0.trans hfg) hgε) hXne
    differentiableOn_id (injOn_id _) (by rw [hpt]; exact hmaps) (by rw [hpt]; exact hh)
  have hQ := ae_transfer hr hXne hred.1 (good hq) rfl hred.2 (Q := fun w => Along (read hq hG 0 a z d f w) a d f Z fun i c δ η _ => read hq hG 0 c (Z i) δ η w)
    (ae_along hq hG hF hZ hz hdf)
  have h2 : ∀ᵐ φ ∂gffLaw dWin M, ∀ (i : ℕ) (k : ℚ × ℚ) (δ η ε' : ℚ), Z i ∈ ball (ratC k) (δ : ℝ) → (δ : ℝ) < η → (η : ℝ) < ε' → ball (ratC k) (ε' : ℝ) ⊆ ball a f →
      N79_1RadialRay.ray q s β (win (ball (ratC k) (δ : ℝ))) (win (ball (ratC k) (η : ℝ))) (win (ball (ratC k) (ε' : ℝ))) (Z i) φ =
        read hq hG 0 (ratC k) (Z i) δ η (code (sd q).r (win (ball a f)) (pullAdd (win (ball a ε)) id (fun ζ => s * argAt β ζ) φ)) := by
    simp only [ae_all_iff]
    intro i k δ η ε' k1 k2 k3 k4
    exact ae_ray_read hq hG s β hM hfε hD hβ k1 k2 k3 ((ball_subset_ball k3.le).trans k4) (k4.trans (ball_subset_ball hfε.le))
  filter_upwards [hQ, h2, ae_ray_read hq hG s β hM hfε hD hβ hz hdf hfε Subset.rfl Subset.rfl] with φ x1 x2 x3 p hp
  rw [x3]
  obtain ⟨x, hx, hx', H⟩ := x1 p hp
  refine ⟨x, hx, hx', fun N hN => ?_⟩
  obtain ⟨i, c, δ, η, ε', u, v, k1, k2, k3, k4, k5, k6⟩ := H N hN
  obtain ⟨k, rfl⟩ := ratPoint_ratC k1
  refine ⟨i, ratC k, δ, η, ε', u, v, k1, k2, k3, k4, k5, ?_⟩
  dsimp only at k6 ⊢
  rw [x2 i k δ η ε' k5 (by exact_mod_cast k2) (by exact_mod_cast k3) (k4.trans inter_subset_right)]
  exact k6

end IGBlueprint.Lib.N79_1Fse
