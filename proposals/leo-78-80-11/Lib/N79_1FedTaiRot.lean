import IGBlueprint.Lib.N79_1FedStyTrn
import IGBlueprint.Lib.N79_1PosInsDsk

/-!
# `follows_edge` of node 79.1, `TailStep`: the rays of the strip are turned rays of the half-plane

The coordinate of the strip is `w = -iζ`. `ae_rot`: for a half-plane field `G` with step data, almost surely every ray of the strip in a small rational disc,
read from `G`, is the ray of `G` in the half-plane from the turned point, up to its exit from the turned disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N79_1Pos (reads_epsilon conf_window)

variable {p : PairParameters}

/-- **The chosen version of a disc ray is the stopped ray**, for the law of its data. -/
theorem eps_code {q : ℝ} (hq : flowing q) {c z : ℂ} {δ η ε : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) :
    ∀ᵐ T ∂N79_1Angle.dataLaw q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z,
      Classical.epsilon (N79_1Angle.Reads q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z) T =
        gr (.flow q 0 0) (around (win (ball c δ)) z) (around (win (ball c η)) z) (reduceField (Seed.flow q 0 0).r T) := by
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hδ : 0 < δ := pos_of_mem_ball hz
  have hU : properData (around (win (ball c ε)) z) (fun _ => 0) := by
    rw [N79_1.around_disc]; exact N79_1.disc_properData (ball_subset_ball (h1.trans h2).le hz0)
  have hVe : exitWindow (around (win (ball c δ)) z) (around (win (ball c ε)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_exitWindow hz0 (h1.trans h2)
  have hOe : exitWindow (around (win (ball c η)) z) (around (win (ball c ε)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_exitWindow (ball_subset_ball h1.le hz0) h2
  have hVO : insideCompactly (around (win (ball c δ)) z) (around (win (ball c η)) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_compactly _ hδ h1
  have hp := flow_good hq
  have hF := version_of N43_2Fin.frozen28_3 hq
  have h3 := gr_exit hp hF hU hVe hOe hVO ((exitLaws_of N22_1Fin.n22_1_of hp hU).pres _ hVe)
  have hR := reads_epsilon hq hz h1 h2
  have hle : around (win (ball c η)) z ≤ around (win (ball c ε)) z := fun w hw => hOe.2.2.2 (subset_closure hw)
  have hdm : Measurable fun x : ExitPair (around (win (ball c ε)) z) => restrictField (around (win (ball c η)) z) x.2 :=
    (N25_2.measurable_restrictField hle).comp measurable_snd
  refine (ae_map_iff hdm.aemeasurable (measurableSet_eq_fun hR.1
    ((measurable_gr hp hVe.1 hVO hF).comp (fun _ hs => hs)))).2 ?_
  filter_upwards [hR.2, h3] with x hx hy
  exact hx.trans hy.symm

/-- The turn of the half-plane into the right half-plane. -/
theorem turn_conf : Conf hWin rightW (fun u => -Complex.I * u) (fun w => Complex.I * w) fun _ => -(π / 2) := by
  obtain ⟨-, C⟩ := conf_window (turn_ext 0).1 (turn_lift 0)
  have hF : localCoord (turnF 0) = fun u => -Complex.I * u := by rw [coord_turn]; simp
  rw [hF] at C
  refine ⟨C.sc1, C.sc2, C.fd, C.bij, ⟨fun u _ => ?_, fun w _ => turn_back w⟩, C.acont, C.arg⟩
  show Complex.I * (-Complex.I * u) = u
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem ball_turn (c₁ : ℂ) (r : ℝ) : (fun u => -Complex.I * u) '' ball (Complex.I * c₁) r = ball c₁ r := by
  have hn : ∀ v : ℂ, ‖Complex.I * v‖ = ‖v‖ := fun v => by rw [norm_mul, Complex.norm_I, one_mul]
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ball_iff_norm] at hu ⊢
    rw [← hn, mul_sub, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]; exact hu
  · intro hw
    refine ⟨Complex.I * w, ?_, turn_back w⟩
    rw [mem_ball_iff_norm] at hw ⊢
    rw [← mul_sub, hn]; exact hw

theorem imW_turn (c₁ : ℂ) (r : ℝ) : imW (fun u => -Complex.I * u) (win (ball (Complex.I * c₁) r)) = win (ball c₁ r) := by
  unfold imW; rw [N79_1.points_disc, ball_turn]

/-- **The ray of the strip is the turned ray of the half-plane**, for one disc. -/
theorem ae_rot_one (hq : flowing p.q) {b : Steps} (hb : b.valid) {c₁ z : ℂ} {δ η ε₁ : ℝ} (hz : z ∈ ball c₁ δ) (h1 : δ < η) (h2 : η < ε₁)
    (hs : ball c₁ ε₁ ⊆ {w : ℂ | 0 < w.re}) :
    ∀ᵐ G ∂b.law, ∃ c : Curve, N43_1Fin.Reads hWin (Complex.I * z) (halfRay p.q 0 b (Complex.I * z) G) (win (ball (Complex.I * c₁) δ)) c ∧
      rayIn p c₁ z δ η ε₁ G = c.map (atInfinity fun u => -Complex.I * u) := by
  have hδ : 0 < δ := pos_of_mem_ball hz
  have hη : 0 < η := hδ.trans h1
  have hF := version_of N43_2Fin.frozen28_3 hq
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have hI : ∀ v : ℂ, (Complex.I * v).im = v.re := fun v => by simp
  have hzH : Complex.I * z ∈ H := by
    show 0 < (Complex.I * z).im
    rw [hI]; exact hs (ball_subset_ball (h1.trans h2).le hz)
  have hmaps : MapsTo (fun v => Complex.I * v) (ball c₁ ε₁) (points hWin) := fun v hv => by
    show 0 < (Complex.I * v).im
    rw [hI]; exact hs hv
  -- the disc ray is a stopped ray
  have a1 : ∀ᵐ G ∂b.law, rayIn p c₁ z δ η ε₁ G = codeO (.flow p.q 0 0) z 0 (win (ball c₁ δ)) (win (ball c₁ η))
      (pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnA p) G) := by
    obtain ⟨g1, g2⟩ := N79_1Angle.moved_ac hq 0 hHG.2 hHm hz h1 h2 (φ := fun v => Complex.I * v) (β := turnA p) (by fun_prop)
      (mul_inj _) hmaps (fun _ _ => InnerProductSpace.harmonicAt_const _)
    filter_upwards [ae_of_ae_map g1 (g2.ae_le (eps_code hq hz h1 h2))] with G hG
    unfold rayIn codeO
    rw [hG]
  -- the stopped ray moves with the chart
  have hball : ∀ r, 0 < r → r < ε₁ → closure (ball (Complex.I * c₁) r) ⊆ points hWin := fun r hr hre => by
    rw [closure_ball _ hr.ne']
    intro u hu
    have h3 : -Complex.I * u ∈ ball c₁ ε₁ := by
      rw [← ball_turn]; exact mem_image_of_mem _ (closedBall_subset_ball hre hu)
    have h4 : 0 < (-Complex.I * u).re := hs h3
    show 0 < u.im
    simpa using h4
  have hP : Pair (points hWin) (win (ball (Complex.I * c₁) δ), win (ball (Complex.I * c₁) η)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, mem_ball_self hδ⟩
    · rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, mem_ball_self hη⟩
    · exact N79_1.disc_compactly _ hδ h1
    · rw [N79_1.points_disc, closure_ball _ hη.ne']; exact isCompact_closedBall _ _
    · rw [N79_1.points_disc]; exact hball η hη h2
  have hzw : Complex.I * z ∈ points (win (ball (Complex.I * c₁) δ)) := by
    rw [N79_1.points_disc, mem_ball_iff_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    exact mem_ball_iff_norm.1 hz
  have a2 : ∀ᵐ G ∂b.law, _ := code_loc hq hF turn_conf hHG le_rfl hHm 0 hP hzw
  -- the stopped ray is read from the ray of the half-plane
  have a3 := N43_1Fin.code_sample (flow_good hq) hF (half_fits hb) (N43_2Fin.version (θ := 0) hq hb hzH).2 hzw hP.c1 hP.c2 hP.ins
    (hP.inside subset_rfl)
  filter_upwards [a1, a2, a3] with G e1 e2 e3
  refine ⟨_, e3, ?_⟩
  have hle : win (ball c₁ η) ≤ rightW := by
    change points _ ⊆ points _
    rw [N79_1.points_disc, points_right]; exact (ball_subset_ball h2.le).trans hs
  have hmR : MapsTo (fun v => Complex.I * v) (points rightW) (points hWin) := fun v hv => by
    show 0 < (Complex.I * v).im
    rw [hI]; rw [points_right] at hv; exact hv
  have h5 := e2 rightW (pullAdd rightW (fun v => Complex.I * v) (turnA p) G) le_rfl (by
    have hsub : win (ball (Complex.I * c₁) η) ≤ hWin := subset_closure.trans hP.sub
    rw [N4_6FieldCompose.pullAdd_comp (f := fun v => Complex.I * v) (g := fun u => -Complex.I * u) (by fun_prop) (mul_inj _) hmR (turnA_cont p _)
      (by fun_prop) (fun _ _ _ _ h => mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h) (fun u hu => turn_conf.bij.mapsTo (hsub hu)) continuousOn_const,
      ← N27_3Fin.pullAdd_self hsub]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) (fun u _ => ?_)
    · show u = Complex.I * (-Complex.I * u)
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · simp only [turnA]; ring)
  have h6 : restrictField (win (ball c₁ η)) (pullAdd rightW (fun v => Complex.I * v) (turnA p) G) =
      pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnA p) G :=
    N21_2.restrictField_pullAdd hle (by fun_prop) (mul_inj _) hmR (turnA_cont p _) G
  have h7 : ∀ O : Window, O = win (ball c₁ η) → ∀ g : Fld rightW, codeO (.flow p.q 0 0) z 0 (win (ball c₁ δ)) O (restrictField O g) =
      codeO (.flow p.q 0 0) z 0 (win (ball c₁ δ)) (win (ball c₁ η)) (restrictField (win (ball c₁ η)) g) := by
    rintro _ rfl g; rfl
  rw [e1, zero_mul, ← h6, ← h7 _ (imW_turn c₁ η)]
  simp only [imW_turn, turn_back] at h5
  exact h5.symm

/-- **The rays of the strip are turned rays of the half-plane**, for all rational discs. -/
theorem ae_rot (hq : flowing p.q) {b : Steps} (hb : b.valid) :
    ∀ᵐ G ∂b.law, ∀ (c₁ z : ℂ) (δ η ε₁ : ℚ), ratPoint c₁ → ratPoint z → z ∈ ball c₁ (δ : ℝ) → δ < η → η < ε₁ →
      ball c₁ (ε₁ : ℝ) ⊆ {w : ℂ | 0 < w.re} →
      ∃ c : Curve, N43_1Fin.Reads hWin (Complex.I * z) (halfRay p.q 0 b (Complex.I * z) G) (win (ball (Complex.I * c₁) δ)) c ∧
        rayIn p c₁ z δ η ε₁ G = c.map (atInfinity fun u => -Complex.I * u) := by
  have key : ∀ᵐ G ∂b.law, ∀ (x y : ℚ × ℚ) (δ η ε₁ : ℚ), ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I) ∈ ball ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) (δ : ℝ) →
      δ < η → η < ε₁ → ball ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) (ε₁ : ℝ) ⊆ {w : ℂ | 0 < w.re} →
      ∃ c : Curve, N43_1Fin.Reads hWin (Complex.I * ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I)) (halfRay p.q 0 b (Complex.I * ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I)) G)
          (win (ball (Complex.I * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I)) δ)) c ∧
        rayIn p ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I) δ η ε₁ G = c.map (atInfinity fun u => -Complex.I * u) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε₁ => ?_
    by_cases hc : ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I) ∈ ball ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) (δ : ℝ) ∧ δ < η ∧ η < ε₁ ∧
        ball ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) (ε₁ : ℝ) ⊆ {w : ℂ | 0 < w.re}
    · obtain ⟨c1, c2, c3, c4⟩ := hc
      exact (ae_rot_one hq hb c1 (by exact_mod_cast c2) (by exact_mod_cast c3) c4).mono fun G hG _ _ _ _ => hG
    · exact ae_of_all _ fun G a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc
  filter_upwards [key] with G hG c₁ z δ η ε₁ hc hz h1 h2 h3 h4
  obtain ⟨x1, x2, rfl⟩ := hc
  obtain ⟨y1, y2, rfl⟩ := hz
  exact hG (x1, x2) (y1, y2) δ η ε₁ h1 h2 h3 h4

end IGBlueprint.Lib.N79_1Fed
