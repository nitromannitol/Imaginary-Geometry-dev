import IGBlueprint.Lib.N28_2FinAtlas
import IGBlueprint.S28ReturnsData

/-!
# Node 28.2, first clause: ordinary representatives through physical returns

`reps_ae`: the first clause of node 28.2 for any sample, from the frozen 22.1, 23.1, 27.5 and from
`Persistence` and `ConicalHelpers`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-! ### Discs -/

theorem disc_facts {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    Greenian (ballWin q ρ) ∧ ballWin q ρ ≠ ⊤ ∧ IsConnected (points (ballWin q ρ)) := by
  refine ⟨⟨?_, LQGMetric.zbAdmissible_of_isBounded ?_⟩, fun h => ?_, ?_⟩
  · rw [points_ball]; exact Metric.nonempty_ball.2 hρ
  · show Bornology.IsBounded (points (ballWin q ρ))
    rw [points_ball]; exact Metric.isBounded_ball
  · have h1 : points (ballWin q ρ) = univ := by
      rw [h]; exact eq_univ_of_forall fun _ => trivial
    rw [points_ball] at h1
    have h2 : (q + (ρ : ℂ)) ∈ Metric.ball q ρ := h1 ▸ mem_univ _
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ] at h2
    exact lt_irrefl _ h2
  · rw [points_ball]
    exact (convex_ball q ρ).isConnected (Metric.nonempty_ball.2 hρ)

theorem inside_disc {q : ℂ} {ρ ρ' : ℝ} (h : ρ < ρ') : insideCompactly (ballWin q ρ) (ballWin q ρ') := by
  constructor
  · rw [points_ball]
    exact (isCompact_closedBall q ρ).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · rw [points_ball, points_ball]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball h)

theorem inside_window {q : ℂ} {ρ : ℝ} {U : Window} (h : Metric.closedBall q ρ ⊆ points U) :
    insideCompactly (ballWin q ρ) U := by
  constructor
  · rw [points_ball]
    exact (isCompact_closedBall q ρ).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · rw [points_ball]
    exact Metric.closure_ball_subset_closedBall.trans h

theorem exists_ratball4 {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) (hx0 : x ≠ 0) :
    ∃ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ Metric.closedBall (ratC q) ρ ⊆ U ∧
      0 ∉ Metric.ball (ratC q) ρ ∧ x ∈ Metric.ball (ratC q) (ρ / 4) := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_compl_singleton) x ⟨hx, hx0⟩
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show x.re - ρ / 8 < x.re by linarith)
  obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show x.im - ρ / 8 < x.im by linarith)
  have hd : dist x (ratC (q1, q2)) < ρ / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(x - ratC (q1, q2)).re| < ρ / 8 := by
      rw [abs_lt]; constructor <;> simp only [ratC, Complex.sub_re] <;> linarith
    have e2 : |(x - ratC (q1, q2)).im| < ρ / 8 := by
      rw [abs_lt]; constructor <;> simp only [ratC, Complex.sub_im] <;> linarith
    linarith
  have hsub : Metric.closedBall (ratC (q1, q2)) ρ ⊆ U ∩ {0}ᶜ := fun w hw => hεO (by
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    have := dist_triangle w (ratC (q1, q2)) x
    rw [dist_comm (ratC (q1, q2)) x] at this
    linarith)
  exact ⟨(q1, q2), ρ, hρ0, fun w hw => (hsub hw).1,
    fun h => (hsub (Metric.ball_subset_closedBall h)).2 rfl, hd⟩

/-! ### Seeds inside a window -/

theorem exists_seeds {U V : Window} {z : ℕ → ℂ} (hz : denseList U z) (hVU : V ≤ U)
    (hV : (points V).Nonempty) :
    ∃ z' : ℕ → ℂ, denseList V z' ∧ ∀ i, ∃ n, z' i = z n := by
  classical
  have key : ∀ N : Set ℂ, IsOpen N → N ⊆ points V → N.Nonempty → ∃ n, z n ∈ N := by
    rintro N hN hNV ⟨w, hw⟩
    obtain ⟨_, h1, n, rfl⟩ := mem_closure_iff.1 (hz.2 (hVU (hNV hw))) N hN hw
    exact ⟨n, h1⟩
  obtain ⟨n₀, hn₀⟩ := key _ V.isOpen subset_rfl hV
  refine ⟨fun n => if z n ∈ points V then z n else z n₀, ⟨?_, fun w hw => ?_⟩, fun i => ?_⟩
  · rintro _ ⟨n, rfl⟩
    show (if z n ∈ points V then z n else z n₀) ∈ points V
    split_ifs with h
    · exact h
    · exact hn₀
  · refine mem_closure_iff.2 fun N hN hwN => ?_
    obtain ⟨n, hn⟩ := key (N ∩ points V) (hN.inter V.isOpen) inter_subset_right ⟨w, hwN, hw⟩
    exact ⟨z n, hn.1, n, ite_eq_left hn.2⟩
  · show ∃ n, (if z i ∈ points V then z i else z n₀) = z n
    split_ifs with h
    · exact ⟨i, rfl⟩
    · exact ⟨n₀, rfl⟩

/-- The part of `helperAt` which concerns the helper. -/
def HelperIn {U : Window} (h : Fld U) (γ : Ray) (p : Seed) (θ s : ℝ) (j : ℤ) (B : HelperTest)
    (V O : Window) (l : Sheet) (w : ℂ) : Prop :=
  w ∈ points O ∧ ∃ y ∈ B V w (θ + j * p.r / p.σ),
    moveField O (-w) (-(θ + j * p.r / p.σ) * chi p.q) y.2 = l.field O p h ∧
      ∃ r t u v, r < s ∧ s < t ∧ Icc r t ⊆ (Passage.fromRay U 0 γ p θ j).I ∧
        (Passage.ray V w y.1 p.q (θ + j * p.r / p.σ)).freshInterval u v ∧
        (Passage.ray V w y.1 p.q (θ + j * p.r / p.σ)).earlier v ⊆ points O ∧
        (Passage.fromRay U 0 γ p θ j).agreesOn
          (Passage.ray V w y.1 p.q (θ + j * p.r / p.σ)) p.q r t u v

theorem period_ratio {p : Seed} (hσ : p.σ ≠ 0) (θ : ℝ) (j : ℤ) :
    -θ * p.σ - j * p.r = -(θ + j * p.r / p.σ) * p.σ := by field_simp; ring

theorem σ_ne {p : Seed} (hp : p.good) (hk : p.q < 4) : p.σ ≠ 0 := by
  have h0 : 0 < p.q := hp.1
  have h1 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 h0
  have h2 : Real.sqrt p.q < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt h0.le hk
  have h3 : 0 < p.σ := by
    show 0 < 2 / Real.sqrt p.q - Real.sqrt p.q / 2
    have h4 : 1 < 2 / Real.sqrt p.q := by rwa [lt_div_iff₀ h1, one_mul]
    linarith
  exact h3.ne'

variable {Ω : Type} [MeasurableSpace Ω]

/-- The first clause on one disc and one sheet. -/
theorem local_reps (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : Frozen27_5) {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hρ : p.ρ < avoid p.q) (hPe : Persistence p.q)
    (hCo : ConicalHelpers p.q) {b : Background} (hb : b.fits p) {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law)
    (hs : RaySample b p P 0 θ h γ) {z : ℕ → ℂ} (hz : denseList b.U z) {B : HelperTest}
    (hB : typicalHelper p.q B) {q : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hqU : Metric.closedBall q ρ ⊆ points b.U) (hq0 : 0 ∉ Metric.ball q ρ) (N j : ℤ) :
    ∀ᵐ x ∂P, ∀ s ∈ Alive (around b.U 0) (γ x), (discSheet 0 q N).marked b.U (γ x) s j →
      (Passage.fromRay b.U 0 (γ x) p θ j).pos s ∈ Metric.ball q (ρ / 4) →
      ∃ i, HelperIn (h x) (γ x) p θ s j B (ballWin q ρ) (ballWin q (ρ / 2)) (discSheet 0 q N)
        (z i) := by
  set V := ballWin q ρ with hVd
  set O := ballWin q (ρ / 2) with hOd
  set l := discSheet 0 q N with hld
  set β := θ + j * p.r / p.σ with hβ
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ0
  have hVU : V ≤ b.U := by
    show points V ⊆ points b.U
    rw [hVd, points_ball]; exact Metric.ball_subset_closedBall.trans hqU
  have hOV : insideCompactly O V := inside_disc (by linarith)
  have hOV' : O ≤ V := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points O).Nonempty := (disc_facts (q := q) (half_pos hρ0)).1.1
  have hlV : l.over V := discSheet_over hρ0 hq0 N
  obtain ⟨z', hz', hzz⟩ := exists_seeds hz hVU g1.1
  have hzV : ∀ i, z' i ∈ points V := fun i => hz'.1 (mem_range_self i)
  have hS : OnSheet P p.q b p θ h γ O l :=
    ⟨hp, rfl, hb, hh, hs, hOV'.trans hVU, over_mono hOV' hlV⟩
  obtain ⟨Λ, J, C, -, hback, hmax⟩ := exists_cast h22 hk hS hlV g1 g2 g3 hVU hOne hOV hzV β
    (J₀ := P) measurable_id Measure.map_id
  have hσ := σ_ne hp hk
  have a1 := C.rep h22 h23 h275 hPe hCo hρ rfl hz' j (period_ratio hσ θ j)
  have a2 : ∀ᵐ e ∂J, ∀ i, (raysOf e.2 i, moveField (around V (z' i)) (z' i) (β * chi p.q) e.2.1) ∈
      B V (z' i) β := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := hB V (z' i) β (hzV i) g1 g3
    rw [← hmax i] at h1
    have h2 : Measurable fun e : Std V =>
        (raysOf e i, moveField (around V (z' i)) (z' i) (β * chi p.q) e.1) :=
      ((measurable_pi_apply i).comp measurable_raysOf).prodMk
        ((measurable_moveField around_maps).comp measurable_fst)
    exact ae_of_ae_map C.mY.aemeasurable (C.lY.ae_le (ae_of_ae_map h2.aemeasurable h1))
  have a3 := C.fine_left h22 h23 hk
  have a4 := C.fine_right h22 h23
  refine (hback _ (a1.and (a2.and (a3.and (a4.and C.field))))).mono fun x ⟨y, b1, b2, b3, b4, b5⟩ => ?_
  intro s hs' hm hsO
  have hsub : Metric.ball q (ρ / 4) ⊆ points O := by
    rw [hOd, points_ball]; exact Metric.ball_subset_ball (by linarith)
  obtain ⟨i, r, t, τ, c1, c2, c3, c4, c5, c6⟩ := b1 s hs' hm _ Metric.isOpen_ball hsub hsO
  have hzi : z' i ∈ points O := by
    have h1 : τ t ∈ Alive (around V (z' i)) (raysOf y i) := c5.2.1 ⟨c5.1.le, le_rfl⟩
    have h2 : z' i ∈ closure (Metric.ball q (ρ / 4)) :=
      subset_closure (c6 ((b4 i).seed_mem h1))
    rw [hOd, points_ball]
    exact (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))) h2
  have key : HelperIn (h x) (γ x) p θ s j B V O l (z' i) := by
    refine ⟨hzi, _, b2 i, ?_, r, t, τ r, τ t, c1, c2, c3, c5, c6.trans hsub, ?_⟩
    · have h1 := move_back (z := z' i) (c := β * chi p.q) hOV' y.1
      rw [← hβ, neg_mul]
      exact h1.trans b5
    · exact agreesOn_of_track b3.isPath (b4 i).isPath (c1.trans c2) c3 c4 c5
  obtain ⟨n, hn⟩ := hzz i
  exact ⟨n, hn ▸ key⟩

end IGBlueprint.Lib.N28_2Fin
