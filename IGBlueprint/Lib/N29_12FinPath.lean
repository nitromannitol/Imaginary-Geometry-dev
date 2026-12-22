import IGBlueprint.Lib.N29_12FinCont

/-!
# Node 29.12: comparison of regular paths

`cover_of_fl`: a path which follows ordinary rays satisfies the covering clause of the frozen
definition. `follow_all`: a path without limit follows every other regular path with the same start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

theorem germ_small {x y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) {N M : Set ℝ} (hN : N ∈ 𝓝 s)
    (hM : M ∈ 𝓝 t) : ∃ ε > 0, ∃ σ : ℝ → ℝ, σ s = t ∧ Fol x y (s - ε) (s + ε) σ ∧
      ∀ r ∈ Icc (s - ε) (s + ε), r ∈ N ∧ σ r ∈ M := by
  obtain ⟨ε, hε, σ, rfl, hσ⟩ := h
  have h1 : ContinuousAt σ s :=
    (hσ.cont s ⟨by linarith, by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN (h1 hM))
  rw [Real.closedBall_eq_Icc] at h2
  exact ⟨min ε η, lt_min hε hη, σ, rfl, hσ.mono' (by linarith [min_le_left ε η])
    (by linarith [min_le_left ε η]), fun r hr => h2 (Icc_subset_Icc
      (by linarith [min_le_right ε η]) (by linarith [min_le_right ε η]) hr)⟩

theorem Fl.locArc {u : ℝ → ℂ} {t : ℝ} (H : Fl hk hG F φ w p h u t) :
    LocArc (fun r => Complex.exp (u r)) t := by
  obtain ⟨L, g, j, s, s', -, hg, -, -, -, -, -, hgm⟩ := H
  exact locArc_of_germ hgm ((hg.rd (j + 1)).ridge.arc s)

/-- The scale of a point of the domain away from the cone. -/
def scl (U : Window) (x : ℂ) : ℝ := min 1 (Metric.infDist x (points U \ {0})ᶜ)

theorem scl_pos {x : ℂ} (hx : x ∈ points U) (h0 : x ≠ 0) : 0 < scl U x := by
  have hO : IsOpen (points U \ {0}) := U.isOpen.sdiff isClosed_singleton
  have hne : ((points U \ {0})ᶜ).Nonempty := ⟨0, fun h => h.2 rfl⟩
  exact lt_min one_pos ((hO.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h ⟨hx, h0⟩)

/-- A travel disc of the size of the scale, with a given logarithm. -/
theorem exists_travel {x c : ℂ} (hx : x ∈ points U) (hc : Complex.exp c = x) :
    ∃ (d : TravelDisk) (l : Sheet), d.allowed U ∧ x ∈ points d.inside ∧ l.z = 0 ∧ l.over d.collar ∧
      l.log x = c ∧ ∀ y ∉ points d.inside, scl U x / 16 < dist x y := by
  have hx0 : x ≠ 0 := hc ▸ Complex.exp_ne_zero c
  have hs := scl_pos hx hx0
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show scl U x / 8 < scl U x / 5 by linarith)
  have hρ : 0 < (ρ : ℝ) := by linarith
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 rs_dense x (ρ / 4) (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, rs n = ratC q := ⟨_, rfl⟩
  rw [hq] at hn
  set d : TravelDisk := ⟨ratC q, ρ⟩ with hd
  have hO : Metric.closedBall (ratC q) (3 * (ρ : ℝ)) ⊆ points U \ {0} := fun y hy => by
    by_contra hcon
    have h1 : Metric.infDist x (points U \ {0})ᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hcon
    have h2 : scl U x ≤ dist x y := (min_le_right _ _).trans h1
    have h3 := dist_triangle x (ratC q) y
    rw [Metric.mem_closedBall, dist_comm] at hy
    linarith
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := fun h =>
    (hO (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) h))).2 rfl
  have hin : points d.inside = Metric.ball (ratC q) ρ := points_ball _ _
  obtain ⟨N, hN⟩ := exists_sheet (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0
    (Metric.mem_ball.2 (by linarith)) hc
  refine ⟨d, discSheet 0 (ratC q) N, ⟨hρ, ratPoint_iff.2 ⟨q, rfl⟩, ⟨_, rfl⟩, ?_⟩, ?_, rfl,
    discSheet_over (by linarith) h0 N, hN, fun y hy => ?_⟩
  · show closure (points (ballWin (ratC q) (3 * (ρ : ℝ)))) ⊆ _
    rw [points_ball]
    exact Metric.closure_ball_subset_closedBall.trans hO
  · rw [hin]; exact Metric.mem_ball.2 (by linarith)
  · rw [hin, Metric.mem_ball, not_lt, dist_comm] at hy
    have h3 := dist_triangle_left (ratC q) y x
    linarith

/-- **The covering clause.** -/
theorem cover_of_fl (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {u : ℝ → ℂ}
    (hu : Continuous u) {t : ℝ} (ht : 0 < t) (hU : Complex.exp (u t) ∈ points U)
    (H : Fl hk hG F φ w p h u t) :
    ∃ (d : TravelDisk) (l : Sheet) (z : ℂ),
      d.allowed U ∧ ratPoint z ∧ z ∈ points d.inside ∧ l.z = 0 ∧ l.over d.collar ∧
      ∃ s r i j, 0 < s ∧ s < t ∧ t < r ∧
        (∀ m ∈ Icc s r, (⟨u⟩ : OffRay).pos m ∈ points d.inside ∧
          l.log ((⟨u⟩ : OffRay).pos m) = u m) ∧
        0 < i ∧ i < j ∧ j < 1 ∧ (⟨u⟩ : OffRay).piece s r = (d.read p z v l h).part i j := by
  obtain ⟨d, l, hall, hxd, hl0, hover, hN, -⟩ := exists_travel hU (c := u t) rfl
  have hxc' : Complex.exp (u t) ∈ points d.collar :=
    inside_sub_collar d hall.1 (subset_closure hxd)
  obtain ⟨L, g, hL, hg, hf, hw, hlog, hread⟩ := reading (hk := hk) (hG := hG) hv hh hall
    hl0 hover
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 d.inside.isOpen _ hxd
  obtain ⟨j, τ, τ', hτ, -, hgm, hpast⟩ := H.chart hL hg hf (by rw [hw]; exact hxc')
    ((hlog hxc').symm.trans hN) (half_pos hε)
  have hR : Ridge (ln F φ (rs j) g) (rs j) := (hg.rd (j + 1)).ridge
  have hz : rs j ∈ points d.inside := hball (Metric.closedBall_subset_ball (half_lt_self hε)
    (Metric.closure_ball_subset_closedBall (seed_mem hR hpast)))
  obtain ⟨T, H'⟩ := hread (j + 1) hz
  change Rdg hk hG F φ w h d _ (rs j) (d.read p (rs j) v _ h) L g T at H'
  have hT : τ' < T := by
    by_contra hcon
    exact H'.exit (hball (Metric.ball_subset_ball (half_lt_self hε).le (hpast T (not_lt.1 hcon))))
  have hnear : ∀ᶠ r in 𝓝 t, 0 < r ∧ Complex.exp (u r) ∈ points d.inside ∧
      l.log (Complex.exp (u r)) = u r := by
    filter_upwards [Ioi_mem_nhds ht, log_near hu.continuousAt hl0
      hover hxc' hN, (Complex.continuous_exp.comp hu).continuousAt
        (d.inside.isOpen.mem_nhds hxd)] with r a1 a2 a3 using ⟨a1, a3, a2.2⟩
  obtain ⟨η, hη, σ, hσt, hσ, hsm⟩ := germ_small hgm hnear (Iio_mem_nhds (hτ.trans hT))
  have hlt : t - η < t + η := by linarith
  have m1 : t - η ∈ Icc (t - η) (t + η) := ⟨le_rfl, hlt.le⟩
  have m2 : t + η ∈ Icc (t - η) (t + η) := ⟨hlt.le, le_rfl⟩
  obtain ⟨E, hE⟩ := part_arc (ini_continuous hR T).continuousOn fun q hq => ini_arc hR hq.1
  have hle : ∀ m ∈ Icc (t - η) (t + η), Real.exp (σ m - T) < 1 := fun m hm => by
    rw [Real.exp_lt_one_iff]; have : σ m < T := (hsm m hm).2; linarith
  let a : unitInterval := ⟨Real.exp (σ (t - η) - T), (Real.exp_pos _).le, (hle _ m1).le⟩
  let b : unitInterval := ⟨Real.exp (σ (t + η) - T), (Real.exp_pos _).le, (hle _ m2).le⟩
  have hab : a < b := Real.exp_lt_exp.2 (by linarith [hσ.mono m1 m2 hlt])
  have hpos : Continuous fun r => Complex.exp (u r) := Complex.continuous_exp.comp hu
  have e1 : arc (fun r => Complex.exp (u r)) (t - η) (t + η) =
      arc (ini (rs j) (ln F φ (rs j) g) T) a b := by
    rw [arc_of_fol hlt hpos.continuousOn hR.cont.continuousOn hσ,
      arc_of_fol (show (a : ℝ) < b from hab) (ini_continuous hR T).continuousOn
        hR.cont.continuousOn (fol_ini (Real.exp_pos _))]
    show _ = arc _ (T + Real.log (Real.exp _)) (T + Real.log (Real.exp _))
    rw [Real.log_exp, Real.log_exp, add_sub_cancel, add_sub_cancel]
  have ha0 : (0 : unitInterval) < a := show (0 : ℝ) < Real.exp _ from Real.exp_pos _
  have hb1 : b < (1 : unitInterval) := show Real.exp _ < (1 : ℝ) from hle _ m2
  refine ⟨d, l, rs j, hall, ?_, hz, hl0, hover, t - η, t + η,
    (E a : unitInterval), (E b : unitInterval), (hsm _ m1).1.1, by linarith, by linarith,
    fun m hm => (hsm m hm).1.2, ?_, E.strictMono hab, ?_, ?_⟩
  · exact ratPoint_iff.2 ⟨_, rfl⟩
  · have := E.strictMono ha0
    rw [N1_2.orderIso_zero] at this; exact this
  · have := E.strictMono hb1
    rw [N1_2.orderIso_one] at this; exact this
  · rw [H'.read, hE a b hab.le, ← e1]; rfl

/-- Continuous logarithms which agree once agree. -/
theorem log_eqOn {f g : ℝ → ℂ} {A : Set ℝ} (hA : IsPreconnected A) (hf : ContinuousOn f A)
    (hg : ContinuousOn g A) (he : ∀ r ∈ A, Complex.exp (f r) = Complex.exp (g r)) {a : ℝ} (ha : a ∈ A)
    (h0 : f a = g a) : EqOn f g A := by
  intro r hr
  have key : ∀ y ∈ A, ∃ n : ℤ, f y - g y = n * (2 * π * Complex.I) := fun y hy => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he y hy)
    exact ⟨n, by rw [hn]; ring⟩
  have h2 : (f a - g a).im = (f r - g r).im :=
    N29_1.connected_turn_constant hA (Complex.continuous_im.comp_continuousOn (hf.sub hg))
      (fun z hz => by
        obtain ⟨n, hn⟩ := key z hz
        exact ⟨n, by show (f z - g z).im = _; rw [hn]; simp [fullTurn]⟩) ha hr
  rw [h0, sub_self] at h2
  obtain ⟨n, hn⟩ := key r hr
  refine sub_eq_zero.1 (Complex.ext ?_ ?_)
  · rw [hn]; simp
  · rw [← h2]

/-- **A path without limit in the domain follows every regular path with the same beginning.** -/
theorem follow_all {x y : ℝ → ℂ} {B s₀ : ℝ} (hx : ContinuousOn x (Icc 0 B)) (hy : Continuous y)
    (h0 : x 0 = y 0) (hfx : ∀ t ∈ Ioo 0 B, Fl hk hG F φ w p h x t)
    (hfy : ∀ t > 0, Fl hk hG F φ w p h y t)
    (nl : ∀ r ∈ Icc 0 B, ¬Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 (Complex.exp (x r))))
    (hs : 0 < s₀) (hsB : s₀ ≤ B) {σ₀ : ℝ → ℝ} (hσ0 : σ₀ 0 = 0)
    (hσ : Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 s₀ σ₀) :
    ∃ σ, σ 0 = 0 ∧ Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 B σ := by
  have hlog : EqOn x (fun r => y (σ₀ r)) (Icc 0 s₀) :=
    log_eqOn isPreconnected_Icc (hx.mono (Icc_subset_Icc le_rfl hsB))
      (hy.comp_continuousOn hσ.cont) (fun r hr => (hσ.pos r hr).symm) (a := 0) ⟨le_rfl, hs.le⟩
      (by show x 0 = y (σ₀ 0); rw [hσ0, h0])
  set s₁ := s₀ / 2 with hs1
  have h1 : 0 < s₁ := by linarith
  have h2 : s₁ < s₀ := by linarith
  have hmem : s₁ ∈ Icc 0 s₀ := ⟨h1.le, h2.le⟩
  have ht₁ : 0 < σ₀ s₁ := by rw [← hσ0]; exact hσ.mono ⟨le_rfl, hs.le⟩ hmem h1
  have hya : ∀ b ≥ σ₀ s₁, LocArc y b := fun b hb =>
    locArc_log (Eventually.of_forall fun _ => hy.continuousAt) (hfy b (ht₁.trans_le hb)).locArc
  have hxat : ∀ a ∈ Ioo 0 B, ContinuousAt x a := fun a ha =>
    (hx a (Ioo_subset_Icc_self ha)).continuousAt (Icc_mem_nhds ha.1 ha.2)
  have hco : Co x y s₁ (σ₀ s₁) := by
    refine ⟨s₀, h2, σ₀, rfl, hσ.cont.mono (Icc_subset_Icc h1.le le_rfl),
      hσ.mono.mono (Icc_subset_Icc h1.le le_rfl), fun r hr => ?_⟩
    exact (hlog ⟨h1.le.trans hr.1, hr.2⟩).symm
  obtain ⟨τ, hτ, hfol⟩ := follow (x := x) (y := y) (s := s₁) (t := σ₀ s₁) (B := B)
    (hx.mono (Icc_subset_Icc h1.le le_rfl)) hy hya
    (fun r hr hT => nl r ⟨h1.le.trans hr.1, hr.2⟩ (Complex.continuous_exp.continuousAt.tendsto.comp hT))
    (fun a ha b hb hab hc => by
      have ha' : a ∈ Ioo 0 B := ⟨h1.trans ha.1, ha.2⟩
      have hcr := (hfx a ha').cr (hfy b (ht₁.trans hb)) hab
      refine Co.log (hxat a ha') hy.continuousAt hab (hcr.keep ?_)
      exact Co.exp (x := neg x) (y := neg y) hc) hco
  have hfol' : Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) s₁ B τ :=
    ⟨hfol.cont, hfol.mono, fun r hr => congrArg Complex.exp (hfol.pos r hr)⟩
  refine ⟨_, ?_, Fol.glue (hσ.mono' le_rfl h2.le) hfol' h1.le (h2.le.trans hsB) hτ.symm⟩
  show (if (0 : ℝ) ≤ s₁ then σ₀ 0 else τ 0) = 0
  rw [ite_eq_left h1.le, hσ0]

end IGBlueprint.Lib.N29_12Fin
