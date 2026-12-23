import IGBlueprint.Lib.N63_3FinCCor
import IGBlueprint.Lib.N62_8FinDetSml

/-!
# Node 63.3: the half disc at a landing

`Rcn`: a receiver at the point `x₀` of a wall, without fields. `rcn_of`: a chart of the half-plane which is good near the wall gives one. `seat_rcn`: the half disc
at the contact. `Lnm`: `r'` is small for the two passages and the curve which lands. `exists_lnm`: it exists.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (pairLift_mono)
open IGBlueprint.Lib.N28_2Fin (IsPath Twin LocArc)
open IGBlueprint.Lib.N62_8Fin

/-- A receiver at the point `x₀` of the wall `A`. -/
structure Rcn (U : Window) (d : Receiver) (A : Passage) (x₀ s' : ℝ) : Prop where
  pos : 0 < d.radius
  cont : ContinuousOn d.F d.rim
  inj : InjOn d.F d.rim
  diff : DifferentiableOn ℂ (localCoord d.F) (points d.cap)
  lift : Lift (points d.cap) (localCoord d.F) d.arg
  maps : MapsTo d.F d.rim (onSphere U)
  base : x₀ ∈ d.base
  wall : ∃ ε > 0, ∃ ρ : ℝ → ℝ, ρ x₀ = s' ∧ Icc (x₀ - ε) (x₀ + ε) ⊆ d.base ∧
    ContinuousOn ρ (Icc (x₀ - ε) (x₀ + ε)) ∧
    StrictMonoOn (fun x => d.s.sign * ρ x) (Icc (x₀ - ε) (x₀ + ε)) ∧
    ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), ρ x ∈ A.I ∧ d.F (realPt x) = pt (A.pos (ρ x))

variable {x₀ s' t' y₀ δ r₁ r' s₀ : ℝ} {U : Window} {d : Receiver} {a A C : Passage} {F : SphereMap} {c : Side} {ρ : ℝ → ℝ} {L : ℂ → ℂ → ℝ} {B : ℂ → ℝ}

theorem rcn_of (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤)) (hd : DifferentiableOn ℂ (localCoord F) H)
    (hB : Lift H (localCoord F) B) (hI : a.I = univ) (hl : ∀ t, LocArc a.pos t) (hN : Nwl F y₀ c a ρ δ) (hT : Twin a A (ρ y₀) s') :
    ∃ D : Receiver, D.s = c ∧ D.F = F ∧ Rcn ⊤ D A y₀ s' := by
  obtain ⟨r₀, hr₀, HR⟩ := kap hF hi hfin hI hl hN B
  have hδ := hN.pos
  set r := min r₀ δ with hr
  have hr' : 0 < r := lt_min hr₀ hδ
  have hle2 : r ≤ δ := min_le_right _ _
  obtain ⟨c1, c2, c3, -⟩ := HR r hr' (min_le_left _ _)
  have hcap : points (win (H ∩ ball (y₀ : ℂ) r)) ⊆ H := fun z hz => (interior_subset hz).1
  let D : Receiver := ⟨y₀, r, c, F, B⟩
  have hbs : D.base ⊆ Ioo (y₀ - δ) (y₀ + δ) := fun y hy => ⟨by have := hy.1; show y₀ - δ < y; exact lt_of_le_of_lt (by linarith) this,
    by have := hy.2; show y < y₀ + δ; exact lt_of_lt_of_le this (by linarith)⟩
  have hb : y₀ ∈ D.base := ⟨by show y₀ - r < y₀; linarith, by show y₀ < y₀ + r; linarith⟩
  exact ⟨D, rfl, rfl, hr', c1, c2, hd.mono hcap, ⟨hB.1.mono hcap, fun z hz => hB.2 z (hcap hz)⟩, c3, hb,
    wall_push (d := D) hb (hN.cont.mono hbs) (hN.mono.mono hbs) (fun y hy => ⟨hI ▸ mem_univ _, hN.wall y (hbs hy)⟩) hT⟩

/-- **The half disc at the contact.** -/
theorem seat_rcn (hP : Rcn U d A x₀ s') {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioc 0 R, ∃ L ρ, Seat d A U x₀ s' r L ρ := by
  obtain ⟨ε, hε, ρ, e1, e2, e3, e4, e5⟩ := hP.wall
  have hb := hP.base
  obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r > 0, r ≤ R ∧ r ≤ ε ∧ ∀ x : ℝ, |x| ≤ r → |x₀ - d.center| + |x| < d.radius := by
    have h1 : |x₀ - d.center| < d.radius := by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]
    refine ⟨min (min R ε) ((d.radius - |x₀ - d.center|) / 2), lt_min (lt_min hR hε) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), fun x hx => ?_⟩
    have := hx.trans (min_le_right _ _)
    linarith
  have hrim : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ r → pt ((x₀ : ℂ) + z) ∈ d.rim := fun z hz hzr => by
    refine mem_rim hP.pos (by simpa using hz) ?_
    have h4 := h3 ‖z‖ (by rwa [abs_norm])
    rw [abs_norm] at h4
    rw [show (x₀ : ℂ) + z - d.center = ((x₀ - d.center : ℝ) : ℂ) + z by push_cast; ring]
    refine ((norm_add_le _ _).trans_lt ?_).le
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hcap : MapsTo (fun z => (x₀ : ℂ) + z) (halfDisk r) (points d.cap) := fun z hz => by
    rw [cap_points]
    refine ⟨by have : 0 < z.im := hz.1; show 0 < ((x₀ : ℂ) + z).im; simpa using this, ?_⟩
    have h5 : ‖z‖ < r := mem_ball_zero_iff.1 hz.2
    have h4 := h3 ‖z‖ (by rw [abs_norm]; exact h5.le)
    rw [abs_norm] at h4
    rw [mem_ball, dist_eq_norm, show (x₀ : ℂ) + z - d.center = ((x₀ - d.center : ℝ) : ℂ) + z by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hcl : closure (halfDisk r) ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ r} := by
    refine closure_minimal (fun z hz => ⟨le_of_lt hz.1, (mem_ball_zero_iff.1 hz.2).le⟩) ?_
    exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
  have hT : MapsTo (fun z => (x₀ : ℂ) + z) (closure (halfDisk r)) {z | pt z ∈ d.rim} := fun z hz =>
    hrim z (hcl hz).1 (hcl hz).2
  have hTi : ∀ S : Set ℂ, InjOn (fun z => (x₀ : ℂ) + z) S := fun S z _ v _ he => add_left_cancel he
  have hc : ContinuousOn (seat d x₀) (closure (halfDisk r)) :=
    (coord_cont hP.maps hP.cont).comp (by fun_prop) hT
  have hi : InjOn (seat d x₀) (closure (halfDisk r)) := (coord_inj hP.maps hP.inj).comp (hTi _) hT
  have hd : DifferentiableOn ℂ (seat d x₀) (halfDisk r) := hP.diff.comp (by fun_prop) hcap
  have hdv : ∀ z ∈ halfDisk r, deriv (seat d x₀) z = deriv (localCoord d.F) ((x₀ : ℂ) + z) := fun z _ =>
    deriv_comp_const_add (f := localCoord d.F) (x₀ : ℂ) z
  have ha : Lift (halfDisk r) (seat d x₀) (fun z => d.arg ((x₀ : ℂ) + z)) :=
    ⟨hP.lift.1.comp (by fun_prop) hcap, fun z hz => by rw [hdv z hz]; exact hP.lift.2 _ (hcap hz)⟩
  obtain ⟨L, hL, hLa⟩ := exists_lift hr hc hi hd ha
  have hI : ∀ x ∈ Ioo (-r) r, x₀ + x ∈ Icc (x₀ - ε) (x₀ + ε) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  refine ⟨r, ⟨hr, h1⟩, L, fun x => ρ (x₀ + x), ⟨hr, hc.mono base_sub_closure, hi.mono base_sub_closure, hd,
    pairLift_mono hL base_sub_closure, hLa, by simpa using e1, e3.comp (by fun_prop) hI, fun x hx y hy hxy => ?_,
    fun x hx => ⟨(e5 _ (hI x hx)).1, ?_⟩⟩, fun x hx => e2 (hI x hx), fun z hz => hrim z hz.1 hz.2.le, hcap,
    fun z hz => value_mem hP.maps (hrim z hz.1 hz.2.le)⟩
  · dsimp only; rw [hopp]; exact e4 (hI x hx) (hI y hy) (by linarith)
  · have := (e5 _ (hI x hx)).2
    show value (d.F (pt ((x₀ : ℂ) + (x : ℂ)))) = _
    rw [← Complex.ofReal_add]
    exact congrArg value this

/-- The closed half disc `r'` at the point `x₀` sees only times near the contact. -/
structure Lnm (Z : ℝ → ℂ) (d : Receiver) (A C : Passage) (x₀ s' s₀ r₁ : ℝ) (ρ σ : ℝ → ℝ) (r' : ℝ) : Prop where
  pos : 0 < r'
  lt : r' < r₁
  late : ∀ z ∈ lid r', ∀ u ∈ C.I, C.pos u = seat d x₀ z → σ s₀ < u
  old : ∀ x : ℝ, |x| ≤ r' → ∀ u ∈ A.I, u ≤ s' → A.pos u = seat d x₀ x → u = ρ x
  off : ∀ r ∈ Icc 0 s₀, ∀ z ∈ lid r', Z r ≠ (x₀ : ℂ) + z

theorem exists_lnm {Z : ℝ → ℂ} {σ : ℝ → ℝ} (hfr : A.freshAt C s' t') (hS : Seat d A U x₀ s' r₁ L ρ) (hZ : ContinuousOn Z (Icc 0 s₀)) (hZx : ∀ r ∈ Icc 0 s₀, Z r ≠ x₀)
    (hσ : σ s₀ < t') : ∃ r', Lnm Z d A C x₀ s' s₀ r₁ ρ σ r' := by
  have hr₁ := hS.chart.pos
  obtain ⟨e, he, e1, -, e3, -⟩ := hfr.1.1
  obtain ⟨ε₁, hε₁, h1⟩ := N36_1Fin.far hfr.2.1 hσ
  obtain ⟨ε₂, hε₂, h2⟩ := N36_1Fin.far hfr.1 (show s' - e < s' by linarith)
  have hs0 := seat_zero hS
  obtain ⟨δ₁, hδ₁, k1⟩ : ∃ δ > 0, ∀ z ∈ base r₁, ‖z‖ < δ → dist (seat d x₀ z) (A.pos s') < min ε₁ ε₂ := by
    have h3 := hS.chart.cont 0 ⟨le_rfl, by rwa [norm_zero]⟩
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 h3 _ (lt_min hε₁ hε₂)
    exact ⟨δ, hδ, fun z hz hzd => by have := h4 hz (by rwa [dist_zero_right]); rwa [hs0] at this⟩
  obtain ⟨δ₂, hδ₂, k2⟩ : ∃ δ > 0, ∀ x ∈ Ioo (-r₁) r₁, |x| < δ → |ρ x - s'| < e := by
    have h3 := hS.chart.time 0 ⟨by linarith, hr₁⟩
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 h3 _ he
    exact ⟨δ, hδ, fun x hx hxd => by
      have := h4 hx (by rwa [Real.dist_eq, sub_zero]); rwa [Real.dist_eq, hS.chart.at_] at this⟩
  obtain ⟨δ₃, hδ₃, k3⟩ : ∃ δ > 0, ∀ r ∈ Icc 0 s₀, δ ≤ dist (Z r) x₀ := by
    have h3 : IsClosed (Z '' Icc 0 s₀) := (isCompact_Icc.image_of_continuousOn hZ).isClosed
    obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 h3.isOpen_compl (x₀ : ℂ) fun ⟨r, hr, hx⟩ => hZx r hr hx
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
    rw [he, ← hfr.2.2] at h4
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

end IGBlueprint.Lib.N63_3Fin
