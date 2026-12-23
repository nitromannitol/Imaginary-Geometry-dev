import IGBlueprint.Lib.N62_8FinDetHgt

/-!
# Node 63.3: an arc which comes to a wall, in general

The height computation of 62.8 (`N62_8FinDetArr`, `N62_8FinDetDsc`, `N62_8FinDetHgt`), for an arc `Z` which need not be a stage, and for a wall which
may run in both directions. `Rcr`: the receiver, the wall `A` and the outgoing ray `C`; here `d.s` is the direction of the wall and no longer the side of the
contact. `Cmr`: the arc `Z` on `[t₀, t]`, which ends at the real point `x₀` with the turn `κ`. `Cry`: the receiver carries `Z` to `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp)
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin

/-- The receiver `d` at a contact: the wall `A` and the ray `C`; the field `g` of the half-plane has the height `v` on the base. -/
structure Rcr (k θ : ℝ) {U : Window} (h : Fld U) (g : HField) (d : Receiver) (v : ℝ) (A C : Passage) (x₀ s' t' : ℝ) : Prop where
  pos : 0 < d.radius
  bv : boundaryValue g d.base v
  cont : ContinuousOn d.F d.rim
  inj : InjOn d.F d.rim
  diff : DifferentiableOn ℂ (localCoord d.F) (points d.cap)
  lift : Lift (points d.cap) (localCoord d.F) d.arg
  maps : MapsTo d.F d.rim (onSphere U)
  field : restrictField d.cap g = coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k))
  base : x₀ ∈ d.base
  wall : ∃ ε > 0, ∃ ρ : ℝ → ℝ, ρ x₀ = s' ∧ Icc (x₀ - ε) (x₀ + ε) ⊆ d.base ∧
    ContinuousOn ρ (Icc (x₀ - ε) (x₀ + ε)) ∧
    StrictMonoOn (fun x => d.s.sign * ρ x) (Icc (x₀ - ε) (x₀ + ε)) ∧
    ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), ρ x ∈ A.I ∧ d.F (realPt x) = pt (A.pos (ρ x))
  pathC : IsPath C
  offset : C.offset = -(θ * chi k)

/-- The arc `Z` on `[t₀, t]`, from the field `g`, ends at the real point `x₀` with the turn `κ`. -/
structure Cmr (k : ℝ) (g : HField) (Z : Passage) (t₀ t x₀ κ : ℝ) : Prop where
  lt : t₀ < t
  cont : ContinuousOn Z.pos (Icc t₀ t)
  inj : InjOn Z.pos (Icc t₀ t)
  up : ∀ r ∈ Icc t₀ t, 0 ≤ (Z.pos r).im
  at_ : Z.pos t = x₀
  leaves : ∀ a b, t₀ ≤ a → a < b → b ≤ t → ∃ r ∈ Ioo a b, Z.pos r ∈ H
  loc : ∀ r ∈ Ioo t₀ t, Z.localArc r
  sec : liftedSecants (Ico t₀ t) Z.pos Z.arg
  bank : ∀ r ∈ Ioo t₀ t, Z.pos r ∈ H → Banked k g Z r
  off : Z.offset = 0
  fin : ∀ r ∈ Ico t₀ t, Tendsto (Z.arg r) (𝓝[<] t) (𝓝 ((Z.pos r - x₀).arg + κ))

/-- On `[s, t]` the receiver carries the arc `Z` onto the passage `C`, read at the time `σ`. -/
structure Cry (d : Receiver) (Z C : Passage) (s t : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc s t)
  mono : StrictMonoOn σ (Icc s t)
  mem : ∀ r ∈ Icc s t, pt (Z.pos r) ∈ d.rim ∧ σ r ∈ C.I ∧ d.F (pt (Z.pos r)) = pt (C.pos (σ r))

variable {k θ v x₀ s' t' t₀ t κ : ℝ} {U : Window} {h : Fld U} {g : HField} {d : Receiver} {A C Z : Passage}

/-- **The half disc at the contact.** -/
theorem seat_of (hP : Rcr k θ h g d v A C x₀ s' t') {R : ℝ} (hR : 0 < R) :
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

variable {r₁ : ℝ} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}

/-- **The height of the wall in the half disc.** -/
theorem wall_hgt (hk : flowing k) (hP : Rcr k θ h g d v A C x₀ s' t')
    (hS : Seat d A U x₀ s' r₁ L ρ) (hb : Banked k h A s') : ∃ c : ℝ,
      A.offset + θ * chi k + chi k * (c - d.s.opp.select 0 π) = v + d.s.sign * lam k ∧
      ∃ r ∈ Ioc 0 r₁, ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y →
        A.arg (min (ρ x) (ρ y)) (max (ρ x) (ρ y)) = L (x : ℝ) (y : ℝ) + c := by
  have hχ := chi_pos hk
  refine ⟨(v + d.s.sign * lam k - A.offset - θ * chi k) / chi k + d.s.opp.select 0 π, by field_simp; ring, ?_⟩
  obtain ⟨r, hr, h1⟩ := hb d.s.opp r₁ _ L _ ρ hS.chart fun z hz => hS.maps (half_sub_base hz)
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  have hsub : halfDisk r ⊆ halfDisk r₁ := fun z hz => ⟨hz.1, ball_subset_ball hr.2 hz.2⟩
  have hrI : Ioo (x₀ - r) (x₀ + r) ⊆ d.base := fun y hy => by
    have := hS.real (y - x₀) ⟨by linarith [hy.1, hr.2], by linarith [hy.2, hr.2]⟩
    simpa using this
  have h2 := bv_move (chi k) (hP.bv) d.s hrI
  have hT : MapsTo (fun z => (x₀ : ℂ) + z) (points (hCap r)) (points d.cap) := by
    rw [cap_pts]; exact hS.cap.mono_left hsub
  rw [coord_change hP.diff ((coord_inj hP.maps hP.inj).mono (cap_rim hP.pos))
    (fun z hz => value_mem hP.maps (cap_rim hP.pos hz)) hP.lift hP.field (V := hCap r) (by fun_prop)
    (fun z _ v _ he => add_left_cancel he) hT continuousOn_const] at h2
  have h3 := bv_shift (c := θ * chi k) (bv_mono (h1 x hx y hy hxy) (I := {y | d.s.sign * y ∈ Ioo 0 r}) fun y hy => by
    have : d.s.sign * y ∈ Ioo 0 r := hy
    cases hs : d.s <;> rw [hs] at this <;> simp only [Side.sign] at this <;> constructor <;> linarith [this.1, this.2, hr.1])
  have h4 : (fun z => (0 : ℝ) + d.arg ((x₀ : ℂ) + z)) = fun z => d.arg ((x₀ : ℂ) + z) := funext fun z => zero_add _
  rw [h4] at h2
  have h5 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop))
    ⟨d.s.sign * (r / 2), by show _ ∈ Ioo 0 r; rw [← mul_assoc, sign_sq, one_mul]; exact ⟨half_pos hr.1, half_lt_self hr.1⟩⟩ h2 h3
  have h6 : d.s.opp.sign = -d.s.sign := by cases d.s <;> simp [Side.opp, Side.sign]
  unfold bankHeight at h5
  rw [h6] at h5
  field_simp
  linarith

end IGBlueprint.Lib.N63_3Fin
