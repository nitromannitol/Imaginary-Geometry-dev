import IGBlueprint.Lib.N62_6FinQKKer

/-!
# Node 72.4, the merging: the exit corner of a pocket, deterministic part

* `Nic y F c d`: the curve `d`, moved by `y`, meets `c` for the first time at a point which is not on the closed real line, and stays in `F` until then.
* `Far s η e`: the curve `e` stays away from the ball of radius `η` at `s.sign * 1` until it visits the flank.
* `exit_det`: when `d` follows the path `e` of the field of a pocket, read from the base point `side.sign * ρ`, and `Far` holds, then `Nic` holds: the images are near the exit
  when the chart maps the far part of the half-plane into `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin.Qk (Nea Bnd measurableSet_nea measurableSet_bnd esc_in range_trace)

local notation "I" => unitInterval

/-- The closed real line. -/
def rl : Set Sph := insert pole (pt '' {z : ℂ | z.im = 0})

theorem rl_closed : IsClosed rl := isClosed_insert_pole (isClosed_eq Complex.continuous_im continuous_const)

theorem half_rl {q : Sph} (h : q ∈ half) : q ∉ rl := by
  rintro (h1 | ⟨z, hz, rfl⟩)
  · obtain ⟨z, -, hz⟩ := h1 ▸ h; exact OnePoint.coe_ne_infty z hz
  · have h2 : 0 < z.im := N4_5.mem_H_of_pt h
    exact h2.ne' hz

/-- The first contact is off the closed real line, and the curve is in `F` until then. -/
def Nic (y : ℝ) (F : Set Sph) (c d : Curve) : Prop :=
  ∃ t : I, translate y (d.rep t) ∈ range c.rep ∧ translate y (d.rep t) ∉ rl ∧ (∀ r : I, r < t → translate y (d.rep r) ∉ range c.rep) ∧
    ∀ r : I, r ≤ t → translate y (d.rep r) ∈ F

theorem nic_iff {y : ℝ} {F : Set Sph} {c d : Curve} : Nic y F c d ↔ Hits y rl c d ∧ Nea y F c d := by
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩; exact ⟨⟨t, h1, h2, h3⟩, t, h1, h4⟩
  · rintro ⟨⟨t, h1, h2, h3⟩, t', h4, h5⟩
    exact ⟨t, h1, h2, h3, fun r hr => h5 r (hr.trans (not_lt.1 fun h => h3 _ h h4))⟩

/-- The complement of the ball at the end of the base. -/
def coB (s : Side) (η : ℝ) : Set Sph := (pt '' ball ((s.sign : ℝ) : ℂ) η)ᶜ

theorem coB_closed (s : Side) (η : ℝ) : IsClosed (coB s η) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

/-- The path of the reading hits the flank before it comes near its end. -/
def Far (s : Side) (η : ℝ) (e : Curve) : Prop := Esc s 1 e ∧ Bnd (flk s 1) (coB s η) e

theorem far_meas (s : Side) (η : ℝ) : MeasurableSet {e : Curve | Far s η e} :=
  (measurableSet_esc s 1).inter (measurableSet_bnd (isClosed_flk _ _) (coB_closed _ _))

theorem abs_sgn (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

/-- From `Far` with the base point at distance `1` the escape for a base point at a slightly larger distance. -/
theorem far_esc {s : Side} {η ρ : ℝ} {e : Curve} (h : Far s η e) (h1 : 1 ≤ ρ) (h2 : ρ - 1 < η) :
    ∃ t : I, (∃ x : ℝ, ρ < s.sign * x ∧ e.rep t = realPt x) ∧ (∀ r : I, r < t → e.rep r ∉ flk s ρ) ∧ ∀ r : I, r ≤ t → e.rep r ∈ coB s η := by
  obtain ⟨⟨t, ⟨x, hx, hxe⟩, hb⟩, t', h3, h4⟩ := h
  have hle : t ≤ t' := not_lt.1 fun h => hb _ h h3
  refine ⟨t, ⟨x, ?_, hxe⟩, fun r hr h5 => hb r hr ?_, fun r hr => h4 r (hr.trans hle)⟩
  · by_contra hn
    refine h4 t hle ⟨x, mem_ball.2 ?_, hxe.symm⟩
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h5 : |x - s.sign| = |s.sign * x - 1| := by
      have h6 : |x - s.sign| = |s.sign * (x - s.sign)| := by rw [abs_mul, abs_sgn, one_mul]
      rw [h6, mul_sub, sign_sq' s]
    rw [h5, abs_of_pos (by linarith)]
    linarith [not_lt.1 hn]
  · rcases h5 with h5 | ⟨y, hy, h5⟩
    · exact Or.inl h5
    · exact Or.inr ⟨y, h1.trans hy, h5⟩

variable {p : Pocket} {c : Curve}

/-- **The second curve meets the holder near the exit.** -/
theorem exit_det (hp : p.ofChord c) {y₀ η ρ R : ℝ} (hρ : 1 ≤ ρ) (hη : ρ - 1 < η) {F : Set Sph} {e d : Curve} (he0 : e.run 0 = pt 0) (he : e.trace ⊆ closure half)
    (hfar : Far p.side.opp η e) (hfol : ∀ m, Follows p ρ y₀ e d (rad 1 m)) (hR : R ≤ η - (ρ - 1))
    (hF : ∀ z : ℂ, pt z ∈ closure half → R ≤ ‖z‖ → p.chart (pt z) ∈ F) (hF' : p.chart pole ∈ F) (harc : (p.arc c).openTrace ⊆ half) :
    Nic y₀ F c d := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨t', ⟨x, hx, hxe⟩, hbef, hco⟩ := far_esc hfar hρ hη
  have hσ := N5_2Fin.sign_sq' p.side
  have hrun : ∀ t : I, e.run t = e.rep t := N17_2Chart.run_coe e
  have hxe' : e.run t' = realPt x := by rw [hrun, hxe]
  have hτ0 : 0 < (t' : ℝ) := by
    refine lt_of_le_of_ne t'.2.1 fun h => ?_
    rw [← h, he0] at hxe'
    have h1 : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective hxe'
    have h2 : x = 0 := by exact_mod_cast h1.symm
    rw [h2, mul_zero] at hx
    linarith
  have hins := esc_in hσ hρ0 he hbef
  obtain ⟨s, hs, hse, hsb⟩ := N6_3Fin.reach_point (y₀ := y₀) hp hρ0 (rad_mono one_pos) (fun x hx => rad_exists hx) he hτ0 t'.2 hins hfol
  -- the images of the followed part lie in `F`
  have hin : ∀ u ∈ Icc (0:ℝ) t', p.chart (translate (p.side.sign * ρ : ℝ) (e.run u)) ∈ F := by
    intro u hu
    have huI : u ∈ I := ⟨hu.1, hu.2.trans t'.2.2⟩
    have h3 : e.run u = e.rep ⟨u, huI⟩ := hrun ⟨u, huI⟩
    have h2 := hco ⟨u, huI⟩ hu.2
    rw [← h3] at h2
    have h4 := N5_2L.translate_closure (Complex.ofReal_im (p.side.sign * ρ)) (he ⟨u, huI, rfl⟩)
    generalize e.run u = q at h2 h4
    induction q using OnePoint.rec with
    | infty => exact hF'
    | coe z =>
      refine hF _ h4 (hR.trans ?_)
      have h5 : η ≤ ‖z - ((p.side.opp.sign : ℝ) : ℂ)‖ := by
        rw [← dist_eq_norm]; exact not_lt.1 fun h => h2 ⟨z, mem_ball.2 h, rfl⟩
      have h6 : z - ((p.side.opp.sign : ℝ) : ℂ) = (z + ((p.side.sign * ρ : ℝ) : ℂ)) - ((p.side.sign * (ρ - 1) : ℝ) : ℂ) := by
        rw [N5_2Fin.opp_sign]; push_cast; ring
      have h7 : ‖((p.side.sign * (ρ - 1) : ℝ) : ℂ)‖ = ρ - 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (by linarith)]
      rw [h6] at h5
      have h8 := norm_sub_le (z + ((p.side.sign * ρ : ℝ) : ℂ)) ((p.side.sign * (ρ - 1) : ℝ) : ℂ)
      rw [h7] at h8
      linarith
  have hdr : ∀ t : I, d.run t = d.rep t := N17_2Chart.run_coe d
  have hbank : translate y₀ (d.run s) ∈ (p.arc c).openTrace := by
    rw [← hp.2.2.2.2.2.2.2.1, hse, hxe']
    have h3 : translate (p.side.sign * ρ : ℝ) (realPt x) = realPt (x + p.side.sign * ρ) := by
      show pt _ = pt _
      congr 1; push_cast; ring
    rw [h3]
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    show 0 < p.side.opp.sign * (x + p.side.sign * ρ)
    rw [N5_2Fin.opp_sign] at hx ⊢
    have : p.side.sign * (p.side.sign * ρ) = ρ := by rw [← mul_assoc, hσ, one_mul]
    linarith
  obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 hbank
  refine ⟨⟨s, hs⟩, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hdr, ← range_trace, ← hτe]
    exact ⟨τ, ⟨hp.1.trans hτ.1.le, hτ.2.le.trans hp.2.2.1⟩, rfl⟩
  · rw [← hdr]; exact half_rl (harc hbank)
  · -- before the hit the images are in the region or on the base
    rw [← hdr, ← range_trace]
    obtain ⟨u', hu', hue⟩ := hsb r ⟨r.2.1, hr⟩
    rw [hue]
    obtain ⟨z, hz, hz0, hze⟩ := hins u' hu'
    have h1 := koe_mem (s := p.side) hρ0 hz hz0
    rw [hze]
    show p.chart (pt _) ∉ _
    rcases h1 with h1 | ⟨h1, h2⟩
    · have h3 : p.chart (pt (koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ))) ∈ onSphere p.dom := by
        rw [← N9_8.image_half hp]; exact mem_image_of_mem _ (N4_5.pt_mem_half h1)
      exact (N6_6Region.dom_in hp h3).2
    · refine disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨_, ⟨(koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ)).re, h2, rfl⟩, ?_⟩
      exact congrArg p.chart (congrArg pt (Complex.ext (by simp) (by simpa using h1.symm)))
  · rw [← hdr]
    rcases (show (r:ℝ) ≤ s from hr).lt_or_eq with h | h
    · obtain ⟨u', hu', hue⟩ := hsb r ⟨r.2.1, h⟩
      rw [hue]; exact hin u' ⟨hu'.1, hu'.2.le⟩
    · rw [h, hse]; exact hin _ ⟨hτ0.le, le_rfl⟩

end IGBlueprint.Lib.N72_4Fin.Mg
