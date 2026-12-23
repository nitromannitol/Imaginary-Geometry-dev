import IGBlueprint.Lib.N29_8FinLog
import IGBlueprint.Lib.N44_2FinInt

/-!
# Node 44.2, step `EdgeStep`: the hydrodynamic inverse between the edges

`semi a b`: the closed semicircle over `[a, b]`. `Fi_seg`: its image under the inverse map of a half path. `inner_touch`: a real point strictly
between the two edges is not sent to a real point off the path, except zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin

/-! ### Semicircles -/

/-- The closed semicircle over `[a, b]`. -/
def semi (a b : ℝ) : Set ℂ := (fun θ : ℝ => (((a + b) / 2 : ℝ) : ℂ) + ((b - a) / 2 : ℝ) * cexp (θ * I)) '' Icc 0 π

variable {a b : ℝ}

theorem semi_cont (a b : ℝ) : Continuous fun θ : ℝ => (((a + b) / 2 : ℝ) : ℂ) + ((b - a) / 2 : ℝ) * cexp (θ * I) := by fun_prop

theorem semi_compact (a b : ℝ) : IsCompact (semi a b) := isCompact_Icc.image (semi_cont a b)

theorem semi_conn (a b : ℝ) : IsPreconnected (semi a b) := isPreconnected_Icc.image _ (semi_cont a b).continuousOn

theorem semi_left (a b : ℝ) : (a : ℂ) ∈ semi a b := ⟨π, ⟨Real.pi_pos.le, le_rfl⟩, by
  simp only [Complex.exp_pi_mul_I]; push_cast; ring⟩

theorem semi_right (a b : ℝ) : (b : ℂ) ∈ semi a b := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring⟩

theorem semi_coord (a b θ : ℝ) : ((((a + b) / 2 : ℝ) : ℂ) + ((b - a) / 2 : ℝ) * cexp (θ * I)).re = (a + b) / 2 + (b - a) / 2 * Real.cos θ ∧
    ((((a + b) / 2 : ℝ) : ℂ) + ((b - a) / 2 : ℝ) * cexp (θ * I)).im = (b - a) / 2 * Real.sin θ := by
  constructor
  · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_add]

theorem semi_re (hab : a < b) {z : ℂ} (hz : z ∈ semi a b) : a ≤ z.re ∧ z.re ≤ b := by
  obtain ⟨θ, -, rfl⟩ := hz
  have h : 0 < (b - a) / 2 := by linarith
  simp only
  rw [(semi_coord a b θ).1]
  constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

/-- A point of the semicircle is an end or it is in the half-plane. -/
theorem semi_cases (hab : a < b) {z : ℂ} (hz : z ∈ semi a b) : z = a ∨ z = b ∨ z ∈ H := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  rcases hθ.1.eq_or_lt with h | h
  · refine .inr (.inl ?_)
    simp only [← h, Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  rcases hθ.2.eq_or_lt with h' | h'
  · refine .inl ?_
    simp only [h', Complex.exp_pi_mul_I]; push_cast; ring
  · refine .inr (.inr ?_)
    show 0 < (_ : ℂ).im
    simp only
    rw [(semi_coord a b θ).2]
    exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi h h')

theorem semi_im (hab : a < b) {z : ℂ} (hz : z ∈ semi a b) : 0 ≤ z.im := by
  rcases semi_cases hab hz with rfl | rfl | h
  exacts [by simp, by simp, le_of_lt h]

/-! ### Between the edges -/

variable {X : HalfPath} {t : ℝ≥0}

section
variable (ha : X.valid)
include ha

/-- The image of a semicircle is compact, connected and in the closed half-plane. -/
theorem Fi_seg (hab : a < b) : IsCompact (Fi X t '' semi a b) ∧ IsPreconnected (Fi X t '' semi a b) ∧ (∀ z ∈ Fi X t '' semi a b, 0 ≤ z.im) ∧
    ∀ z ∈ Fi X t '' semi a b, z = Fi X t a ∨ z = Fi X t b ∨ z ∈ QuantumZipper.H \ Kf X t := by
  have hc : ContinuousOn (Fi X t) (semi a b) := (Fi_nearId ha t).cont.mono fun z hz => semi_im hab hz
  refine ⟨(semi_compact a b).image_of_continuousOn hc, (semi_conn a b).image _ hc, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases semi_cases hab hz with rfl | rfl | h
    · rcases (Fi_bdry ha a (t := t)).2.2 with h | h
      · exact h.ge
      · obtain ⟨s, -, e⟩ := h; rw [← e]; exact ha.2.2.1 s
    · rcases (Fi_bdry ha b (t := t)).2.2 with h | h
      · exact h.ge
      · obtain ⟨s, -, e⟩ := h; rw [← e]; exact ha.2.2.1 s
    · exact le_of_lt ((Fi_conf ha t).2.mapsTo h).1
  · rintro _ ⟨z, hz, rfl⟩
    rcases semi_cases hab hz with rfl | rfl | h
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ((Fi_conf ha t).2.mapsTo h))]

theorem track_compact (t : ℝ≥0) : IsCompact (X.track t) := N29_3.isCompact_image ha.1 t

theorem track_conn (t : ℝ≥0) : IsPreconnected (X.track t) := isPreconnected_Icc.image _ ha.1.continuousOn

omit ha in
theorem track_hull {z : ℂ} (hz : z ∈ X.track t) : z ∉ QuantumZipper.H \ Kf X t := fun h => by
  exact h.2 ⟨h.1, Or.inl (subset_closure hz)⟩

theorem extent_track (d : Side) : ((d.sign * X.extent d t : ℝ) : ℂ) ∈ X.track t := by
  have hS : IsClosed (N29_3M.S X.η d.sign t) := by
    have h1 : N29_3M.S X.η d.sign t = Ici 0 ∩ (fun r : ℝ => ((d.sign * r : ℝ) : ℂ)) ⁻¹' X.track t := rfl
    rw [h1]
    exact isClosed_Ici.inter ((track_compact ha t).isClosed.preimage (by fun_prop))
  exact (hS.csSup_mem ⟨0, N29_3M.zero_mem_S ha.2.1 t⟩ (N29_3M.bddAbove_S ha.1 (sign_or d) t)).2

/-- A free real point is the image of one point only, which is beyond the edge. -/
theorem free_edge {d : Side} {x y : ℝ} (hx : X.extent d t < d.sign * x) (h : Fi X t y = x) : y = Bv X t x ∧ d.sign * X.edge d t ≤ d.sign * y := by
  obtain ⟨ρ, hρ, hd⟩ := N29_4Fin.free ha hx
  have h1 := N29_3R.tendsto_bv (hull ha t) (mapOut ha t) hρ hd
  have hre : N29_3R.bv (Gf X t) x = (Bv X t x : ℂ) :=
    Complex.ext (by simp [Bv]) (by rw [N29_3R.im_bv (hull ha t) (mapOut ha t) hρ hd]; simp)
  rw [hre] at h1
  have h2 := h1.comp (tendsto_nhdsWithin_iff.2 ⟨by have := Fi_lim ha t y; rwa [h] at this,
    by filter_upwards [self_mem_nhdsWithin] with z hz using ((Fi_conf ha t).2.mapsTo hz).1⟩)
  have := N29_3R.neBot y
  have h3 : (y : ℂ) = (Bv X t x : ℂ) := by
    refine tendsto_nhds_unique (Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)) h2
    filter_upwards [self_mem_nhdsWithin] with z hz using (Gf_Fi ha hz).symm
  have h4 : y = Bv X t x := by exact_mod_cast h3
  refine ⟨h4, ?_⟩
  obtain ⟨hb, he⟩ := edge_sInf ha (s := d) (t := t)
  rw [he, h4]
  refine csInf_le hb ⟨d.sign * x, hx, ?_⟩
  show d.sign * Bv X t (d.sign * (d.sign * x)) = _
  rw [sgn_mul]

/-- **Between the edges** the image of a real point is not a real point off the path. -/
theorem inner_touch {x y : ℝ} (hy : y ∈ Ioo (X.edge .left t) (X.edge .right t)) (h : Fi X t y = x) (hx : x ≠ 0) : (x : ℂ) ∈ X.track t := by
  by_contra hn
  have key : ∀ d : Side, 0 < d.sign * x → False := fun d hd => by
    have hxe : d.sign * x < X.extent d t := by
      rcases lt_trichotomy (d.sign * x) (X.extent d t) with h1 | h1 | h1
      · exact h1
      · refine absurd (extent_track ha d (t := t)) ?_
        rw [← h1, sgn_mul]; exact hn
      · have h2 := (free_edge ha h1 h).2
        cases d
        · have : (-1 : ℝ) * X.edge .left t ≤ -1 * y := h2
          linarith [hy.1]
        · have : (1 : ℝ) * X.edge .right t ≤ 1 * y := h2
          linarith [hy.2]
    -- a far point on the other side
    obtain ⟨R, hR⟩ : ∃ R : ℝ, X.extent d.opp t < R ∧ 0 < R := ⟨max (X.extent d.opp t) 0 + 1, by linarith [le_max_left (X.extent d.opp t) 0],
      by linarith [le_max_right (X.extent d.opp t) 0]⟩
    have hfar : X.extent d.opp t < d.opp.sign * (d.opp.sign * R) := by rw [sgn_mul]; exact hR.1
    have h3 := Fi_Bv ha hfar
    set y' := Bv X t (d.opp.sign * R) with hy'
    have hoff : ((d.opp.sign * R : ℝ) : ℂ) ∉ X.track t := fun h' => by
      refine absurd (le_csSup (N29_3M.bddAbove_S ha.1 (sign_or d.opp) t) (show R ∈ N29_3M.S X.η d.opp.sign t from ⟨hR.2.le, h'⟩)) (not_le.2 hR.1)
    have hne : y ≠ y' := fun e => by
      rw [e, h3] at h
      have h4 : d.opp.sign * R = x := by exact_mod_cast h
      rw [← h4] at hd
      have h5 : d.sign * d.opp.sign = -1 := by cases d <;> simp [Side.sign, Side.opp]
      nlinarith [hR.2]
    obtain ⟨C, hC1, hC2, hC3, hC4, hC5, hC6⟩ : ∃ C : Set ℂ, IsCompact C ∧ IsPreconnected C ∧ (∀ z ∈ C, 0 ≤ z.im) ∧ (x : ℂ) ∈ C ∧
        ((d.opp.sign * R : ℝ) : ℂ) ∈ C ∧ Disjoint C (X.track t) := by
      rcases lt_or_gt_of_ne hne with h5 | h5
      · obtain ⟨c1, c2, c3, c4⟩ := Fi_seg ha (t := t) h5
        refine ⟨_, c1, c2, c3, ⟨_, semi_left y y', h⟩, ⟨_, semi_right y y', h3⟩, disjoint_left.2 fun z hz hz' => ?_⟩
        rcases c4 z hz with e | e | e
        · rw [e, h] at hz'; exact hn hz'
        · rw [e, h3] at hz'; exact hoff hz'
        · exact track_hull hz' e
      · obtain ⟨c1, c2, c3, c4⟩ := Fi_seg ha (t := t) h5
        refine ⟨_, c1, c2, c3, ⟨_, semi_right y' y, h⟩, ⟨_, semi_left y' y, h3⟩, disjoint_left.2 fun z hz hz' => ?_⟩
        rcases c4 z hz with e | e | e
        · rw [e, h3] at hz'; exact hoff hz'
        · rw [e, h] at hz'; exact hn hz'
        · exact track_hull hz' e
    have h0 : ((0 : ℝ) : ℂ) ∈ X.track t := ⟨0, ⟨le_rfl, by positivity⟩, by rw [ha.2.1]; simp⟩
    have hT := track_compact ha t
    have hTc := track_conn ha t
    have hTi : ∀ z ∈ X.track t, 0 ≤ z.im := by rintro _ ⟨s, -, rfl⟩; exact ha.2.2.1 s
    have he := extent_track ha d (t := t)
    have hfin : (X.track t ∩ C).Nonempty := by
      cases d
      · have a1 : (-1 : ℝ) * x < X.extent .left t := hxe
        have a2 : 0 < (-1 : ℝ) * x := hd
        exact chords_meet hT hTc hTi hC1 hC2 hC3 he h0 hC4 hC5 (by show (-1 : ℝ) * _ < x; linarith) (by linarith)
          (.inr (by show 0 < (1 : ℝ) * R; linarith [hR.2]))
      · have a1 : (1 : ℝ) * x < X.extent .right t := hxe
        have a2 : 0 < (1 : ℝ) * x := hd
        exact chords_meet hT hTc hTi hC1 hC2 hC3 h0 he hC4 hC5 (by linarith) (by show x < (1 : ℝ) * _; linarith)
          (.inl (by show (-1 : ℝ) * R < 0; linarith [hR.2]))
    obtain ⟨z, hz, hz'⟩ := hfin
    exact disjoint_left.1 hC6 hz' hz
  rcases lt_or_gt_of_ne hx with h1 | h1
  · exact key .left (by show 0 < (-1 : ℝ) * x; linarith)
  · exact key .right (by show 0 < (1 : ℝ) * x; linarith)

end

end IGBlueprint.Lib.N44_2Fin
