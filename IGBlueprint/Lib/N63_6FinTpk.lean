import IGBlueprint.Lib.N63_6FinTpi
import IGBlueprint.Lib.N63_6FinTpj
import IGBlueprint.Lib.N63_6FinHsc
import IGBlueprint.Lib.N59_2FinCalib

/-!
# Node 63.6: the integers of two matching landings agree

`Sym.bv_left`: a boundary value on the left of `0` passes to a chart. `integer_eq`: if the fields seen from two corners agree in common
charts, the integers agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (viewed)
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N62_8Fin (bv_mono bv_restrict)

variable {φ θ h θ' : ℂ → ℂ}

/-- **A boundary value on the left of `0` passes to a chart.** -/
theorem Sym.bv_left (S : Sym φ θ) {g : HField} {χ b ε : ℝ} (hε : 0 < ε) (hb : boundaryValue g {y | Side.left.sign * (y - (0:ℝ)) ∈ Ioo 0 ε} b) :
    ∃ δ > 0, ∀ ε' > 0, ε' ≤ δ → boundaryValue (restrictField (win (ball ((0:ℝ):ℂ) ε' ∩ H)) (coordField (hCap 1) φ (fun u => (θ u).im) χ g))
      {y | Side.left.sign * (y - (0:ℝ)) ∈ Ioo 0 ε'} b := by
  have z0 : ((0:ℝ):ℂ) = 0 := ofReal_zero
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ one_pos
  have h0I : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  -- a small disk with positive real part of the derivative
  obtain ⟨δ₀, hδ₀, hδ1, hre⟩ : ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ z ∈ ball (0:ℂ) δ₀, 0 < (deriv φ z).re := by
    have h1 : ContinuousAt (fun z => (exp (θ z)).re) 0 :=
      continuous_re.continuousAt.comp (continuous_exp.continuousAt.comp (S.thol.differentiableAt hB).continuousAt)
    have h2 : 0 < (exp (θ 0)).re := by
      have h3 : (θ 0).im = 0 := by have := S.realT h0I; rwa [z0] at this
      rw [exp_re, h3, Real.cos_zero, mul_one]; exact Real.exp_pos _
    obtain ⟨d, hd, h4⟩ := Metric.mem_nhds_iff.1 (h1.eventually (lt_mem_nhds h2))
    refine ⟨min d 1, by positivity, min_le_right _ _, fun z hz => ?_⟩
    rw [← S.texp z (ball_subset_ball (min_le_right _ _) hz)]
    exact h4 (ball_subset_ball (min_le_left _ _) hz)
  have hRH : N59_2Fin.RH φ 0 δ₀ := ⟨by rw [z0]; exact S.hol.mono (ball_subset_ball hδ1), fun x hx => by
    rw [z0, mem_ball_zero_iff, norm_real] at hx
    rw [S.real (abs_lt.1 (lt_of_lt_of_le hx hδ1)), ofReal_im]⟩
  obtain ⟨Ψ, r, ρ, hr, hrδ, hg⟩ := N59_2Fin.exists_germ hδ₀ hRH (fun z hz hi => by
    rw [z0] at hz
    have hz1 := ball_subset_ball hδ1 hz
    have h1 := S.conjL hz1
    have h2 := S.maps (x := conj z) ⟨by show 0 < (conj z).im; rw [conj_im]; linarith, conj_ball hz1⟩
    have h3 : 0 < (φ (conj z)).im := h2
    rw [h1, conj_im] at h3; linarith) (by rw [z0]; exact hre)
  rw [show (φ ((0:ℝ):ℂ)).re = 0 from S.zero_re] at hg
  have hρ : 0 < ρ := by
    have h1 := hg.maps (mem_ball_self hr)
    exact pos_of_mem_ball h1
  set η : ℝ := min ε (ρ/2) with hη
  have hη0 : 0 < η := lt_min hε (half_pos hρ)
  have hηρ : η < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  obtain ⟨d, hd, hdm⟩ : ∃ d > 0, MapsTo φ (ball (0:ℂ) d) (ball ((0:ℝ):ℂ) η) := by
    have h1 := (S.hol.differentiableAt hB).continuousAt
    have h2 := h1.preimage_mem_nhds (by rw [S.zero]; exact ball_mem_nhds _ hη0)
    obtain ⟨d, hd, h4⟩ := Metric.mem_nhds_iff.1 h2
    exact ⟨d, hd, fun z hz => by rw [z0]; exact h4 hz⟩
  refine ⟨min d r, lt_min hd hr, fun ε' hε' hle => ?_⟩
  have hd' := hle.trans (min_le_left _ _)
  have hr' := hle.trans (min_le_right _ _)
  have hm : MapsTo φ (ball ((0:ℝ):ℂ) ε') (ball ((0:ℝ):ℂ) η) := by rw [z0] at hdm ⊢; exact hdm.mono_left (ball_subset_ball hd')
  have hUp := N59_2Fin.points_half 0 ε'
  have hVp := N59_2Fin.points_half 0 η
  set U := win (ball ((0:ℝ):ℂ) ε' ∩ H)
  set V := win (ball ((0:ℝ):ℂ) η ∩ H)
  have hcap : points (hCap 1) = halfDisk 1 := cap_points 1
  have h1U : ball ((0:ℝ):ℂ) ε' ⊆ ball (0:ℂ) 1 := by rw [z0]; exact ball_subset_ball (hr'.trans (hrδ.trans hδ1))
  have hUW : U ≤ hCap 1 := fun z hz => by
    have h1 : z ∈ points U := hz
    rw [hUp] at h1
    show z ∈ points (hCap 1); rw [hcap]; exact ⟨h1.2, h1U h1.1⟩
  have hVW : V ≤ hWin := fun z hz => by
    have h1 : z ∈ points V := hz
    rw [hVp] at h1; exact h1.2
  have hUs : points U ⊆ halfDisk 1 := fun z hz => by rw [hUp] at hz; exact ⟨hz.2, h1U hz.1⟩
  have hsub : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have hc1 : ContinuousOn (fun u => (θ u).im) (ball 0 1) := continuous_im.comp_continuousOn S.thol.continuousOn
  have b2 := N59_2Fin.bv_transport hg (ε := ε') (ε' := η) hr' hηρ hm hUp hVp (β := fun u => -χ * (θ u).im) (β₀ := 0)
    (continuousOn_const.mul (hc1.mono (by rw [z0]; exact ball_subset_ball (hrδ.trans hδ1)))) (fun x hx => by
      rw [z0, mem_ball_zero_iff, norm_real] at hx
      rw [S.realT (abs_lt.1 (hx.trans_le (hrδ.trans hδ1))), mul_zero]) (s := .left)
    (bv_restrict hVW (I := {y | Side.left.sign * (y - (0:ℝ)) ∈ Ioo 0 η}) hVp hb (fun v hv => ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩) fun v hv => by
      have h1 : -1 * (v - 0) ∈ Ioo 0 η := hv
      constructor <;> linarith [h1.1, h1.2])
  rw [add_zero] at b2
  have e1 : restrictField U (coordField (hCap 1) φ (fun u => (θ u).im) χ g) = pullAdd U φ (fun u => -χ * (θ u).im) (restrictField V g) := by
    have h4 := N14_1.coordField_restrict_ambient hVW (V := U) (f := φ) (a := fun u => (θ u).im) χ
      (S.hol.mono (hUs.trans hsub)) (S.inj.mono (hUs.trans hsub)) (fun z hz => by
        have h5 := S.maps (hUs hz)
        rw [hUp] at hz; rw [hVp]; exact ⟨hm hz.1, h5⟩) (hc1.mono (hUs.trans hsub)) g
    have h5 : restrictField U (coordField (hCap 1) φ (fun u => (θ u).im) χ g) = coordField U φ (fun u => (θ u).im) χ g :=
      N21_2.restrictField_pullAdd (U := hWin) hUW (by rw [hcap]; exact S.hol.mono hsub) (by rw [hcap]; exact S.inj.mono hsub)
        (by rw [hcap]; exact S.maps) (by rw [hcap]; exact continuousOn_const.mul (hc1.mono hsub)) g
    rw [h5, ← h4]; rfl
  rw [e1]; exact b2

/-- **Agreement of the fields on the left of `0`.** -/
theorem left_eq (S : Sym φ θ) (S' : Sym h θ') {g g' : HField} {χ χ' b b' ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hb : boundaryValue g {y | Side.left.sign * (y - (0:ℝ)) ∈ Ioo 0 ε} b) (hb' : boundaryValue g' {y | Side.left.sign * (y - (0:ℝ)) ∈ Ioo 0 ε'} b')
    (he : coordField (hCap 1) φ (fun u => (θ u).im) χ g = coordField (hCap 1) h (fun u => (θ' u).im) χ' g') : b = b' := by
  obtain ⟨δ, hδ, h1⟩ := S.bv_left (χ := χ) hε hb
  obtain ⟨δ', hδ', h2⟩ := S'.bv_left (χ := χ') hε' hb'
  have h3 := h1 (min δ δ') (lt_min hδ hδ') (min_le_left _ _)
  have h4 := h2 (min δ δ') (lt_min hδ hδ') (min_le_right _ _)
  rw [he] at h3
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  refine N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ⟨-(min δ δ' / 2), ?_⟩ h3 h4
  show -1 * (-(min δ δ' / 2) - 0) ∈ Ioo 0 (min δ δ')
  constructor <;> linarith

/-- The value on the inner bank seen from a corner. -/
theorem inner_bv {a : Arrival} (hj : a.jumpLaw) (s : Side) :
    ∃ ε > 0, boundaryValue (viewed flip a s) {y | Side.left.sign * (y - (0:ℝ)) ∈ Ioo 0 ε} (s.sign * arriveHeight a.k a.index s) := by
  obtain ⟨-, -, ε, hε, -, h1⟩ := hj.1
  refine ⟨ε, hε, bv_viewed s (fun x hx => ?_) (h1 s).2⟩
  have hx' : -1 * (x - 0) ∈ Ioo 0 ε := hx
  show s.sign * (a.port s - (a.port s + s.sign * x)) ∈ Ioo 0 ε
  rw [show s.sign * (a.port s - (a.port s + s.sign * x)) = -(s.sign * s.sign) * x by ring, sgn_sq]
  constructor <;> linarith [hx'.1, hx'.2]

theorem inner_int (k : ℝ) (n : ℤ) (s : Side) : s.sign * arriveHeight k n s = -lam k + (s.select (1 - n) n : ℤ) * period k := by
  cases s
  · simp [arriveHeight, Side.sign, Side.select]; ring
  · simp [arriveHeight, Side.sign, Side.select]

/-- **The integers agree.** -/
theorem integer_eq {E E' : SharedEnd} {a b : Arrival} (hk : flowing a.k) (hkk : b.k = a.k) (ha : a.jumpLaw) (hb : b.jumpLaw) (S : Sym φ θ) (S' : Sym h θ')
    (he : coordField (hCap 1) φ (fun u => (θ u).im) (chi a.k) (viewed flip a E.ori) =
      coordField (hCap 1) h (fun u => (θ' u).im) (chi b.k) (viewed flip b E'.ori)) : E.integer a = E'.integer b := by
  obtain ⟨ε, h1, h2⟩ := inner_bv ha E.ori
  obtain ⟨ε', h1', h2'⟩ := inner_bv hb E'.ori
  have h3 := left_eq S S' h1 h1' h2 h2' he
  rw [inner_int, inner_int, hkk] at h3
  have h4 := mul_right_cancel₀ (N59_2Fin.period_pos hk).ne' (add_left_cancel h3)
  exact_mod_cast h4

/-- The chosen corners lie at the same side of the window. -/
theorem chosen_eq (E : SharedEnd) (a : Arrival) : a.chosen = tw (if E.integer a ≤ 0 then .right else .left) E.ori := by
  unfold SharedEnd.integer Arrival.chosen tw
  cases E.ori <;> simp only [Side.select, Side.opp] <;> split_ifs <;> simp_all <;> omega

end IGBlueprint.Lib.N63_6Fin
