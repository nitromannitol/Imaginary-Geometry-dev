import IGBlueprint.Lib.N4_6BankNhd

/-! A countable family of physical half-ball windows is sufficient to choose
a common neighborhood of any cleared open-bank contact. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex

namespace IGBlueprint.Lib.N4_6RationalWindow

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_6BankNhd
open QuantumZipper (Hbar)

/-- The physical open half-ball used as an observable window. -/
def rationalWindow (j : ℚ × ℚ) : Set ℂ := ball ((j.1 : ℝ) : ℂ) (j.2 : ℝ) ∩ H

/-- Its spherical neighborhood includes the real diameter. -/
def rationalNeighborhood (j : ℚ × ℚ) : Set Sph := pt '' ball ((j.1 : ℝ) : ℂ) (j.2 : ℝ)

theorem rationalNeighborhood_open (j : ℚ × ℚ) : IsOpen (rationalNeighborhood j) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- A sufficiently small rational half-ball is contained in the physical cap
and in any prescribed open spherical neighborhood of a genuine bank point.
Its entire real diameter lies in the genuine open bank. -/
theorem exists_rational_window {C : Cap} (hC : C.valid) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {O : Set Sph} (hO : IsOpen O) (hxO : realPt x ∈ O) :
    ∃ j : ℚ × ℚ, 0 < j.2 ∧ realPt x ∈ rationalNeighborhood j ∧ rationalNeighborhood j ⊆ O ∧
      points C.inside ∩ pt ⁻¹' rationalNeighborhood j = rationalWindow j ∧
      (∀ y : ℝ, realPt y ∈ rationalNeighborhood j → y ∈ Ioo C.l C.r) ∧
      (∀ z ∈ ball ((j.1 : ℝ) : ℂ) (j.2 : ℝ) ∩ Hbar, pt z ∈ closure (onSphere C.inside)) := by
  obtain ⟨ε,hε,hinside,hclosed⟩ := nhd_inside hC (Ioo_subset_Icc_self hx) (base_not_mem_edge hC hx)
  have hpre : IsOpen (pt ⁻¹' O) := hO.preimage OnePoint.continuous_coe
  obtain ⟨δ,hδ,hδO⟩ := Metric.isOpen_iff.1 hpre (x : ℂ) hxO
  let d := min ε (min δ (min (x-C.l) (C.r-x)))
  have hd : 0 < d := lt_min hε (lt_min hδ (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)))
  have hdε : d ≤ ε := min_le_left _ _
  have hdδ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hdl : d ≤ x-C.l := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdr : d ≤ C.r-x := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c,hc₁,hc₂⟩ := exists_rat_btwn (show x-d/8 < x+d/8 by linarith)
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show d/4 < d/2 by linarith)
  have hr : 0 < r := by exact_mod_cast (show (0 : ℝ) < (r : ℝ) by linarith)
  have hc : dist ((c : ℝ) : ℂ) (x : ℂ) < d/8 := by
    rw [Complex.dist_eq,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith,by linarith⟩
  have hxc : (x : ℂ) ∈ ball ((c : ℝ) : ℂ) (r : ℝ) := by rw [mem_ball,dist_comm]; linarith
  have hsub : ball ((c : ℝ) : ℂ) (r : ℝ) ⊆ ball (x : ℂ) d := by
    intro z hz
    change dist z (x : ℂ) < d
    exact (dist_triangle z ((c : ℝ) : ℂ) (x : ℂ)).trans_lt (by linarith [mem_ball.1 hz])
  refine ⟨(c,r),hr,⟨(x : ℂ),hxc,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hδO (ball_subset_ball hdδ (hsub hw))
  · ext z
    constructor
    · rintro ⟨hz,⟨w,hw,he⟩⟩
      exact ⟨OnePoint.coe_injective he ▸ hw,inside_le_hWin hC hz⟩
    · rintro ⟨hz,hzH⟩
      obtain ⟨w,hw,he⟩ := hinside z (ball_subset_ball hdε (hsub hz)) hzH
      exact ⟨OnePoint.coe_injective he ▸ hw,⟨z,hz,rfl⟩⟩
  · rintro y ⟨w,hw,he⟩
    have hw' : w = (y : ℂ) := OnePoint.coe_injective he
    rw [hw'] at hw
    have hdist := hsub hw
    rw [mem_ball,Complex.dist_eq,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt] at hdist
    exact ⟨by linarith [hdist.1],by linarith [hdist.2]⟩
  · intro z hz
    exact hclosed z (ball_subset_ball hdε (hsub hz.1)) hz.2

end IGBlueprint.Lib.N4_6RationalWindow
