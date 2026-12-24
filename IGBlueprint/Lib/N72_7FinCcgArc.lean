import IGBlueprint.Lib.N72_7FinCcgFlo
import IGBlueprint.Lib.N72_7FinCcpDefs
import IGBlueprint.Lib.N72_6FinCelHgt
import IGBlueprint.Lib.N61_3FinMk

/-!
# Node 72.7, `CcpPic`: the arc below the last mark, and the small half discs

`arc_height`: just below an angle of `(0, 2π)` the circle has no mark, and one height. `way_of`: if the rest of the path does not touch a point `z` of the wall, then for small `ρ`
the point `0` is joined to `z` outside of the half disc about the last mark. `arcAt_ev`, `kept_ev`: the clauses `ArcAt`, `Kept` for small `ρ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good i1 all_offset)
open IGBlueprint.Lib.N49_3Fin (Free)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (mE)
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {x : DiskPair} {W : Angle}

/-- **One height just below an angle.** -/
theorem arc_height (hg : p.good) {c : ℝ} (hc : c ∈ Ioo 0 (2 * π)) :
    ∃ ε > 0, ∃ h : ℝ, ε ≤ c ∧ ∀ θ ∈ Ioo (c - ε) c, ¬p.realMark (-θ⁻¹) ∧ p.coverHeight (-θ⁻¹) = h := by
  have hfin := (N72_6Fin.Cel.circle_fin p).subset (diff_subset (t := {c}))
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl c (fun h => h.2 rfl)
  set ε := min δ c with hε
  have hε0 : 0 < ε := lt_min hδ hc.1
  have hεc : ε ≤ c := min_le_right _ _
  have hI : ∀ θ ∈ Ioo (c - ε) c, θ ∈ Ioo (0 : ℝ) fullTurn ∧ ¬N72_2Fin.circleMark p θ := fun θ hθ => by
    refine ⟨⟨by linarith [hθ.1], by unfold fullTurn; linarith [hθ.2, hc.2]⟩, fun hm => ?_⟩
    refine h1 (show θ ∈ Metric.ball c δ from ?_) ⟨hm, hθ.2.ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, min_le_left δ c]
  have hd : ∀ θ ∈ Ioo (c - ε) c, HasDerivAt p.clockwiseSum 0 θ := fun θ hθ =>
    (hasDerivAt_const θ (p.clockwiseSum θ)).congr_of_eventuallyEq (N72_6Fin.Cel.sum_loc hg (hI θ hθ).1 (hI θ hθ).2)
  have hm : c - ε / 2 ∈ Ioo (c - ε) c := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε0, -lam (dual p.K) - p.clockwiseSum (c - ε / 2) * lam p.K - (0 : ℤ) * p.r - chi (dual p.K) * (π / 2 - 2 * π), hεc, fun θ hθ => ?_⟩
  have h0 : 0 < θ := (hI θ hθ).1.1
  have e1 : -θ⁻¹ = -1 / θ := by ring
  have e2 : θ = θ + fullTurn * (0 : ℤ) := by push_cast; ring
  refine ⟨fun h => (hI θ hθ).2 ((N72_5Fin.mark_cover hg e1 (hI θ hθ).1 e2 h0.ne').1 h), ?_⟩
  rw [N72_5Fin.cover_val e1 (hI θ hθ).1 e2 h0.ne', isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt) (fun a ha => (hd a ha).deriv) hθ hm,
    Complex.arg_ofReal_of_neg (neg_lt_zero.2 (inv_pos.2 h0))]

/-! ### The way to the wall -/

/-- The half disc about `cis y` is small. -/
theorem nbh_small (y : ℝ) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, nbh y ρ ⊆ Metric.ball (cis y) r := by
  have hc : Continuous fun w : ℂ => Complex.exp (Complex.I * ((y : ℂ) + w)) := by fun_prop
  obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hc 0 r hr
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h2 : ‖mE z‖ ≤ 1 := (N72_5Fin.mE_mem hz).2
  have h3 := h1 (ρ * mE z) (by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact (mul_le_of_le_one_right hρ.1.le h2).trans_lt hρ.2)
  have e : cis y = Complex.exp (Complex.I * ((y : ℂ) + 0)) := by rw [add_zero, N23_1Fin.cis_eq_exp]
  rw [Metric.mem_ball, e]; exact h3

/-- **The way.** -/
theorem way_of (hA : AllGen W) {σ : ℝ≥0} {y z : ℝ} (hz : Free W σ z) (hyz : cis z ≠ cis y) :
    ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, cis z ∈ closure (connectedComponentIn (radialDomain W σ \ nbh y ρ) 0) := by
  have hK : IsCompact (radialTip W '' Icc 0 σ) := isCompact_Icc.image hA.tip0
  have hzK : cis z ∈ (radialTip W '' Icc 0 σ)ᶜ := by rintro ⟨v, hv, he⟩; exact hz.1 v hv.2 he
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hzK
  have hU : radialDomain W σ = connectedComponentIn (D \ radialTip W '' Icc 0 σ) 0 := (hA.gen0 σ).2.2.2.2.2
  have hDo : IsOpen D := Metric.isOpen_ball
  have hO : IsOpen (radialDomain W σ) := by rw [hU]; exact (hDo.sdiff hK.isClosed).connectedComponentIn
  have hd0 : 0 < dist (cis z) (cis y) := dist_pos.2 hyz
  set r' := min r (dist (cis z) (cis y) / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (half_pos hd0)
  have hbr : Metric.ball (cis z) r' ⊆ Metric.ball (cis z) r := Metric.ball_subset_ball (min_le_left _ _)
  have hNc : IsPreconnected (Metric.ball (cis z) r' ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨u, hub, hu⟩ := mem_closure_iff.1 hz.2 _ Metric.isOpen_ball (Metric.mem_ball_self hr'0)
  have hu' := hu
  rw [hU] at hu'
  have huD : u ∈ D := (connectedComponentIn_subset _ _ hu').1
  have hsub : Metric.ball (cis z) r' ∩ D ⊆ radialDomain W σ := by
    rw [hU, connectedComponentIn_eq hu']
    exact hNc.subset_connectedComponentIn ⟨hub, huD⟩ fun w hw => ⟨hw.2, fun h1 => hball (hbr hw.1) h1⟩
  have h0 : (0 : ℂ) ∈ radialDomain W σ := by
    rw [hU]; exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨u, hu'⟩)
  have hC : IsConnected (radialDomain W σ) := ⟨⟨0, h0⟩, by rw [hU]; exact isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := (hO.isConnected_iff_isPathConnected.1 hC).joinedIn 0 h0 u hu
  have hγK : IsCompact (range γ) := isCompact_range γ.continuous
  have hyγ : cis y ∉ range γ := by
    rintro ⟨s, hs⟩
    have h1 := hγ s
    rw [hs, hU] at h1
    have h2 : cis y ∈ D := (connectedComponentIn_subset _ _ h1).1
    have h3 : ‖cis y‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I y
    have h4 : ‖cis y‖ < 1 := mem_ball_zero_iff.1 h2
    rw [h3] at h4; exact lt_irrefl _ h4
  obtain ⟨s, hs, hsγ⟩ := Metric.isOpen_iff.1 hγK.isClosed.isOpen_compl _ hyγ
  obtain ⟨δ, hδ, h1⟩ := nbh_small y (lt_min hs (half_pos hd0))
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  have h2 := h1 ρ hρ
  have hγ' : range γ ⊆ radialDomain W σ \ nbh y ρ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨hγ a, fun h3 => hsγ (Metric.ball_subset_ball (min_le_left _ _) (h2 h3)) ⟨a, rfl⟩⟩
  have hB' : Metric.ball (cis z) r' ∩ D ⊆ radialDomain W σ \ nbh y ρ := fun w hw => ⟨hsub hw, fun h3 => by
    have h4 : dist w (cis y) < dist (cis z) (cis y) / 2 := (h2 h3).trans_le (min_le_right _ _)
    have h5 : dist w (cis z) < dist (cis z) (cis y) / 2 := (Metric.mem_ball.1 hw.1).trans_le (min_le_right _ _)
    have h6 := dist_triangle (cis z) w (cis y)
    rw [dist_comm (cis z) w] at h6
    linarith⟩
  have hS : IsPreconnected (range γ ∪ Metric.ball (cis z) r' ∩ D) :=
    (isPreconnected_range γ.continuous).union u ⟨1, γ.target⟩ ⟨hub, huD⟩ hNc
  have h3 : Metric.ball (cis z) r' ∩ D ⊆ connectedComponentIn (radialDomain W σ \ nbh y ρ) 0 :=
    subset_union_right.trans (hS.subset_connectedComponentIn (Or.inl ⟨0, γ.source⟩) (union_subset hγ' hB'))
  exact closure_mono h3 (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hr'0, RadSew.mem_closure_D_cis z⟩)

/-- Different angles of one turn. -/
theorem cis_ne {y z : ℝ} (h1 : y < z) (h2 : z < y + 2 * π) : cis z ≠ cis y := fun e => by
  rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n, hn⟩ := e
  have hn' : z = y + n * (2 * π) := by
    have : (z : ℂ) = ((y + n * (2 * π) : ℝ) : ℂ) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [hn]; push_cast; ring
    exact_mod_cast this
  have hpi := Real.pi_pos
  have b1 : (n : ℝ) < 1 := by by_contra! hc; nlinarith
  have b2 : (0 : ℝ) < n := by by_contra! hc; nlinarith
  have b1' : n < 1 := by exact_mod_cast b1
  have b2' : 0 < n := by exact_mod_cast b2
  omega

/-- **The clause `Kept`.** -/
theorem kept_ev (hg : Good p x.1) {v : ℝ≥0} (h : Tim p x.1 v) : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, Kept p x v ρ := by
  have hAs := N28_1Fin.allGen_shift hg.sound.gen v
  have hpi := Real.pi_pos
  obtain ⟨η, hη⟩ := h.wall
  obtain ⟨-, h1, h2, h3⟩ := hη (x.1.W (T p x.1) + π / 2) ⟨by linarith, by linarith⟩
  set z := η (x.1.W (T p x.1) + π / 2) with hz
  obtain ⟨δ, hδ, h4⟩ := way_of hAs (y := x.1.V (lst p) v) h3 (cis_ne h1 (by linarith [h.low]))
  refine ⟨min δ (z - x.1.V (lst p) v), lt_min hδ (sub_pos.2 h1), fun ρ hρ => ⟨h.top, z, ⟨?_, h2⟩, h4 ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, ?_⟩⟩
  · show x.1.V (lst p) v + ρ < z
    linarith [hρ.2.trans_le (min_le_right δ (z - x.1.V (lst p) v))]
  · rintro ⟨u, hu, e⟩
    exact h3.1 u hu.2 e

/-- **The clause `ArcAt`.** -/
theorem arcAt_ev (hg : Good p x.1) {v : ℝ≥0} (h : Tim p x.1 v) : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, ArcAt p x v ρ := by
  have hle : ∀ i : (markedWord p).Idx, x.1.V i v ≤ x.1.V (lst p) v := fun i =>
    ((N61_2Fin.ends (by unfold markedWord; simp) all_offset hg.mono hg.run).2 v i).2
  have hmk : ∃ δ > 0, ∀ i : (markedWord p).Idx, x.1.V i v = x.1.V (lst p) v ∨ δ ≤ x.1.V (lst p) v - x.1.V i v := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : (markedWord p).Idx, x.1.V i v = x.1.V (lst p) v ∨ δ ≤ x.1.V (lst p) v - x.1.V i v :=
      eventually_all.2 fun i => by
        rcases (hle i).lt_or_eq with h2 | h2
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h2)] with δ hδ using Or.inr hδ.2.le
        · exact Eventually.of_forall fun δ => Or.inl h2
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨δ, hδ, h1⟩ := hmk
  have a1 := h.low
  have a2 := h.top v ⟨le_rfl, h.lt⟩
  refine ⟨min (min δ 1) (min (x.1.V (lst p) v - x.1.W v) (x.1.W v + 2 * π - x.1.V (lst p) v)),
    lt_min (lt_min hδ one_pos) (lt_min (sub_pos.2 a1) (sub_pos.2 a2)), fun ρ hρ => ?_⟩
  obtain ⟨b1, b2⟩ := lt_min_iff.1 hρ.2
  obtain ⟨b3, b4⟩ := lt_min_iff.1 b1
  obtain ⟨b5, b6⟩ := lt_min_iff.1 b2
  refine ⟨hρ.1, b4, ?_, ?_, fun i => (h1 i).imp id fun h2 => ?_⟩
  · show x.1.W v < x.1.V (lst p) v - ρ; linarith
  · show x.1.V (lst p) v + ρ < x.1.W v + 2 * π; linarith
  · show x.1.V i v < x.1.V (lst p) v - ρ; linarith

end IGBlueprint.Lib.N72_7Fin.Ccg
