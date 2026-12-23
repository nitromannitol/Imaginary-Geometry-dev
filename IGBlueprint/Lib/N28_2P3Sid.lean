import IGBlueprint.Lib.N28_2P3SidLift

/-!
# Node 28.2, piece P3: the side of the force point at a first return

`side_goal`: the recent past of the ray lies on the side `E.opp` of the tip in the chart of a landing. In the exterior
chart this is the side of the larger angles for `E = left` and of the smaller angles for `E = right`. If the force point
were on the other side, one bank would be the whole circle, and by the order of the visits on a bank every point of the
circle would be visited between a time shortly before the return and the return: every angle would be an access of the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2P7 IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_1Fin (GoodPlane access_unique isClosed_pt_trace collision_of_trace)
open IGBlueprint.Lib.N29_6Fin (cis_w exists_last order_upper order_lower inv_mem_trace mem_trace trace_mono)

variable {e : PlaneRay} {τ : ℝ} {D : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {χ : ℂ → ℂ}

/-- A later point off the past is in the exterior of the past. -/
theorem side_later_ext (hg : e.generated) {t : ℝ} (ht : τ ≤ t) (hn : e.η t ∉ e.trace τ) : e.η t ∈ ext (e.trace τ) := by
  show pt (e.η t) ∈ e.domain τ
  by_contra h
  have hO : IsOpen (pt '' e.trace τ)ᶜ := (isClosed_pt_trace hg τ).isOpen_compl
  have hd : IsOpen (e.domain τ) := hO.connectedComponentIn
  have h1 : pt (e.η t) ∈ frontier (e.domain τ) := by
    rw [hd.frontier_eq]; exact ⟨N29_7Fin.later_closure hg ht, h⟩
  refine N23_1Fin.frontier_component_subset hO pole h1 ?_
  rintro ⟨z, hz, he⟩
  exact hn (OnePoint.coe_injective he ▸ hz)

/-- The cell of a landing is in the exterior of the past. -/
theorem side_cell_ext (hg : e.generated) (hL : Lands D (e.trace τ) u N E e.η τ χ) :
    cellOf D (e.trace τ) u ⊆ ext (e.trace τ) := by
  obtain ⟨t, ht, htτ⟩ := (hL.enters.and_eventually self_mem_nhdsWithin).exists
  have hp := side_later_ext hg (le_of_lt htτ) (cell_off ht)
  have h1 : IsPreconnected (pt '' cellOf D (e.trace τ) u) :=
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  intro z hz
  have h2 : pt '' cellOf D (e.trace τ) u ⊆ (pt '' e.trace τ)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    exact cell_off hw (OnePoint.coe_injective he ▸ hv)
  have h3 := h1.subset_connectedComponentIn (mem_image_of_mem pt ht) h2 (mem_image_of_mem pt hz)
  have h4 : connectedComponentIn (pt '' e.trace τ)ᶜ pole = connectedComponentIn (pt '' e.trace τ)ᶜ (pt (e.η t)) :=
    connectedComponentIn_eq hp
  show pt z ∈ connectedComponentIn (pt '' e.trace τ)ᶜ pole
  rw [h4]; exact h3

/-- **The recent past in the exterior chart**: its angles are above the tip for `E = left` and below it for `E = right`. -/
theorem side_recent_angle (h : GoodPlane e) (hN : N.valid) (hL : Lands D (e.trace τ) u N E e.η τ χ) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[<] τ, ∃ ϑ : ℝ, E.opp.sign * (ϑ + e.U τ) ∈ Ioo 0 ε ∧ e.inv τ (cpt ϑ) = pt (e.η t) := by
  have hg := h.gen
  have hK : Hull (e.trace τ) := hull_trace (hg τ) le_rfl
  have hinv : mapOf (e.trace τ) = e.inv τ := mapOf_trace (hg τ) le_rfl
  have hηc := (N24_5.continuous_η_of_generated hg)
  obtain ⟨r, hr, hS⟩ := lands_seat hN hL hηc.continuousAt
  have hS := hS r hr le_rfl
  obtain ⟨ε₁, hε₁, hεr, θ, t0, tc, tm, tv⟩ := side_bank_angle hK hS.pos hS.cont hL.holo
    (fun z hz hi => side_cell_ext hg hL (hS.cell z hz hi)) hS.wall (a₀ := -e.U τ) fun ζ hζ he => by
      rw [hS.zero, hinv] at he
      rw [access_unique h τ hζ he, cis_w]
  rw [hinv] at tv
  have hz : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨by linarith, hε₁⟩
  intro ε hε
  obtain ⟨x, hx0, hx⟩ := hL.back
  have hθ : Tendsto (fun t => θ (x t)) (𝓝[<] τ) (𝓝 (-e.U τ)) := by
    have h1 := ((tc 0 hz).continuousAt (isOpen_Ioo.mem_nhds hz)).tendsto.comp hx0
    rwa [t0] at h1
  filter_upwards [hx, hx0.eventually (isOpen_Ioo.mem_nhds hz), hθ.eventually (ball_mem_nhds _ hε)] with t ht hxt hd
  obtain ⟨hs, hv⟩ := ht
  have hs : 0 < E.opp.sign * x t := hs
  refine ⟨θ (x t), ?_, by rw [tv _ hxt, hv]⟩
  have hx1 : x t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hs; exact lt_irrefl _ hs
  have hne : θ (x t) ≠ -e.U τ := fun he => by
    have h1 := tv _ hxt
    rw [he, ← t0, tv 0 hz] at h1
    have h2 := hS.inj (Seat.real_mem (by simpa using hr.le)) (Seat.real_mem (abs_le.2
      ⟨by linarith [hxt.1], by linarith [hxt.2]⟩)) (OnePoint.coe_injective h1)
    exact hx1 (Complex.ofReal_injective h2).symm
  rw [Real.dist_eq, abs_lt] at hd
  cases E with
  | left =>
    simp only [Side.opp, Side.sign, one_mul] at hs ⊢
    have h1 := tm hz hxt hs.le
    rw [t0] at h1
    exact ⟨by linarith [lt_of_le_of_ne h1 (Ne.symm hne)], by linarith [hd.2]⟩
  | right =>
    simp only [Side.opp, Side.sign] at hs ⊢
    have h1 := tm hxt hz (by linarith)
    rw [t0] at h1
    exact ⟨by linarith [lt_of_le_of_ne h1 hne], by linarith [hd.1]⟩

/-- Only the access of the tip can be visited at times arbitrarily close to `τ`. -/
theorem side_not_recent (h : GoodPlane e) {φ : ℝ} (hφ : cis φ ≠ cis (-e.U τ)) {z : ℂ} (hz : e.inv τ (cpt φ) = pt z)
    (hv : ∀ᶠ t in 𝓝[<] τ, ∃ s ∈ Icc t τ, e.η s = z) : False := by
  have hηc := (N24_5.continuous_η_of_generated h.gen)
  have he : e.η τ = z := by
    by_contra hne
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hηc.continuousAt.eventually_ne hne)
    have h1 : ∀ᶠ t in 𝓝[<] τ, t ∈ ball τ δ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)
    obtain ⟨t, ⟨s, hs, hsz⟩, ht⟩ := (hv.and h1).exists
    refine hb s ?_ hsz
    rw [Real.ball_eq_Ioo] at ht ⊢
    exact ⟨ht.1.trans_le hs.1, by linarith [hs.2]⟩
  rw [← he] at hz
  exact hφ ((access_unique h τ (N28_1Fin.cis_mem_circle φ) hz).trans (cis_w e τ))

/-- **The force point is on the side of the wall.** -/
theorem side_goal : SideGoal := by
  rintro e τ D u N E χ h ⟨q, hq, hret, -⟩ - hN hL
  have hπ := Real.pi_pos
  have hc := collision_of_trace h hq hret
  have hcis : ∀ s : ℝ, cis (s + 2 * π) = cis s := fun s => by
    have := N28_1Fin.cis_add_turn s 1
    simpa using this
  have hopp : cis (-e.U τ + π) ≠ cis (-e.U τ) := fun he => by
    have h1 : cis (-e.U τ + π) = -cis (-e.U τ) := by
      unfold cis
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have h2 : cis (-e.U τ) ≠ 0 := Complex.exp_ne_zero _
    rw [h1] at he
    exact h2 (self_eq_neg.1 he.symm)
  obtain ⟨z, hzt, hz⟩ := inv_mem_trace h.gen τ (-e.U τ + π)
  have hrec := side_recent_angle h hN hL π hπ
  have hlast : ∀ t < τ, ∃ c ≤ τ, t ≤ c ∧ e.η c = e.η t ∧ ∀ s, c < s → s ≤ τ → e.η s ≠ e.η c := fun t ht => by
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_last h.gen (mem_trace e ht.le) (h.ne t)
    refine ⟨c, hc1, ?_, hc2, fun s h1 h2 => by rw [hc2]; exact hc3 s h1 h2⟩
    by_contra hct
    exact hc3 t (not_le.1 hct) ht.le rfl
  cases E with
  | left =>
    refine hc.resolve_right fun hX => ?_
    refine side_not_recent h hopp hz ?_
    filter_upwards [hrec, self_mem_nhdsWithin] with t ⟨ϑ, hϑ, he⟩ ht
    simp only [Side.opp, Side.sign, one_mul] at hϑ
    obtain ⟨c, h1, h2, h3, h4⟩ := hlast t ht
    rw [← h3] at he
    have hw : ∀ v : ℝ, v ∈ Ioo 0 (2 * π) → v ∈ Ioo (2 * π - e.X τ) (2 * π) := fun v hv => by
      rw [hX, fullTurn, sub_self]; exact hv
    obtain ⟨s, hs, hsz⟩ := order_upper h h1 (θ := ϑ) (θ' := -e.U τ + π) (by linarith [hϑ.2])
      (hw _ ⟨hϑ.1, by linarith [hϑ.2]⟩) (hw _ ⟨by linarith, by linarith⟩) he h4 hz hzt
    exact ⟨s, ⟨h2.trans hs.1, hs.2⟩, hsz⟩
  | right =>
    refine hc.resolve_left fun hX => ?_
    refine side_not_recent h hopp hz ?_
    filter_upwards [hrec, self_mem_nhdsWithin] with t ⟨ϑ, hϑ, he⟩ ht
    simp only [Side.opp, Side.sign] at hϑ
    obtain ⟨c, h1, h2, h3, h4⟩ := hlast t ht
    rw [← h3] at he
    have he' : e.inv τ (cpt (ϑ + 2 * π)) = pt (e.η c) := by
      show e.inv τ (pt (cis (ϑ + 2 * π))) = _
      rw [hcis]; exact he
    have hw : ∀ v : ℝ, v ∈ Ioo 0 (2 * π) → v ∈ Ioo 0 (2 * π - e.X τ) := fun v hv => by
      rw [hX, sub_zero]; exact hv
    obtain ⟨s, hs, hsz⟩ := order_lower h h1 (θ := ϑ + 2 * π) (θ' := -e.U τ + π) (by linarith [hϑ.2])
      (hw _ ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩) (hw _ ⟨by linarith, by linarith⟩) he' h4 hz hzt
    exact ⟨s, ⟨h2.trans hs.1, hs.2⟩, hsz⟩

end IGBlueprint.Lib.N28_2P3
