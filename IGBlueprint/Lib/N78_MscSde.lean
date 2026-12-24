import IGBlueprint.Lib.N78_MscDat
import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N62_6FinQKPkt

/-! Node 78.1, the Markov step, `SideChartStep`: the statement for one pair of ordered lifts.
`pocket_lens`: a pocket on the right side gives the side lens. `lens_pocket`: a side lens gives a pocket on the right side.
`onRight_iff`: `onRight` is the side of the pocket. `side_chart`: the two clauses of `SideChartStep`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.E3.Msc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.SeedM hiding Core proper_deck
open IGBlueprint.Lib.N77_2Fin (Core proper_deck)

variable {a b : Passage} {l : Lens} {X : Curve} {χ : ℝ → ℝ} {𝔭 : Pocket} {s z : ℂ}

def sd (near : Bool) : Side := if near then .right else .left

theorem gap_near (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hL : LiftOK l) (T : Tra l b X χ)
    (hp : 𝔭.ofChord X) (hs : 𝔭.side = .right) : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ Gap a.pos b.pos := fun ζ hζ =>
  ⟨(N77_1Fin.Lin.dom_sub hl (hL.maps (dom_half hp hζ))).1, near_down h hl hL T hp hs ζ hζ⟩

theorem gap_far (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hL : LiftOK l) (T : Tra l b X χ)
    (hp : 𝔭.ofChord X) (hs : 𝔭.side = .left) : ∀ ζ ∈ points 𝔭.dom, l.liftMap ζ ∈ Gap b.pos (a.translate 1).pos := fun ζ hζ =>
  ⟨far_up h hl hL T hp hs ζ hζ, (N77_1Fin.Lin.dom_sub hl (hL.maps (dom_half hp hζ))).2⟩

theorem swap_core (h : Core a.pos b.pos) : Core b.pos (a.translate 1).pos :=
  ⟨h.lg, proper_deck h.lf 1, h.hi, N77_2Fin.below_trans h.lf h.lg h.lo 1, h.n2,
    fun s t hst h' => h.n1 s t hst ((N77_2Fin.sub_trans 1).1 h')⟩

/-- A pocket on the side `near` gives the side lens, with the composed chart. -/
theorem pocket_lens (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hL : LiftOK l) (T : Tra l b X χ)
    {near : Bool} (hp : 𝔭.ofChord X) (hs : 𝔭.side = sd near) {u₀ : ℂ} (hu : u₀ ∈ H) (h1 : u₀.im = 1) :
    ∃ M : Lens, M.incident (sidePair a b near).1 (sidePair a b near).2 ∧
      l.liftMap (localCoord 𝔭.chart u₀) ∈ points M.dom ∧ EqOn M.chart (cmp l 𝔭) (closure half) ∧
      M.liftMap u₀ = l.liftMap (localCoord 𝔭.chart u₀) := by
  cases near
  · have hs : 𝔭.side = .left := hs
    exact exists_side (f := b.pos) (g := (a.translate 1).pos) (swap_core h) hl.1 hL T hp (Or.inl rfl)
      (fun x hx => ray_opp T hp (by rw [hs]; exact hx))
      (fun x hx => ray_base (f := a.translate 1) (proper_deck h.lf 1) hp (by rw [hs]; exact hl.2.2.2.2.2) (by rw [hs]; exact hx))
      (gap_far h hl hL T hp hs) hu h1
  · have hs : 𝔭.side = .right := hs
    exact exists_side (f := a.pos) (g := b.pos) h hl.1 hL T hp (Or.inr rfl)
      (fun x hx => ray_base h.lf hp (by rw [hs]; exact hl.2.2.2.2.1) (by rw [hs]; exact hx))
      (fun x hx => ray_opp T hp (by rw [hs]; exact hx))
      (gap_near h hl hL T hp hs) hu h1

theorem pair_core (h : Core a.pos b.pos) (near : Bool) : Core (sidePair a b near).1.pos (sidePair a b near).2.pos := by
  cases near
  · exact swap_core h
  · exact h

/-- A point off the chord has a pocket in which it has height 1. -/
theorem exists_at (hX : N5_3Fin.Good X) (hz : z ∈ H) (hn : pt z ∉ X.trace) : ∃ 𝔭, pocketAt X z 𝔭 := by
  obtain ⟨p, hp, w, hw, e⟩ := N5_3Fin.exists_pocket_at hX ⟨N4_5.pt_mem_half hz, hn⟩
  have e' : w = z := OnePoint.coe_injective e
  rw [e', ← (N4_5J.pocket_facts hp).2.2.2.1] at hw
  obtain ⟨v, hv, hvz⟩ := hw
  have hv' : 0 < v.im := hv
  obtain ⟨q, hq, -, -, hc⟩ := N62_6Fin.Qk.exists_sca hp hv'
  have him : (((v.im⁻¹ : ℝ) : ℂ) * v).im = 1 := by
    rw [Complex.im_ofReal_mul]; exact inv_mul_cancel₀ hv'.ne'
  have hu : ((v.im⁻¹ : ℝ) : ℂ) * v ∈ H := by
    have h0 : (0 : ℝ) < (((v.im⁻¹ : ℝ) : ℂ) * v).im := by rw [him]; exact one_pos
    exact h0
  refine ⟨q, hq, _, hu, him, ?_⟩
  show value (q.chart (pt _)) = z
  rw [hc _ (subset_closure (N4_5.pt_mem_half hu)), PocketExist.dilation_pt, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hv'.ne', Complex.ofReal_one, one_mul]
  exact hvz

theorem at_dom (hp : pocketAt X z 𝔭) : z ∈ points 𝔭.dom := by
  obtain ⟨hp, u, hu, -, rfl⟩ := hp
  exact coord_dom hp hu

/-- `onRight` is the side of the pocket. -/
theorem onRight_iff (hp : pocketAt X z 𝔭) : onRight X z ↔ 𝔭.side = .right := by
  have hz := at_dom hp
  have hc : connectedComponentIn (H \ X.finiteTrace) z = points 𝔭.dom := by
    obtain ⟨w, -, hw⟩ := hp.1.2.2.2.1
    rw [hw] at hz ⊢
    exact (connectedComponentIn_eq hz).symm
  unfold onRight
  rw [hc]
  constructor
  · rintro ⟨y, hy, hyX, hyc⟩
    by_contra hs
    have hs' : 𝔭.side = .left := by cases h : 𝔭.side <;> simp_all
    refine N9_8.not_mem_closure hp.1 hs' hy hyX ?_
    exact mem_closure_image OnePoint.continuous_coe.continuousAt hyc
  · intro hs
    obtain ⟨y, hy, -, hyX, hyc⟩ := base_pt hp.1 (sign_mem 𝔭.side)
    rw [hs] at hy
    exact ⟨y, mem_ray.1.1 hy, hyX, closure_dom hyc⟩

/-- A side lens at `s` gives a pocket on that side. -/
theorem lens_pocket (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hL : LiftOK l) (T : Tra l b X χ)
    (hz : z ∈ H) (hzs : l.liftMap z = s) {near : Bool} {M : Lens} (hM : sideLensProp (sidePair a b near).1 (sidePair a b near).2 s M) :
    (∃ 𝔭, pocketAt X z 𝔭) ∧ ∀ 𝔭, pocketAt X z 𝔭 → 𝔭.side = sd near := by
  have hsub : s ∈ Gap (sidePair a b near).1.pos (sidePair a b near).2.pos := by
    obtain ⟨w, -, hw⟩ := hM.1.2.1
    have := hM.2.2
    rw [hw] at this
    exact connectedComponentIn_subset _ _ this
  have hsb : (near = true → s ∈ downSet b.pos) ∧ (near = false → s ∈ upSet b.pos) :=
    ⟨fun e => by rw [e] at hsub; exact hsub.2, fun e => by rw [e] at hsub; exact hsub.1⟩
  obtain ⟨-, -, o3, -⟩ := h.lg.sides
  refine ⟨exists_at (T.good h.lg) hz fun hX => ?_, fun 𝔭 hp => ?_⟩
  · have h2 := T.arc hX
    rw [chart_packed hL (half_slit hz), arcSet_packed, hzs] at h2
    cases near
    · exact notMem_of_up (hsb.2 rfl) h2
    · exact notMem_of_down (hsb.1 rfl) h2
  · have hzd := at_dom hp
    cases hs : 𝔭.side <;> cases near <;> try rfl
    · exact (disjoint_left.1 o3 (hzs ▸ far_up h hl hL T hp.1 hs z hzd) (hsb.1 rfl)).elim
    · exact (disjoint_left.1 o3 (hsb.2 rfl) (hzs ▸ near_down h hl hL T hp.1 hs z hzd)).elim

/-- The chart of a pocket takes the value `pole` at most at `pole`. -/
theorem chart_ne_pole (hX : X.Simple) (hX1 : X.run 1 = pole) (hp : 𝔭.ofChord X) {u : ℂ} (hu : u ∈ closure H) :
    𝔭.chart (pt u) ≠ pole := by
  intro he
  have hmem : pt u ∈ closure half := N4_5.pt_mem_closure_half (mem_clH.1 hu)
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hone : ∀ t ∈ unitInterval, X.run t = pole → t = 1 := fun t ht e => hX ht m1 (e.trans hX1.symm)
  by_cases h0 : u = 0
  · rw [h0, hp.2.2.2.2.1.1.2.1] at he
    have := hone _ ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ he
    linarith [hp.2.1, hp.2.2.1]
  rcases real_cases ⟨hu, h0⟩ with h1 | ⟨x, rfl, hx⟩
  · have := (N7_3Pocket.dom_in hp (N9_8.image_half hp ▸ mem_image_of_mem _ (N4_5.pt_mem_half h1))).1
    rw [he] at this
    obtain ⟨w, -, hw⟩ := this
    exact OnePoint.coe_ne_infty _ hw
  · by_cases hxs : x ∈ 𝔭.side.ray
    · obtain ⟨y, -, e, -⟩ := base_pt hp hxs
      exact OnePoint.coe_ne_infty _ (e.symm.trans he)
    · have hxo : x ∈ 𝔭.side.opp.ray := by
        have hx0 : x ≠ 0 := by rcases hx with h | h <;> [exact h.ne'; exact h.ne]
        show 0 < 𝔭.side.opp.sign * x
        have h3 : ¬ 0 < 𝔭.side.sign * x := hxs
        have h4 : 𝔭.side.sign * x ≠ 0 := mul_ne_zero (fun h => by have := sign_sq 𝔭.side; simp [h] at this) hx0
        rw [N6_6.opp_sign]
        have := lt_of_le_of_ne (not_lt.1 h3) h4
        linarith
      have h1 : 𝔭.chart (realPt x) ∈ (𝔭.arc X).openTrace := by
        rw [← hp.2.2.2.2.2.2.2.1]; exact ⟨realPt x, ⟨x, hxo, rfl⟩, rfl⟩
      change _ ∈ (X.part 𝔭.first 𝔭.last).openTrace at h1
      rw [N4_5B.openTrace_part hX hp.1 hp.2.1 hp.2.2.1] at h1
      obtain ⟨t, ht, e⟩ := h1
      have hd := sub_pos.2 hp.2.1
      have h5 := mul_pos hd ht.1
      have h6 := mul_lt_mul_of_pos_left ht.2 hd
      have := hone _ ⟨by linarith [hp.1], by linarith [hp.2.2.1]⟩ (e.trans he)
      linarith [hp.2.2.1]

/-- **The two clauses of `SideChartStep`** for one pair of ordered lifts, one lens and one seed. -/
theorem side_chart (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (T : Tra l b X χ) (hz : z ∈ H)
    (hzs : l.liftMap z = s) (near : Bool) :
    ((∃ M, sideLensProp (sidePair a b near).1 (sidePair a b near).2 s M) ↔
      ((∃ 𝔭, pocketAt X z 𝔭) ∧ (onRight X z ↔ near = true))) ∧
    ((∃ M, sideLensProp (sidePair a b near).1 (sidePair a b near).2 s M) →
      sideSeed (sidePair a b near).1 (sidePair a b near).2 s = pocketSeed X z ∧
      (pocketOf X z).side = (if near then Side.right else Side.left) ∧
      ∀ u ∈ closure H, (sideLens (sidePair a b near).1 (sidePair a b near).2 s).project u =
        l.project (localCoord (pocketOf X z).chart u)) := by
  have hL := N77_1Fin.Lin.lift_ok h hl
  have hX := T.good h.lg
  have mk : ∀ 𝔭, pocketAt X z 𝔭 → 𝔭.side = sd near → ∃ M, sideLensProp (sidePair a b near).1 (sidePair a b near).2 s M ∧
      EqOn M.chart (cmp l 𝔭) (closure half) := by
    rintro 𝔭 ⟨hp, u, hu, h1, e⟩ hs
    obtain ⟨M, m1, m2, m3, m4⟩ := pocket_lens h hl hL T hp hs hu h1
    rw [e, hzs] at m2 m4
    exact ⟨M, ⟨m1, ⟨u, hu, h1, m4⟩, m2⟩, m3⟩
  constructor
  · constructor
    · rintro ⟨M, hM⟩
      obtain ⟨⟨𝔭, hp⟩, hs⟩ := lens_pocket h hl hL T hz hzs hM
      refine ⟨⟨𝔭, hp⟩, (onRight_iff hp).trans ?_⟩
      rw [hs 𝔭 hp]; cases near <;> simp [sd]
    · rintro ⟨⟨𝔭, hp⟩, hr⟩
      obtain ⟨M, hM, -⟩ := mk 𝔭 hp (by
        rw [onRight_iff hp] at hr
        cases near
        · cases hs : 𝔭.side
          · rfl
          · exact absurd (hr.1 hs) (by simp)
        · exact hr.2 rfl)
      exact ⟨M, hM⟩
  · intro hex
    have hN : sideLensProp (sidePair a b near).1 (sidePair a b near).2 s (sideLens (sidePair a b near).1 (sidePair a b near).2 s) :=
      Classical.epsilon_spec hex
    set N := sideLens (sidePair a b near).1 (sidePair a b near).2 s with hNd
    obtain ⟨hpx, hs⟩ := lens_pocket h hl hL T hz hzs hN
    have hq : pocketAt X z (pocketOf X z) := Classical.epsilon_spec hpx
    set 𝔮 := pocketOf X z with h𝔮
    have hqs := hs 𝔮 hq
    obtain ⟨M, hM, hE⟩ := mk 𝔮 hq hqs
    obtain ⟨n1, ⟨u, hu, hu1, hue⟩, n3⟩ := hN
    obtain ⟨m1, ⟨u', hu', hu1', hue'⟩, m3⟩ := hM
    have hNE : EqOn N.chart (cmp l 𝔮) (closure half) :=
      (lens_eq (to_core (pair_core h near)) n1 m1 n3 m3 hu hu' hu1 hu1' hue hue').trans hE
    have hlift : ∀ v ∈ H, N.liftMap v = l.liftMap (localCoord 𝔮.chart v) := fun v hv => by
      show unpack (N.chart (pt v)) = _
      rw [hNE (subset_closure (N4_5.pt_mem_half hv)), cmp_pt hL hq.1 hv, N29_5.unpack_packed]
    refine ⟨?_, hqs, fun v hv => ?_⟩
    · have e1 : sideSeed (sidePair a b near).1 (sidePair a b near).2 s ∈ H ∧
          N.liftMap (sideSeed (sidePair a b near).1 (sidePair a b near).2 s) = s :=
        Classical.epsilon_spec (p := fun v => v ∈ H ∧ N.liftMap v = s) ⟨u, hu, hue⟩
      have e2 : pocketSeed X z ∈ H ∧ localCoord 𝔮.chart (pocketSeed X z) = z :=
        Classical.epsilon_spec (p := fun v => v ∈ H ∧ localCoord 𝔮.chart v = z) (by
          obtain ⟨v, hv, -, hvz⟩ := hq.2; exact ⟨v, hv, hvz⟩)
      refine (liftMap_diff n1.1).2.1 e1.1 e2.1 (e1.2.trans ?_)
      rw [hlift _ e2.1, e2.2, hzs]
    · show Complex.exp (unpack (N.chart (pt v))) = Complex.exp (unpack (l.chart (pt (value (𝔮.chart (pt v))))))
      rw [hNE (N4_5.pt_mem_closure_half (mem_clH.1 hv)), N17_2Chart.pt_value (chart_ne_pole hX.1 hX.2.2.1 hq.1 hv)]
      rfl

end IGBlueprint.E3.Msc
end
