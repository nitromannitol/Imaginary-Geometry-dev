import IGBlueprint.Lib.N28_2P7Real
import IGBlueprint.Lib.N28_2P7Land
import IGBlueprint.Lib.N28_2FinPerSpot
import IGBlueprint.Lib.N28_2FinPerLand

/-!
# Node 28.2, piece P7: landings in an ordered gate

`ordered_side`: near an interior contact the first line lies on the side of the second line opposite to the root side,
read in a straightening of the second line. `ordered_lands`: hence a landing at the contact has the side `e.opp`.
`gate_side`: the statement `GateSide k` of the caller; no gap before the return is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N27_4Fin
open InteractingSLE

variable {a b : Passage} {x y : ℝ} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {ρ ρ' : ℝ → ℝ≥0} {e : Side}

/-- A small window at an interior time: straight, in the half-plane, inside the times of the passage. -/
theorem Path.window (h : Path b y Δ ξ ρ') {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hH : b.pos τ ∈ H) {f : Flattening}
    (hf : f.straight b τ) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, d ≤ η ∧ Icc (τ - d) (τ + d) ⊆ Ioo (0 : ℝ) 1 ∧ Straight f.F b.pos τ d ∧
      ContinuousOn b.pos (Icc (τ - d) (τ + d)) ∧ ∀ u ∈ Icc (τ - d) (τ + d), b.pos u ∈ H := by
  have hl := h.ride.localArc hτ
  obtain ⟨d₀, hd₀, h1⟩ := straight_of hf hl
  obtain ⟨d₁, hd₁, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((localArc_continuousAt hl).eventually (N27_3Fin.isOpen_H.mem_nhds hH))
  refine ⟨min (min d₀ d₁) η, lt_min (lt_min hd₀ hd₁) hη, min_le_right _ _, ?_⟩
  obtain ⟨h3, h4, h5, -, -⟩ := h1 _ (lt_min (lt_min hd₀ hd₁) hη) ((min_le_left _ _).trans (min_le_left _ _))
  rw [h.ride.I] at h3
  refine ⟨h3, h4, h5, fun u hu => h2 ?_⟩
  rw [Real.closedBall_eq_Icc]
  have h6 := (min_le_left (min d₀ d₁) η).trans (min_le_right d₀ d₁)
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **The side of the first line at a contact of an ordered gate.** -/
theorem ordered_side (ha : Path a x Γ ζ ρ) (hb : Path b y Δ ξ ρ')
    (hl : ∀ A C : ℝ≥0, (A : ℝ≥0∞) < ζ → (C : ℝ≥0∞) < ξ → ∃ γ δ : ℝ≥0 → ℂ, Lined e γ δ ∧
      (e = .right → range γ ⊆ closedLeftSide δ) ∧ (∀ t ≤ A, γ t = Γ t) ∧ ∀ t ≤ C, δ t = Δ t)
    {s τ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) (hst : a.pos s = b.pos τ) (hH : b.pos τ ∈ H)
    {f : Flattening} (hf : f.straight b τ) :
    ∀ᶠ z in 𝓝 (b.pos τ), z ∈ a.earlier 1 → 0 ≤ e.sign * (f.F z).im := by
  obtain ⟨d, hd, -, hd1, hS, hc, hup⟩ := hb.window hτ hH hf one_pos
  have hlast : τ + d ∈ Icc (τ - d) (τ + d) := ⟨by linarith, le_rfl⟩
  have hI : ∀ u ∈ Icc (τ - d) (τ + d), u ∈ Ico (0 : ℝ) 1 := fun u hu => Ioo_subset_Ico_self (hd1 hu)
  obtain ⟨S, hS1⟩ := exists_between hs.2
  have hS' : S ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hS1.1.le, hS1.2⟩
  obtain ⟨γ, δ, h1, h2, hγ, hδ⟩ := hl (ρ S) (ρ' (τ + d)) (ha.ride.lt S hS') (hb.ride.lt _ (hI _ hlast))
  have key := N27_5Fin.side_in_chart N27_3Fin.isOpen_H (bijOn_id H) differentiableOn_id h1.right h1.real' (σ := ρ') hc
    (fun u hu => ⟨hup u hu, by
      rw [hδ _ (hb.ride.mono.monotoneOn (hI u hu) (hI _ hlast) hu.2)]
      exact hb.ride.pos u (hI u hu)⟩) (hb.ride.mono.mono hI) hf.1 hS
  have hnear := ha.near hs (hst ▸ hH) hS1 1
  rw [hst] at hnear
  filter_upwards [key, hnear] with z hz hz1 hz2
  obtain ⟨r, hr, rfl⟩ := hz1 hz2
  have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hS1.2⟩
  have hm : a.pos r ∈ range γ :=
    ⟨ρ r, by rw [hγ _ (ha.ride.mono.monotoneOn hr' hS' hr.2.le)]; exact (ha.ride.pos r hr').symm⟩
  cases e with
  | left =>
    have hside := h1.side
    rw [show Side.left.sign = -1 from rfl] at hside ⊢
    have h3 := Supp9B.range_subset_closedRightSide h1.left h1.right h1.real h1.real' (by linarith) h1.sub hm
    linarith [hz.2.2 h3]
  | right =>
    rw [show Side.right.sign = 1 from rfl, one_mul]
    exact hz.2.1 (h2 rfl hm)

/-- **In an ordered gate a landing at an interior contact has the side `e.opp`.** -/
theorem ordered_lands (ha : Path a x Γ ζ ρ) (hb : Path b y Δ ξ ρ')
    (hl : ∀ A C : ℝ≥0, (A : ℝ≥0∞) < ζ → (C : ℝ≥0∞) < ξ → ∃ γ δ : ℝ≥0 → ℂ, Lined e γ δ ∧
      (e = .right → range γ ⊆ closedLeftSide δ) ∧ (∀ t ≤ A, γ t = Γ t) ∧ ∀ t ≤ C, δ t = Δ t)
    {s τ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) (hst : a.pos s = b.pos τ) (hH : b.pos τ ∈ H)
    {D : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {χ : ℂ → ℂ} (hN : N.valid)
    (hL : Lands D (a.earlier 1 ∪ b.earlier τ) u N E b.pos τ χ) : E = e.opp := by
  by_contra hne
  have hE : E = e := by cases E <;> cases e <;> simp_all [Side.opp]
  subst hE
  obtain ⟨f, hf⟩ := exists_straight (hb.ride.localArc hτ)
  obtain ⟨d, hd, -, hd1, hS, hc, hup⟩ := hb.window hτ hH hf one_pos
  have hg : N27_5Fin.GoodLine b y := ⟨⟨_, _, _, hb.ride⟩, by
    rw [hb.ride.pos 0 ⟨le_rfl, one_pos⟩, hb.ride.zero, hb.start], fun u hu => by
    rw [hb.ride.pos u hu]; exact hb.up _ (hb.ride.lt u hu).le⟩
  refine not_lands_back hN hL hf.1 hS hc (fun v hv => Or.inr (hb.mem_earlier ?_ hv.2)) fun d' hd' => ?_
  · exact hd1 ⟨hv.1, hv.2.trans (by linarith)⟩
  have h0 : τ - d' ∈ Ioo (0 : ℝ) 1 := hd1 ⟨by linarith [hd'.2], by linarith [hd'.1]⟩
  have hK : IsClosed (b.pos '' Icc 0 (τ - d')) := (isCompact_Icc.image_of_continuousOn
    (hb.ride.posCont.mono fun v hv => ⟨hv.1, hv.2.trans_lt h0.2⟩)).isClosed
  have hno : b.pos τ ∉ b.pos '' Icc 0 (τ - d') := by
    rintro ⟨v, hv, he⟩
    have := hb.ride.posInj ⟨hv.1, hv.2.trans_lt h0.2⟩ ⟨hτ.1.le, hτ.2⟩ he
    linarith [hv.2, hd'.1]
  filter_upwards [ordered_side ha hb hl hs hτ hst hH hf, hK.isOpen_compl.mem_nhds hno, N27_3Fin.isOpen_H.mem_nhds hH]
    with z h1 h2 h3 hz
  rcases hz with hz | hz
  · exact Or.inr (h1 hz)
  · obtain ⟨v, hv, rfl⟩ := (N28_2FinPer.earlier_line hg hτ h3).1 hz
    refine Or.inl ⟨v, ⟨?_, hv.2⟩, rfl⟩
    by_contra! hn
    exact h2 ⟨v, ⟨hv.1.le, hn.le⟩, rfl⟩

/-- A contact of the closed first line with the second line is an interior contact of the two passages. -/
theorem contact_of_mem (ha : Path a x Γ ζ ρ) (hb : Path b y Δ ξ ρ')
    (hc : ∀ t τ : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 < τ → (τ : ℝ≥0∞) < ξ → Γ t = Δ τ → (Δ τ).im ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hm : b.pos τ ∈ a.earlier 1) :
    b.pos τ ∈ H ∧ ∃ s ∈ Ioo (0 : ℝ) 1, a.pos s = b.pos τ := by
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  obtain ⟨t, ht, he⟩ := ha.earlier hm
  have hH : b.pos τ ∈ H := by
    rw [hb.ride.pos τ hτ'] at he ⊢
    exact lt_of_le_of_ne (hb.up _ (hb.ride.lt τ hτ').le)
      (hc t _ ht (N27_5Fin.clock_pos hb.ride hτ) (hb.ride.lt τ hτ') he).symm
  exact ⟨hH, ha.earlier_one hm hH⟩

/-- **In an ordered gate every landing of the second line at the first line has the side `e.opp`.** -/
theorem ae_ordered_lands {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side} (ho : (gateOf k 0 e.sign α β).ordered k e) :
    ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
      ∀ τ ∈ Ioo (0 : ℝ) 1, ((gateOf k 0 e.sign α β).second k h).pos τ ∈ ((gateOf k 0 e.sign α β).first k h).earlier 1 →
        ∀ (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (χ : ℂ → ℂ), N.valid →
          Lands D (((gateOf k 0 e.sign α β).first k h).earlier 1 ∪ ((gateOf k 0 e.sign α β).second k h).earlier τ)
            u N E ((gateOf k 0 e.sign α β).second k h).pos τ χ → E = e.opp := by
  obtain ⟨hv, -, hfa, hfb⟩ := ho.1
  have hP := prob_steps hk hv
  obtain ⟨Γ, Δ, ζ, ξ, HL⟩ := exists_orderedLines hk ho
  filter_upwards [ae_path hk hv (ready_of_free hk.1 hv hfa) HL.first, ae_path hk hv (ready_of_free hk.1 hv hfb) HL.second,
    HL.lined, ae_contact hk α β e HL.first HL.second] with h h1 h2 h3 h4 τ hτ hm D u N E χ hN hL
  obtain ⟨ρ, ha⟩ := h1
  obtain ⟨ρ', hb⟩ := h2
  obtain ⟨hH, s, hs, hst⟩ := contact_of_mem ha hb h4 hτ hm
  exact ordered_lands ha hb h3 hs hτ hst hH hN hL

/-- **The side of a landing in an ordered gate** (the statement of the caller). -/
theorem gate_side {k : ℝ} (hk : flowing k) : GateSide k := fun α β e ho => by
  filter_upwards [ae_ordered_lands hk ho] with h h1 a b τ hτ hm _ D u N E χ _ _ hN hL
  exact h1 τ hτ hm D u N E χ hN hL

end IGBlueprint.Lib.N28_2P7
