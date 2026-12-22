import IGBlueprint.Lib.N28_2P7Real
import IGBlueprint.Lib.N27_5FinGateB

/-!
# Node 28.2, piece P7: the second line of a crossing pair after its first contact

`ae_later`: for a height in `(-πχ, 0)` the second line is, near each contact after another contact, on the far side of the
first line. `cross_stay`: hence, once it has been on the far side at times decreasing to the first contact, it stays there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
open InteractingSLE

variable {a b : Passage} {x y : ℝ} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {ρ ρ' : ℝ → ℝ≥0} {e : Side}

/-- A window at an interior time in which the path is after a given time. -/
theorem Path.after (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hH : a.pos s ∈ H) {r₀ : ℝ≥0} (hr : r₀ < ρ s) :
    ∃ d₀ > 0, ∀ u ∈ Icc (s - d₀) (s + d₀), u ∈ Ico (0 : ℝ) 1 ∧ a.pos u = Γ (ρ u) ∧ a.pos u ∈ H ∧
      r₀ < ρ u ∧ (ρ u : ℝ≥0∞) < ζ := by
  have h1 := (localArc_continuousAt (h.ride.localArc hs)).eventually (isOpen_H.mem_nhds hH)
  have h2 : Ico (0 : ℝ) 1 ∈ 𝓝 s := Ico_mem_nhds hs.1 hs.2
  have h3 := (h.ride.cont.continuousAt h2).eventually (lt_mem_nhds hr)
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
  refine ⟨d, hd, fun u hu => ?_⟩
  rw [← Real.closedBall_eq_Icc] at hu
  obtain ⟨h4, h5, h6⟩ := hsub hu
  exact ⟨h5, h.ride.pos u h5, h4, h6, h.ride.lt u h5⟩

/-- The later contacts of a crossing pair, for passages. -/
def Later (k : ℝ) (g : GatePair) (a b : Passage) : Prop :=
  ∀ e : Side, 0 < e.sign * (g.y - g.x) → -π * chi k < e.sign * g.height k → e.sign * g.height k < 0 →
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, ∀ τ' ∈ Ioo (0 : ℝ) 1, a.pos s = b.pos τ →
      b.pos τ ∈ H → a.pos s' = b.pos τ' → b.pos τ' ∈ H → τ < τ' → ∀ (f : Flattening) (d : ℝ),
        PairLift univ f.F f.L → Straight f.F a.pos s' d → ContinuousOn a.pos (Icc (s' - d) (s' + d)) →
          ∀ᶠ u in 𝓝 τ', 0 ≤ e.sign * (f.F (b.pos u)).im

theorem ae_later {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k) : 
    ∀ᵐ h ∂g.steps.law, Later k g (g.first k h) (g.second k h) := by
  obtain ⟨hv, hxy, hfa, hfb⟩ := id hg
  have hP := prob_steps hk hv
  have hgff := gff_law hv
  obtain ⟨-, -, hχ⟩ := critical_gap hk
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.x) (θ := g.α) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.y) (θ := g.β) hgff
  have hR := eventually_imp_distrib_left.2 fun h1 : g.x < g.y ∧ g.α < g.β ∧ g.β < g.α + π =>
    (AuditFix.strongCrossStatement_holds.{0} hk.1 hk.2 _ _ hv h1.1 h1.2.1 h1.2.2 hgff hG hF).1
  have hL := eventually_imp_distrib_left.2 fun h1 : g.y < g.x ∧ g.β < g.α ∧ g.α < g.β + π =>
    (AuditFix.strongCrossStatement_holds.{0} hk.1 hk.2 _ _ hv h1.1 h1.2.1 h1.2.2 hgff hF hG).1
  filter_upwards [ae_path hk hv (ready_of_free hk.1 hv hfa) hF, ae_path hk hv (ready_of_free hk.1 hv hfb) hG, hR, hL]
    with h h1 h2 h5 h6
  obtain ⟨ρ, ha⟩ := h1
  obtain ⟨ρ', hb⟩ := h2
  have ha' : Path (g.first k h) g.x (Γ h) (ζ h) ρ := ha
  have hb' : Path (g.second k h) g.y (Δ h) (ξ h) ρ' := hb
  generalize g.first k h = a at ha' ⊢
  generalize g.second k h = b at hb' ⊢
  intro e he hlow hup s hs τ hτ s' hs' τ' hτ' hst hH hst' hH' hlt f d hf hS hc
  have i1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have i2 : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have i3 : s' ∈ Ico (0 : ℝ) 1 := ⟨hs'.1.le, hs'.2⟩
  have i4 : τ' ∈ Ico (0 : ℝ) 1 := ⟨hτ'.1.le, hτ'.2⟩
  have e1 : Γ h (ρ s) = Δ h (ρ' τ) := by rw [← ha'.ride.pos _ i1, ← hb'.ride.pos _ i2]; exact hst
  have e2 : Γ h (ρ s') = Δ h (ρ' τ') := by rw [← ha'.ride.pos _ i3, ← hb'.ride.pos _ i4]; exact hst'
  have m1 : Δ h (ρ' τ) ∈ H := by rw [← hb'.ride.pos _ i2]; exact hH
  have l1 := ha'.ride.lt _ i1
  have l2 := hb'.ride.lt _ i2
  have l3 := ha'.ride.lt _ i3
  have l4 := hb'.ride.lt _ i4
  have hm := hb'.ride.mono i2 i4 hlt
  have hd := hS.pos
  -- both lines are after their first contact
  have key : ∀ t₀ s₀ : ℝ≥0, t₀ ≤ ρ s' → s₀ ≤ ρ' τ → Γ h t₀ = Δ h s₀ → t₀ < ρ s' ∧ s₀ < ρ' τ' := by
    intro t₀ s₀ k1 k2 k3
    refine ⟨lt_of_le_of_ne k1 fun k4 => ?_, k2.trans_lt hm⟩
    rw [k4, e2] at k3
    have k5 := hb'.good.1 l4.le ((ENNReal.coe_le_coe.2 k2).trans l2.le) k3
    exact absurd (k5 ▸ k2) (not_le.2 hm)
  have hcb := localArc_continuousAt (hb'.ride.localArc hτ')
  have haH : a.pos s' ∈ H := by rw [hst']; exact hH'
  unfold GatePair.height at hlow hup
  cases e with
  | right =>
    rw [show Side.right.sign = 1 from rfl] at he hlow hup ⊢
    obtain ⟨s₀, t₀, hfc, hC, -⟩ := h5 ⟨by linarith, by nlinarith, by nlinarith⟩ _ _ ⟨l2, l1, e1.symm, m1⟩
    have hle := hfc.2.2.2 _ _ l2.le l1.le e1.symm
    have hle' := hfc.2.2.2 _ _ l4.le l3.le e2.symm
    obtain ⟨D, φ, γ₁, γ₂, hA⟩ := N27_5Fin.exists_after hb'.good ha'.good hfc
      ((ENNReal.coe_le_coe.2 hle.1).trans_lt l2) ((ENNReal.coe_le_coe.2 hle.2).trans_lt l1) hC
    obtain ⟨k1, k2⟩ := key t₀ s₀ hle'.2 hle.1 hfc.2.2.1.symm
    obtain ⟨d₁, hd₁, w1⟩ := ha'.after hs' haH k1
    obtain ⟨d₂, hd₂, w2⟩ := hb'.after hτ' hH' k2
    have hdm : 0 < min d d₁ := lt_min hd hd₁
    have hsub : ∀ u ∈ Icc (s' - min d d₁) (s' + min d d₁), u ∈ Icc (s' - d₁) (s' + d₁) := fun u hu =>
      ⟨by linarith [hu.1, min_le_right d d₁], by linarith [hu.2, min_le_right d d₁]⟩
    simp only [one_mul]
    exact hA.left (σ := ρ) (τ := ρ') hdm (hc.mono (Icc_subset_Icc (by linarith [min_le_left d d₁])
        (by linarith [min_le_left d d₁])))
      (fun u hu => ⟨(w1 u (hsub u hu)).2.1, (w1 u (hsub u hu)).2.2.1, (w1 u (hsub u hu)).2.2.2⟩)
      (fun u hu v hv huv => ha'.ride.mono (w1 u (hsub u hu)).1 (w1 v (hsub v hv)).1 huv)
      hcb hst' (N27_5Fin.incoming_window hb'.ride hd₂ w2) hf (hS.shrink hdm (min_le_left _ _))
  | left =>
    rw [show Side.left.sign = -1 from rfl] at he hlow hup ⊢
    obtain ⟨t₀, s₀, hfc, hC, -⟩ := h6 ⟨by linarith, by nlinarith, by nlinarith⟩ _ _ ⟨l1, l2, e1, e1 ▸ m1⟩
    have hle := hfc.2.2.2 _ _ l1.le l2.le e1
    have hle' := hfc.2.2.2 _ _ l3.le l4.le e2
    obtain ⟨D, φ, γ₁, γ₂, hA⟩ := N27_5Fin.exists_after ha'.good hb'.good hfc
      ((ENNReal.coe_le_coe.2 hle.1).trans_lt l1) ((ENNReal.coe_le_coe.2 hle.2).trans_lt l2) hC
    obtain ⟨k1, k2⟩ := key t₀ s₀ hle'.1 hle.2 hfc.2.2.1
    obtain ⟨d₁, hd₁, w1⟩ := ha'.after hs' haH k1
    obtain ⟨d₂, hd₂, w2⟩ := hb'.after hτ' hH' k2
    have hdm : 0 < min d d₁ := lt_min hd hd₁
    have hsub : ∀ u ∈ Icc (s' - min d d₁) (s' + min d d₁), u ∈ Icc (s' - d₁) (s' + d₁) := fun u hu =>
      ⟨by linarith [hu.1, min_le_right d d₁], by linarith [hu.2, min_le_right d d₁]⟩
    filter_upwards [hA.right (σ := ρ) (τ := ρ') hdm (hc.mono (Icc_subset_Icc (by linarith [min_le_left d d₁])
        (by linarith [min_le_left d d₁])))
      (fun u hu => ⟨(w1 u (hsub u hu)).2.1, (w1 u (hsub u hu)).2.2.1, (w1 u (hsub u hu)).2.2.2⟩)
      (fun u hu v hv huv => ha'.ride.mono (w1 u (hsub u hu)).1 (w1 v (hsub v hv)).1 huv)
      hcb hst' (N27_5Fin.incoming_window hb'.ride hd₂ w2) hf (hS.shrink hdm (min_le_left _ _))] with u hu
    linarith

/-- The last zero of a continuous function which goes from positive to negative values. -/
theorem last_zero {g : ℝ → ℝ} {w v : ℝ} (hwv : w < v) (hg : ContinuousOn g (Icc w v)) (h0 : 0 < g w) (h1 : g v < 0) :
    ∃ u ∈ Ioo w v, g u = 0 ∧ ∀ r ∈ Ioc u v, g r < 0 := by
  set A := {u ∈ Icc w v | 0 ≤ g u} with hA
  have hcl : IsClosed A := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hK : IsCompact A := isCompact_Icc.of_isClosed_subset hcl fun u hu => hu.1
  obtain ⟨u, hu, hmax⟩ := hK.exists_isGreatest ⟨w, ⟨le_rfl, hwv.le⟩, h0.le⟩
  have hneg : ∀ r ∈ Ioc u v, g r < 0 := fun r hr => by
    by_contra! hn
    exact absurd (hmax ⟨⟨hu.1.1.trans hr.1.le, hr.2⟩, hn⟩) (not_le.2 hr.1)
  have huv : u < v := lt_of_le_of_ne hu.1.2 fun h => by rw [← h] at h1; exact absurd hu.2 (not_le.2 h1)
  have hz : g u = 0 := by
    refine le_antisymm ?_ hu.2
    have hc : ContinuousWithinAt g (Ioc u v) u := (hg u hu.1).mono fun r hr => ⟨hu.1.1.trans hr.1.le, hr.2⟩
    have : (𝓝[Ioc u v] u).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc huv.ne]; exact ⟨le_rfl, huv.le⟩
    exact le_of_tendsto hc.tendsto (eventually_mem_nhdsWithin.mono fun r hr => (hneg r hr).le)
  refine ⟨u, ⟨lt_of_le_of_ne hu.1.1 fun h => ?_, huv⟩, hz, hneg⟩
  rw [← h] at hz; exact h0.ne' hz

/-- **After its first contact the second line of a crossing pair stays on the far side.** -/
theorem cross_stay (ha : Path a x Γ ζ ρ) (hb : Path b y Δ ξ ρ') {s τ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hst : a.pos s = b.pos τ) (hH : b.pos τ ∈ H) {f F : Flattening} (hf : f.straight a s)
    (hF : PairLift univ F.F F.L) {d₀ : ℝ} (hFS : Straight F.F a.pos s d₀)
    (hfar : ∃ᶠ v in 𝓝[>] τ, 0 < e.sign * (F.F (b.pos v)).im)
    (hl : ∀ s' ∈ Ioo (0 : ℝ) 1, ∀ τ' ∈ Ioo (0 : ℝ) 1, a.pos s' = b.pos τ' → b.pos τ' ∈ H → τ < τ' →
      ∀ (f : Flattening) (d : ℝ), PairLift univ f.F f.L → Straight f.F a.pos s' d →
        ContinuousOn a.pos (Icc (s' - d) (s' + d)) → ∀ᶠ u in 𝓝 τ', 0 ≤ e.sign * (f.F (b.pos u)).im) :
    ∀ᶠ v in 𝓝[>] τ, 0 ≤ e.sign * (f.F (b.pos v)).im := by
  have haH : a.pos s ∈ H := by rw [hst]; exact hH
  have hla := ha.ride.localArc hs
  have hcb := localArc_continuousAt (hb.ride.localArc hτ)
  obtain ⟨d₁, hd₁, h1⟩ := straight_of hf hla
  have hdm : 0 < min d₀ d₁ := lt_min hFS.pos hd₁
  obtain ⟨hI, hS, hc, -, -⟩ := h1 _ hdm (min_le_right _ _)
  set d := min d₀ d₁ with hd
  rw [ha.ride.I] at hI
  -- the two straightenings have the same sides
  have hside : ∀ᶠ z in 𝓝 (a.pos s), (0 < (F.F z).im ↔ 0 < (f.F z).im) ∧ ((F.F z).im < 0 ↔ (f.F z).im < 0) := by
    have hFS' := hFS.shrink hdm (min_le_left _ _)
    refine same_side hF hf.1 univ_mem f.F.continuous.continuousOn hFS' hS hc ?_
    filter_upwards [hS.on_arc hc] with z hz h2
    obtain ⟨u, hu, rfl⟩ := hz h2
    exact hFS'.real u hu
  have harc := (hS.shrink (half_pos hdm) (by linarith)).on_arc
    (hc.mono (Icc_subset_Icc (by linarith) (by linarith)))
  rw [hst] at hside harc
  have hgood := hcb.eventually (hside.and (harc.and (isOpen_H.mem_nhds hH)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hgood.and (Ioo_mem_nhds hτ.1 hτ.2))
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨v, hv1, hv2⟩ := (hcon.and_eventually (Ioo_mem_nhdsGT (show τ < τ + δ by linarith))).exists
  obtain ⟨w, hw1, hw2⟩ := (hfar.and_eventually (Ioo_mem_nhdsGT hv2.1)).exists
  have hin : ∀ r ∈ Icc w v, _ := fun r hr => hball (show dist r τ < δ by
    rw [Real.dist_eq, abs_of_pos (by linarith [hr.1, hw2.1])]; linarith [hr.2, hv2.2])
  have hw3 : 0 < e.sign * (f.F (b.pos w)).im := by
    have h3 := (hin w ⟨le_rfl, hw2.2.le⟩).1.1
    cases e with
    | left =>
      rw [show Side.left.sign = -1 from rfl] at hw1 ⊢
      linarith [h3.2.1 (by linarith)]
    | right =>
      rw [show Side.right.sign = 1 from rfl, one_mul] at hw1 ⊢
      exact h3.1.1 hw1
  have hbc : ContinuousOn b.pos (Icc w v) :=
    hb.ride.posCont.mono fun r hr => Ioo_subset_Ico_self (hin r hr).2
  obtain ⟨u, hu, hu0, hneg⟩ := last_zero (g := fun r => e.sign * (f.F (b.pos r)).im) hw2.2
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (f.F.continuous.comp_continuousOn hbc)))
    hw3 (not_le.1 hv1)
  have hu' : u ∈ Icc w v := Ioo_subset_Icc_self hu
  obtain ⟨⟨-, h4, h5⟩, h6⟩ := hin u hu'
  have him : (f.F (b.pos u)).im = 0 :=
    (mul_eq_zero.1 hu0).resolve_left (by cases e <;> norm_num [Side.sign])
  obtain ⟨s', hs', he⟩ := h4 him
  obtain ⟨r1, r2, r3⟩ := recentre hf.1 him
  have hsub : Icc (s' - d / 2) (s' + d / 2) ⊆ Icc (s - d) (s + d) := fun r hr =>
    ⟨by linarith [hr.1, hs'.1], by linarith [hr.2, hs'.2]⟩
  have hlast := hl s' (hI ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) u h6 he h5 (hw2.1.trans hu.1)
    ⟨f.F.trans (Homeomorph.addRight (-f.F (b.pos u))), f.L⟩ (d / 2) r1
    ⟨half_pos hdm, by
      show f.F (a.pos s') + -f.F (b.pos u) = 0
      rw [he]; ring, fun p hp q hq hpq => by
      simp only [r3]
      exact sub_lt_sub_right (hS.mono (hsub hp) (hsub hq) hpq) _, fun p hp => by
      simp only [r2]
      exact hS.real p (hsub hp)⟩ (hc.mono hsub)
  obtain ⟨r, hr1, hr2⟩ := ((hlast.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.2)).exists
  have h7 := hneg r ⟨hr2.1, hr2.2.le⟩
  simp only [r2] at hr1
  exact absurd hr1 (not_le.2 h7)

end IGBlueprint.Lib.N28_2P7
