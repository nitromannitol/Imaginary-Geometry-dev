import IGBlueprint.Lib.N28_2P7Side
import IGBlueprint.Lib.N28_2P7Cross
import IGBlueprint.Lib.N27_3K5
import IGBlueprint.Lib.N27_3K6

/-!
# Node 28.2, piece P7: a landing at the first contact of a reference gate

`gate_first`: the second line arrives at its first contact with the first line from the side of its root and lands there.
Then the gate is ordered and the landing has the side `e.opp`. For a height in `(-πχ, 0)` the second line goes to the far
side of the first line, for the height `0` it runs along the first line, and for a height `≤ -πχ` it does not arrive.
The companion `gate_side` is in `N28_2P7Side.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N27_4Fin
open InteractingSLE
open IGBlueprint.Lib.N27_3K5 (RefFacts clock_of clock_left clock_straight ae_refFacts)

variable {k : ℝ} {a b : Passage} {e : Side} {s τ S : ℝ}

/-- An arrival from the side `e` without an earlier contact is strictly on the side `e`. -/
theorem arrive_strict (hla : a.localArc s) (hcb : ContinuousAt b.pos τ) (hs : 0 < s) (h0 : 0 < τ) (hsS : s < S)
    (hst : a.pos s = b.pos τ) (hmiss : ∀ v ∈ Ico 0 τ, ∀ r ∈ Icc 0 S, a.pos r ≠ b.pos v) {f : Flattening}
    (hf : f.straight a s) (hfs : f.fromSide e b τ) : ∀ᶠ v in 𝓝[<] τ, 0 < f.height e b v := by
  obtain ⟨d₀, hd₀, h1⟩ := straight_of hf hla
  have hd : 0 < min d₀ (min s (S - s)) := lt_min hd₀ (lt_min hs (by linarith))
  obtain ⟨-, hS, hc, -, -⟩ := h1 _ hd (min_le_left _ _)
  have h2 := hS.on_arc hc
  rw [hst] at h2
  filter_upwards [hfs.1, (hcb.eventually h2).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT h0] with v h3 h4 h5
  refine lt_of_le_of_ne h3 fun h6 => ?_
  have h7 : (f.F (b.pos v)).im = 0 := by
    have h8 : -e.sign * (f.F (b.pos v)).im = 0 := h6.symm
    exact (mul_eq_zero.1 h8).resolve_left (by cases e <;> norm_num [Side.sign])
  obtain ⟨r, hr, he⟩ := h4 h7
  have m1 := (min_le_right d₀ (min s (S - s))).trans (min_le_left _ _)
  have m2 := (min_le_right d₀ (min s (S - s))).trans (min_le_right _ _)
  exact hmiss v ⟨h5.1.le, h5.2⟩ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ he

/-- **The reference outcome at the first contact of the two gate lines.** -/
theorem ref_of_first {g : GatePair} {h : HField} (hR : RefFacts k g h) (he : 0 < e.sign * (g.y - g.x))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) (hst : (g.first k h).pos s = (g.second k h).pos τ)
    (hH : (g.second k h).pos τ ∈ H) (hS : S ∈ Ioo s 1)
    (hmiss : ∀ v ∈ Ico 0 τ, ∀ r ∈ Icc 0 S, (g.first k h).pos r ≠ (g.second k h).pos v) {f : Flattening}
    (hf : f.straight (g.first k h) s) (hfs : ∀ᶠ r in 𝓝[<] τ, 0 < f.height e (g.second k h) r) {τ₁ : ℝ}
    (hτ₁ : τ₁ ∈ Ioo τ 1) :
    Ref k (g.first k h).pos (g.second k h).pos s S τ τ₁ e (e.sign * g.height k) := by
  obtain ⟨Γ, Δ, ζ, ξ, ρ, ρ', ra, rb, hR⟩ := hR
  have ma : ∀ r ∈ Icc 0 S, r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt hS.2⟩
  have mb : ∀ r ∈ Icc 0 τ₁, r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt hτ₁.2⟩
  have hsI : s ∈ Ioo 0 S := ⟨hs.1, hS.1⟩
  have hτI : τ ∈ Ioo 0 τ₁ := ⟨hτ.1, hτ₁.1⟩
  have hs' := Ioo_subset_Icc_self hsI
  have hτ' := Ioo_subset_Icc_self hτI
  have la : S ∈ Icc 0 S := ⟨hs'.1.trans hs'.2, le_rfl⟩
  have lb : τ₁ ∈ Icc 0 τ₁ := ⟨hτ'.1.trans hτ'.2, le_rfl⟩
  obtain ⟨σa, τa, ca, ea⟩ := clock_of (α := (g.first k h).pos) (β := realTime Γ)
    (σ := fun r => (ρ r : ℝ)) (NNReal.continuous_coe.comp_continuousOn (ra.cont.mono ma))
    (fun p hp q hq hpq => NNReal.coe_lt_coe.2 (ra.mono (ma p hp) (ma q hq) hpq)) la.1
    (fun r hr => by rw [realTime_coe, ← ra.pos _ (ma r hr)])
  obtain ⟨σb, τb, cb, eb⟩ := clock_of (α := (g.second k h).pos) (β := realTime Δ)
    (σ := fun r => (ρ' r : ℝ)) (NNReal.continuous_coe.comp_continuousOn (rb.cont.mono mb))
    (fun p hp q hq hpq => NNReal.coe_lt_coe.2 (rb.mono (mb p hp) (mb q hq) hpq)) lb.1
    (fun r hr => by rw [realTime_coe, ← rb.pos _ (mb r hr)])
  have qa : σa s = ρ s := ea hs'
  have qb : σb τ = ρ' τ := eb hτ'
  have hcon : IsInteriorAvailableContact Δ ξ Γ ζ (ρ' τ) (ρ s) := by
    refine ⟨rb.lt _ (mb τ hτ'), ra.lt _ (ma s hs'), ?_, ?_⟩
    · rw [← ra.pos _ (ma s hs'), ← rb.pos _ (mb τ hτ'), hst]
    · rw [← rb.pos _ (mb τ hτ')]; exact hH
  have hmiss' : ∃ T > ρ s, ∀ s' < ρ' τ, ∀ t' ≤ T, Δ s' ≠ Γ t' := by
    refine ⟨ρ S, ra.mono (ma s hs') (ma S la) hS.1, fun s' hs2 t' ht2 h1 => ?_⟩
    obtain ⟨r, hr, rfl⟩ := rb.surj s' ((ENNReal.coe_lt_coe.2 hs2).trans (rb.lt _ (mb τ hτ')))
    obtain ⟨u, hu, rfl⟩ := ra.surj t' ((ENNReal.coe_le_coe.2 ht2).trans_lt (ra.lt _ (ma S la)))
    refine hmiss r ⟨hr.1, (rb.mono.lt_iff_lt hr (mb τ hτ')).1 hs2⟩ u
      ⟨hu.1, (ra.mono.le_iff_le hu (ma S la)).1 ht2⟩ ?_
    rw [ra.pos _ hu, rb.pos _ hr, h1]
  rcases hR e he _ _ hcon hmiss' with h1 | h1
  · refine Ref.clock ca cb hsI hτI ?_
    rw [qa, qb]
    exact h1 _ (NNReal.coe_lt_coe.2 (ra.mono (ma s hs') (ma S la) hS.1)) _
      (NNReal.coe_lt_coe.2 (rb.mono (mb τ hτ') (mb τ₁ lb) hτ₁.1))
  · exfalso
    obtain ⟨d₀, hd₀, h2⟩ := straight_of hf (ra.localArc hs)
    obtain ⟨-, h3, -⟩ := h2 d₀ hd₀ le_rfl
    have hs2 := ca.mem hsI
    have ht2 := cb.mem hτI
    obtain ⟨d, h4⟩ := clock_straight ca.symm hs2 (p := σa s) (F := f.F) (d := d₀) (by rwa [ca.l s hs'])
    rw [qa] at h4
    refine h1 f d hf.1 h4 ?_
    have h6 := clock_left cb.symm ht2
    rw [cb.l τ hτ'] at h6
    rw [← qb]
    filter_upwards [h6.eventually hfs, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht2.1 ht2.2)] with r h7 h8
    rw [← cb.symm.eq r h8]
    exact h7

/-- A common directed piece after the contact keeps the second line in the trace of the first one. -/
theorem run_of_follow {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {ρ : ℝ → ℝ≥0} (ha : Path a x Γ ζ ρ) (hs : 0 < s) {u v : ℝ}
    (hu : u ∈ Ioo s 1) (hv : τ < v) (hF : Follow a.pos b.pos s u τ v) : ∀ᶠ w in 𝓝[>] τ, b.pos w ∈ a.earlier 1 := by
  obtain ⟨σ, hc, -, rfl, rfl, h1⟩ := hF
  filter_upwards [Ioo_mem_nhdsGT hv] with w hw
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hu.1.le hc (Ioo_subset_Icc_self hw)
  rw [h1 r hr]
  exact ha.mem_earlier ⟨hs.trans_le hr.1, hr.2.trans_lt hu.2⟩ (hr.2.trans hu.2.le)

/-- **A landing at the first contact forces the order of the gate.** -/
theorem gate_first {k : ℝ} (hk : flowing k) : GateFirst k := by
  intro α β e
  have hsg : (0 : ℝ) ≠ e.sign := by cases e <;> norm_num [Side.sign]
  have hg : (gateOf k 0 e.sign α β).valid k := gateOf_valid hsg
  have he : 0 < e.sign * ((gateOf k 0 e.sign α β).y - (gateOf k 0 e.sign α β).x) := by
    show 0 < e.sign * (e.sign - 0)
    rw [sub_zero]; exact mul_self_pos.2 hsg.symm
  obtain ⟨hv, -, hfa, hfb⟩ := id hg
  have hP := prob_steps hk hv
  have hgff := gff_law hv
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := (gateOf k 0 e.sign α β).x)
    (θ := (gateOf k 0 e.sign α β).α) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := (gateOf k 0 e.sign α β).y)
    (θ := (gateOf k 0 e.sign α β).β) hgff
  filter_upwards [ae_path hk hv (ready_of_free hk.1 hv hfa) hF, ae_path hk hv (ready_of_free hk.1 hv hfb) hG,
    ae_contact hk α β e hF hG, ae_later hk hg, ae_refFacts hk (N27_3K6.lateGap hk) hg,
    eventually_imp_distrib_left.2 fun ho => ae_ordered_lands hk (α := α) (β := β) (e := e) ho]
    with h h1 h2 h3 h4 h5 h6
  intro a b s hs τ hτ hst hS hf D u N E χ hD hDH hN hL
  obtain ⟨ρ, ha⟩ := h1
  obtain ⟨ρ', hb⟩ := h2
  have ha' : Path a (gateOf k 0 e.sign α β).x (Γ h) (ζ h) ρ := ha
  have hb' : Path b (gateOf k 0 e.sign α β).y (Δ h) (ξ h) ρ' := hb
  obtain ⟨S, hS, hmiss⟩ := hS
  obtain ⟨f, hf, hfs⟩ := hf
  have hm : b.pos τ ∈ a.earlier 1 := hst ▸ ha'.mem_earlier hs hs.2.le
  have hH := (contact_of_mem ha' hb' h3 hτ hm).1
  have hla := ha'.ride.localArc hs
  have hcb := localArc_continuousAt (hb'.ride.localArc hτ)
  rcases lt_or_ge 0 (e.sign * (gateOf k 0 e.sign α β).height k) with h0 | h0
  · have ho : (gateOf k 0 e.sign α β).ordered k e := ⟨hg, he, h0⟩
    exact ⟨ho, h6 ho τ hτ hm D u N E χ hN hL⟩
  exfalso
  have hstr := arrive_strict hla hcb hs.1 hτ.1 hS.1 hst hmiss hf hfs
  obtain ⟨τ₁, hτ₁⟩ := exists_between hτ.2
  have hR : Ref k a.pos b.pos s S τ τ₁ e _ := ref_of_first h5 he hs hτ hst hH hS hmiss hf hstr hτ₁
  rcases h0.lt_or_eq with h0 | h0
  · -- the second line goes to the far side
    obtain ⟨-, F, hF1, ⟨d₀, hFS⟩, hfar⟩ := hR.neg h0
    have hafter := cross_stay ha' hb' hs hτ hst hH hf hF1 hFS hfar fun s' hs' τ' hτ' hst' hH' hlt =>
      h4 e he hR.low h0 s hs τ hτ s' hs' τ' hτ' hst hH hst' hH' hlt
    obtain ⟨d₁, hd₁, h7⟩ := straight_of hf hla
    obtain ⟨hI, hSt, hc, -, -⟩ := h7 d₁ hd₁ le_rfl
    have harc := hSt.on_arc hc
    rw [hst] at harc
    refine not_lands_across hN hL hcb f.F.continuous (σ := -e.sign) ?_ hstr.frequently ?_
    · filter_upwards [harc] with z hz hz0
      obtain ⟨r, hr, rfl⟩ := hz hz0
      have hr' := hI hr
      rw [ha'.ride.I] at hr'
      exact Or.inl (ha'.mem_earlier hr' hr'.2.le)
    · filter_upwards [hafter] with v hv
      linarith
  · -- the second line runs along the first one
    obtain ⟨p, hp, q, hq, hFo⟩ := hR.zero h0
    exact not_lands_run hL ((run_of_follow ha' hs.1 ⟨hp.1, hp.2.trans_lt hS.2⟩ hq.1 hFo).mono fun v hv => Or.inl hv)

end IGBlueprint.Lib.N28_2P7
