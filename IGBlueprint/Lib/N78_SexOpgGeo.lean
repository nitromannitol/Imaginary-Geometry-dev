import IGBlueprint.Lib.N78_SexOpgFix
import IGBlueprint.Lib.N78_XoneGeo

/-!
# 78.1, `OpenPointStep` without 77.1: a later visit of a known point is a common point of both walls

`geom_later` is `N78_XoneFin.geomStep` (same proof) with the ball around the later point taken away from the line up to a time `T` which is not the time of
the earlier visit. `later_pinched`: a point which is known at the capacity `t` and is visited after `t` is then on both walls.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_SexOpg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_XoneFin IGBlueprint.Lib.N78_SexOpn
open IGBlueprint.Lib.N77_5RayMeas (rayη measurable_rayη)

theorem geom_later {B : Curve} {C : Set Lens} (hC : Cover B C) {A : Curve} (hG : Good B A) {T v₀ v : ℝ} (hT : T < v) {k : ℤ} (hk : k ≠ 0)
    (he : (bl B A).pos v = (bl B A).pos v₀ + k * (2 * π * Complex.I))
    (hnot : ¬((bl B A).pos v ∈ range (heldLift' B).pos ∧ (bl B A).pos v ∈ range (deck 1 ∘ (heldLift' B).pos))) :
    ∃ l ∈ C, ∃ (d : ℚ × ℚ × ℚ) (z : ℝ), (∃ u, T ≤ u ∧ packed ((bl B A).pos u) = l.chart ((trv B l A).through (bal d)).finish) ∧
      l.chart (realPt z) = packed ((bl B A).pos v) ∧ realPt z ∈ (trv B l A).trace ∧ realPt z ∉ ((trv B l A).through (bal d)).trace := by
  have hcore := core_of_ordered hG.1
  set a := heldLift' B with ha
  set b := bl B A with hb
  have hP : N29_1.ProperLine a.pos := hcore.lf
  have hc : (a.translate 1).pos = deck 1 ∘ a.pos := rfl
  have hac : N29_5Fin.Below a.pos (a.translate 1).pos := hcore.lo.trans hcore.hi
  set w := (bl B A).pos v with hw
  have hone : w ∈ range a.pos ∨ w ∈ range (a.translate 1).pos := by
    rcases lt_or_gt_of_ne hk with h | h
    · refine Or.inl (walls_of_turns hcore (t := v) (t' := v₀) (k := -k) (by omega) ?_).1
      change b.pos v₀ = w + _
      rw [he]; push_cast; ring
    · exact Or.inr (walls_of_turns hcore (t := v₀) (t' := v) (k := k) (by omega) he).2
  have hnot' : ¬(w ∈ range a.pos ∧ w ∈ range (a.translate 1).pos) := hnot
  -- the lens
  obtain ⟨U, hU, hlens⟩ := N78_Tips.gap_lens hP hc hac hone hnot'
  obtain ⟨l, hlC, hlU⟩ := hC.2.2 U hU
  have hl : l ∈ Lns B := hC.1 hlC
  obtain ⟨hcl, hen, hex⟩ := hlens l hl.1 hlU
  have hv : l.valid := hl.1.1
  have hcr : l.crosses b.packedLine := hG.2.1 l hl
  have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
  -- the point of the chart
  obtain ⟨x, hx, hxw⟩ := hbij.surjOn hcl
  have hxh : x ∉ half := fun h => by
    obtain ⟨y, hy, e⟩ := hv.2.1 h
    have hyw : y = w := N29_5Fin.pk_injective (OnePoint.coe_injective (e.trans hxw))
    rw [hlU, hyw] at hy
    obtain ⟨z0, -, rfl⟩ := hU
    have hg : w ∈ N29_1.upSet a.pos ∩ N29_1.downSet (a.translate 1).pos := connectedComponentIn_subset _ _ hy
    rcases hone with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (N29_5Fin.range_notMem_sides hP t).1 (ht ▸ hg.1)
    · exact (N29_5Fin.range_notMem_sides (hc ▸ N29_2.properLine_deck hP 1) t).2 (ht ▸ hg.2)
  obtain ⟨z, hz, rfl⟩ := N78_Tips.real_of_boundary hx hxh (fun h => hen (by rw [← hxw, h]; rfl))
    (fun h => hex (by rw [← hxw, h]; rfl))
  have hwt : packed w ∈ b.packedLine.trace := by
    obtain ⟨σ, hσ, e⟩ := N29_5Fin.exists_lt v
    rw [N29_5Fin.packed_trace hcore.lg]
    refine ⟨_, ⟨σ, Ioo_subset_Icc_self hσ, rfl⟩, ?_⟩
    rw [N29_5Fin.lineArc_mid hσ, e]; rfl
  have hzt : realPt z ∈ (trv B l A).trace := by
    have h1 := N78_Tips.mem_traversal hv hcr hwt hcl
    have h2 : InverseOn l.chart (closure half) (packed w) = realPt z := by
      have h3 := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = packed w) (hbij.surjOn hcl)
      exact hbij.injOn h3.1 hx (h3.2.trans hxw.symm)
    rwa [h2] at h1
  -- the ball
  obtain ⟨F, hF, hF1, hF2⟩ := past_closed hcore.lg T
  obtain ⟨h0, htr⟩ := traversal_facts hv hcr
  obtain ⟨d, h1, h2, h3⟩ := exists_bal (c := trv B l A) h0 hz hzt
    (hv.2.2.1.preimage_isClosed_of_isClosed isClosed_closure hF) fun h => by
      have h4 : l.chart (realPt z) ∈ F := h.2
      rw [hxw] at h4
      exact hF1 _ hT h4
  obtain ⟨m1, m2⟩ := htr _ h2
  obtain ⟨u, hv1, hv2⟩ := hF2 _ m2 fun h => h3 ⟨m1, h⟩
  exact ⟨l, hlC, d, z, ⟨u, hv1, hv2⟩, hxw, hzt, h1⟩

variable {p : PairParameters} {B : Curve} {M : Measure Curve}

/-- **A later visit of a known point.** -/
theorem later_pinched (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents' p B M) (t : ℝ)
    {Φ : C(ℝ, ℂ) → ℂ} (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable Φ μ) (hst : ∀ f, Φ (stop t f) = Φ f) :
    ∀ᵐ A ∂M, Good B A ∧ ∀ v₀ v : ℝ, clk B A t < v → v₀ < v → Φ (rayη A) ≠ 0 → Complex.exp ((bl B A).pos v₀) = Φ (rayη A) →
      Complex.exp ((bl B A).pos v) = Φ (rayη A) →
        (bl B A).pos v ∈ range (heldLift' B).pos ∧ (bl B A).pos v ∈ range (deck 1 ∘ (heldLift' B).pos) := by
  have hgood := ae_good h
  obtain ⟨A₀, hA₀⟩ := hgood.exists
  obtain ⟨C, hC, hcC⟩ := exists_cover h (gap_isOpen hA₀)
  filter_upwards [hgood, known_missed hp h hC hcC t hΦ hst] with A hA hm
  refine ⟨hA, fun v₀ v hv hv0 h0 e0 e1 => ?_⟩
  by_contra hn
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e1.trans e0.symm)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hv0.ne' ((core_of_ordered hA.1).lg.inj (by simpa using hk))
  obtain ⟨l, hl, d, z, b1, b2, b3, b4⟩ := geom_later hC hA hv hk0 hk hn
  have hvl : l.valid := (hC.1 hl).1.1
  obtain ⟨m, hm'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e1.trans (Complex.exp_log h0).symm)
  have hz : co l m (Complex.log (Φ (rayη A))) = z := by
    have h3 : InverseOn l.chart (closure half) (l.chart (realPt z)) = realPt z :=
      N6_4Fin.inverseOn_eq hvl.2.2.2.1.injOn (N9_8.realPt_mem_closure_half z)
    unfold co
    rw [← hm', ← b2, h3]; rfl
  have hr : kn B l d Φ t A = (1, Complex.log (Φ (rayη A))) := ite_eq_left b1
  refine hm l hl d m ⟨by rw [hr], ?_, ?_⟩
  · rw [hr]; show realPt (co l m _) ∈ _; rw [hz]; exact b3
  · rw [hr]; show realPt (co l m _) ∉ _; rw [hz]; exact b4

end IGBlueprint.Lib.N78_SexOpg
