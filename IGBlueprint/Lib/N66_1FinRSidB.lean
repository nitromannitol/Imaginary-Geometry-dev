import IGBlueprint.Lib.N66_1FinRSid
import IGBlueprint.Lib.N62_8FinBkGate

/-!
# Node 66.1, `ReadStep`: side charts at a visit carried by a gate chart

`line_sided`, `typical_sided`: the lines of a gate pair have side charts on their gate arcs. `sided_gate`: so has a passage
near a visit which is carried by a gate chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin

variable {k : ℝ}

/-- **The side charts of a line.** -/
theorem line_sided {b : Steps} {x θ : ℝ} {h : HField} {X : Stage} {τ : ℝ → ℝ≥0}
    (hX : Reg (b.word k x θ) X)
    (R : Rides (boundaryPassage k θ (b.line k x θ h)) (fun t => X.η t + x) X.life τ) {u : ℝ}
    (hu : (boundaryPassage k θ (b.line k x θ h)).gateArc u) :
    Sided H (boundaryPassage k θ (b.line k x θ h)) u := by
  set p := boundaryPassage k θ (b.line k x θ h) with hp
  obtain ⟨S, hS1, hS2, hS3⟩ := R.arc_up hu
  obtain ⟨j, hj1, hj2⟩ := exists_rat_btwn (show (τ u : ℝ) < S from NNReal.coe_lt_coe.2 hS1)
  set t := (j : ℝ).toNNReal with ht
  have hj0 : (0 : ℝ) < j := (NNReal.coe_nonneg _).trans_lt hj1
  have htj : (t : ℝ) = j := Real.coe_toNNReal _ hj0.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hj0
  have htS : t < S := NNReal.coe_lt_coe.1 (htj ▸ hj2)
  have htl : (t : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 htS).trans hS2
  obtain ⟨u₁, hu₁, hτu⟩ := R.surj t htl
  have huu : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2.1⟩
  have hlt : u < u₁ := (R.mono.lt_iff_lt huu hu₁).1 (by rw [hτu]; exact NNReal.coe_lt_coe.1 (htj ▸ hj1))
  have hu₁0 : 0 < u₁ := hu.1.trans hlt
  have hsub : Icc 0 u₁ ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hu₁.2⟩
  have h0 : X.η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hX.gen
    simpa using h0
  have hp0 : p.pos 0 = x := by
    rw [R.pos 0 ⟨le_rfl, one_pos⟩, R.zero]
    show X.η 0 + _ = _
    rw [h0, zero_add]
  -- the line seen from its root
  have key : Sided H (movedBy p x) u := by
    refine reg_sided hX ht0 htl.le (fun s hs => ?_) (φ := fun s => (τ s : ℝ)) hu₁0
      (NNReal.continuous_coe.comp_continuousOn (R.cont.mono hsub))
      (fun s hs r hr hsr => NNReal.coe_lt_coe.2 (R.mono (hsub hs) (hsub hr) hsr)) (by simp only [R.zero]; rfl)
      (by simp only [hτu]) (fun s hs => ?_) ?_ (fun s hs => ?_) ?_ ⟨hu.1, hlt⟩
    · have := hS3 s ⟨hs.1, hs.2.trans htS.le⟩
      have h1 : 0 < (X.η s + (x : ℂ)).im := this
      simpa using h1
    · show p.pos s - x = X.η (τ s : ℝ).toNNReal
      rw [Real.toNNReal_coe, R.pos s (hsub hs)]; exact add_sub_cancel_right _ _
    · have h1 := R.sec
      refine ⟨h1.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩, fun q hq => ?_⟩
      have h2 := h1.2 q ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
      show ArgOf (p.arg q.1 q.2) (p.pos q.2 - x - (p.pos q.1 - x))
      rw [sub_sub_sub_cancel_right]; exact h2
    · show p.arg 0 s = (p.pos s - x).arg
      rw [R.start s ⟨hs.1, hs.2.trans_lt hu₁.2⟩, hp0]
    · exact fun s hs => (⟨hs.1, hs.2.trans hu₁.2⟩ : s ∈ Ioo (0 : ℝ) 1)
  -- the translation
  have hW : MapsTo (fun z : ℂ => z + x) (points hWin) (points hWin) := fun z hz => by
    have h1 : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h1
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + x) (points hWin) := by fun_prop
  have hi : InjOn (fun z : ℂ => z + x) (points hWin) := fun z _ w _ hzw => add_right_cancel hzw
  have hup : ∀ s ∈ Ioo 0 u₁, p.pos s ∈ H := fun s hs => by
    rw [R.pos s (hsub ⟨hs.1.le, hs.2.le⟩)]
    refine hS3 _ ⟨?_, ?_⟩
    · have := R.mono ⟨le_rfl, one_pos⟩ (hsub ⟨hs.1.le, hs.2.le⟩) hs.1
      rwa [R.zero] at this
    · have := R.mono (hsub ⟨hs.1.le, hs.2.le⟩) hu₁ hs.2
      rw [hτu] at this; exact this.le.trans htS.le
  refine sided_carry (k := k) (V := points hWin) (O := H) (f := fun z => z + x) (T := fun _ _ => 0) (β := fun _ => 0)
    (c := θ * chi k) (v := movedBy p x) (u := u) (I := Ioo 0 u₁) (t := id) hWin.isOpen hd hi hW ?_
    (fun z _ => tendsto_const_nhds) ?_ (Ioo_mem_nhds hu.1 hlt) rfl key
  · refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
    rw [add_sub_add_right_eq_sub, div_self (sub_ne_zero.2 hzw.symm)]
    have := argOf_of_pos one_pos
    rwa [Complex.ofReal_one] at this
  · refine ⟨fun s hs => ⟨hs.1, hs.2.trans hu₁.2⟩, fun s hs => ?_, strictMonoOn_id, continuousOn_id, fun s hs => ⟨?_, ?_⟩,
      fun s _ r _ _ => ?_⟩
    · show s ∈ p.I
      exact ⟨hs.1, hs.2.trans hu₁.2⟩
    · have h1 : 0 < (p.pos s).im := hup s hs
      show 0 < (p.pos s - x).im
      simpa using h1
    · exact sub_add_cancel _ _
    · show -θ * chi k + θ * chi k + chi k * p.arg s r = 0 + chi k * (p.arg s r + 0)
      ring

theorem ae_line_sided (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ u, (boundaryPassage k θ (b.line k x θ h)).gateArc u →
      Sided H (boundaryPassage k θ (b.line k x θ h)) u := by
  have := N42_1Fin.prob_law hk hb
  filter_upwards [ae_line_stage hk hb hw] with h ⟨X, τ, h1, h2, h3⟩ u hu
  exact line_sided h1 h3 hu

/-- Both lines of the gate pair have side charts on their gate arcs. -/
def SidedGates (k : ℝ) (g : GatePair) : Set HField :=
  {h | (∀ u, (g.first k h).gateArc u → Sided H (g.first k h) u) ∧ ∀ u, (g.second k h).gateArc u → Sided H (g.second k h) u}

theorem typical_sided (hk : flowing k) : Typical k (SidedGates k) := fun g hg => by
  obtain ⟨hv, -, hfa, hfb⟩ := hg
  filter_upwards [ae_line_sided hk hv (ready_of_free hk.1 hv hfa), ae_line_sided hk hv (ready_of_free hk.1 hv hfb)]
    with h h1 h2 using ⟨h1, h2⟩

/-- **The side charts at a visit carried by a gate chart.** -/
theorem sided_gate {O : Window} {C : GateChart} {a v : Passage} {s u₀ x : ℝ} (hC : C.good O)
    (hc : C.carries k a s v u₀)
    (hv : GoodLine v x) (hb : ∀ u, v.gateArc u → Sided H v u) : ∀ᶠ r in 𝓝 s, Sided (points O) a r := by
  obtain ⟨c0, -, c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨hg, I, hI, hIa, t, hts, ht1, ht2, ht3, ht4, ht5⟩ := hc
  have hcs : ContinuousAt t s := ht3.continuousAt hI
  have h1 : ∀ᶠ r in 𝓝 s, v.gateArc (t r) := hcs.eventually (by rw [hts]; exact gate_near hv hg)
  filter_upwards [h1, eventually_mem_nhds_iff.2 hI] with r hr hrI
  refine sided_carry (k := k) (V := points C.cap) (c := 0) C.cap.isOpen c1 c2 c3 c5 c6
    ⟨hIa, ht1, ht2, ht3, ht4, fun p hp q hq hpq => ?_⟩ hrI rfl (hb _ hr)
  rw [add_zero]; exact ht5 p hp q hq hpq

end IGBlueprint.Lib.N66_1Fin
