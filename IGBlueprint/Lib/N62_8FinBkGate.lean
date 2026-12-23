import IGBlueprint.Lib.N62_8FinBkLine

/-!
# Node 62.8: the flow line heights at a visit carried by a gate chart

`typical_banked`: almost surely both lines of a gate pair have the flow line heights on all gate arcs.
`banked_gate`: so has a passage near a visit which is carried by a gate chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N27_5Fin

variable {k : ℝ}

/-- Both lines of the gate pair have the flow line heights on their gate arcs. -/
def BankGates (k : ℝ) (g : GatePair) : Set HField :=
  {h | (∀ u, (g.first k h).gateArc u → Banked k h (g.first k h) u) ∧
    ∀ u, (g.second k h).gateArc u → Banked k h (g.second k h) u}

theorem typical_banked (hk : flowing k) : Typical k (BankGates k) := fun g hg => by
  obtain ⟨hv, -, hfa, hfb⟩ := hg
  filter_upwards [ae_line_banked hk hv (ready_of_free hk.1 hv hfa), ae_line_banked hk hv (ready_of_free hk.1 hv hfb)]
    with h h1 h2 using ⟨h1, h2⟩

theorem gate_near {v : Passage} {x u : ℝ} (hv : GoodLine v x) (hu : v.gateArc u) : ∀ᶠ r in 𝓝 u, v.gateArc r := by
  obtain ⟨⟨Γ, ζ, τ, R⟩, -, -⟩ := hv
  obtain ⟨S, hS1, hS2, hS3⟩ := R.arc_up hu
  obtain ⟨u₁, hu₁, hτ⟩ := R.surj S hS2
  have hlt : u < u₁ := (R.mono.lt_iff_lt ⟨hu.1.le, hu.2.1⟩ hu₁).1 (hτ ▸ hS1)
  filter_upwards [Ioo_mem_nhds hu.1 hlt] with r hr
  have hsub : Icc 0 r ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt (hr.2.trans hu₁.2)⟩
  refine ⟨hr.1, hr.2.trans hu₁.2, R.posInj.mono hsub, fun s hs => ?_⟩
  have hs' := hsub (Ioc_subset_Icc_self hs)
  rw [R.pos s hs']
  refine hS3 _ ⟨?_, ?_⟩
  · have := R.mono ⟨le_rfl, one_pos⟩ hs' hs.1
    rwa [R.zero] at this
  · rw [← hτ]; exact (R.mono hs' hu₁ (hs.2.trans_lt hr.2)).le

/-- **The flow line heights at a visit carried by a gate chart.** -/
theorem banked_gate {O : Window} {h : Fld O} {H' : HField} {C : GateChart} {a v : Passage} {s u₀ x : ℝ} (hC : C.good O)
    (hf : coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H') (hc : C.carries k a s v u₀)
    (hv : GoodLine v x) (hb : ∀ u, v.gateArc u → Banked k H' v u) : ∀ᶠ r in 𝓝 s, Banked k h a r := by
  obtain ⟨c0, -, c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨hg, I, hI, hIa, t, hts, ht1, ht2, ht3, ht4, ht5⟩ := hc
  have hcs : ContinuousAt t s := ht3.continuousAt hI
  have h1 : ∀ᶠ r in 𝓝 s, v.gateArc (t r) := hcs.eventually (by rw [hts]; exact gate_near hv hg)
  filter_upwards [h1, eventually_mem_nhds_iff.2 hI] with r hr hrI
  refine banked_carry (V := C.cap) (W := hWin) (c := 0) c0 c1 c2 c3 c4.1 c5 c6 ?_
    ⟨hIa, ht1, ht2, ht3, ht4, fun p hp q hq hpq => ?_⟩ hrI rfl (hb _ hr)
  · rw [N25_2Pin.shift_zero]; exact hf.symm
  · rw [add_zero]; exact ht5 p hp q hq hpq

end IGBlueprint.Lib.N62_8Fin
