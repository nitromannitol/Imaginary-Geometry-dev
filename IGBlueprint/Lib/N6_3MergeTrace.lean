import IGBlueprint.Lib.N6_3AfterContact
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N6_2

/-!
# Node 6.3: the trace of the second line after merging

IG.tex 2398-2403: `B` meets the chosen subarc of `A` and then merges with `A` to infinity, so
the trace of `B` is its part up to the contact together with the part of `A` from the contact
on. This file proves that statement for completed Loewner curves, from the merger isomorphisms
of node 5.2 at every contact (`N5_2.ae_agree`). The first line has infinite lifetime; the second
may be killed.

Loewner times are compared with the run times of the curves through the capacity clock
(`N5_2.capacityClock`, monotone, with `run (capacityClock t) = η t`), so no injectivity of the
Loewner curves is used; only the simplicity of the two completed curves is.

* `trace_ct_sub`: every point of a completed regular curve is `pole` or a Loewner point.
* `clock_pos_of_ne`: a completed curve with two distinct points has a positive clock.
* **`trace_after_merge`**: if `B` reaches the point `A.run rA` at run time `sB`, then the trace
  of `B` lies in `B.run '' [0, sB] ∪ A.run '' [rA, 1] ∪ {pole}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3MergeTrace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2

/-- **Points of a completed curve** are `pole` or Loewner points within the lifetime. -/
theorem trace_ct_sub {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) :
    (completedTrace η ζ).trace ⊆
      {p | p = pole ∨ ∃ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ ∧ p = pt (η σ)} := by
  rw [completedTrace_eq, trace_ofFun (continuousOn_ctFun hr)]
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.2.lt_or_eq with hlt | heq
  · induction ζ using ENNReal.recTopCoe with
    | top =>
      exact Or.inr ⟨(u / (1 - u)).toNNReal, le_top, ctFun_lt hlt⟩
    | coe z =>
      refine Or.inr ⟨min z (u / (1 - u)).toNNReal, ENNReal.coe_le_coe.2 (min_le_left _ _), ?_⟩
      exact ctFun_fin_lt η z hlt
  · rw [heq]
    induction ζ using ENNReal.recTopCoe with
    | top => exact Or.inl (ctFun_one η)
    | coe z => exact Or.inr ⟨z, le_rfl, ctFun_fin_one η z⟩

/-- **A completed curve with two distinct points has a positive clock.** -/
theorem clock_pos_of_ne {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) {a b : ℝ}
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
    (hne : (completedTrace η ζ).run a ≠ (completedTrace η ζ).run b) :
    0 < Curve.clock (rawOf (ctFun η ζ)) 1 := by
  rcases (N4_3Rep.clock_nonneg (rawOf (ctFun η ζ)) 1).lt_or_eq with h | h
  · exact h
  · exfalso
    have hF := continuousOn_ctFun hr
    have hconst (u : ℝ) (hu : u ∈ unitInterval) : ctFun η ζ u = ctFun η ζ 0 := by
      have h1 := N6_2.const_of_clock_one h.symm ⟨u, hu⟩
      have e1 : rawOf (ctFun η ζ) ⟨u, hu⟩ = ctFun η ζ u := N1_2.ofFun_spec hF ⟨u, hu⟩
      have e0 : rawOf (ctFun η ζ) 0 = ctFun η ζ ((0 : unitInterval) : ℝ) := N1_2.ofFun_spec hF 0
      rw [e1, e0, Set.Icc.coe_zero] at h1
      exact h1
    have htr : (completedTrace η ζ).trace ⊆ {ctFun η ζ 0} := by
      rw [completedTrace_eq, trace_ofFun hF]
      rintro _ ⟨u, hu, rfl⟩
      exact hconst u hu
    have h1 := htr ⟨a, ha, rfl⟩
    have h2 := htr ⟨b, hb, rfl⟩
    exact hne (h1.trans h2.symm)

/-- **The trace of the second line after merging.** Let `A` be a simple completed curve of
infinite lifetime and `B` a simple completed curve, with merger isomorphisms at every contact.
If `B` reaches the finite point `A.run rA` at run time `sB`, away from its start, then every point
of `B` lies on `B` up to `sB`, on `A` from `rA` on, or is `pole`. -/
theorem trace_after_merge {η₁ η₂ : ℝ≥0 → ℂ} {ζ₂ : ℝ≥0∞}
    (h₁ : Regular η₁ ⊤) (h₂ : Regular η₂ ζ₂)
    (hAs : (completedTrace η₁ ⊤).Simple) (hBs : (completedTrace η₂ ζ₂).Simple)
    (hag : ∀ s t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t →
      InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s η₂ ζ₂ t)
    {sB rA : ℝ} (hsB : sB ∈ unitInterval) (hrA : rA ∈ unitInterval)
    (hz : (completedTrace η₂ ζ₂).run sB = (completedTrace η₁ ⊤).run rA)
    (hzf : (completedTrace η₂ ζ₂).run sB ≠ pole)
    (hz0 : (completedTrace η₂ ζ₂).run sB ≠ (completedTrace η₂ ζ₂).run 0) :
    (completedTrace η₂ ζ₂).trace ⊆
      (completedTrace η₂ ζ₂).run '' Icc 0 sB ∪ (completedTrace η₁ ⊤).run '' Icc rA 1 ∪ {pole} := by
  set A := completedTrace η₁ ⊤ with hAdef
  set B := completedTrace η₂ ζ₂ with hBdef
  have hL₁ := clock_pos h₁
  have hL₂ : 0 < Curve.clock (rawOf (ctFun η₂ ζ₂)) 1 :=
    clock_pos_of_ne h₂ hsB ⟨le_rfl, zero_le_one⟩ hz0
  -- The contact point as Loewner points of both curves.
  have hzA : B.run sB ∈ A.trace := hz ▸ ⟨rA, hrA, rfl⟩
  obtain hpA | ⟨sA, -, hsA⟩ := trace_ct_sub h₁ hzA
  · exact absurd hpA hzf
  obtain hpB | ⟨tB, htB, htBe⟩ := trace_ct_sub h₂ (⟨sB, hsB, rfl⟩ : B.run sB ∈ B.trace)
  · exact absurd hpB hzf
  have hmeet : η₁ sA = η₂ tB := OnePoint.coe_injective (hsA.symm.trans htBe)
  -- The capacity clocks of the contact are the given run times.
  have hcA : (capacityClock η₁ ⊤ sA : ℝ) = rA := by
    have h := capacityClock_run h₁ hL₁ (t := sA) le_top
    exact hAs (capacityClock η₁ ⊤ sA).2 hrA (h.trans (hsA.symm.trans hz))
  have hcB : (capacityClock η₂ ζ₂ tB : ℝ) = sB := by
    have h := capacityClock_run h₂ hL₂ htB
    exact hBs (capacityClock η₂ ζ₂ tB).2 hsB (h.trans htBe.symm)
  intro q hq
  obtain hqp | ⟨σ, hσ, rfl⟩ := trace_ct_sub h₂ hq
  · exact Or.inr hqp
  rcases le_total σ tB with hle | hge
  · -- Before the contact: a point of `B` up to `sB`.
    refine Or.inl (Or.inl ⟨capacityClock η₂ ζ₂ σ, ⟨(capacityClock η₂ ζ₂ σ).2.1, ?_⟩,
      capacityClock_run h₂ hL₂ hσ⟩)
    rw [← hcB]
    exact capacityClock_mono η₂ ζ₂ hle
  · -- After the contact: a point of `A` from `rA` on.
    obtain ⟨σ', hσ', he⟩ := N6_3AfterContact.after_contact (hag sA tB htB hmeet) hσ hge
    refine Or.inl (Or.inr ⟨capacityClock η₁ ⊤ σ', ⟨?_, (capacityClock η₁ ⊤ σ').2.2⟩, ?_⟩)
    · rw [← hcA]
      exact capacityClock_mono η₁ ⊤ hσ'
    · rw [capacityClock_run h₁ hL₁ (t := σ') le_top, he]

end IGBlueprint.Lib.N6_3MergeTrace
