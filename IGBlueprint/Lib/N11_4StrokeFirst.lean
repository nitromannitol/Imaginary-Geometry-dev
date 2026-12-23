import IGBlueprint.Lib.N11_4Stroke
import IGBlueprint.Lib.N11_4GateMarkov
import IGBlueprint.Lib.N11_3FinMar

/-!
# Node 11.4: the first domain Markov identity of a stroke

Any version `L` of the continuation after the crossing is the chord law of the slit data at the
first hit of `w`: the hypothesis `hfirst` of `stroke_of_data`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N11_4Gate

theorem first_markov {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) (hl : d.w.legal)
    {F : BoxData} {N : ℕ} {H : ℝ} (hF : F.valid N H) (h0 : d.launch ∉ F.box.w) (hg : d.goal ∉ F.box.w)
    [IsFiniteMeasure (d.law k)] (L : Kernel Curve Curve) [IsFiniteKernel L]
    (h : splitW F d k = (((d.law k).restrict F.startEvent).map F.box.toW) ⊗ₘ L) :
    ∀ᵐ u ∂((d.law k).restrict F.startEvent).map F.box.toW,
      L u = (gateData k d F.box.w u).law k ∧ (gateData k d F.box.w u).good ∧
        (gateData k d F.box.w u).w.legal ∧ (gateData k d F.box.w u).launch = u.finish ∧
        (gateData k d F.box.w u).goal = d.goal := by
  have hE : F.box.valid := hF.1
  have hZ : IsClosed F.box.w := N11_3Fin.w_closed hE
  have hZH : F.box.w ⊆ half := fun p hp => hE.2.2 (image_mono (sep_subset _ _) hp)
  obtain ⟨L', hL', hmap, hae⟩ := gate_markov k hk d hd hd.1 F.box.w hZ hZH h0 hg
  haveI := hL'
  set A : Set Curve := {c | F.front c} with hA
  have mA : MeasurableSet A := (N11_3Fin.front_arcs hF).meas
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hE
  have mF : Measurable F.box.fromW := N11_3Fin.meas_fromW hE
  have hAfin : ∀ u ∈ A, u.finish ∈ F.box.w := fun u hu => hu.2.1
  have hpass : ∀ᵐ c ∂d.law k, c ∈ F.startEvent → c.through F.box.w ≠ c := by
    filter_upwards [N11_3Fin.ae_ends hk hd hl] with c hc hs he
    have : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    rw [show F.box.toW c = c from he, hc.2] at this
    exact hg this
  have hset : (d.law k).restrict F.startEvent =
      (d.law k).restrict ((fun c => c.through F.box.w) ⁻¹' A ∩ {c | c.through F.box.w ≠ c}) := by
    refine Measure.restrict_congr_set (eventuallyEq_set.2 ?_)
    filter_upwards [hpass] with c hc
    exact ⟨fun hs => ⟨hs, hc hs⟩, fun hs => hs.1⟩
  have hsplit : splitW F d k = (((d.law k).restrict F.startEvent).map F.box.toW) ⊗ₘ L' := by
    have := hmap A mA hAfin
    rw [← hset] at this
    exact this
  have hLL : ∀ᵐ u ∂((d.law k).restrict F.startEvent).map F.box.toW, L u = L' u :=
    Kernel.ae_eq_of_compProd_eq (h.symm.trans hsplit)
  have hac : ((d.law k).restrict F.startEvent).map F.box.toW ≪
      ((d.law k).restrict {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map
        (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    rw [hset]
    have hsub : (fun c : Curve => c.through F.box.w) ⁻¹' A ∩ {c : Curve | c.through F.box.w ≠ c} ⊆
        {c : Curve | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c} :=
      fun c hc => ⟨hAfin _ hc.1, hc.2⟩
    exact Measure.restrict_mono hsub le_rfl
  filter_upwards [hLL, hac.ae_le hae] with u h1 h2
  exact ⟨h1.trans h2.1, h2.2.1, h2.2.2.1 hl, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩

end IGBlueprint.Lib.N11_4
