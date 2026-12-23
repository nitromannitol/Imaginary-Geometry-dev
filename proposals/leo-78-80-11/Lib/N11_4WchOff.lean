import IGBlueprint.Lib.N11_4PokRed
import IGBlueprint.Lib.N14_1FinTrcFwdGte
import IGBlueprint.Lib.N9_4FinMirB
import IGBlueprint.Lib.N8_2Wall

/-!
# Node 11.4, `WallChange`: the redrawn chord does not touch its walls

`law_inside`: a chord whose weights are everywhere at least `avoid k` stays in its region between its ends. `front_stage`: for almost every
departure `u` of a chord between two shields, the path is the image of a part of a stage, and it stays in the region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Wch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_3Fin

variable {k : ℝ}

theorem avoid_nonpos (hk : ordinary k) : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]

theorem one_cum {w : Word} {s : Side} {x v r : ℝ} (h : w.atSide s = [(x, v)]) (hv : v ≤ 0) : v ≤ w.cum s r := by
  rw [show w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum from
    N8_2Wall.sum_get (w.atSide s) fun p => if |p.1| ≤ r then p.2 else 0, h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs
  · exact le_rfl
  · exact hv

/-- The weights of the rest of the chord between two shields. -/
theorem rest_cum (hk : ordinary k) (c : Stage) (t : ℝ≥0) (s : Side) (r : ℝ) :
    avoid k ≤ (c.reword (.adjacent (avoid k) (avoid k)) t).cum s r := by
  cases s
  · exact one_cum (x := c.toDrive.left (.adjacent (avoid k) (avoid k)) ⟨0, Nat.one_pos⟩ t - c.W t) (by rfl) (avoid_nonpos hk)
  · exact one_cum (x := c.toDrive.right (.adjacent (avoid k) (avoid k)) ⟨0, Nat.one_pos⟩ t - c.W t) (by rfl) (avoid_nonpos hk)

/-- A chord with weights at least `avoid k` does not touch the line. -/
theorem ae_inside (hk : ordinary k) {w : Word} (hr : w.ready) (hl : w.legal) (hc : ∀ s r, 0 ≤ r → avoid k ≤ w.cum s r) :
    ∀ᵐ c ∂chordal k w, c.trace ⊆ insert (pt 0) (insert pole half) := by
  filter_upwards [N9_4Fin.stage_mir hk (s := .left) hr (hc _), N9_4Fin.stage_mir hk (s := .right) hr (hc _),
    N14_1FinTrcFwd.ae_path hk hr hl] with c h1 h2 h3
  have o1 := h1.2.1.off
  have o2 := h2.2.1.off
  rw [h1.1] at o1
  rw [h2.1] at o2
  intro q hq
  rcases N14_1FinTrcFwd.half_cases (h3.1 hq) with h | h | ⟨x, rfl⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · rcases lt_trichotomy x 0 with h | h | h
    · exact absurd ⟨x, show 0 < (-1 : ℝ) * x by linarith, rfl⟩ (disjoint_left.1 o2 hq)
    · left; rw [h]; show pt ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero]
    · exact absurd ⟨x, show 0 < (1 : ℝ) * x by linarith, rfl⟩ (disjoint_left.1 o1 hq)

theorem law_inside (hk : ordinary k) {d : ChordData} (hd : d.good) (hl : d.w.legal) (hc : ∀ s r, 0 ≤ r → avoid k ≤ d.w.cum s r) :
    ∀ᵐ c ∂d.law k, c.trace ⊆ insert d.launch (insert d.goal d.region) := by
  have hf : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (N11_3Fin.ae_trace_half hk hd.1)
  have : IsProbabilityMeasure (chordal k d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  show ∀ᵐ c ∂(chordal k d.w).map (fun c => c.map d.f), _
  refine AeFactor.ae_map_of_aemeasurable hf ?_
  filter_upwards [ae_inside hk hd.1 hl hc, N11_3Fin.ae_trace_half hk hd.1] with c h1 h2
  rw [N62_6Fin.trace_map' (hd.2.1.2.mono h2)]
  rintro _ ⟨q, hq, rfl⟩
  rcases h1 hq with rfl | rfl | h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨q, h, rfl⟩)

/-- **Almost every departure of a chord which does not touch its walls.** -/
theorem front_stage (hk : ordinary k) {d₀ : ChordData} (good : d₀.good) (hleg : d₀.w.legal)
    (hl : d₀.launch = pt 0) (hg : d₀.goal = pole) (hc : ∀ s r, 0 ≤ r → avoid k ≤ d₀.w.cum s r) {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) :
    ∀ᵐ u ∂fr k J₀ d₀ D₀, (sd k J₀ d₀ D₀ u).good ∧ (sd k J₀ d₀ D₀ u).w.legal ∧
      StageOf d₀.w (gateBack k (dz J₀ d₀ D₀) (box₀ J₀).box.w u) ∧
      (gateBack k (dz J₀ d₀ D₀) (box₀ J₀).box.w u).trace ⊆ closure half ∧
      (gateBack k (dz J₀ d₀ D₀) (box₀ J₀).box.w u).map (dz J₀ d₀ D₀).f = u ∧
      u.trace ⊆ insert (dz J₀ d₀ D₀).launch (insert (dz J₀ d₀ D₀).goal (dz J₀ d₀ D₀).region) := by
  set dd : ChordData := dz J₀ d₀ D₀ with hdd
  set F : BoxData := box₀ J₀ with hF
  have hV : N11_4R.boxValid F J₀.N J₀.H := (ok₀.models.midBox J₀.i).valid
  have hEb : F.box.valid := hV.1
  have dgood : dd.good := good_zoom good _ _
  have hlaunch : dd.launch = pt 0 := by
    show dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.launch = pt 0
    rw [hl]
    show pt (((Real.exp (-(J₀.e.sign * h₀ J₀ D₀)) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  have hgoal : dd.goal = pole := by
    show dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.goal = pole
    rw [hg]
    rfl
  have h0w : dd.launch ∉ F.box.w := by
    rw [hlaunch]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hEb.2.2 ⟨z, hz, h⟩)
  have hgw : dd.goal ∉ F.box.w := by
    rw [hgoal]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hEb.2.2 ⟨z, hz, h⟩)
  have hZ : IsClosed F.box.w := N11_3Fin.w_closed hEb
  have hZH : F.box.w ⊆ half := fun q hq => hEb.2.2 (image_mono (sep_subset _ _) hq)
  obtain ⟨L', -, -, hae⟩ := gate_markov_stage k hk dd dgood dgood.1 F.box.w hZ hZH h0w hgw
  have hArcs : N11_3Fin.Arcs F.box.w {c | F.front c} := front_arcsR hV
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hEb
  have hpass : ∀ᵐ c ∂dd.law k, c ∈ F.startEvent → c.through F.box.w ≠ c := by
    filter_upwards [N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)] with c hc hs he
    have : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    rw [show F.box.toW c = c from he, hc.2] at this
    exact hgw this
  have hac : fr k J₀ d₀ D₀ ≪ ((dd.law k).restrict
      {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    have hset : (dd.law k).restrict F.startEvent =
        (dd.law k).restrict (F.startEvent ∩ {c | c.through F.box.w ≠ c}) := by
      refine Measure.restrict_congr_set (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hpass] with c hc
      exact ⟨fun hs => ⟨hs, hc hs⟩, fun hs => hs.1⟩
    change (dd.law k).restrict F.startEvent ≤ _
    rw [hset]
    have hsub : F.startEvent ∩ {c : Curve | c.through F.box.w ≠ c} ⊆
        {c : Curve | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c} :=
      fun c hc => ⟨(show F.front (F.box.toW c) from hc.1).2.1, hc.2⟩
    exact Measure.restrict_mono hsub le_rfl
  have hins : ∀ᵐ u ∂fr k J₀ d₀ D₀, u.trace ⊆ insert dd.launch (insert dd.goal dd.region) := by
    have : IsProbabilityMeasure (dd.law k) := law_prob hk dgood
    refine AeFactor.ae_map_of_ae mW ?_
    filter_upwards [ae_restrict_of_ae (law_inside hk dgood hleg hc)] with c h1
    exact (N14_1FinTrcFwd.thr_sub c F.box.w).trans h1
  filter_upwards [hac.ae_le hae, hins] with u hu hiu
  obtain ⟨⟨-, ugood, uleg, -, -, -, -⟩, hst, huy, hyc⟩ := hu
  rw [N14_4.mapOnTrace_apply hyc] at huy
  exact ⟨good_zoom ugood _ _, uleg hleg, hst, hyc, huy, hiu⟩

end IGBlueprint.Lib.N11_4Wch
