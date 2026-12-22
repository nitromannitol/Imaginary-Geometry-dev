import IGBlueprint.Lib.N17_1FinCrit

/-!
# Node 17.1: the pieces of the glued path

`piece_past`, `piece_future`: the piece in a gap is a piece of the past or the image of a piece of the future.
`chart_future`: the law in the image of a gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N16_1Fin (mob_dilation)

local notation "I" => unitInterval

variable {A B p f : Curve} {K : ℝ}

/-- The order of first visits passes to the image. -/
theorem first_map {f : Curve} {g : SphereMap} (hf : f.trace ⊆ closure half) (hg : ContinuousOn g (closure half))
    (hi : InjOn g (closure half)) {x y : Sph} (hx : x ∈ f.trace) (hy : y ∈ f.trace)
    (hlt : f.firstTime {x} < f.firstTime {y}) :
    (f.map g).firstTime {g x} < (f.map g).firstTime {g y} := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have e0 := N17_2Raw.part_map hK hf hg 0 1
  rw [StrongMarkov.part_zero_one'] at e0
  set R := N17_2Raw.piece (N17_2Chart.comp g f.rep hg fun u => hf (N17_2Chart.rep_mem_trace f u)) 0 1 with hR
  have hrun : ∀ s : I, R s = g (f.run s) := fun s => by
    show g (f.rep (projIcc 0 1 zero_le_one (0 + (1 - 0) * (s : ℝ)))) = _
    have e : (0 : ℝ) + (1 - 0) * s = s := by ring
    rw [e, projIcc_of_mem zero_le_one s.2, ← N17_2Chart.run_coe]
  have hin : ∀ s : ℝ, f.run s ∈ closure half := fun s => hf (N9_8.run_mem_trace f s)
  have hfst : ∀ z ∈ f.trace, ∃ s : I, (s : ℝ) = f.firstTime {z} ∧ R s = g z ∧ ∀ u, R u = g z → s ≤ u := by
    intro z hz
    obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hz
    refine ⟨⟨_, a1⟩, rfl, by rw [hrun]; exact congrArg g a2, fun u hu => ?_⟩
    rw [hrun] at hu
    exact Subtype.coe_le_coe.1 (N16_1Fin.firstTime_le u.2 (hi (hin _) (hf hz) hu))
  obtain ⟨s, s1, s2, s3⟩ := hfst x hx
  obtain ⟨t, t1, t2, t3⟩ := hfst y hy
  have hne : g x ≠ g y := fun he => hlt.ne (by rw [hi (hf hx) (hf hy) he])
  have hL : 0 < Curve.clock R 1 := N5_2.clock_pos_of_ne R (a := s) (b := t) (by rw [s2, t2]; exact hne)
  rw [e0, N15_1.firstTime_ofRaw hL s2 s3, N15_1.firstTime_ofRaw hL t2 t3]
  refine Subtype.coe_lt_coe.2 (lt_of_le_of_ne (N4_3Rep.Phi_mono R
    (Subtype.coe_le_coe.1 (by rw [s1, t1]; exact hlt.le))) fun he => hne ?_)
  rw [← s2, ← t2]
  exact N4_3Rep.eq_of_Phi_eq R hL he

/-- **The piece of the past.** -/
theorem piece_past (h : Fit A B p f) {C : Chamber} (hC : C.gap (escaping A) (alongRay .right)) :
    C.piece (p.join (glue (A, f))) = C.piece p := by
  obtain ⟨-, h1, h2, h3, -⟩ := h.past.2.2.order.2.2.2.2.2.2.2.1.1 C hC
  exact h.meet.left h1 h2 h3

/-- The points of the floor are not visited by the past before its end. -/
theorem floor_once (h : Fit A B p f) {x : Sph} (hx : x ∈ (alongRay .right).trace) (y : Curve) :
    Once p (undo (A, y) x) := by
  have hi := exists_inc h.past.1
  rw [N7_3Fin.alongRay_trace] at hx
  have hgap : ∀ t : ℝ, -1 ≤ t → t < 0 → Once p (realPt t) := fun t h1 h2 s _ he =>
    absurd (he ▸ N9_8.run_mem_trace p s) (h.past.2.1.gap t h1 h2)
  have hreal : ∀ s : ℝ, 0 ≤ s → Once p (undo (A, y) (realPt s)) := by
    intro s hs
    show Once p (incomingChart A (up (realPt s)))
    rw [up_real]
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add, hi.mark_one]; exact hgap _ le_rfl (by norm_num)
    · obtain ⟨t, h1, h2, h3, -⟩ := hi.real (s := s + 1) (by linarith)
      rw [h2]; exact hgap _ (h3 (by linarith)).le h1
  have h0 : Once p (undo (A, y) pole) := by
    rw [(undo_facts (a := (A, y)) h.past.1).2.2.2.2]; exact h.meet.once
  rcases hx with rfl | ⟨s, hs, rfl⟩
  · exact h0
  · refine hreal _ ?_
    have h1 : (0 : ℝ) ≤ 1 * s := hs
    linarith

/-- **The piece of the future.** -/
theorem piece_future (h : Fit A B p f) {D : Chamber} (hD : D.gap (wallB B) (alongRay .right)) (y : Curve) :
    (D.image (undo (A, y))).piece (p.join (glue (A, f))) = glue (A, D.piece f) := by
  obtain ⟨-, h1, h2, h3, -⟩ := h.fut.order.2.2.2.2.2.2.2.1.1 D hD
  obtain ⟨u1, u2, -⟩ := undo_facts (a := (A, y)) h.past.1
  have ht := glue_trace h.past.1 h.half y
  have hsub : (D.piece f).trace ⊆ closure half := by
    obtain ⟨a1, -⟩ := N17_2Step.firstTime_spec h1
    obtain ⟨b1, -⟩ := N17_2Step.firstTime_spec h2
    show (f.part _ _).trace ⊆ _
    rw [N15_1.trace_part f a1.1 (show f.firstTime {D.enter} ≤ f.firstTime {D.leave} from h3.le) b1.2]
    rintro _ ⟨s, -, rfl⟩
    exact h.half (N9_8.run_mem_trace f s)
  have h4 := h.meet.right (x := undo (A, y) D.enter) (y := undo (A, y) D.leave)
    (ht ▸ mem_image_of_mem _ h1) (ht ▸ mem_image_of_mem _ h2) (floor_once h hD.2.2.2.1.2.1 y)
    (floor_once h hD.2.2.2.1.1 y)
    (by rw [glue_undo h.past.1 h.half y]; exact first_map h.half u1 u2 h1 h2 h3)
  refine (show (D.image (undo (A, y))).piece (p.join (glue (A, f))) = _ from h4).trans ?_
  rw [glue_undo h.past.1 h.half y, glue_undo h.past.1 hsub y]
  exact between_map h.half u1 u2 h1 h2 h3

/-- **The law in the image of a gap.** -/
theorem chart_future (hK : 0 < K) (hA : landed A) {D : Chamber} (hm : D.marked) (hU : D.U ⊆ half) (y : Curve) :
    (inChart D.chart (critical K)).map (fun c => glue (A, c)) =
      inChart (D.image (undo (A, y))).chart (critical K) := by
  have hi := exists_inc hA
  obtain ⟨u1, u2, u3, -⟩ := undo_facts (a := (A, y)) hA
  have hD : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hm
  have hpd : pole ∉ onSphere (incident A (-1)).dom := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hu : StripChart (undo (A, y)) (incomingChart A '' half) (undo (A, y) (pt 0)) (undo (A, y) pole) := by
    have h1 := N17_2Comp.stripChart_comp hpd hi.strip strip_up Subset.rfl
    refine ⟨⟨h1.1.1, rfl, rfl⟩, h1.2⟩
  have hpd' : pole ∉ incomingChart A '' half := by
    rw [hi.strip.1.1.1.2.2.1.image_eq]; exact hpd
  have h2 : StripChart (undo (A, y) ∘ D.chart) (D.image (undo (A, y))).U (D.image (undo (A, y))).enter
      (D.image (undo (A, y))).leave := N17_2Comp.stripChart_comp hpd' hu hD hU
  have h3 : StripChart (D.image (undo (A, y))).chart (D.image (undo (A, y))).U (D.image (undo (A, y))).enter
      (D.image (undo (A, y))).leave :=
    Classical.epsilon_spec (p := fun g => StripChart g (D.image (undo (A, y))).U (D.image (undo (A, y))).enter
      (D.image (undo (A, y))).leave) ⟨_, h2⟩
  have hpU : pole ∉ (D.image (undo (A, y))).U := by
    rintro ⟨z, hz, he⟩
    have h4 := hi.strip.1.1.1.2.2.1.mapsTo (up_half (hU hz))
    exact hpd (he ▸ h4)
  obtain ⟨β, hβ, he⟩ := N17_2Chart.stripChart_unique hpU h3 h2
  have ho : (Word.adjacent (crit K) (crit K)).ordered := N3_2.ordered_adj _ _
  have hcomp : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hdc : Continuous (dilation β) := N61_1.continuous_dilation hβ.ne'
  have hDm : MapsTo D.chart (closure half) (closure half) := fun w hw => by
    have := hD.1.1.2.image_closure (mem_image_of_mem D.chart hw)
    rw [hD.1.1.1.2.2.1.image_eq] at this
    exact closure_mono hU this
  have hae : ∀ᵐ c ∂critical K, c.trace ⊆ closure half := N3_2.ae_trace hK ho
  have hg : Measurable fun c : Curve => glue (A, c) := measurable_glue.comp measurable_prodMk_left
  have m1 : AEMeasurable (fun c : Curve => c.map D.chart) (critical K) :=
    N14_1.aemeasurable_map_chordal hK ho hD.1.1.2
  have m2 : AEMeasurable (fun c : Curve => c.map (undo (A, y) ∘ D.chart)) (critical K) :=
    N14_1.aemeasurable_map_chordal hK ho h2.1.1.2
  have hdil : (critical K).map (fun c => c.map (dilation β)) = critical K := N16_1Fin.adj_dil hK hβ
  have e1 : (inChart D.chart (critical K)).map (fun c => glue (A, c)) =
      (critical K).map fun c => c.map (undo (A, y) ∘ D.chart) := by
    unfold inChart
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable m1]
    refine Measure.map_congr ?_
    filter_upwards [hae] with c hc
    have ht : (c.map D.chart).trace ⊆ closure half := by
      rw [N6_4Fin.trace_map_on hcomp hc hD.1.1.2]
      rintro _ ⟨z, hz, rfl⟩; exact hDm (hc hz)
    show glue (A, c.map D.chart) = _
    rw [glue_undo hA ht y]
    exact N17_2Chart.map_map hcomp hcomp hc hD.1.1.2 hDm u1
  have e2 : inChart (D.image (undo (A, y))).chart (critical K) =
      ((critical K).map fun c => c.map (dilation β)).map fun c => c.map (undo (A, y) ∘ D.chart) := by
    unfold inChart
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hdil]; exact m2) (N61_1.measurable_cmap hdc).aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hae] with c hc
    show c.map _ = (c.map (dilation β)).map _
    rw [N17_2Chart.map_map hcomp hcomp hc hdc.continuousOn (mob_dilation hβ).closed h2.1.1.2]
    exact N17_2Chart.map_congr hc he
  rw [e1, e2, hdil]

end IGBlueprint.Lib.N17_1Fin
