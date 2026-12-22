import IGBlueprint.Lib.N8_2FinCong
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 8.2: values from two states with the same word

`val_near`: if the payoffs after the same continuation differ by at most `ε`, the values differ by at
most `ε`. `dist_arc_le`: the distance of two arcs with the same continuation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts Emb map_facts)
open IGBlueprint.Lib.N3_2 (fillChart)

/-- The curves that continue a pass. -/
def Cont (c : Curve) : Prop := c.trace ⊆ closure half ∧ c.start = pt 0

/-- The word is met by a pass. -/
def Met (k : ℝ) (s : Side) (w : Word) : Prop := ∃ (u : Wall) (z : St), Inv k s u z ∧ z.2.1 = w

/-- The chart of the state starts at the end of the arc. -/
def Tipped (x : St) : Prop := x.1.finish = ch x (pt 0)

variable {k : ℝ} {s : Side}

theorem Cont.join {a c : Curve} (ha : Cont a) (hc : Cont c) {Z : SphereMap}
    (hZc : ContinuousOn Z (closure half)) (hZm : MapsTo Z (closure half) (closure half))
    (h : a.finish = Z (pt 0)) : Cont (a.join (c.map Z)) := by
  have h1 := map_facts hc.1 hZc
  have h2 : a.finish = (c.map Z).start := by rw [h1.1, hc.2, h]
  refine ⟨?_, by rw [N42_1Fin.start_join h2, ha.2]⟩
  rw [N7_3Fin.trace_join h2, h1.2.2]
  exact union_subset ha.1 ((image_mono hc.1).trans hZm.image_subset)

/-- The arc after two pieces. -/
theorem arc_arc {x : St} (hx : Tipped x) {a c : Curve} (ha : Cont a) (hc : Cont c) {Z : SphereMap}
    (hZc : ContinuousOn Z (closure half)) (hZm : MapsTo Z (closure half) (closure half))
    (h : a.finish = Z (pt 0)) (w : Word) :
    arcOf (arcOf x a, w, bk (fillChart x.2.2 ∘ Z)) c = arcOf x (a.join (c.map Z)) := by
  have hcx := ch_cont x
  have hcZ : ContinuousOn (ch x ∘ Z) (closure half) := hcx.comp hZc hZm
  have h1 := map_facts hc.1 hZc
  have h2 : a.finish = (c.map Z).start := by rw [h1.1, hc.2, h]
  have hs1 : (c.map Z).trace ⊆ closure half := by
    rw [h1.2.2]
    exact (image_mono hc.1).trans hZm.image_subset
  have h3 := map_facts ha.1 hcx
  have h4 := map_facts hs1 hcx
  have e1 : c.map (fillChart (bk (fillChart x.2.2 ∘ Z))) = (c.map Z).map (ch x) := by
    refine (N17_2Chart.map_congr hc.1 (fill_bk hcZ)).trans ?_
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc.1 hZc
      hZm hcx).symm
  show (x.1.join (a.map (ch x))).join (c.map (fillChart (bk (fillChart x.2.2 ∘ Z)))) =
    x.1.join ((a.join (c.map Z)).map (ch x))
  rw [e1, map_join' h2 ha.1 hs1 hcx, join_assoc']
  · rw [h3.1, ha.2]
    exact hx
  · rw [h3.2.1, h4.1, h2]

theorem tipped_next {x : St} (hx : Tipped x) {a : Curve} (ha : Cont a) {Z : SphereMap}
    (hZc : ContinuousOn Z (closure half)) (hZm : MapsTo Z (closure half) (closure half))
    (h : a.finish = Z (pt 0)) (w : Word) :
    Tipped (arcOf x a, w, bk (fillChart x.2.2 ∘ Z)) := by
  have hcx := ch_cont x
  have h3 := map_facts ha.1 hcx
  have h0 : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl
  show (x.1.join (a.map (ch x))).finish = fillChart (bk (fillChart x.2.2 ∘ Z)) (pt 0)
  rw [N42_1Fin.finish_join (by rw [h3.1, ha.2]; exact hx), h3.2.1, h]
  exact (fill_bk (hcx.comp hZc hZm) h0).symm

theorem emb_translate (y : ℝ) : Emb (translate (y : ℂ)) := by
  rw [N7_3Fin.translate_eq]
  exact Emb.aff one_pos y

theorem cont_line (y : ℝ) : Cont (linePiece 0 y) := by
  rw [N7_3Fin.linePiece_eq]
  refine ⟨?_, ?_⟩
  · rw [N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact N7_3Fin.realPt_mem _
  · rw [N4_3Rep.start_ofRaw]
    show realPt (((0 : unitInterval) : ℝ) * y) = pt 0
    simp [realPt]

theorem finish_line (y : ℝ) : (linePiece 0 y).finish = translate (y : ℂ) (pt 0) := by
  rw [N7_3Fin.linePiece_eq, N4_3Rep.finish_ofRaw]
  show realPt (((1 : unitInterval) : ℝ) * y) = pt (0 + (y : ℂ))
  simp [realPt]

/-- **Values from two states with the same word.** -/
theorem val_near (hk : ordinary k) (hF : AeFit k s) {ε : ℝ≥0∞} (n : ℕ) :
    ∀ {Φ Φ' : Curve → ℝ≥0∞} {x y : St}, x.2.1 = y.2.1 → Met k s x.2.1 → Tipped x → Tipped y →
      (∀ c, Cont c → Φ (arcOf x c) ≤ Φ' (arcOf y c) + ε) → val k s Φ n x ≤ val k s Φ' n y + ε := by
  induction n with
  | zero => intros; exact zero_le
  | succ n ih =>
    intro Φ Φ' x y hw hM hx hy h
    obtain ⟨u, z, hz, hzw⟩ := id hM
    -- one more piece from both states
    have key : ∀ {a : Curve} {Z : SphereMap} {w : Word}, Cont a → Emb Z → a.finish = Z (pt 0) →
        Met k s w → val k s Φ n (arcOf x a, w, bk (fillChart x.2.2 ∘ Z)) ≤
          val k s Φ' n (arcOf y a, w, bk (fillChart y.2.2 ∘ Z)) + ε := by
      intro a Z w ha hZ hf hmw
      refine ih rfl hmw (tipped_next hx ha hZ.cont hZ.maps hf w) (tipped_next hy ha hZ.cont hZ.maps hf w) fun c hc => ?_
      rw [arc_arc hx ha hc hZ.cont hZ.maps hf, arc_arc hy ha hc hZ.cont hZ.maps hf]
      exact h _ (ha.join hc hZ.cont hZ.maps hf)
    unfold val
    rw [← hw]
    by_cases hr : x.2.1.ready
    · rw [ite_eq_left hr, ite_eq_left hr]
      have : IsProbabilityMeasure (chordal k x.2.1) := StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
      calc ∫⁻ c, outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1
          ≤ ∫⁻ c, (outS Φ' (val k s Φ' n) y (rdr k x.2.1 c) + ε) ∂chordal k x.2.1 := by
            refine lintegral_mono_ae ?_
            have hfit := ae_fit hF hk hz (by rw [hzw]; exact hr)
            rw [hzw] at hfit
            filter_upwards [hfit] with c hc
            obtain ⟨h1, h2, h3⟩ := hc
            set a := rdr k x.2.1 c
            have hca : Cont a.path := ⟨h3.walk.sub, h3.walk.start⟩
            unfold outS
            by_cases hl : a.life = ⊤
            · rw [ite_eq_left hl, ite_eq_left hl]
              exact h _ hca
            · rw [ite_eq_right hl, ite_eq_right hl]
              obtain ⟨xa, Sa, -, -⟩ := h3.stop_at (lt_top_iff_ne_top.2 hl)
              have h4 := inv_act hz (a := a) (by rw [hzw]; exact h3) hl
              have h5 := key hca Sa.emb (by rw [Sa.fin, Sa.zero])
                (w := a.reword x.2.1 a.life.toNNReal) ⟨u, _, h4, by
                  show a.reword z.2.1 _ = _
                  rw [hzw]⟩
              unfold actS
              rw [← hw]
              exact h5
        _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    · rw [ite_eq_right hr, ite_eq_right hr]
      by_cases hE : sit s x.2.1 = ∅
      · rw [ite_eq_left hE, ite_eq_left hE]
        exact h _ ⟨(N7_3Fin.last_alongRay s).walk.sub, (N7_3Fin.last_alongRay s).walk.start⟩
      · rw [ite_eq_right hE, ite_eq_right hE]
        obtain ⟨hp, h4⟩ := inv_con hk hz (by rw [hzw]; exact hr) (by rw [hzw]; exact hE)
        have h5 := key (cont_line (nxt s x.2.1)) (emb_translate (nxt s x.2.1))
          (finish_line (nxt s x.2.1))
          (w := x.2.1.atNewRoot k (nxt s x.2.1))
          ⟨u, _, h4, by show z.2.1.atNewRoot k (nxt s z.2.1) = _; rw [hzw]⟩
        unfold conS
        rw [← hw]
        exact h5

/-! ### Distances -/

section Dist

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem dist_map_le {f g : SphereMap} (hf : ContinuousOn f (closure half))
    (hg : ContinuousOn g (closure half)) {c : Curve} (hc : c.trace ⊆ closure half) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ closure half, dist (f p) (g p) ≤ δ) : dist (c.map f) (c.map g) ≤ Real.pi / 2 * δ := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [N17_2Chart.map_eq hK hc hf, N17_2Chart.map_eq hK hc hg, CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (ContinuousMap.dist_le hδ).2 fun u => h _ (hc (N17_2Chart.rep_mem_trace _ u))

/-- **The distance of two arcs with the same continuation.** -/
theorem dist_arc_le {x y : St} (hx : Tipped x) (hy : Tipped y) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ closure half, dist (ch x p) (ch y p) ≤ δ) {c : Curve} (hc : Cont c) :
    dist (arcOf x c) (arcOf y c) ≤ max (dist x.1 y.1) (Real.pi / 2 * δ) := by
  have h1 := map_facts hc.1 (ch_cont x)
  have h2 := map_facts hc.1 (ch_cont y)
  refine (CurveMeas.dist_join_le ?_ ?_).trans (max_le_max le_rfl
    (dist_map_le (ch_cont x) (ch_cont y) hc.1 hδ h))
  · exact hx.trans (by rw [← hc.2]; exact h1.1.symm)
  · exact hy.trans (by rw [← hc.2]; exact h2.1.symm)

end Dist

end IGBlueprint.Lib.N8_2Fin
