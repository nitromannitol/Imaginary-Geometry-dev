import IGBlueprint.Lib.N7_4FinAT
import IGBlueprint.Lib.N9_4FinCnjB

/-!
# Node 7.4: the last region is the region between the shields

`last_mean`: the line of the last region, sent back to the half-plane, is a critical chord in the composed
chart `f ∘ exchange ∘ g ∘ exchange`. `btw_redraw`: the redraw in any chart of the region between the shields.
`bank_*`: the banks of the composed chart are the two shields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N9_4Fin (Btw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {q : Profile} {f g : SphereMap}

/-! ### The profile without walls -/

theorem zp_valid {o : Option Side} {r : ℝ} (h : o ≠ none → -2 < r) : (ZP o r).valid := ⟨fun _ => N9_4Fin.zero_valid, h⟩

theorem const_top (x : ℝ) : (Wall.constant x).top = x := by
  rw [top_eq]; simp [Wall.constant]

theorem zp_ends (o : Option Side) (r : ℝ) : (ZP o r).endsOK := fun _ _ => by
  constructor
  · exact le_rfl
  · show 0 ≤ (Wall.constant 0).top
    rw [const_top]

theorem zp_turned (o : Option Side) (r : ℝ) : (ZP o r).turned = ZP (o.map Side.opp) r := by
  have h : (Wall.constant 0).flip = Wall.constant 0 := by
    rw [flip_eq N9_4Fin.zero_valid, const_top]
    simp [Wall.constant]
  show (⟨fun s => (Wall.constant 0).flip, o.map Side.opp, r⟩ : Profile) = _
  rw [h]; rfl

theorem weight_low (hk : ordinary k) (hq : q.valid) (d : Side) : -2 < q.redrawWeight k d := by
  unfold Profile.redrawWeight
  split_ifs with h
  · exact N9_3Fin.avoid_low hk
  · exact hq.2 fun h' => h (Or.inl h')

/-- **Without walls the restricted law is the law of the redraw.** -/
theorem zp_restricted (hk : ordinary k) (hq : q.valid) : (ZP q.one q.r).restricted k =
    adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right) := by
  have hw : ∀ (g : ℝ → ℝ), g 0 = 0 → ∀ d, (ZP q.one q.r).wallWeights k g d = [(0, q.redrawWeight k d)] := fun g hg d => by
    unfold Profile.wallWeights Profile.redrawWeight
    have hr : (ZP q.one q.r).required d ↔ q.required d := Iff.rfl
    by_cases h : q.required d
    · rw [ite_eq_left (hr.2 h), ite_eq_left h]
      show [((0 : ℝ), avoid k + g 0)] = _
      rw [hg, add_zero]
    · rw [ite_eq_right (fun h' => h (hr.1 h')), ite_eq_right h]; rfl
  have h1 : (ZP q.one q.r).actual k = .adjacent (q.redrawWeight k .left) (q.redrawWeight k .right) := by
    unfold Profile.actual Profile.wordFor
    rw [hw id rfl, hw id rfl]; rfl
  have h2 : (ZP q.one q.r).protectedWord k = .adjacent (q.redrawWeight k .left) (q.redrawWeight k .right) := by
    unfold Profile.protectedWord Profile.wordFor
    rw [hw abs abs_zero, hw abs abs_zero]; rfl
  obtain ⟨-, h3, -⟩ := IGBlueprint.n7_2 k (ZP q.one q.r) hk (zp_valid hq.2)
  have h4 : (ZP q.one q.r).reference k = (chordal k ((ZP q.one q.r).actual k)) := by
    unfold Profile.reference
    rw [h1, h2]
  rw [h4] at h3
  unfold Profile.restricted
  have h5 : ∀ᵐ c ∂chordal k ((ZP q.one q.r).actual k), c ∈ {c | (ZP q.one q.r).avoids c} := h3.mono fun c hc => hc.1.2.2
  rw [Measure.restrict_eq_self_of_ae_mem h5, h1]
  rfl

/-! ### The line in the last region -/

/-- The composed chart. -/
def Uc (f g : SphereMap) : SphereMap := f ∘ (exchange ∘ g ∘ exchange)

theorem uc_emb (hf : Emb f) (hg : Emb g) (h0 : g (pt 0) = pt 0) : Emb (Uc f g) := hf.comp (emb_conj hg h0)

theorem uc_zero (hf : f (pt 0) = pt 0) (hg : Emb g) : Uc f g (pt 0) = pt 0 := by
  show f (exchange (g (exchange (pt 0)))) = _
  rw [N7_1C.exchange_zero, hg.inf, N17_2Ends.exchange_pole, hf]

theorem adj_facts (hk : ordinary k) (hq : q.valid) :
    IsProbabilityMeasure (adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)) ∧
      ∀ᵐ c ∂adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right), c.trace ⊆ closure half :=
  ⟨StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj _ _),
    (N3_2.good_adjacent hk (weight_low hk hq _) (weight_low hk hq _)).mono fun _ hc => hc.2.2.2⟩

/-- **The line of the last region, sent back.** -/
theorem last_mean (hk : ordinary k) (hq : q.valid) : ∃ a : ℝ≥0, ∀ f g : SphereMap, Emb f → Emb g →
    g (pt 0) = pt 0 → ∀ H : Curve → ℝ≥0∞, Measurable H →
    ∫⁻ m, H (imgB (bk f, changeEnds (m.map g))) ∂(ZP (q.one.map Side.opp) q.r).restricted k =
      a * ∫⁻ c, H c ∂inChart (Uc f g) (adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)) := by
  have ho : (q.one.map Side.opp).map Side.opp = q.one := by
    rcases q.one with _ | d
    · rfl
    · cases d <;> rfl
  have hv : (ZP (q.one.map Side.opp) q.r).valid := zp_valid fun h => hq.2 fun h' => h (by rw [h']; rfl)
  have ht : (ZP (q.one.map Side.opp) q.r).turned = ZP q.one q.r := by rw [zp_turned, ho]
  obtain ⟨a, -, ha⟩ := rev_restricted hk hv (zp_ends _ _) (by rw [ht]; exact zp_valid hq.2)
    (by rw [ht]; exact zp_ends _ _)
  rw [ht, zp_restricted hk hq] at ha
  refine ⟨a, fun f g hf hg h0 H hH => ?_⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hU := uc_emb hf hg h0
  have hc := emb_conj hg h0
  obtain ⟨-, hsub⟩ := adj_facts hk hq
  have h1 : Measurable fun c => H (imgB (bk (Uc f g), c)) := hH.comp (measurable_img _)
  have h2 : ∫⁻ c, H c ∂inChart (Uc f g) (adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)) =
      ∫⁻ c, H (imgB (bk (Uc f g), c)) ∂adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right) := by
    unfold inChart
    rw [lintegral_map' hH.aemeasurable (N17_2Chart.aemeasurable_map hK hU.cont hsub)]
    exact lintegral_congr_ae (hsub.mono fun c hc => congrArg H (imgB_bk hU.cont hc).symm)
  have h3 : ∫⁻ c, H (imgB (bk (Uc f g), c)) ∂((ZP (q.one.map Side.opp) q.r).restricted k).map changeEnds =
      a * ∫⁻ c, H (imgB (bk (Uc f g), c)) ∂adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right) := by
    rw [ha, lintegral_smul_measure]; rfl
  rw [h2, ← h3, lintegral_map h1 N17_2Rev.measurable_changeEnds]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_res hk hv (zp_ends _ _)] with m hm
  have hms := hm.1.sub
  have hes : (changeEnds m).trace ⊆ closure half := N17_2Ends.trace_changeEnds_subset hms
  show H _ = H _
  rw [N9_4Fin.ends_map hms hg.cont, imgB_bk hf.cont (sub_map hes hc), imgB_bk hU.cont hes,
    N17_2Chart.map_map hK hK hes hc.cont hc.maps hf.cont]
  rfl

/-! ### Banks -/

theorem image_sub_ray (d : Side) : d.physicalRay ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩
  exact realPt_mem x

/-- The open trace of an image. -/
theorem open_map (hf : Emb f) {c : Curve} (hc : c.trace ⊆ closure half) (hs : c.Simple) :
    (c.map f).openTrace = f '' c.openTrace := by
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hc hf.cont
  rw [N9_3Fin.openTrace_simple (N7_3Fin.simple_map hs hc hf.cont hf.inj), N9_3Fin.openTrace_simple hs, m1, m2, m3]
  have h0 := hc (N7_3Fin.start_mem c)
  have h1 := hc (N7_3Fin.finish_mem c)
  ext p
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn (h.elim (fun h => Or.inl (by rw [h])) fun h => Or.inr (by rw [show x = _ from h]; rfl))⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun h => hn ?_⟩
    rcases h with h | h
    · exact Or.inl (hf.inj (hc hx) h0 h)
    · exact Or.inr (hf.inj (hc hx) h1 h)

theorem uc_bank (f g : SphereMap) (d : Side) : bank (Uc f g) d = f '' (exchange '' (g '' d.opp.physicalRay)) := by
  unfold bank Uc
  rw [image_comp, image_comp, image_comp, N9_4Fin.exch_ray]

/-- The shield of the second walk. -/
theorem shield_form (hf : Emb f) {C : Curve} (hC : C.trace ⊆ closure half) :
    (imgB (bk (f ∘ exchange), C)).rev = (changeEnds C).map f := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hE := N6_5Fin.sym_exchange
  have h1 : ContinuousOn (f ∘ exchange) (closure half) := hf.cont.comp hE.cont.continuousOn hE.closed
  have hr : C.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hC
  rw [imgB_bk h1 hC, N3_2.rev_map hK hC h1]
  exact (N17_2Chart.map_map hK hK hr hE.cont.continuousOn hE.closed hf.cont).symm

/-- The second shield is the bank of the composed chart. -/
theorem bank_shield (hf : Emb f) {d : Side} {C : Curve} (hC : C.trace ⊆ closure half) (hs : C.Simple)
    (hb : g '' d.opp.physicalRay = C.openTrace) : bank (Uc f g) d = ((changeEnds C).map f).openTrace := by
  rw [uc_bank, hb, ← N9_4Fin.openTrace_ends hs, open_map hf (N17_2Ends.trace_changeEnds_subset hC)
    (N6_6Pocket.simple_changeEnds hs)]

/-! ### The redraw -/

/-- The pair of curves with `L` on the side `s`. -/
def mkS {α : Type} (s : Side) (L R : α) : α × α := match s with
  | .left => (L, R)
  | .right => (R, L)

theorem btw_mk {L R : Curve} (hf : Emb f) (h0 : f (pt 0) = pt 0) (h1 : bank f s = L.openTrace)
    (h2 : bank f s.opp = R.openTrace) : Btw (mkS s L R).1 (mkS s L R).2 f := by
  cases s
  · exact ⟨hf, h0, h1, h2⟩
  · exact ⟨hf, h0, h2, h1⟩

/-- **The redraw in any chart of the region between the shields.** -/
theorem btw_redraw (hk : ordinary k) (hq : q.valid) {S : Shields} (hL : halfChord S.1) (hR : halfChord S.2)
    (hf : Btw S.1 S.2 f) :
    q.redraw k S = inChart f (adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)) := by
  have hbet : IsBetween S.1 S.2 (f '' half) f := by
    refine ⟨?_, ?_, ?_, hf.left, hf.right⟩
    · rw [hL.1, hL.2.1]; exact hf.emb.strip hf.zero
    · rw [hR.1, hL.1]
    · rw [hR.2.1, hL.2.1]
  refine ChartChoice.betweenLaw_eq hbet hL.2.1 (fun U' g hg => ?_)
    (ChartChoice.adjLaw_dil hk.1 _ _) (adj_facts hk hq).2
  have hs := hg.1
  rw [hL.1, hL.2.1] at hs
  refine N9_3Fin.region_unique hs (hf.emb.strip hf.zero) fun s => ?_
  cases s
  · rw [hg.2.2.2.1, hf.left]
  · exact hg.2.2.2.2.trans hf.right.symm

end IGBlueprint.Lib.N7_4Fin
