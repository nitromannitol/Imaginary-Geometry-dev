import IGBlueprint.Lib.N65_4FinPCht

/-!
# Node 65.4, the lap rule: the walk in the witness of 65.1 at a real point

`witness_flow`: the walk `W` which is held behind the cut in the witness of 65.1 is one flow stage `Flow0`, and the point of the contact is off the stem and is not at a
mark. `witness_walk`: in the witness of 65.1 the new part of the bank runs, near a contact with a real image, along the walk `W` which is held behind the cut. Its angle is
the angle of the colour of the bank with `m = 1 + ⌊w⌋` turns to the side opposite to the fusion, `w` the number of the contact. At each time at which `W` is the point
`y` of the contact, all is known that is asked in `RealTurn`: the point is off the stem and off the piece before the cut, and it is not at a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin (Geo)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N65_1Fin (body)
open IGBlueprint.Fusion (rootedArm forwardGap beforeFoot)
open IGBlueprint.Lib.N65_2Fin (upp)

/-- **The angle of the witness**, with the number of turns. -/
theorem gap_turn (d : Fusion) (e : Side) {w : ℝ} (hw : 0 < w) (hχ : chi (dual d.K) ≠ 0) : ∃ m : ℕ, (m : ℝ) = 1 + ⌊w⌋ ∧ m ≠ 0 ∧
    (Fusion.side d).θ - (Fusion.side d).sign * forwardGap d e w / chi (dual d.K) = turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m := by
  have h1 : ((⌊w⌋.toNat : ℕ) : ℝ) = (⌊w⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 hw.le)
  refine ⟨1 + ⌊w⌋.toNat, by push_cast; rw [h1], by omega, ?_⟩
  unfold turnAngle forwardGap period
  push_cast; rw [h1]
  cases Fusion.side d <;> cases e <;> simp [Side.θ, Side.orient, Side.opp, Side.sign, Side.select] <;> field_simp <;> ring

/-- **The walk of the witness is one flow stage.** `L` is the slit of the comparison, `o` the stage behind the cut, `X` the strand with `m` turns. -/
theorem witness_flow {d : Fusion} {e : Side} {t v y r : ℝ} {c : Candidate} {ct : BoundaryTurn} {C : Set Sample} {b : Steps}
    (hk : flowing (dual d.K)) (hcr : c.outward = translate (r : ℂ))
    (hR : ∀ i, Ready (dual d.K) C b r (centeredOut (dual d.K) d.g) (c.slit d.K d.w d.g) ct i)
    (hc : ContinuousOn (c.slit d.K d.w d.g).state.chart (closure half))
    (hG : ∀ i, let o := Outward.atStage (dual d.K) ((c.slit d.K d.w d.g).stepMean (dual d.K)) [ct, i] (c.slit d.K d.w d.g).state.h 1
      o.state.done = false → Geo o.state.chart o.state.past)
    (hw : 0 < (rootedArm d e).number t) (hg : 0 < forwardGap d e ((rootedArm d e).number t)) (h : body d e t c ct 1 2 v)
    (hy : coverOut d.u (upp d ((rootedArm d e).run t)) = realPt y) :
    ∃ m : ℕ, (m : ℝ) = 1 + ⌊(rootedArm d e).number t⌋ ∧ m ≠ 0 ∧
      let φ := turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m
      let L := c.slit d.K d.w d.g
      let o := Outward.atStage (dual d.K) (L.stepMean (dual d.K)) [ct, foreverTurn φ (Fusion.side d)] L.state.h 1
      let X := o.state.strand (dual d.K) φ
      let W := Stand.walk r (L.state.chart ∘ o.state.chart) X
      ∃ (f : ℂ → ℂ) (θ : ℂ → ℝ) (q : Curve) (κ : ℝ → ℝ≥0),
        Stand (dual d.K) b r ct (L.state.chart ∘ o.state.chart) q o.state.w o.state.last o.state.h (centeredOut (dual d.K) d.g) f θ ∧
        Flow0 (dual d.K) C b φ r (shift (centeredOut (dual d.K) d.g) (φ * chi (dual d.K))) (Stand.stem r q) W 0 1 (L.state.chart ∘ o.state.chart) q.trace
          o.state.w o.state.last f θ X κ ∧
        W.trace ⊆ closure half ∧ (Stand.stem r q).finish = W.start ∧ realPt y ∉ (Stand.stem r q).trace ∧
        L.state.chart (o.state.chart (realPt v)) = realPt (y - r) ∧ realPt (y - r) ∉ q.trace ∧ v ∈ (Fusion.side d).opp.ray ∧ v ∉ o.state.w.marks ∧
        ∃ a ∈ Ico 0 t, ∃ l ∈ Ioc t (beforeFoot d e), ((((rootedArm d e).part a l).map (upp d)).map (coverOut d.u)).subarc W := by
  have hχ : 0 < chi (dual d.K) := N28_4Fin.chi_pos' hk
  obtain ⟨m, hm, hm0, ha⟩ := gap_turn d e hw hχ.ne'
  unfold body at h
  dsimp only at h
  rw [ha] at h
  set σ := Fusion.side d with hσ
  set k := dual d.K with hkd
  set L := c.slit d.K d.w d.g with hL
  set φ := turnAngle (σ.orient e) σ.opp m with hφd
  set o := Outward.atStage k (L.stepMean k) [ct, foreverTurn φ σ] L.state.h 1 with ho
  obtain ⟨-, hθ, -, -, -, -, -, -, hrun, hflow, hH, -, -, hoff, -, hx, hv, hvm, -, -, q', hq', l, hl, hsub⟩ := h
  have hrun : o.state.runs k φ := hrun
  have hflow : Outward.atStage k (L.stepMean k) [ct, foreverTurn φ σ] L.state.h 2 = o.flow k (foreverTurn φ σ) := hflow
  rw [hflow] at hsub
  have hφ : 0 ≤ σ.opp.sign * (φ - ct.θ) := by
    have h1 : σ.opp.sign * (φ - ct.θ) = forwardGap d e ((rootedArm d e).number t) / chi k := by
      rw [← ha, hθ]; cases σ <;> simp only [Side.opp, Side.sign] <;> ring
    rw [h1]; exact (div_pos hg hχ).le
  obtain ⟨f, θ, q, hq, HS⟩ := (hR (foreverTurn φ σ)).stand hrun.1
  obtain ⟨hT, hV⟩ := (hR (foreverTurn φ σ)).test (σ.orient e) σ.opp m hφ hrun
  have hGo : Geo o.state.chart o.state.past := hG _ hrun.1
  have hgeo := HS.fit.geo
  have hLp : L.state.past.trace ⊆ q.trace := by rw [hq]; exact subset_union_left
  have hLo : L.state.chart '' o.state.past.trace ⊆ q.trace := by rw [hq]; exact subset_union_right
  have htr : Continuous (translate (r : ℂ)) := N5_2.continuous_translate _
  have hcF : ContinuousOn (c.outward ∘ L.state.chart) (closure half) := by rw [hcr]; exact htr.comp_continuousOn hc
  have e1 : (o.state.past.map (c.outward ∘ L.state.chart)).trace = translate (r : ℂ) '' (L.state.chart '' o.state.past.trace) := by
    rw [(N7_3Fin.map_facts hGo.sub hcF).2.2, image_comp, hcr]
  have e2 : (c.stem d.K d.w d.g).trace = translate (r : ℂ) '' L.state.past.trace := by
    show (L.state.past.map c.outward).trace = _
    rw [hcr]; exact (N7_3Fin.map_facts (hLp.trans hgeo.sub) htr.continuousOn).2.2
  have hqn : q.Nontrivial := by
    have h1 : (o.state.past.map (c.outward ∘ L.state.chart)).trace.Nontrivial := hH
    rw [e1] at h1
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨p', hp', rfl⟩, hne⟩ := h1
    exact ⟨p, hLo hp, p', hLo hp', fun e' => hne (by rw [e'])⟩
  obtain ⟨w1, w2, κ, hF⟩ := HS.flow0 hk hT hV hφ hqn
  set X := o.state.strand k φ with hXd
  have hXsub := N4_1.trace_path_subset hT.reg.gen
  have hinj : InjOn o.state.chart X.path.trace := fun p hp p' hp' he => HS.inj hk hT.reg hV hφ hqn hp hp' (by
    show translate (r : ℂ) (L.state.chart (o.state.chart p)) = translate (r : ℂ) (L.state.chart (o.state.chart p'))
    rw [he])
  have hwalk : ((o.flow k (foreverTurn φ σ)).state.past.after o.state.past).map (c.outward ∘ L.state.chart) =
      Stand.walk r (L.state.chart ∘ o.state.chart) X := by
    rw [flow_after hT.reg hT.life hGo hinj, N17_2Chart.map_map (N37_3.isCompact_trace X.path) ((N37_3.isCompact_trace X.path).image_of_continuousOn
      (hGo.cont.mono hXsub)) Subset.rfl (hGo.cont.mono hXsub) (mapsTo_image _ _)
      (hcF.mono (by rintro _ ⟨p, hp, rfl⟩; exact hGo.maps (hXsub hp))), hcr]
    rfl
  rw [hwalk] at hsub
  -- the point `y`
  have hoffS : realPt y ∉ (Stand.stem r q).trace := by
    rw [Stand.stem_trace hgeo.sub, hq, image_union, ← e1, ← e2, ← hy]; exact hoff
  have hCv : L.state.chart (o.state.chart (realPt v)) = pt ((y : ℂ) - r) := by
    refine pt_sub_eq (r := r) ?_
    have h1 := hy.symm.trans hx
    rw [hcr] at h1; exact h1
  have hyr : pt ((y : ℂ) - r) = realPt (y - r) := by unfold realPt; push_cast; rfl
  have hnq : pt ((y : ℂ) - r) ∉ q.trace := fun hm => hoffS (by
    rw [Stand.stem_trace hgeo.sub]
    refine ⟨_, hm, ?_⟩
    show pt ((y : ℂ) - r + r) = _
    rw [sub_add_cancel]; rfl)
  exact ⟨m, hm, hm0, f, θ, q, κ, HS, hF, w1, w2, hoffS, hCv.trans hyr, hyr ▸ hnq, hv, hvm, q', hq', l, hl, hsub⟩

/-- **The walk of the witness.** -/
theorem witness_walk {d : Fusion} {e : Side} {t v y r : ℝ} {c : Candidate} {ct : BoundaryTurn} {C : Set Sample} {b : Steps}
    (hk : flowing (dual d.K)) (hcr : c.outward = translate (r : ℂ)) (hb : b.valid)
    (hbj : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes)
    (hR : ∀ i, Ready (dual d.K) C b r (centeredOut (dual d.K) d.g) (c.slit d.K d.w d.g) ct i)
    (hc : ContinuousOn (c.slit d.K d.w d.g).state.chart (closure half))
    (hG : ∀ i, let o := Outward.atStage (dual d.K) ((c.slit d.K d.w d.g).stepMean (dual d.K)) [ct, i] (c.slit d.K d.w d.g).state.h 1
      o.state.done = false → Geo o.state.chart o.state.past)
    (hw : 0 < (rootedArm d e).number t) (hg : 0 < forwardGap d e ((rootedArm d e).number t)) (h : body d e t c ct 1 2 v)
    (hy : coverOut d.u (upp d ((rootedArm d e).run t)) = realPt y) :
    ∃ m : ℕ, (m : ℝ) = 1 + ⌊(rootedArm d e).number t⌋ ∧ m ≠ 0 ∧ ∃ W : Curve, W.Simple ∧
      (∃ a ∈ Ico 0 t, ∃ l ∈ Ioc t (beforeFoot d e), ((((rootedArm d e).part a l).map (upp d)).map (coverOut d.u)).subarc W) ∧
      ∀ T ∈ Ioo (0 : ℝ) 1, W.run T = realPt y → ∃ (S' A' : Curve) (t' : ℝ), Meet W A' T t' ∧ Ahead W A' T t' ∧
        Spot C (dual d.K) (turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m) b
          (shift (centeredOut (dual d.K) d.g) (turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m * chi (dual d.K))) r S' A' (Fusion.side d).opp t' y ∧
        ¬ LineAt A' r t' y ∧ LandB (dual d.K)
          (shift (centeredOut (dual d.K) d.g) (turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m * chi (dual d.K))) r (Fusion.side d).opp S' A' t' y := by
  obtain ⟨m, hm, hm0, f, θ, q, κ, HS, hF, w1, w2, hoffS, hCv, hnq, hv, hvm, hsub⟩ := witness_flow hk hcr hR hc hG hw hg h hy
  have hgeo := HS.fit.geo
  set σ := Fusion.side d with hσ
  set L := c.slit d.K d.w d.g with hL
  set φ := turnAngle (σ.orient e) σ.opp m with hφd
  set o := Outward.atStage (dual d.K) (L.stepMean (dual d.K)) [ct, foreverTurn φ σ] L.state.h 1 with ho
  have hside : 0 < σ.opp.sign * (y - r) := by
    obtain ⟨y', hy', h1⟩ := (hgeo.bd σ.opp v hv).resolve_left (by
      show L.state.chart (o.state.chart (realPt v)) ∉ _
      rw [hCv]; exact hnq)
    have h2 : L.state.chart (o.state.chart (realPt v)) = realPt y' := h1
    rw [hCv] at h2
    rw [N7_3Fin.realPt_inj h2]; exact hy'
  refine ⟨m, hm, hm0, _, hF.simple, hsub, fun T hT' hWT => ?_⟩
  have hhid : ¬ Hid (Stand.stem r q) (Stand.walk r (L.state.chart ∘ o.state.chart) (o.state.strand (dual d.K) φ)) 0 T := by
    unfold Hid
    rw [hWT, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
    rintro (h1 | h1)
    · exact hoffS h1
    · refine hoffS ?_
      rw [show realPt y = (Stand.stem r q).finish from Eq.trans h1 w2.symm]
      exact N15_8Fin.finish_mem _
  have hyc : y ∉ b.changes := by
    refine hF.no_change hbj ⟨hT'.1, hT'.2.le⟩ hT'.2 hWT hside hhid fun x hx' hmx => hvm ?_
    have h1 := hF.clk.run T ⟨hT'.1.le, hT'.2.le⟩ hT'.2
    rw [hWT, hx'] at h1
    have h2 : L.state.chart (o.state.chart (realPt x)) = realPt (y - r) := by
      have h3 : L.state.chart (o.state.chart (realPt x)) = pt ((y : ℂ) - r) := pt_sub_eq (r := r) h1
      rw [h3]; unfold realPt; push_cast; rfl
    have h3 := (Hull.of_geo hgeo).inj_free (closure_real x) (closure_real v) (h2.trans hCv.symm) (by
      show L.state.chart (o.state.chart (realPt x)) ∉ _
      rw [h2]; exact hnq)
    rwa [← N7_3Fin.realPt_inj h3]
  exact hF.spot w1 w2 hyc hb hT' hWT hside hhid hoffS

end IGBlueprint.Lib.N65_4Fin
