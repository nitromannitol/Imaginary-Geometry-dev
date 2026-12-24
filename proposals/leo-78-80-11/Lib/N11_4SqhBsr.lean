import IGBlueprint.Lib.N11_4SqhLkB

/-! # Node 11.4, the middle of a walk: the stages of the two chords

`reg_same`: a stage with a simple path may be replaced by a regular one with the same path, chart and word. `stg_fine`: so each such stage is a `Stg`.
`bs_of`: a part of a path off the gate, in the two charts, is a `Bs`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqd (Low Top cutPart Inn core_facts common_half)
open IGBlueprint.Lib.N11_4Sqc (Two two_of pass free)

variable {w : Word} {a b : Stage} {t T : ℝ≥0}

/-- Chart and word after a part of the path are read from the path. -/
theorem same_seg (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hb : N11_1FinDefs.Fine w b) (h0' : 0 < T) (ht' : (T : ℝ≥0∞) ≤ b.life)
    (e : a.segment t = b.segment T) : a.zipChart t = b.zipChart T ∧ a.reword w t = b.reword w T := by
  obtain ⟨a', fa, wa, -, za, sa, ra⟩ := exists_long ha h0 ht
  obtain ⟨b', fb, wb, -, zb, sb, rb⟩ := exists_long hb h0' ht'
  have e' : a'.segment t = b'.segment T := by rw [sa, sb, e]
  refine ⟨?_, by rw [← ra, ← rb]; exact N6_4Fin.reword_congr fa fb h0 h0' e'⟩
  obtain ⟨rfl, hE⟩ := StrongMarkov.driver_eq_of_segment fa.good fb.good h0 h0' e'
  refine N8_2Fin.zip_congr' ha.reg.cont hb.reg.cont fun s hs => ?_
  have h1 : a'.W (s : ℝ).toNNReal = b'.W (s : ℝ).toNNReal := hE ⟨s.coe_nonneg, hs⟩
  rwa [Real.toNNReal_coe, wa, wb] at h1

theorem reg_same (hw : w.ordered) (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hs : (a.segment t).Simple) :
    ∃ (b : Stage) (T : ℝ≥0), N11_1FinDefs.Fine w b ∧ N42_1Fin.Reg w b ∧ 0 < T ∧ (T : ℝ≥0∞) ≤ b.life ∧ b.segment T = a.segment t ∧
      b.zipChart T = a.zipChart t ∧ b.reword w T = a.reword w t := by
  obtain ⟨b, T, h1, h2, h3, h4, h5⟩ := N11_4Ssn.reg_of hw ha h0 ht hs
  obtain ⟨e1, e2⟩ := same_seg h1 h3 h4 ha h0 ht h5
  exact ⟨b, T, h1, h2, h3, h4, h5, e1, e2⟩

/-- **A part of a simple path.** -/
theorem stg_fine (hw : w.ordered) (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hs : (a.segment t).Simple) :
    Stg w (a.segment t).trace (a.zipChart t) (a.reword w t) ∧ a.zipChart t (pt 0) = (a.segment t).finish := by
  obtain ⟨b, T, h1, h2, h3, h4, h5, h6, h7⟩ := reg_same hw ha h0 ht hs
  have h := stg_of hw h1 h2 h3 h4 (h5.symm ▸ hs)
  have h' := (h2.geo h3 h4).tip
  rw [h5, h6] at h'
  rw [h5, h6, h7] at h
  exact ⟨h, h'⟩

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {Λ : ℂ → Sph} {h : SphereMap}

/-- **A part of a path off the gate, in the two charts.** -/
theorem bs_of (hδ : 0 < δ) (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g Λ) (hT : Top E Λ h) (ha : N11_1FinDefs.Fine E.before.d.w a) (h0 : 0 < t)
    (ht : (t : ℝ≥0∞) ≤ a.life) (hsm : ((a.segment t).map E.before.d.f).Simple) (hd : Disjoint ((a.segment t).map E.before.d.f).trace (g '' long)) :
    ∃ (b : Stage) (T : ℝ≥0), N11_1FinDefs.Fine E.alt.d.w b ∧ 0 < T ∧ (T : ℝ≥0∞) ≤ b.life ∧ (b.segment T).map E.alt.d.f = (a.segment t).map E.before.d.f ∧
      Bs far N B δ g E Λ h (a.segment t).trace (a.zipChart t) (a.reword E.before.d.w t) (b.segment T).trace (b.zipChart T) (b.reword E.alt.d.w T) := by
  have two := two_of hδ hv
  obtain ⟨n, d⟩ := N11_4Sqc.run_pass hδ hv hs ha h0 ht hsm hd
  obtain ⟨b, T, b1, b2, b3, b4⟩ := two.stage ha h0 ht n.simple d
  obtain ⟨n', etr, -⟩ := two.move n d
  have hc := two.in_common n d
  have G0 := good_of hv false
  have G1 := good_of hv true
  have b5 : (b.segment T).Simple := b4.symm ▸ n'.simple
  obtain ⟨S, tip⟩ := stg_fine G0.1.1 ha h0 ht n.simple
  obtain ⟨S', tip'⟩ := stg_fine G1.1.1 b1 b2 b3.ge b5
  -- the way back
  have back : ∀ p ∈ closure E.before.common, h (pass E.before E.alt p) = p := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := two.lift hp
    rw [two.pass_core hz]; exact hT.core hz
  have hP : (b.segment T).trace = pass E.before E.alt '' (a.segment t).trace := by rw [b4, etr]
  have trp : ∀ (c : Stage) (r : ℝ≥0) (v : Word), N11_1FinDefs.Fine v c → 0 < r → (r : ℝ≥0∞) ≤ c.life → (c.segment r).trace = pt '' (c.η '' Icc 0 r) := by
    intro c r v hc h0 hr
    obtain ⟨b', hb', -, he, -, hs', -⟩ := exists_long hc h0 hr
    rw [← hs', StrongMarkov.trace_segment hb'.good h0]
    exact congrArg (image pt) (image_congr fun u hu => he u hu.2)
  refine ⟨b, T, b1, b2, b3.ge, by rw [b4]; exact two.map_eq n d, hv, hs, hL, hT, S, S', ?_, ?_, hc, ?_, ?_⟩
  · rw [hP, image_image, image_congr fun p hp => back p (hc hp), image_id']
  · rw [tip', tip, b4, N62_6Fin.finish_map' (two.pass_cont.mono hc)]
    exact back _ (hc ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  · rw [disjoint_left]
    rintro _ hp ⟨z, hz, rfl⟩
    refine disjoint_left.1 hd ?_ ⟨z, hz, rfl⟩
    have e := N19_2.trace_map_eq S.sub G0.2.1.2
    exact e.symm.subset ⟨_, hp, hL.pic hz⟩
  · intro p hp hpZ
    have cη : ∀ (c : Stage) (r : ℝ≥0) (v : Word), N11_1FinDefs.Fine v c → IsCompact (c.η '' Icc 0 r) := fun c r v hc =>
      isCompact_Icc.image (N2_5.continuous_eta_of_generated hc.traced.generated)
    obtain ⟨q, hq, rfl⟩ := (core_facts hv false).2.2.2.2.2.1.2.2.1.surjOn hp
    rw [free_of ha h0 ht] at hpZ
    have k := two.free_go (cη a t _ ha) (cη b T _ b1) (by rw [← trp a t _ ha h0 ht]; exact hc) (by rw [← trp a t _ ha h0 ht]; exact d)
      (by rw [← trp a t _ ha h0 ht, ← trp b T _ b1 b2 b3.ge]; exact hP) hq hpZ
    rw [← free_of b1 b2 b3.ge] at k
    obtain ⟨p', hp', e'⟩ := k
    exact ⟨p', hp', by show h (b.zipChart T p') = _; rw [e']; exact hT.core (subset_closure hq)⟩

end IGBlueprint.Lib.N11_4Sqh
