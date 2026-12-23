import IGBlueprint.Lib.N14_1FinTrcPosReg
import IGBlueprint.Lib.N14_1FinTrcPosTrl
import IGBlueprint.Lib.N31_6

/-!
# Node 11.4: a positive chance above the line `w`, `posS`

If the good upper part has positive probability for the word `d`, there is a good path in the chart after the lower part `ℓ` (`null_of_no`). It is moved up a little
(`thr_of_way`), carried to the chart after `ℓ'` (`move`; both lower parts have the same tip, and the good paths meet them only in the common crossing), completed
to a chord (`curve_of_thr`), and followed by a random chord with positive probability (`pos_of_curve`), whatever the word is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrcPos
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N27_4Fin
open IGBlueprint.Lib.N65_1Fin (le_top')

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k a B : ℝ} {L : ℕ} {s : Side} {P Q : Tst} {d : ChordData} {c : Stage} {t : ℝ≥0} {ℓ X : Curve}

/-- The lower part in the chart. -/
theorem low_img (hf : ContinuousOn d.f (closure half)) (hA : Aft d Q.E c t ℓ) : ℓ.trace = d.f '' (c.segment t).trace ∧ ℓ.finish = d.f (pt (c.η t)) := by
  have g := hA.rat.reg.geo hA.pos (le_top' hA.rat.life t)
  rw [← hA.eq, N62_6Fin.trace_map' (hf.mono g.sub), N62_6Fin.finish_map' (hf.mono g.sub), N40_1Fin.seg_finish hA.rat.reg]
  exact ⟨rfl, rfl⟩

/-- The crossing ends where the lower part ends. -/
theorem crs_finish (hQ : Q.ok) (ℓ : Curve) : (crs Q.E ℓ).finish = ℓ.finish := by
  obtain ⟨x, hx, -, -, e, -⟩ := through_seg ℓ.rev (v_closed hQ.box)
  have h1 : (crs Q.E ℓ).finish = (ℓ.rev.through Q.E.v).start := N31_6.finish_rev _
  have h2 : ℓ.rev.start = ℓ.finish := N31_6.start_rev _
  rw [h1, e, (seg_ends (run_cont _) ⟨le_rfl, zero_le_one⟩ hx).1, ← h2]; rfl

/-- **Positivity for one test.** -/
theorem posW (hk : ordinary k) (hQ : Q.ok) (hS : Sep Q) : PosW s k L B a P Q := by
  intro X d b hd hb hf _ _ c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hpos
  have hC := N14_1FinTrcFwd.outS_cht hd.cur hd.ch
  have hC' : ContinuousOn b.f (closure half) := by rw [← hf]; exact hC.cont
  have g := hA.rat.reg.geo hA.pos (le_top' hA.rat.life t)
  have g' := hA'.rat.reg.geo hA'.pos (le_top' hA'.rat.life t')
  obtain ⟨l1, l2⟩ := low_img hC.cont hA
  obtain ⟨l1', l2'⟩ := low_img hC' hA'
  rw [← hf] at l1' l2'
  have hw : Way Q (d.after c t) := by
    by_contra hn
    exact hpos (null_of_no hk hA.good hA.legal hn (meas_upp hQ) fun _ h => h)
  obtain ⟨c₀, w1, w2, w3, w4⟩ := hw
  have hF : ContinuousOn (d.after c t).f (closure half) := hA.good.2.1.2
  have w5 := (upp_iff.1 w4).2
  rw [N62_6Fin.trace_map' (hF.mono w1)] at w5
  have hG := gd_open hQ
  -- the two tips agree
  have etip : c.η t = c'.η t' := by
    have h1 : ℓ.finish = ℓ'.finish := by rw [← crs_finish hQ ℓ, hcr, crs_finish hQ ℓ']
    rw [l2, l2'] at h1
    have m1 : pt (c.η t) ∈ closure half := g.sub ((trace_eta hA.rat.reg hA.pos).2 ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
    have m2 : pt (c'.η t') ∈ closure half := g'.sub ((trace_eta hA'.rat.reg hA'.pos).2 ⟨t', ⟨zero_le, le_rfl⟩, rfl⟩)
    exact OnePoint.coe_injective (hC.inj m1 m2 h1)
  -- the good path in the first chart
  obtain ⟨W, hW, e⟩ := continuousOn_iff'.1 hF _ hG
  have t1 : Thr (Pre c t {y : ℂ | d.f (pt y) ∈ Gd Q}) := by
    have h1 := thr_of_way hW w1 w2 w3 fun p hp => (show p ∈ W ∩ closure half by rw [← e]; exact ⟨w5 ⟨p, hp, rfl⟩, w1 hp⟩).1
    intro r hr N
    obtain ⟨z₁, z₂, a1, a2, a3⟩ := h1 r hr N
    refine ⟨z₁, z₂, a1, a2, a3.mono fun z hz => ⟨hz.1, ?_⟩⟩
    have h2 : pt z ∈ (d.after c t).f ⁻¹' Gd Q ∩ closure half := by rw [e]; exact ⟨hz.2, N14_1FinTrcFwd.closed_pt hz.1.le⟩
    show d.f (pt (zipMap c t z)) ∈ Gd Q
    rw [pt_zip g (show 0 ≤ z.im from hz.1.le)]; exact h2.1
  -- in the second chart
  have t2 := move hA'.use.good hA.rat hA'.rat hA.pos hA'.pos etip (D := {y : ℂ | d.f (pt y) ∈ Gd Q}) (fun y hy hy0 hyn hyn' => by
    have h1 : pt y ∈ (c'.segment t').trace := (trace_eta hA'.rat.reg hA'.pos).2 hyn'
    have h2 : d.f (pt y) ∈ (crs Q.E ℓ').trace := low_off hQ hS hℓ' (by rw [l1']; exact ⟨_, h1, rfl⟩) hy
    rw [← hcr] at h2
    have h3 : d.f (pt y) ∈ ℓ.trace := by rw [low_split hQ]; exact .inr h2
    rw [l1] at h3
    obtain ⟨q, hq, e1⟩ := h3
    have := hC.inj (g.sub hq) (N14_1FinTrcFwd.closed_pt hy0.le) e1
    subst this
    exact hyn ((trace_eta hA.rat.reg hA.pos).1 hq)) t1
  have hstart : (b.after c' t').f (pt 0) = d.f (pt (c'.η t')) := by
    show b.f (c'.zipChart t' (pt 0)) = _
    rw [g'.tip, N40_1Fin.seg_finish hA'.rat.reg, hf]
  have p0 : c₀.start ∈ c₀.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have p1 : c₀.finish ∈ c₀.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have s0 : (b.after c' t').f (pt 0) ∈ Gd Q := by
    have h1 := w5 ⟨_, p0, rfl⟩
    rw [w2] at h1
    have h2 : (d.after c t).f (pt 0) = d.f (pt (c.η t)) := by
      show d.f (c.zipChart t (pt 0)) = _
      rw [g.tip, N40_1Fin.seg_finish hA.rat.reg]
    rwa [h2, etip, ← hstart] at h1
  have s1 : (b.after c' t').f pole ∈ Gd Q := by
    have h1 := w5 ⟨_, p1, rfl⟩
    rw [w3] at h1
    have h2 : (d.after c t).f pole = d.f pole := by show d.f (c.zipChart t pole) = _; rw [g.inf]
    have h3 : (b.after c' t').f pole = d.f pole := by show b.f (c'.zipChart t' pole) = _; rw [g'.inf, hf]
    rwa [h2, ← h3] at h1
  refine pos_of_curve hk hA'.good hA'.legal hG s0 s1 ?_ fun u hu hu' => upp_iff.2 ⟨?_, hu'⟩
  · intro r hr N
    obtain ⟨z₁, z₂, a1, a2, a3⟩ := t2 r hr N
    refine ⟨z₁, z₂, a1, a2, a3.mono fun z hz => ⟨hz.1, ?_⟩⟩
    show b.f (c'.zipChart t' (pt z)) ∈ Gd Q
    rw [← pt_zip g' (show 0 ≤ z.im from hz.1.le), ← hf]; exact hz.2
  · rw [hu]
    show (b.after c' t').f (pt 0) ∈ _
    rw [hstart, ← l2']; exact hA'.hit

/-- **A positive chance above the line `w`, for both sides.** -/
theorem posS (hk : ordinary k) : ∀ s, PosS s k := by
  intro s L B _
  refine ⟨1, le_rfl, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  cases s with
  | left =>
    obtain ⟨σ₀, s0, h⟩ := sep_lft ha h0 h1 hγ hG
    exact ⟨σ₀, s0, fun σ i0 i1 => ⟨1, ENNReal.one_ne_top, posW hk (lftT_ok hG) (h σ i0 i1)⟩⟩
  | right => exact ⟨1, one_pos, fun σ _ _ => ⟨1, ENNReal.one_ne_top, posW hk (rayT_ok a h0 h1) (sep_ray ha h0 h1)⟩⟩

end IGBlueprint.Lib.N14_1FinTrcPos
