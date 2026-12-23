import IGBlueprint.Lib.N11_4RgdCod

/-! # Node 11.4, the core lemma: the path back is unique

`inner_of`: a simple segment of a good stage visits the half plane densely. `back_unique`: so the path back is unique. `back_iff`: `Back` in terms of a stage. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply)

/-- **A simple segment of a good stage visits the half plane densely.** -/
theorem inner_of {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) (hs : (a.segment t).Simple) : a.segment t ∈ N11_4Gate.Inner := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  have htl : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  have hc : Continuous fun s => (pt (a.η s) : Sph) := OnePoint.continuous_coe.comp hη
  have htr := N4_6PrefixGeom.trace_segment_generated ha.1 t
  set y := a.segment t with hy
  have dn : ∀ p ∈ y.trace, p ∈ closure (y.trace ∩ half) := by
    rw [htr]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have h1 := N10_6.dense_interior ha.1 ha.2.2.1.1 ha.2.2.2 ht htl hs
    refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ h1))
    rintro _ ⟨q, ⟨hq, hqH⟩, rfl⟩
    exact ⟨⟨a.η q, ⟨q, ⟨zero_le, hq.le⟩, rfl⟩, rfl⟩, a.η q, hqH, rfl⟩
  have off : ∀ z : Sph, ∀ p ∈ y.trace, p ≠ z → p ∈ closure ((y.trace ∩ half) \ {z}) := fun z p hp hpz => by
    have h1 : p ∈ closure ((y.trace ∩ half) ∩ {z}ᶜ) := by
      rw [mem_closure_iff]
      intro o ho hpo
      obtain ⟨q, ⟨q1, q2⟩, q3⟩ := mem_closure_iff.1 (dn p hp) (o ∩ {z}ᶜ) (ho.inter isOpen_compl_singleton) ⟨hpo, hpz⟩
      exact ⟨q, q1, q3, q2⟩
    exact h1
  refine ⟨hs, ?_, fun z p hp => ?_⟩
  · have hcu : Continuous fun u : ℝ => (pt (a.η ((t : ℝ) * u).toNNReal) : Sph) :=
      hc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
    rw [hy]
    unfold Stage.segment
    rw [N4_3Rep.start_ofFun hcu.continuousOn]
    have h0 : a.η 0 = 0 := ha.1.1.1
    simp [h0]
  · by_cases hpz : p = z
    swap
    · exact off z p hp hpz
    subst hpz
    obtain ⟨s, hsI, rfl⟩ := hp
    -- the other points of the curve come close
    have hsc : s ∈ closure (unitInterval \ {s}) := by
      have : (𝓝[unitInterval \ {s}] s).NeBot := by
        have h2 := (convex_Icc (0:ℝ) 1).isPreconnected.preperfect_of_nontrivial (show (Icc (0:ℝ) 1).Nontrivial from ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩)
        have := h2 s hsI
        rw [accPt_iff_nhds] at this
        rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
        intro o ho
        obtain ⟨q, ⟨q1, q2⟩, q3⟩ := this o ho
        exact ⟨q, q1, q2, q3⟩
      exact mem_closure_iff_nhdsWithin_neBot.2 this
    have h3 : MapsTo y.run (unitInterval \ {s}) (closure ((y.trace ∩ half) \ {y.run s})) := fun r hr =>
      off _ _ ⟨r, hr.1, rfl⟩ fun e => hr.2 (hs hr.1 hsI e)
    have h4 : ContinuousWithinAt y.run (unitInterval \ {s}) s := ((N11_3Fin.run_cont y) s hsI).mono sdiff_subset
    have := h4.mem_closure hsc h3
    rwa [closure_closure] at this

theorem Back.inner {g : ChordData} {z y : Curve} (h : Back g z y) : y ∈ N11_4Gate.Inner := by
  obtain ⟨c, t, hc, -, ht, -, e⟩ := h.stage
  have := h.simple
  rw [e] at this ⊢
  exact inner_of hc ht this

/-- **The path back is unique.** -/
theorem back_unique {g : ChordData} (hg : g.good) {z y y' : Curve} (h : Back g z y) (h' : Back g z y') : y = y' :=
  N11_4Gate.map_injOn hg h.inner h'.inner (h.img.trans h'.img.symm)

/-- A stage of the word gives a path back. -/
theorem back_of_stage {g : ChordData} (hg : g.good) {c : Stage} {t : ℝ≥0} (hc : c ∈ GoodSt) (hm : c ∈ wordM g.w) (ht : 0 < t)
    (hs : (c.segment t).Simple) (hsub : (c.segment t).trace ⊆ closure half) (hr : (c.reword g.w t).ready) :
    Back g ((c.segment t).map g.f) (c.segment t) := by
  have e1 := reword_eq_segWord g.w hc hm ht
  have e2 := segChart_spec hc ht
  refine ⟨⟨c, t, hc, hm, ht, e1.symm, rfl⟩, hs, hsub, mapOnTrace_apply hsub, ?_⟩
  have e3 : (g.after c t).w = c.reword g.w t := N11_3Fin.after_word hg.1.1 hc hm t
  refine N11_4Gate.good_congr (d := g.after c t) (e1.symm.trans e3.symm) (fun q hq => congrArg g.f (e2 hq)) ?_
  exact N11_3Fin.after_good hg hc ht (e3.symm ▸ hr)

end IGBlueprint.Lib.N11_4Rgd
