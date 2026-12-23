import IGBlueprint.Lib.N11_4RokTip
import IGBlueprint.Lib.N11_4RgdDefs

/-!
# Node 11.4: the domain after a middle arc, read by the stage of the gate

`Cut`: the domain after the arc `m` is that of a stage of the word after the departure, read by its chart; the part of the stage meets the line at the
base only. `cut_of`: so it is for each arc and each path back (`GateBy`). `run_region`: the arc runs in the domain after the departure, up to its end.
`Cut.flank`, `Cut.path`: the readings of the new word all along the flanks and the path. No shape of the flanks is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Arr IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rgd

structure Cut (g : ChordData) (m : Curve) (d : ChordData) (a : Stage) (t : ℝ≥0) : Prop where
  stage : a ∈ GoodSt
  word : a ∈ wordM g.w
  pos : 0 < t
  dw : d.w = a.reword g.w t
  df : ∀ q, d.f q = g.f (segChart (a.segment t) q)
  sub : (a.segment t).trace ⊆ closure half
  tr : m.trace = g.f '' (a.segment t).trace
  fin : m.finish = g.f (a.segment t).finish
  base : ∀ p ∈ (a.segment t).trace, p ∉ half → p = pt 0

/-- The half plane without two flanks and a path. -/
theorem region_sub {F P : Set Sph} {U : Set Sph} (h : IsComp (half \ (F ∪ P)) U) : U ⊆ half \ (F ∪ P) := by
  obtain ⟨q, -, e⟩ := h
  rw [e]
  exact connectedComponentIn_subset _ _

/-- The arc runs in the domain, up to its end. -/
theorem run_region {F P U : Set Sph} (h : IsComp (half \ (F ∪ P)) U) {m : Curve} (hin : m.openTrace ⊆ U) (h1 : m.finish ∈ half)
    (h2 : m.finish ∉ F) (h3 : m.finish ∉ P) : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∈ U := by
  have hS : IsPreconnected (m.run '' Ioc 0 1) :=
    isPreconnected_Ioc.image _ ((N11_3Fin.run_cont m).mono Ioc_subset_Icc_self)
  have hUs := region_sub h
  have hSA : m.run '' Ioc 0 1 ⊆ half \ (F ∪ P) := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with k | rfl
    · exact hUs (hin ⟨s, ⟨hs.1, k⟩, rfl⟩)
    · exact ⟨h1, fun h => h.elim h2 h3⟩
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq : m.run (1 / 2) ∈ U := hin ⟨_, hh, rfl⟩
  obtain ⟨q, -, e⟩ := h
  have k := hS.subset_connectedComponentIn (mem_image_of_mem _ (Ioo_subset_Ioc_self hh)) hSA
  rw [e] at hq
  rw [connectedComponentIn_eq hq] at e
  rw [e]
  exact fun s hs => k (mem_image_of_mem _ hs)

/-- **The cut at the gate.** -/
theorem cut_of {g : ChordData} (hg : g.good) {e : End} {h : ℝ} {Z : Set Sph} {m y : Curve} (hm0 : m.start = g.launch)
    (hrun : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∈ g.region) (hbase : ∀ p ∈ closure half, g.f p = g.launch → p = pt 0)
    (G : GateBy (zoomData e h g) Z (zoomEnd e h m) y) :
    ∃ (a : Stage) (t : ℝ≥0), Cut g m (zoomData e (-h) (slit (zoomData e h g) y)) a t := by
  set dil : SphereMap := dilation (Real.exp (-(e.sign * h))) with hdil
  have hdilc : Continuous dil := cont_zoom e h
  have hdili : Function.Injective dil := inj_zoom e h
  have hψ : Extended g.f half g.region := hg.2.1
  have hbij : BijOn g.f half g.region := hψ.1.2.2.1
  have hgo : ∀ U ⊆ half, IsOpen U → IsOpen (g.f '' U) := fun U h1 h2 => isOpen_image_uniform hψ hg.2.2 h1 h2
  obtain ⟨a, t, ha, haw, ht, hw₂, hya⟩ := G.stage
  have hsub : (a.segment t).trace ⊆ closure half := hya ▸ G.sub
  have himg : zoomEnd e h m = (a.segment t).map (dil ∘ g.f) := by
    rw [← hya]
    refine Eq.trans ?_ (N14_4.mapOnTrace_apply G.sub)
    exact G.img.symm
  have hcomp : ContinuousOn (dil ∘ g.f) (a.segment t).trace := (hdilc.comp_continuousOn hψ.2).mono hsub
  have hmtr : m.trace = g.f '' (a.segment t).trace := by
    have e1 : (zoomEnd e h m).trace = dil '' m.trace := N62_6Fin.trace_map' hdilc.continuousOn
    rw [himg, N62_6Fin.trace_map' hcomp, image_comp] at e1
    exact (image_injective.2 hdili e1).symm
  have hmf : m.finish = g.f (a.segment t).finish := by
    have e1 : (zoomEnd e h m).finish = dil m.finish := N62_6Fin.finish_map' hdilc.continuousOn
    rw [himg, N62_6Fin.finish_map' hcomp] at e1
    exact (hdili e1).symm
  refine ⟨a, t, ha, haw, ht, hw₂, fun q => ?_, hsub, hmtr, hmf, fun p hp hph => hbase p (hsub hp) ?_⟩
  · show dilation (Real.exp (-(e.sign * -h))) (dil (g.f (segChart y q))) = _
    rw [hdil, dil_dil, ← Real.exp_add, show -(e.sign * -h) + -(e.sign * h) = 0 by ring, Real.exp_zero, dil_one, hya]
  · have hqm : g.f p ∈ m.trace := by rw [hmtr]; exact mem_image_of_mem _ hp
    by_contra hne
    have hqU : g.f p ∈ g.region := by
      obtain ⟨s, hs, e⟩ := hqm
      have hs0 : s ≠ 0 := by
        intro e0
        rw [e0] at e
        exact hne (e.symm.trans hm0)
      rw [← e]
      exact hrun s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
    rw [← hbij.image_eq] at hqU
    exact not_mem_image_of_boundary hψ.2 hbij.injOn hgo (hsub hp) hph hqU

variable {g : ChordData} {m : Curve} {d : ChordData} {a : Stage} {t : ℝ≥0}

/-- A point of the line off the arc reads the old word. -/
theorem Cut.old (C : Cut g m d a t) (hg : g.good) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (h : d.f (realPt u) ∉ m.trace) :
    ∃ x₀ ∈ s.ray, d.f (realPt u) = g.f (realPt x₀) ∧ d.w.cum s |u| = g.w.cum s |x₀| := by
  have hp : segChart (a.segment t) (realPt u) ∉ (a.segment t).trace := fun hc =>
    h (by rw [C.tr, C.df]; exact mem_image_of_mem _ hc)
  obtain ⟨x₀, hx₀, e, ec⟩ := N11_4GateGeom.bank_reading hg.1.1 C.stage C.word C.pos s (v := u) hu hp
  exact ⟨x₀, hx₀, by rw [C.df, e], by rw [C.dw, ec]⟩

theorem real_ne {s : Side} {x : ℝ} (hx : x ∈ s.ray) : realPt x ≠ pt 0 := fun h => by
  have h1 : x = 0 := by exact_mod_cast OnePoint.coe_injective h
  have h2 : 0 < s.sign * x := hx
  rw [h1, mul_zero] at h2
  exact lt_irrefl _ h2

/-- **Off the flanks the new word reads nothing**, if the old word does. -/
theorem Cut.path (C : Cut g m d a t) (hg : g.good) {F : Set Sph} (hF : IsClosed F) {s : Side}
    (hold : ∀ x ∈ s.ray, g.f (realPt x) ∉ F → g.w.cum s |x| = 0) {u : ℝ} (hu : u ∈ s.ray) (h : d.f (realPt u) ∉ F) :
    d.w.cum s |u| = 0 := by
  by_cases hcl : segChart (a.segment t) (realPt u) ∈ closure s.physicalRay
  swap
  · rw [C.dw]
    exact cum_off_ray hg.1.1 C.stage C.word C.pos s hu hcl
  by_cases hp : segChart (a.segment t) (realPt u) ∈ (a.segment t).trace
  · have hph : segChart (a.segment t) (realPt u) ∉ half := by
      rcases N14_1.closure_physicalRay s hcl with e | ⟨x₂, -, e⟩
      · rw [e]; exact N15_1.pole_notMem_half
      · rw [← e]; exact N15_1.pt_notMem_half (z := (x₂ : ℂ)) (by simp)
    have h0 := C.base _ hp hph
    rw [C.dw]
    refine base_cum hg.1.1 C.stage C.word C.pos s hu h0 (fun x hx hc => real_ne hx (C.base _ hc ?_)) ?_
    · exact N15_1.pt_notMem_half (z := (x : ℂ)) (by simp)
    · rw [C.df, h0] at h
      have hc : Tendsto (fun x : ℝ => g.f (realPt x)) (𝓝 0) (𝓝 (g.f (pt 0))) := by
        have h1 : Continuous fun x : ℝ => realPt x := OnePoint.continuous_coe.comp Complex.continuous_ofReal
        have h2 : ContinuousOn (fun x : ℝ => g.f (realPt x)) univ :=
          hg.2.1.2.comp h1.continuousOn fun x _ => N9_8.realPt_mem_closure_half x
        have h3 := (continuousOn_univ.1 h2).tendsto 0
        have e0 : realPt 0 = pt 0 := by show pt ((0 : ℝ) : ℂ) = pt 0; rw [Complex.ofReal_zero]
        rwa [e0] at h3
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (hF.isOpen_compl.mem_nhds h))
      exact ⟨δ, hδ, fun x hx hxd => hold x hx (hb (by rwa [Real.dist_0_eq_abs]))⟩
  · obtain ⟨x₀, hx₀, e, ec⟩ := N11_4GateGeom.bank_reading hg.1.1 C.stage C.word C.pos s (v := u) hu hp
    rw [C.dw, ec]
    refine hold x₀ hx₀ ?_
    rw [← e, ← C.df]
    exact h

/-- **Off the path the new word reads the flanks.** -/
theorem Cut.flank (C : Cut g m d a t) (hg : g.good) {P : Set Sph} {r : ℝ} {s : Side}
    (hold : ∀ x ∈ s.ray, g.f (realPt x) ∉ P → g.w.cum s |x| = r) {u : ℝ} (hu : u ∈ s.ray) (h : d.f (realPt u) ∉ P ∪ m.trace) :
    d.w.cum s |u| = r := by
  obtain ⟨x₀, hx₀, e, ec⟩ := C.old hg hu fun hc => h (Or.inr hc)
  rw [ec]
  exact hold x₀ hx₀ fun hc => h (Or.inl (e ▸ hc))

/-- The marks of the new word lie at the old launch or at old marks. -/
theorem Cut.marks (C : Cut g m d a t) (hg : g.good) {u : ℝ} (hu : u ∈ d.w.marks) (h0 : u ≠ 0) :
    d.f (realPt u) = g.launch ∨ ∃ v ∈ g.w.marks, v ≠ 0 ∧ d.f (realPt u) = g.f (realPt v) := by
  rw [C.dw] at hu
  rw [C.df]
  rcases N11_4GateGeom.bank_marks hg.1.1 C.stage C.word C.pos hu h0 with hp | ⟨v, hv, e⟩
  · rw [C.base _ hp (N11_4GateGeom.mark_off_half hg.1.1 C.stage C.word C.pos hu h0)]
    exact Or.inl rfl
  · rw [e]
    by_cases hv0 : v = 0
    · left
      rw [hv0]
      show g.f (pt ((0 : ℝ) : ℂ)) = g.f (pt 0)
      rw [Complex.ofReal_zero]
    · exact Or.inr ⟨v, hv, hv0, rfl⟩

end IGBlueprint.Lib.N11_4Rok

end
