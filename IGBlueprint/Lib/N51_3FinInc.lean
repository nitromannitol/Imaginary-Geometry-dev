import IGBlueprint.Lib.N51_3FinInb
import IGBlueprint.Lib.N51_3FinPlc
import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N51_1FinRotBlk
import IGBlueprint.Lib.N49_1FinBlk

/-!
# Node 51.3: the loop of a cell

`Loop f U G b`: the image `b` of a rooted filling `G` of the half-plane under the chart `f` of a cell `U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

/-- What is used of a rooted filling. -/
structure Rfl (G : Curve) (y : SeedList) : Prop where
  chord : IsChord half pole pole G
  tr : G.trace = closure half
  vis : G.denseVisits y
  mid : ∃! t, t ∈ G.times (pt Complex.I)

theorem rfl_ae (h49 : Stm49_2) {K : ℝ} (hK : narrow K) {y : SeedList} (hy : inHalf y) (s : Side) :
    ∀ᵐ h ∂s.rootLaw K, Rfl (rootFill K s h) y := by
  obtain ⟨-, -, -, -, h1, h2, -, -⟩ := (h49 K s hK).2.1
  obtain ⟨z, hz, m, hm⟩ := N44_1Fin.list_through (v := Complex.I) I_mem
  filter_upwards [h1, h2 y hy, h2 z hz] with h a1 a2 a3
  exact ⟨a1.1, a1.2, a2, hm ▸ a3.1 m⟩

section
variable {G : Curve} {y : SeedList} {f : SphereMap} {U : Region} (hG : Rfl G y) (hf : Extended f half U) (hU : U ⊆ half)
include hG hf hU

/-- A clock of the loop which is strictly monotone. -/
theorem loop_clock (hy : inHalf y) : ∃ φ, Clocked (G.map f) (f ∘ G.run) φ ∧ StrictMonoOn φ I := by
  obtain ⟨φ, hφ⟩ := N36_2Fin.Phy.clock_of hf.2 hG.tr.subset
  refine ⟨φ, hφ, fun s hs s' hs' hss => lt_of_le_of_ne (hφ.mono hs hs' hss.le) fun e => ?_⟩
  obtain ⟨i, h1, h2⟩ := N44_1Fin.Cod.time_between hG.vis.2 hs.1 hss hs'.2
  obtain ⟨j, h3, h4⟩ := N44_1Fin.Cod.time_between hG.vis.2 (hs.1.trans h1.le) h2 hs'.2
  have a1 := N44_1Fin.Cod.visit_mem G (y i)
  have a2 := N44_1Fin.Cod.visit_mem G (y j)
  have h5 : φ (G.firstTime {pt (y i)}) = φ (G.firstTime {pt (y j)}) := by
    refine le_antisymm (hφ.mono a1 a2 h3.le) ?_
    exact ((hφ.mono a2 hs' h4.le).trans e.symm.le).trans (hφ.mono hs a1 h1.le)
  have h6 := hφ.run _ a1
  rw [h5, hφ.run _ a2] at h6
  simp only [Function.comp_apply, N44_1Fin.Cod.visit_run hG.vis] at h6
  have hm : ∀ i, pt (y i) ∈ half := fun i => ⟨y i, hy.1.1 (mem_range_self i), rfl⟩
  have h7 := hf.1.2.2.1.injOn (hm j) (hm i) h6
  rw [h7] at h3
  exact lt_irrefl _ h3

/-- An interior point which is visited once. -/
theorem loop_once {φ : ℝ → ℝ} (hφ : Clocked (G.map f) (f ∘ G.run) φ) {v : ℂ} (hv : v ∈ H) {s : ℝ} (hs : s ∈ I) (hr : G.run s = pt v)
    (ho : ∀ s' ∈ I, G.run s' = pt v → s' = s) : (G.map f).run (φ s) = f (pt v) ∧
      ∀ u' ∈ I, (G.map f).run u' = (G.map f).run (φ s) → u' = φ s := by
  have h1 : (G.map f).run (φ s) = f (pt v) := by rw [hφ.run s hs, Function.comp_apply, hr]
  refine ⟨h1, fun u' hu' he => ?_⟩
  obtain ⟨s', hs', rfl⟩ := hφ.surj hu'
  rw [h1, hφ.run s' hs'] at he
  rw [ho s' hs' (N49_1Fin.only_pt hf hU (hG.tr ▸ ⟨s', hs', rfl⟩) hv he)]

/-- **The loop.** -/
theorem loop (hy : inHalf y) : (G.map f).run 0 = f pole ∧ (G.map f).run 1 = f pole ∧ (G.map f).trace = closure U ∧
    (∀ s s' : ℝ, 0 ≤ s → s < s' → s' ≤ 1 → ∃ r ∈ Ioo s s', (G.map f).run r ∈ U ∧ ∀ r' ∈ I, (G.map f).run r' = (G.map f).run r → r' = r) ∧
    ∃ u ∈ I, (G.map f).run u = f (pt Complex.I) ∧ ∀ u' ∈ I, (G.map f).run u' = (G.map f).run u → u' = u := by
  obtain ⟨φ, hφ, hs⟩ := loop_clock hG hf hU hy
  refine ⟨?_, ?_, ?_, fun s s' h0 h1 h2 => ?_, ?_⟩
  · exact (N6_4Fin.start_map_on hG.tr.subset hf.2).trans (congrArg f hG.chord.1)
  · exact (N6_4Fin.finish_map_on hG.tr.subset hf.2).trans (congrArg f hG.chord.2.1)
  · rw [N6_4Fin.trace_map_on N6_4Fin.cpt_half hG.tr.subset hf.2, hG.tr, image_closure_of_isCompact N6_4Fin.cpt_half hf.2, hf.1.2.2.1.image_eq]
  · obtain ⟨a, ha, rfl⟩ := hφ.surj (show s ∈ I from ⟨h0, h1.le.trans h2⟩)
    obtain ⟨a', ha', rfl⟩ := hφ.surj (show s' ∈ I from ⟨h0.trans h1.le, h2⟩)
    have h3 := (hs.lt_iff_lt ha ha').1 h1
    obtain ⟨i, h4, h5⟩ := N44_1Fin.Cod.time_between hG.vis.2 ha.1 h3 ha'.2
    have a1 := N44_1Fin.Cod.visit_mem G (y i)
    have a2 := N44_1Fin.Cod.visit_run hG.vis i
    have hv : y i ∈ H := hy.1.1 (mem_range_self i)
    obtain ⟨a3, a4⟩ := loop_once hG hf hU hφ hv a1 a2 fun s' hs' e => (hG.vis.1 i).unique ⟨hs', e⟩ ⟨a1, a2⟩
    exact ⟨_, ⟨hs ha a1 h4, hs a1 ha' h5⟩, a3 ▸ hf.1.2.2.1.mapsTo ⟨y i, hv, rfl⟩, a4⟩
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hG.mid
    obtain ⟨a3, a4⟩ := loop_once hG hf hU hφ I_mem h1 h2 fun s' hs' e => h3 s' ⟨hs', e⟩
    exact ⟨_, hφ.maps h1, a3, a4⟩

end

end IGBlueprint.Lib.N51_3Fin
