import IGBlueprint.Lib.N6_3MergeAfter
import IGBlueprint.Lib.N5_2ConnectedPrefix
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N5_2L

/-!
# Node 6.3: the second line misses the interval once it has merged

IG.tex 2398-2403: "earlier real contacts near `y` ... merger to infinity since the common suffix
misses `I`". The second line `B` is given by its recentred curve `C` (root `0`) and
`B = C.map (translate y)`. Suppose:

* `B` follows the first line `c` after every finite contact (`merge`, from
  `N6_3MergeAfter.ae_trace_after_merge`);
* `C` meets `c` at run time `sB'`, at the point `translate (-y) (c.run rA)`, away from its start;
* before `sB'`, the points of `B` lie off a set `N` (the earlier real contacts near `y`);
* `c` misses `N` from `rA` on, and `pole ∉ N`.

Then `B` misses `N`. Only the simplicity of `C` and `c` is used, through
`N5_2.prefix_subset_of_connected`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3MissAfter
open IGBlueprint IGBlueprint.Lib

/-- **The merged second line misses the interval.** -/
theorem disjoint_of_merge {c C : Curve} {y : ℝ} {N : Set Sph}
    (hcs : c.Simple) (hCs : C.Simple)
    (merge : (C.map (translate (y : ℂ))).Simple → ∀ sB rA : ℝ, sB ∈ unitInterval → rA ∈ unitInterval →
      (C.map (translate (y : ℂ))).run sB = c.run rA →
      (C.map (translate (y : ℂ))).run sB ≠ pole →
      (C.map (translate (y : ℂ))).run sB ≠ (C.map (translate (y : ℂ))).run 0 →
      (C.map (translate (y : ℂ))).trace ⊆
        (C.map (translate (y : ℂ))).run '' Icc 0 sB ∪ c.run '' Icc rA 1 ∪ {pole})
    {sB' rA : ℝ} (hsB' : sB' ∈ unitInterval) (hrA : rA ∈ unitInterval)
    (hz : translate (y : ℂ) (C.run sB') = c.run rA) (hzf : c.run rA ≠ pole)
    (hz0 : C.run sB' ≠ C.start)
    (hpre : ∀ r ∈ Ico 0 sB', translate (y : ℂ) (C.run r) ∉ N)
    (hafter : Disjoint (c.run '' Icc rA 1) N) (hpole : pole ∉ N) :
    Disjoint (C.map (translate (y : ℂ))).trace N := by
  set f := translate (y : ℂ) with hf
  have hfc : Continuous f := N5_2.continuous_translate _
  have hfi : Function.Injective f := N5_2L.translate_injective _
  set B := C.map f with hB
  have hBs : B.Simple := N59_2.map_simple hCs hfc hfi
  have hBtr : B.trace = f '' C.trace := N7_1C.trace_map C hfc
  have hBstart : B.start = f C.start := by
    rw [hB, N17_2Chart.map_eq isCompact_univ (subset_univ _) hfc.continuousOn, N4_3Rep.start_ofRaw,
      N17_2Chart.comp_apply]
    exact congrArg f (N1_2.run_eq_rep C 0).symm
  -- The contact as a time of `B`.
  have hzB : f (C.run sB') ∈ B.trace := hBtr ▸ ⟨C.run sB', ⟨sB', hsB', rfl⟩, rfl⟩
  obtain ⟨sB, hsB, hsBe⟩ := hzB
  have hB0 : B.run 0 = B.start := rfl
  have hne0 : B.run sB ≠ B.run 0 := by
    rw [hsBe, hB0, hBstart]
    exact fun h => hz0 (hfi h)
  have hzf' : B.run sB ≠ pole := by
    rw [hsBe, hz]
    exact hzf
  have hmerge := merge hBs sB rA hsB hrA (hsBe.trans hz) hzf' hne0
  -- The part of `B` before the contact lies in the image of the part of `C` before it.
  set E := f '' (C.run '' Icc 0 sB') with hE
  have hEc : IsPreconnected E := by
    rw [hE, ← image_comp]
    exact (isPreconnected_Icc).image _ ((hfc.comp (N17_2Window.continuous_run C)).continuousOn)
  have hEsub : E ⊆ B.trace := by
    rw [hBtr]
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨C.run r, ⟨r, ⟨hr.1, hr.2.trans hsB'.2⟩, rfl⟩, rfl⟩
  have hE0 : B.start ∈ E := by
    rw [hBstart]
    exact ⟨C.run 0, ⟨0, ⟨le_rfl, hsB'.1⟩, rfl⟩, rfl⟩
  have hEt : B.run sB ∈ E := hsBe ▸ ⟨C.run sB', ⟨sB', ⟨hsB'.1, le_rfl⟩, rfl⟩, rfl⟩
  have hpref := N5_2.prefix_subset_of_connected hBs hEc hEsub hE0 hsB hEt
  rw [Set.disjoint_left]
  intro p hp hpN
  rcases hmerge hp with (hp1 | hp2) | hp3
  · obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hpref hp1
    rcases hr.2.lt_or_eq with hlt | heq
    · exact hpre r ⟨hr.1, hlt⟩ hpN
    · rw [heq, hz] at hpN
      exact Set.disjoint_left.1 hafter ⟨rA, ⟨le_rfl, hrA.2⟩, rfl⟩ hpN
  · exact Set.disjoint_left.1 hafter hp2 hpN
  · rw [Set.mem_singleton_iff.1 hp3] at hpN
    exact hpole hpN

end IGBlueprint.Lib.N6_3MissAfter
