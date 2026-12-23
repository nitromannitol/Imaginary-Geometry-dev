import IGBlueprint.Lib.N40_2CorDefs
import IGBlueprint.Lib.N24_2FinFull
import IGBlueprint.Lib.RepDisk

/-!
# Node 40.2, corrected form: the rational dictionary, and the two choices at a fixed word

`rational_dense`: the last clause of the corrected statement. `diskVersion_ae_eq`: at a fixed legal
word the frozen choice `diskVersion` and the joint choice `diskVersion'` agree almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Cor

open IGBlueprint.Lib.RepDisk

/-! ### The rational dictionary -/

theorem measurableSet_later (x : ℝ) :
    MeasurableSet {r : Instructions | ∀ i ∈ r, i.2 < x} := by
  have he : {r : Instructions | ∀ i ∈ r, i.2 < x} =
      ⋂ n : ℕ, {r | r[n]? ∈ insert none (some '' {i : ℝ × ℝ | i.2 < x})} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n
      rcases hn : r[n]? with _ | i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨i, h i (List.mem_of_getElem? hn), rfl⟩
    · intro h i hi
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
      have := h n
      rw [hn] at this
      rcases this with h1 | ⟨j, hj, h1⟩
      · exact absurd h1 (by simp)
      · rw [← Option.some.inj h1]; exact hj
  have hm (n : ℕ) : Measurable fun r : Instructions => r[n]? :=
    (measurable_pi_apply n).comp (comap_measurable fun l : Instructions => fun i : ℕ => l[i]?)
  rw [he]
  refine MeasurableSet.iInter fun n => hm n ?_
  have h1 : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have h2 : MeasurableSet (some '' {i : ℝ × ℝ | i.2 < x}) :=
    MeasurableSpace.measurableSet_generateFrom
      (mem_insert_of_mem _ ⟨_, measurableSet_lt measurable_snd measurable_const, rfl⟩)
  exact h1.union h2

theorem rational_valid (q : ℕ → ℚ) (θ : ℝ) (n : ℕ) : (PlaneDictionary.rational q θ n).valid := by
  refine ⟨?_, ?_, ?_⟩
  · show Measurable fun x : Instructions × PlaneRay =>
      if ∀ i ∈ x.1, i.2 < (q n : ℝ) then some (q n : ℝ) else none
    exact Measurable.ite (measurable_fst (measurableSet_later _)) measurable_const measurable_const
  · intro r e s h i hi
    simp only [PlaneDictionary.rational] at h
    split_ifs at h with hr
    rw [← Option.some.inj h]
    exact hr i hi
  · intro r e f t _
    exact Iff.rfl

theorem rational_dense (p : Seed) {q : ℕ → ℚ} (hq : Function.Surjective q) (A : Set ℝ) :
    dense' (PlaneDictionary.rational q) p A := by
  refine ⟨fun θ _ n => rational_valid q θ n, ae_of_all _ fun h u _ => ?_⟩
  intro c _ a b hab hs
  obtain ⟨x, hax, hxb⟩ := exists_rat_btwn hab
  obtain ⟨n, rfl⟩ := hq x
  refine ⟨n, (q n : ℝ), ⟨hax, hxb⟩, ?_⟩
  exact ite_eq_left fun i hi => (hs i hi).trans_lt hax

/-! ### A fixed word -/

theorem exists_version {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal) :
    ∃ F, DiskVersion q b C a F := by
  have hL := RepDisk.diskKernels_diskK (b := b) (C := C) hq
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hg := (N24_2Fin.ae_rg (μ := b / Real.sqrt q) hq hε hcl).mono fun r hr => hr.gp
  have h24 : N24_2Fin.GraphClause := fun q b C o h1 h2 => (N24_1Fin.n24_1_of.2 q b C o h1 h2).2
  obtain ⟨f, hf, hfe⟩ := N24_2Fin.recovers_of_core h24 hq hL ha
    (N24_2Fin.core_disk hq ha.1 hL hg)
  exact ⟨f, hf, hfe.mono fun x hx => hx.symm⟩

/-- The joint choice is a version of the path at every legal word. -/
theorem version_legal {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal) :
    DiskVersion q b C a (diskVersion' q b C a) :=
  RepDisk.diskVersion_diskVersion' hq ha.1 (exists_version hq ha)

/-- **Step 2.** At a fixed legal word the frozen and the joint choice agree almost surely. -/
theorem diskVersion_ae_eq {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal) :
    ∀ᵐ x ∂diskK q b C a, diskVersion q b C a x.2 = diskVersion' q b C a x.2 :=
  (RepDisk.diskVersion'_ae_eq hq ha.1 (exists_version hq ha)).mono fun _ h => h.symm

end IGBlueprint.Lib.N40_2Cor
