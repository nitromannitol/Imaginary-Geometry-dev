import IGBlueprint.Lib.N49_3FinDefs
import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N35_4FinRad
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N40_2RepPath

/-!
# Node 49.3: the radial path of an interior target

`ae_run`: the facts of `Run` for the radial law of the circular word. `runStep`: they pass to the path read from the field, since the
disc field seen from the target has the law of the second marginal of the disc kernel (`DiskLaw`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The first and the last mark of the circular word. -/
theorem circ_ends (w : Word) (K : ℝ) (u : ℂ) : ∃ i j : (w.circular K u).Idx,
    (∀ k, i ≤ k ∧ k ≤ j) ∧ (w.circular K u).offset i = 0 ∧ (w.circular K u).offset j = 0 ∧
      (w.circular K u).v i = (w.circular K u).w ∧ (w.circular K u).v j = (w.circular K u).w + 2 * π := by
  have hne : 0 < (w.circular K u).data.length := by simp [Word.circular]
  have h0 : ∀ k : (w.circular K u).Idx, (w.circular K u).turns k = 0 := fun k => by
    have h1 : (w.circular K u).data.get k ∈ (w.circular K u).data := List.get_mem _ _
    show ((w.circular K u).data.get k).2.2 = 0
    simp only [Word.circular, List.mem_append, List.mem_map, List.mem_singleton] at h1
    rcases h1 with (⟨p, -, h⟩ | h) | ⟨p, -, h⟩
    · exact (congrArg (fun x : ℝ × ℝ × ℤ => x.2.2) h).symm
    · exact congrArg (fun x : ℝ × ℝ × ℤ => x.2.2) h
    · exact (congrArg (fun x : ℝ × ℝ × ℤ => x.2.2) h).symm
  refine ⟨⟨0, hne⟩, ⟨(w.circular K u).data.length - 1, by omega⟩, fun k => ⟨Nat.zero_le _, Nat.le_sub_one_of_lt k.2⟩, ?_, ?_, ?_, ?_⟩
  · unfold CircleWord.offset; rw [h0]; simp
  · unfold CircleWord.offset; rw [h0]; simp
  · show ((w.circular K u).data.get ⟨0, hne⟩).1 = _
    simp [Word.circular]
  · show ((w.circular K u).data.get ⟨(w.circular K u).data.length - 1, _⟩).1 = _
    rw [List.get_eq_getElem, ← List.getLast_eq_getElem (List.ne_nil_of_length_pos hne)]
    simp [Word.circular, fullTurn]

/-- **The facts of the radial law.** -/
theorem ae_run (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ r ∂radial K 0 (w.circular K u), Run (w.circular K u) r := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hleg
  have hc : -2 < (w.circular K u).total := by rw [htot]; linarith [hK.1]
  obtain ⟨i, j, hends, oi, oj, vi, vj⟩ := circ_ends w K u
  filter_upwards [N35_2Fin.ae_good (μ := 0) hK0 hε hcl, N35_4FinRad.ae_fine (μ := 0) hK0 hleg hc,
    N21_1Pair.ae_radialValidityEvent (μ := 0) hK0 hleg.1,
    N35_2Fin.ae_fuse' (μ := 0) hK0 hε hc (by rw [htot]; linarith [hK.2]) hcl] with r h1 h2 h3 h4
  obtain ⟨hg, h0⟩ := h1
  obtain ⟨B, -, -, hrun, hW⟩ := hg.run
  have hW0 : r.W 0 = (w.circular K u).w := congrArg CircleWord.w h0
  have gi : ∀ {k : (w.circular K u).Idx}, (w.circular K u).offset k = 0 → r.gap (w.circular K u) k = fun t => r.V k.val t - r.W t :=
    fun hk => funext fun t => by unfold Radial.gap; rw [hk, add_zero]
  have hV0 : ∀ k : (w.circular K u).Idx, r.V k.val 0 = (w.circular K u).v k := fun k => by
    have e := congrArg CircleWord.data h0
    have e1 := List.ofFn_injective (e.trans (List.ofFn_get (w.circular K u).data).symm)
    exact congrArg Prod.fst (congrFun e1 k)
  have hV : ∀ k : (w.circular K u).Idx, (w.circular K u).offset k = 0 → ∀ t,
      r.V k.val t = r.V k.val 0 + cotInt (fun s => r.V k.val s - r.W s) t := fun k hk t => by
    have a1 := hrun.eq k t
    have a2 := hW t
    rw [← gi hk]
    have a3 : ∑ i, (w.circular K u).ρ i / 2 * cotInt (r.gap (w.circular K u) i) t =
        (∑ i, (w.circular K u).ρ i * cotInt (r.gap (w.circular K u) i) t) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [a3] at a1
    have a4 := congrFun (gi hk) t
    have a5 := congrFun (gi hk) 0
    linarith
  have hm := fun t => hrun.mono i j t (hends i).2
  refine ⟨⟨h2.life, h2.valid, h2.lim, h2.cont⟩, N40_2Cor.allGen_of_event hg.life ⟨hg.contW, hg.contV⟩ h3, ⟨i, j, oi, oj,
    ⟨hg.contV _, hg.contV _, by rw [hV0, vi, hW0], by rw [hV0, vj, hW0], fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
      hV i oi, hV j oj⟩, fun t k => ⟨hrun.mono _ _ t (hends k).1, hrun.mono _ _ t (hends k).2⟩⟩, hrun.cont, h4⟩
  · have := hm t; rw [gi oi, gi oj] at this; linarith
  · have := (hrun.mem i t).1; rw [gi oi] at this; linarith
  · have := (hrun.mem j t).2; rw [gi oj] at this; linarith
  · have := hrun.nc i t; rwa [gi oi] at this
  · have := hrun.nc j t; rwa [gi oj] at this

/-- **The radial path read from the field.** -/
theorem runStep (hD : DiskLaw) : RunStep := by
  intro K w hK hw u hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hc := N35_3.circular35 K w hK.1 hw u hu
  have hl := hD K w hK.1 hw u hu hc
  have hs := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K u) hK0).2 _ hc.1.1).1
  have hv := (jointDisk_spec (b := 0) hK0).2 (w.diskConstant K u) _ hc.1
  have h1 := ae_run hK hw hu
  set F : DiskField → Radial := fun h => IGBlueprint.jointDisk K 0 ((w.diskConstant K u, w.circular K u), h) with hF
  have h2 : (w.field K).map (fun g => F (diskTargetField K u g)) = radial K 0 (w.circular K u) := by
    have e1 := hs.1
    rw [zero_div] at e1
    have e2 : (w.field K).map (diskTargetField K u) = (diskK K 0 (w.diskConstant K u) (w.circular K u)).map Prod.snd :=
      hl.2.trans hs.2.symm
    rw [← e1, ← Measure.map_congr hv.2]
    show Measure.map (F ∘ diskTargetField K u) _ = Measure.map (F ∘ Prod.snd) _
    rw [← AEMeasurable.map_map_of_aemeasurable hv.1.aemeasurable hl.1, e2, Measure.map_map hv.1 measurable_snd]
  rw [← h2] at h1
  have h3 : ∀ᵐ g ∂w.field K, Run (w.circular K u) (F (diskTargetField K u g)) := ae_of_ae_map (hv.1.comp_aemeasurable hl.1) h1
  exact h3

end IGBlueprint.Lib.N49_3Fin
