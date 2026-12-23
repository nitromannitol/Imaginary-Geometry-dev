import IGBlueprint.Lib.N36_3CutMatch
import IGBlueprint.Lib.N36_3CutPhi
import IGBlueprint.Lib.N36_3Dom
import IGBlueprint.Lib.N36_3BranchMeas

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

variable {K : ℝ} {w : Word} {h : HField} {z : ℕ → ℂ}

private theorem pt_eq_disk_zero (u : ℂ) : pt u = diskToHalf u (pt 0) := by
  rw [diskToHalf_pt zero_ne_one]
  simp [dh]

private theorem seed_not_mem {u : ℂ} (hu : u ∈ H) {r : Radial}
    (hg : ∀ x : ℝ≥0, diskGenerated r.W x) (c : ℝ) : pt u ∉ path u r '' Icc 0 c := by
  rintro ⟨v, -, hv⟩
  change diskToHalf u (pt (r.tip v.toNNReal)) = pt u at hv
  rw [pt_eq_disk_zero u] at hv
  have h0 : r.tip v.toNNReal = 0 := diskToHalf_pt_injective hu hv
  have h1 := zero_mem_radialDomain (hg v.toNNReal)
  rw [(hg v.toNNReal).2.2.2.2.2] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨v.toNNReal, ⟨zero_le, le_rfl⟩, h0⟩

/-- While the branches of the seeds `0` and `m` agree (up to a time change), the seed `m` is
in the disk domain of the branch of the seed `0`. -/
theorem sep_mem_dom (hz : inHalf z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid)
    (m : ℕ) {τ σ : ℝ≥0}
    (hseg : seg (path (z 0) (radialTarget K w (z 0) h)) 0 τ =
      seg (path (z m) (radialTarget K w (z m) h)) 0 σ)
    {s : ℝ≥0} (hs : s < τ) :
    hd (z 0) (z m) ∈ radialDomain (radialTarget K w (z 0) h).W s := by
  set r0 := radialTarget K w (z 0) h with hr0
  set rm := radialTarget K w (z m) h with hrm
  have hu : z 0 ∈ H := hz.1.1 (mem_range_self _)
  have hv : z m ∈ H := hz.1.1 (mem_range_self _)
  have haD : hd (z 0) (z m) ∈ D := hd_mem_D hu hv
  have hg0 (x : ℝ≥0) : diskGenerated r0.W x :=
    (hr 0).2.2 x (by rw [(hr 0).1]; exact ENNReal.coe_lt_top)
  have hgm (x : ℝ≥0) : diskGenerated rm.W x :=
    (hr m).2.2 x (by rw [(hr m).1]; exact ENNReal.coe_lt_top)
  have key (s : ℝ≥0) (hs0 : 0 < s) (hs : s < τ) :
      hd (z 0) (z m) ∈ radialDomain r0.W s := by
    have hF : Trace (path (z 0) r0) := path_trace hu (hr 0).1 (hr 0).2
    have hG : Trace (path (z m) rm) := path_trace hv (hr m).1 (hr m).2
    have hτ : (0 : ℝ) < τ := NNReal.coe_pos.2 (hs0.trans hs)
    have hsr : (s : ℝ) < τ := NNReal.coe_lt_coe.2 hs
    have hs0r : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
    obtain ⟨hσ, θ, hθc, hθm, h0, hτσ, he⟩ := Trace.tc hF hG hτ σ.coe_nonneg hseg
    have hθs0 : 0 < θ s := by
      rw [← h0]
      exact hθm (left_mem_Icc.2 hτ.le) ⟨hs0r.le, hsr.le⟩ hs0r
    have hθsσ : θ s < σ := by
      rw [← hτσ]
      exact hθm ⟨hs0r.le, hsr.le⟩ (right_mem_Icc.2 hτ.le) hsr
    have hstem : seg (path (z 0) r0) 0 s = seg (path (z m) rm) 0 (θ s) := by
      have h1 := TC_restrict hθc hθm he (le_refl 0) hsr.le
      rw [h0] at h1
      exact seg_eq_of_TC hF.cont hG.cont hs0r.le h1
    have harc : seg (path (z 0) r0) s τ = seg (path (z m) rm) (θ s) σ := by
      have h1 := TC_restrict hθc hθm he hs0r.le (le_refl (τ : ℝ))
      rw [hτσ] at h1
      exact seg_eq_of_TC hF.cont hG.cont hsr.le h1
    set c : ℝ≥0 := (θ s).toNNReal with hc
    have hcθ : (c : ℝ) = θ s := Real.coe_toNNReal _ hθs0.le
    set a : Excursion := ⟨0, s, τ⟩ with ha
    set b : Excursion := ⟨m, c, σ⟩ with hb
    have hcσ : c ≤ σ := by
      rw [← NNReal.coe_le_coe, hcθ]
      exact hθsσ.le
    have hsa : stemAt K w z h a = seg (path (z 0) r0) 0 s := by
      show pieceAt K w z h a 0 s = _
      rw [pieceAt_eq K z w h a zero_le, NNReal.coe_zero]
    have hsb : stemAt K w z h b = seg (path (z m) rm) 0 (θ s) := by
      show pieceAt K w z h b 0 c = _
      rw [pieceAt_eq K z w h b zero_le, NNReal.coe_zero, hcθ]
    have haa : arcAt K w z h a = seg (path (z 0) r0) s τ := pieceAt_eq K z w h a hs.le
    have hab : arcAt K w z h b = seg (path (z m) rm) (θ s) σ := by
      show pieceAt K w z h b c σ = _
      rw [pieceAt_eq K z w h b hcσ, hcθ]
    have hsame : sameBirthAt K w z h a b := by
      refine ⟨by rw [hsa, hsb, hstem], seg (path (z 0) r0) s τ,
        Trace.nontrivial hF hs0r.le hsr, ?_, ?_⟩
      · rw [haa]
        exact seg_prefix hF.cont hsr le_rfl (hF.noPause hs0r.le)
      · rw [hab, ← harc]
        exact seg_prefix hF.cont hsr le_rfl (hF.noPause hs0r.le)
    have hdom := birthDom_eq K w z h hz hr a b hs hcσ hsame
    -- the seed `m` is in the birth domain of `b`
    have hpm : pt (z m) ∈ birthDom K w z h b := by
      refine mem_connectedComponentIn ⟨⟨z m, hv, rfl⟩, fun hin => ?_⟩
      rw [hsb, seg_trace hG.cont hθs0.le] at hin
      exact seed_not_mem hv hgm _ hin
    rw [← hdom] at hpm
    unfold birthDom at hpm
    set C := connectedComponentIn (half \ (stemAt K w z h a).trace) (pt (z a.index)) with hC
    have hCsub : C ⊆ half \ (stemAt K w z h a).trace := connectedComponentIn_subset _ _
    have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
    set S : Set ℂ := backDisk (z 0) '' C with hS
    have hSc : IsPreconnected S :=
      hCc.image _ ((continuousOn_backDisk hu).mono fun x hx => subset_closure (hCsub hx).1)
    have h0S : (0 : ℂ) ∈ S := by
      refine ⟨pt (z 0), mem_connectedComponentIn ⟨⟨z 0, hu, rfl⟩, fun hin => ?_⟩, ?_⟩
      · rw [hsa, seg_trace hF.cont s.coe_nonneg] at hin
        exact seed_not_mem hu hg0 _ hin
      · rw [pt_eq_disk_zero (z 0), backDisk_diskToHalf hu (by simp)]
    have haS : hd (z 0) (z m) ∈ S := by
      refine ⟨pt (z m), hpm, ?_⟩
      have h1 : hd (z 0) (z m) ≠ 1 := by
        intro h1
        have h2 := haD
        rw [h1, mem_D] at h2
        simp at h2
      have h2 : diskToHalf (z 0) (pt (hd (z 0) (z m))) = pt (z m) := by
        rw [diskToHalf_pt h1, dh_hd hu (sub_star_ne' hu (subset_closure hv))]
      rw [← h2, backDisk_diskToHalf hu (le_of_lt (mem_D.1 haD))]
    have hSD : S ⊆ D \ radialTip r0.W '' Icc 0 s := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hxh, hxs⟩ := hCsub hx
      refine ⟨mem_D.2 (norm_backDisk_lt hu hxh), fun ⟨v, hv', hvx⟩ => hxs ?_⟩
      have h1 : path (z 0) r0 v = x := by
        show diskToHalf (z 0) (pt (r0.tip (v : ℝ).toNNReal)) = x
        rw [Real.toNNReal_coe]
        have h2 : r0.tip v = backDisk (z 0) x := hvx
        rw [h2, diskToHalf_backDisk hu (subset_closure hxh)]
      rw [hsa, seg_trace hF.cont s.coe_nonneg]
      exact ⟨v, ⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv'.2⟩, h1⟩
    rw [(hg0 s).2.2.2.2.2]
    exact hSc.subset_connectedComponentIn h0S hSD haS
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with hs0 | hs0
  · subst hs0
    refine ⟨fun _ => hd (z 0) (z m), rfl, fun _ _ => haD, fun x hx => ?_⟩
    have h1 : Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ) \ {x} = ∅ := by
      rw [NNReal.coe_zero, Icc_self] at hx ⊢
      rw [mem_singleton_iff.1 hx, sdiff_self]
    rw [hasDerivWithinAt_iff_tendsto_slope, h1, nhdsWithin_empty]
    exact tendsto_bot
  · exact key s hs0 hs

end IGBlueprint.Lib.N36_3
