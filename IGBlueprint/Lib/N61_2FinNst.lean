import IGBlueprint.Lib.N61_2FinNul

/-!
# Node 61.2: `NullStep`

The null set of visited boundary points is read in the uniformizing coordinate of the cell at the time `t` (`N60_1Fin.nestStep`), then on the
circle of accesses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N51_1Fin.Tre (KK Ck)
open IGBlueprint (radialTarget)

variable {K : ℝ} {w : Word} {u : ℂ} {r : Radial}

theorem ang_formula {v : ℂ} (hv : v ∈ H) (x : ℝ) : ang v x = π + 2 * Real.arctan ((x - v.re) / v.im) := by
  have h0 : 0 < v.im := hv
  set y := (x - v.re) / v.im with hy
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  have hm : π + 2 * Real.arctan y ∈ Ioo 0 (2 * π) := ⟨by linarith, by linarith⟩
  have h3 : pos v (π + 2 * Real.arctan y) = x := by
    unfold pos
    rw [show (π + 2 * Real.arctan y) / 2 = Real.arctan y + π / 2 by ring, Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      neg_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan, hy]
    field_simp; ring
  calc ang v x = ang v (pos v (π + 2 * Real.arctan y)) := by rw [h3]
    _ = _ := ang_pos hv hm

theorem ang_diff {v : ℂ} (hv : v ∈ H) : Differentiable ℝ (ang v) := by
  have : ang v = fun x => π + 2 * Real.arctan ((x - v.re) / v.im) := funext (ang_formula hv)
  rw [this]
  exact ((Real.differentiable_arctan.comp ((differentiable_id.sub_const _).div_const _)).const_mul _).const_add _

/-- The chart on the line. -/
theorem KK_real (W : Angle) (t : ℝ≥0) (x : ℝ) : KK u W t (realPt x) = toH u (radialInv W t (cis (W t + ang Complex.I x))) := by
  show diskToHalf u (atInfinity (radialInv W t) (N51_1Fin.Tre.GG W t (pt (x : ℂ)))) = _
  rw [N51_1Fin.Tre.G_pt (by simp)]
  unfold N51_1Fin.Tre.Gg
  rw [hd_real N51_1Fin.Tre.I_mem, ← cis_add]; rfl

/-- **Null accesses** for one path. -/
theorem acc_null (hW : Whole r) (hu : u ∈ H) (t : ℝ≥0)
    (h : volume {x : ℝ | realPt x ∈ closure (toH u '' r.dom t) ∧ realPt x ∈ ((r.arc t).map (diskToHalf u)).trace} = 0) : circleNull (Acc u r t) := by
  have hck : Ck u r.W t := ⟨hu, hW.cont, hW.gen t⟩
  set E : Set Sph := (closure (toH u '' r.dom t) ∩ ((r.arc t).map (diskToHalf u)).trace ∩ frontier half) ∪ {pole} with hE
  have hEc : IsCompact E :=
    (((isClosed_closure.inter (N9_8.isClosed_trace _)).inter isClosed_frontier).union isClosed_singleton).isCompact
  have himg : diskToHalf u '' (pt '' radialDomain r.W t) = toH u '' r.dom t := by rw [image_image]; rfl
  have hUh : toH u '' r.dom t ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact N49_3Fin.toH_mem_half hu (RadSew.radialDomain_subset_D hz)
  have h1 : volume {x : ℝ | realPt x ∈ E} = 0 := by
    refine measure_mono_null (fun x hx => ?_) h
    rcases hx with ⟨⟨a, b⟩, -⟩ | hx
    · exact ⟨a, b⟩
    · exact absurd hx (OnePoint.coe_ne_infty _)
  have hS := N60_1Fin.nestStep (KK u r.W t) (toH u '' r.dom t) E (himg ▸ hck.extended) hUh hEc
    (union_subset inter_subset_right (singleton_subset_iff.2 N17_2Far.pole_mem_frontier)) h1
  set S := {x : ℝ | KK u r.W t (realPt x) ∈ E} with hSd
  have hsub : {θ : ℝ | cpt θ ∈ Acc u r t} ⊆ ⋃ n : ℤ, ({r.W t + n * (2 * π)} ∪ (fun x => r.W t + ang Complex.I x + n * (2 * π)) '' S) := by
    rintro θ ⟨θ', he, hA⟩
    rw [← OnePoint.coe_injective he] at hA
    set φ := toIcoMod Real.two_pi_pos 0 (θ - r.W t) with hφ
    set n := toIcoDiv Real.two_pi_pos 0 (θ - r.W t) with hn
    have hm : φ ∈ Ico 0 (2 * π) := by have := toIcoMod_mem_Ico Real.two_pi_pos 0 (θ - r.W t); rwa [zero_add] at this
    have hθ : θ = r.W t + φ + n * (2 * π) := by
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (θ - r.W t)
      rw [← hφ, ← hn, zsmul_eq_mul] at this; linarith
    refine mem_iUnion.2 ⟨n, ?_⟩
    rcases hm.1.eq_or_lt with h0 | h0
    · left; rw [mem_singleton_iff, hθ, ← h0, add_zero]
    · right
      have hφm : φ ∈ Ioo 0 (2 * π) := ⟨h0, hm.2⟩
      refine ⟨pos Complex.I φ, ?_, by show r.W t + ang _ _ + _ = θ; rw [ang_pos N51_1Fin.Tre.I_mem hφm, hθ]⟩
      have hcis : cis (r.W t + φ) = cis θ := by
        rw [hθ]; unfold cis
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-n, by push_cast; ring⟩
      show KK u r.W t (realPt _) ∈ E
      rw [KK_real, ang_pos N51_1Fin.Tre.I_mem hφm, hcis]
      rcases hA with hA | ⟨hA, hA'⟩
      · exact Or.inr hA
      · refine Or.inl ⟨⟨?_, hA'⟩, hA⟩
        have h2 := hW.inv_mem_closure t (N47_2Fin.cis_mem θ)
        rw [← hW.dom_eq, show r.inv t '' D = radialInv r.W t '' D from rfl, (hW.gen t).2.2.1.image_eq] at h2
        exact image_closure_subset_closure_image (N49_3Fin.continuous_toH hu) (mem_image_of_mem _ h2)
  refine measure_mono_null hsub (measure_iUnion_null fun n => measure_union_null (measure_singleton _) ?_)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ hS
  exact (((ang_diff N51_1Fin.Tre.I_mem).const_add _).add_const _).differentiableOn

/-- **`NullStep`.** -/
theorem nullStep : NullStep := by
  intro h35 K w u hK hw hu t
  obtain ⟨ε, hε, hgood⟩ := good_ae h35 hK hw hu
  rcases (zero_le : 0 ≤ t).eq_or_lt with h0 | h0
  · filter_upwards [hgood] with g ⟨hR, _, _, _⟩ _
    refine acc_null hR.whole hu t (measure_mono_null (t := {x : ℝ | realPt x = toH u ((radialTarget K w u g).tip 0)}) (fun x hx => ?_) ?_)
    · have h1 := hx.2
      rw [half_trace hR.whole hu, ← h0] at h1
      obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h1
      rw [show s = 0 from le_antisymm hs.2 zero_le] at he
      exact he.symm
    · refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
      exact Complex.ofReal_injective (OnePoint.coe_injective (hx.trans hy.symm))
  · filter_upwards [hgood, seen_null h35 hK hw hu h0] with g ⟨hR, _, _, hG⟩ hg ht
    refine acc_null hR.whole hu t ?_
    have hcell : ((((radialTarget K w u g).arc t).map (diskToHalf u)).atPoint u) = toH u '' (radialTarget K w u g).dom t :=
      N51_1Fin.cell_eq (N51_1Fin.Good.tame hG) hR.gen hR.whole hu t
    have h1 : volume {x : ℝ | realPt x = (((radialTarget K w u g).arc t).map (diskToHalf u)).finish} = 0 :=
      Set.Subsingleton.measure_zero (fun x hx y hy => Complex.ofReal_injective (OnePoint.coe_injective (hx.trans hy.symm))) _
    refine measure_mono_null (fun x hx => ?_) (measure_union_null (hg ht) h1)
    by_cases hf : realPt x = (((radialTarget K w u g).arc t).map (diskToHalf u)).finish
    · exact Or.inr hf
    · exact Or.inl ⟨by rw [hcell]; exact hx.1, hx.2, hf⟩

end IGBlueprint.Lib.N61_2Fin
