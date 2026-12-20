import IGBlueprint.Lib.N1_3Boundary
import IGBlueprint.Lib.N1_3Erase
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N3_2

/-! The variance-two example, including restart with a passive finite mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_3
open IGBlueprint N1_1 StrongMarkov

theorem bare_ready : Word.bare.ready := by
  exact ⟨ordered_bare, N15_2.not_threshold_of_neg bare_sumL bare_sumR _ _ _⟩

theorem bare_trace : ∀ᵐ c ∂chordal 2 .bare, c.realTrace ⊆ {0} := by
  have hr : OpenReading .bare .right (Ioi 0) 0 := by
    refine ⟨isOpen_Ioi, isConnected_Ioi, ?_, fun x _ => ?_⟩
    · simp [Side.ray,Side.sign]; exact fun _ h => h
    · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hl : OpenReading .bare .left (Iio 0) 0 := by
    refine ⟨isOpen_Iio, isConnected_Iio, ?_, fun x _ => ?_⟩
    · simp [Side.ray,Side.sign]; exact fun _ h => h
    · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hk : ordinary 2 := by norm_num [ordinary]
  have ha : avoid 2 ≤ 0 := by norm_num [avoid]
  filter_upwards [N5_1Full.n5_1_full 2 .bare _ _ _ hk bare_ready hr ha,
    N5_1Full.n5_1_full 2 .bare _ _ _ hk bare_ready hl ha] with c hR hL x hx
  exact le_antisymm (le_of_not_gt fun h => disjoint_left.mp hR hx h)
    (le_of_not_gt fun h => disjoint_left.mp hL hx h)

theorem extreme_of_trivial {c : Curve} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ y : ℝ, 0 < y → realPt y ∉ c.trace) :
    sSup (insert x (c.realTrace ∩ Ici 0)) = x := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_insert _ _,?_⟩
  rintro y (rfl|hy)
  · exact le_rfl
  · exact le_of_not_gt fun he => h y (hx.trans_lt he) hy.1

theorem bare_mark {x : ℝ} (hx : 0 ≤ x) :
    RestartU (chordal 2 .bare) (MarkQ (fun _ => chordal 2 .bare) x) := by
  have hk : (0 : ℝ) < 2 := by norm_num
  have hg := ae_goodSt hk ordered_bare bare_sumL bare_sumR
  refine ⟨StageLaw.isProbabilityMeasure_chordal hk ordered_bare,?_,?_⟩
  · filter_upwards [N15_1.ae_start_ready hk bare_ready,
      N15_2.ae_finish_pole hk ordered_bare bare_sumL bare_sumR,
      N3_2.ae_trace hk ordered_bare,bare_trace] with c h0 hf ht hr
    exact ⟨⟨h0,hf,ht⟩,measure_mono_null hr (measure_singleton _)⟩
  intro S hS
  by_cases h : c0 ∈ S.hits
  · apply restart_c0 hk ordered_bare hS hg h (R := MarkQ (fun _ => chordal 2 .bare) x)
    have he := extreme_of_trivial (c := c0) hx (by
      intro y hy
      rw [trace_c0,mem_singleton_iff]
      exact fun hz => hy.ne' (Complex.ofReal_eq_zero.mp (OnePoint.coe_injective hz)))
    refine ⟨x,⟨hx,by rw [he]; rfl,?_⟩,rfl⟩
    rw [he]
    exact (show Function.Injective realPt from
      fun _ _ h => Complex.ofReal_injective (OnePoint.coe_injective h)).injOn.bijOn_image
  refine restart_live hk ordered_bare hS hg h (Λ := fun _ => chordal 2 .bare)
    (R := MarkQ (fun _ => chordal 2 .bare) x)
    (Eventually.of_forall fun a _ => by rw [reword_bare]) ?_
  have htr : ∀ᵐ a ∂stageLaw 2 .bare, a.path.realTrace ⊆ {0} :=
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk ordered_bare) bare_trace
  filter_upwards [hg,htr] with a ha htrace hlive
  let t := (hitE S a).toNNReal
  have ht : 0 < t := ENNReal.toNNReal_pos (hitE_ne_zero hS h ha) (hitE_lt_top hS ha hlive).ne
  have hav (y : ℝ) (hy : 0 < y) : realPt y ∉ (a.segment t).trace := by
    rw [trace_segment ha ht]
    rintro ⟨z,⟨u,-,hu⟩,hz⟩
    have hmem : pt z ∈ a.path.trace := by
      rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)]
      exact N15_2Fill.mem_trace_of_eta ha.1 hu
    rw [hz] at hmem
    exact hy.ne' (htrace hmem)
  obtain ⟨v,hv,hf,hb⟩ := zip_ray ha ht hx hav
  rw [← segment_hitE hS ha hlive]
  refine ⟨v,⟨hv,?_,?_⟩,rfl⟩
  · rw [extreme_of_trivial hx hav]; exact hf
  · rw [extreme_of_trivial hx hav]; exact hb

end IGBlueprint.Lib.N1_3
