import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N40_2RepNull

/-!
# Node 40.2, repaired form: the chart field of the ray from the origin fills the centre

`Filled k`: the field `k` off the centre is the restriction of a disk field which fills the centre. `ae_filled_entrance`: at a
fixed time the plane field in the exterior chart of almost every entrance pair is filled. The law of this field modulo the
period is the restriction of a disk field with the mean of the word (21.2); the set of filled fields contains a Borel set, the
image of a Borel set of disk fields under the restriction, which is injective there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (cutExteriorField ExteriorRecord)

/-- The field off the centre comes from a disk field which fills the centre. -/
def Filled (k : Fld punctured) : Prop := ∃ g : DiskField, Fills g ∧ k = restrictField punctured g

theorem Filled.shift {k : Fld punctured} (h : Filled k) (c : ℝ) : Filled (shift k c) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨IGBlueprint.shift g c, hg.add (fills_regular continuousOn_const), (restrict_shift' g c).symm⟩

theorem restrict_add' (g k : DiskField) :
    restrictField punctured (g + k) = restrictField punctured g + restrictField punctured k := by
  refine N25_2.fld_ext fun φ => ?_
  show _ = restrictField punctured g φ + restrictField punctured k φ
  rw [N2_3R.restrictField_apply punctured_le, N2_3R.restrictField_apply punctured_le,
    N2_3R.restrictField_apply punctured_le]
  rfl

/-- **Borel set of filled fields**, of full measure for the field with zero mean. -/
theorem exists_filled_set : ∃ (E : Set DiskField) (R : Set (Fld punctured)), MeasurableSet R ∧
    (∀ᵐ g ∂gffLaw dWin fun _ => (0:ℝ), g ∈ E) ∧ (∀ g ∈ E, restrictField punctured g ∈ R) ∧ ∀ k ∈ R, Filled k := by
  have p : Seed := default
  have h0 : ∀ᵐ g ∂gffLaw dWin fun _ => (0:ℝ), Fills g := by
    have hc := contOn_harmonic default p.q p.C
    have h1 := ae_fills p default
    unfold fieldLaw at h1
    rw [N21_1Pair.diskGffLaw_eq_map_add (hc.locallyIntegrableOn dWin.isOpen.measurableSet)] at h1
    refine (ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h1).mono fun g hg => ?_
    have := hg.sub (fills_regular hc)
    rwa [add_sub_cancel_right] at this
  obtain ⟨E, hE, hEae, hEf⟩ := OnGood.exists_good h0
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have : StandardBorelSpace (Fld punctured) := LQGMetric.standardBorelSpace_distOn punctured
  refine ⟨E, restrictField punctured '' E, hE.image_of_measurable_injOn (N25_2.measurable_restrictField punctured_le)
    fun g hg k hk h => ?_, hEae, fun g hg => mem_image_of_mem _ hg, ?_⟩
  · rw [← fill_eq (hEf g hg), ← fill_eq (hEf k hk), h]
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hEf g hg, rfl⟩

theorem punctured_nonempty : (points punctured).Nonempty := by
  rw [PlaneTurn.points_punctured]
  refine ⟨(1/2 : ℂ), ?_, ?_⟩
  · norm_num [Metric.mem_ball, dist_zero_right, Complex.norm_div]
  · norm_num

theorem rep_reduce_shift {r : ℝ} (hr : 0 < r) (k : Fld punctured) :
    ∃ n : ℤ, k = shift (reduceField r k).rep (n * r) :=
  N25_2Pin.reduce_eq_iff.1 (N25_2Pin.rep_spec punctured_nonempty hr (reduceField r k)).1

/-- **The chart field at a fixed time is filled**, for almost every entrance pair. -/
theorem ae_filled_entrance {p : Seed} (hp : p.good) (s : ℝ) :
    ∀ᵐ x ∂entrance p, Filled (cutExteriorField p x.1 s x.2.rep) := by
  have hr := N21_2.seed_r_pos hp
  have := N24_5.Closed.isProb_entrance hp
  obtain ⟨E, R, hR, hE, hER, hRf⟩ := exists_filled_set
  obtain ⟨K, hG, hK⟩ := N28_4Fin.disk_restart hp s
  have : Nonempty (ModField punctured p.r) := ⟨reduceField p.r 0⟩
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hG
  have hprob : IsProbabilityMeasure ((entrance p).map fun x => x.1.record p.ρ s) :=
    (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  let m : ExteriorRecord → Fld punctured := fun z => restrictField punctured (regular dWin (z.2.2.harmonic p.q p.C))
  have hm : Measurable m := (N25_2.measurable_restrictField punctured_le).comp
    ((measurable_harm p).comp measurable_snd.snd)
  let M : Set (ExteriorRecord × ModField punctured p.r) := {x | ∃ n : ℤ, shift x.2.rep (n * p.r) - m x.1 ∈ R}
  have hM : MeasurableSet M := by
    have : M = ⋃ n : ℤ, {x | shift x.2.rep (n * p.r) - m x.1 ∈ R} := by ext; simp [M]
    rw [this]
    refine MeasurableSet.iUnion fun n => ?_
    have h1 : Measurable fun x : ExteriorRecord × ModField punctured p.r => shift x.2.rep (n * p.r) - m x.1 := by
      have h2 : Measurable fun x : ExteriorRecord × ModField punctured p.r => shift x.2.rep (n * p.r) :=
        ((N25_2.measurable_add_fld (regular punctured fun _ => (n:ℝ) * p.r)).comp
          (N29_1.measurable_rep_window punctured_nonempty hr)).comp measurable_snd
      refine N25_2.measurable_fld_iff.2 fun φ => ?_
      exact ((N25_2.measurable_eval φ).comp h2).sub ((N25_2.measurable_eval φ).comp (hm.comp measurable_fst))
    exact h1 hR
  have hred : Measurable (reduceField (U := punctured) p.r ∘ restrictField (U := dWin) punctured) :=
    (show Measurable (reduceField (U := punctured) p.r) from fun _ h => h).comp
      (N25_2.measurable_restrictField punctured_le)
  have h1 : ∀ᵐ x ∂((entrance p).map fun x => x.1.record p.ρ s) ⊗ₘ κ, x ∈ M := by
    refine Measure.ae_compProd_of_ae_ae hM ?_
    filter_upwards [hκK, hK] with z hz h
    rw [hz, h.2.2]
    refine (ae_map_iff hred.aemeasurable (measurable_prodMk_left hM)).2 ?_
    rw [N21_1Pair.diskGffLaw_eq_map_add
      ((contOn_harmonic z.2.2 p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet)]
    refine (ae_map_iff (N25_2.measurable_add_fld _).aemeasurable (hred (measurable_prodMk_left hM))).2 ?_
    filter_upwards [hE] with g hg
    obtain ⟨n, hn⟩ := rep_reduce_shift hr (restrictField punctured (g + regular dWin (z.2.2.harmonic p.q p.C)))
    refine ⟨n, ?_⟩
    show shift (reduceField p.r (restrictField punctured (g + regular dWin (z.2.2.harmonic p.q p.C)))).rep (n * p.r) - m z ∈ R
    rw [← hn, restrict_add', add_sub_cancel_right]
    exact hER g hg
  rw [← hj] at h1
  filter_upwards [ae_of_ae_map (hG.1.prodMk hG.2.1) h1] with x hx
  obtain ⟨n, hn⟩ := hx
  obtain ⟨g, hg, hge⟩ := hRf _ hn
  obtain ⟨i, hi⟩ := rep_reduce_shift hr (cutExteriorField p x.1 s x.2.rep)
  have h2 : Filled (shift (x.1.rechart p s x.2).rep (n * p.r)) := by
    refine ⟨g + regular dWin ((x.1.record p.ρ s).2.2.harmonic p.q p.C), hg.add (fills_regular (contOn_harmonic _ _ _)), ?_⟩
    rw [restrict_add', ← hge]
    exact (sub_add_cancel _ _).symm
  have h3 := h2.shift (-(n * p.r) + i * p.r)
  rw [N25_2Pin.shift_shift, show (n : ℝ) * p.r + (-(n * p.r) + i * p.r) = i * p.r by ring] at h3
  rw [hi]
  exact h3

/-- **The chart field of the ray from the origin is filled**, at a fixed time. -/
theorem ae_filled {p : Seed} (hp : p.good) (hq : p.q < 4) (θ s : ℝ) :
    ∀ᵐ h ∂wpField p.r, (planeVersion p (h.raise (θ * p.σ))).generated ∧
      Filled (cutExteriorField p (planeVersion p (h.raise (θ * p.σ))) s (shift h.rep (θ * p.σ))) := by
  have hr := N21_2.seed_r_pos hp
  have hF := planeVersion_spec hp hq
  have h1 := (ae_version_aligned hp hq).and (by
    have h0 := ae_filled_entrance hp s
    rw [N29_2Closed.entrance_eq_map hp hF] at h0
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h0)
  rw [← N29_1.wpField_map_raise hp (θ * p.σ)] at h1
  filter_upwards [ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h1] with h ⟨⟨hg, _⟩, hf⟩
  refine ⟨hg, ?_⟩
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (h.raise (θ * p.σ)))
  rw [hj, cut_shift hg]
  exact hf.shift _

end IGBlueprint.Lib.N40_2Rep
