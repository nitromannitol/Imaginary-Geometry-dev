import IGBlueprint.S32WallsData
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_Parameters
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.PlaneTurn

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 34.3, the future side of the space filling contour -/

namespace IGBlueprint.Lib.N34_3

/-- The raw path whose curve is one side of the contour at `z`. -/
def sideRun (c : Contour) (z : ℂ) (σ : ℝ) : ℝ → Sph :=
  fun u => if u < 1 then pt (c.η (c.through z + σ*u/(1-u))) else pole

theorem tendsto_ratio_atTop :
    Tendsto (fun u : ℝ => u/(1-u)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ => 1-u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have : Tendsto (fun u : ℝ => 1-u) (𝓝 1) (𝓝 (1-1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have : u < 1 := hu
      exact sub_pos.2 this
  have h2 : Tendsto (fun u : ℝ => (1-u)⁻¹) (𝓝[<] 1) atTop := tendsto_inv_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact h3.pos_mul_atTop one_pos h2

theorem continuousOn_sideRun {c : Contour} (hc : c.proper) (z : ℂ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ContinuousOn (sideRun c z σ) unitInterval := by
  have hpt : Continuous (pt ∘ c.η) := OnePoint.continuous_coe.comp hc.1
  intro u hu
  rcases lt_or_eq_of_le hu.2 with h1 | h1
  · refine ContinuousAt.continuousWithinAt ?_
    have hg : ContinuousAt (fun u : ℝ => c.through z + σ*u/(1-u)) u := by
      refine continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) ?_)
      exact (sub_pos.2 h1).ne'
    have h2 : ContinuousAt (fun u : ℝ => (pt ∘ c.η) (c.through z + σ*u/(1-u))) u :=
      ContinuousAt.comp (g := pt ∘ c.η) (f := fun u : ℝ => c.through z + σ*u/(1-u))
        hpt.continuousAt hg
    refine h2.congr ?_
    filter_upwards [Iio_mem_nhds h1] with v hv
    exact (if_pos hv).symm
  · subst h1
    have hle : (unitInterval : Set ℝ) ⊆ Iio 1 ∪ {1} := by
      intro v hv
      rcases lt_or_eq_of_le hv.2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine ContinuousWithinAt.mono ?_ hle
    refine ContinuousWithinAt.union ?_ continuousWithinAt_singleton
    have hval : sideRun c z σ 1 = pole := if_neg (lt_irrefl _)
    rw [ContinuousWithinAt, hval]
    have hA : Tendsto (fun u : ℝ => (pt ∘ c.η) (c.through z + σ*u/(1-u))) (𝓝[<] 1) (𝓝 pole) := by
      rcases hσ with h | h
      · have h2 : Tendsto (fun u : ℝ => c.through z + σ*u/(1-u)) (𝓝[<] 1) atTop := by
          refine tendsto_atTop_add_const_left _ _ (tendsto_ratio_atTop.congr fun u => ?_)
          rw [h, one_mul]
        exact hc.2.2.comp h2
      · have h2 : Tendsto (fun u : ℝ => c.through z + σ*u/(1-u)) (𝓝[<] 1) atBot := by
          refine tendsto_atBot_add_const_left _ _
            ((tendsto_neg_atTop_atBot.comp tendsto_ratio_atTop).congr fun u => ?_)
          rw [h, neg_one_mul, neg_div]
          rfl
        exact hc.2.1.comp h2
    refine hA.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv1 : v < 1 := hv
    exact (if_pos hv1).symm

theorem side_trace {c : Contour} (hc : c.proper) (z : ℂ) (e : Side) :
    (c.side z e).trace = sideRun c z e.sign '' unitInterval := by
  have h := N5_2.trace_ofFun (continuousOn_sideRun hc z (σ := e.sign)
    (by cases e <;> simp [Side.sign]))
  cases e
  · change (Curve.ofFun (sideRun c z Side.left.sign)).rev.trace = _
    rw [N14_1.trace_rev_eq]
    exact h
  · exact h

theorem sideRun_right (c : Contour) (z : ℂ) :
    sideRun c z 1 '' unitInterval ⊆ insert pole (pt '' (c.η '' Ici (c.through z))) := by
  rintro _ ⟨u, hu, rfl⟩
  by_cases h : u < 1
  · refine Or.inr ⟨_, ⟨c.through z + 1*u/(1-u), ?_, rfl⟩, (if_pos h).symm⟩
    have h0 : 0 ≤ 1*u/(1-u) := div_nonneg (by rw [one_mul]; exact hu.1) (sub_pos.2 h).le
    exact le_add_of_nonneg_right h0
  · exact Or.inl (if_neg h)

theorem mem_sideRun_right (c : Contour) (z : ℂ) {t : ℝ} (ht : c.through z ≤ t) :
    pt (c.η t) ∈ sideRun c z 1 '' unitInterval := by
  set s := t - c.through z with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 ht
  have h1 : (0:ℝ) < 1+s := by linarith
  have hlt : s/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
  refine ⟨s/(1+s), ⟨div_nonneg hs0 h1.le, hlt.le⟩, ?_⟩
  have h2 : 1 - s/(1+s) = 1/(1+s) := by
    rw [eq_div_iff h1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have h3 : c.through z + 1*(s/(1+s))/(1-s/(1+s)) = t := by
    rw [h2, one_mul]
    have : s/(1+s)/(1/(1+s)) = s := by field_simp
    rw [this, hs]
    ring
  change (if s/(1+s) < 1 then _ else _) = _
  rw [if_pos hlt, h3]

theorem sideRun_left (c : Contour) (z : ℂ) :
    sideRun c z (-1) '' unitInterval ⊆ insert pole (pt '' (c.η '' Iic (c.through z))) := by
  rintro _ ⟨u, hu, rfl⟩
  by_cases h : u < 1
  · refine Or.inr ⟨_, ⟨c.through z + (-1)*u/(1-u), ?_, rfl⟩, (if_pos h).symm⟩
    have h0 : 0 ≤ u/(1-u) := div_nonneg hu.1 (sub_pos.2 h).le
    have h1 : (-1)*u/(1-u) = -(u/(1-u)) := by rw [neg_one_mul, neg_div]
    change c.through z + (-1)*u/(1-u) ≤ c.through z
    linarith
  · exact Or.inl (if_neg h)

/-- Past and future of a time parametrised contour overlap in zero area. -/
theorem volume_past_future {c : Contour} (hc : c.atArea) {s t0 b : ℝ} (hs : s ≤ t0)
    (hb : t0 ≤ b) : volume (c.interval s t0 ∩ c.interval t0 b) = 0 := by
  have hcont : Continuous c.η := hc.1.1
  have hY : MeasurableSet (c.interval t0 b) :=
    (isCompact_Icc.image hcont).measurableSet
  have hun : c.interval s t0 ∪ c.interval t0 b = c.interval s b := by
    unfold Contour.interval
    rw [← image_union, Icc_union_Icc_eq_Icc hs hb]
  have h := measure_union_add_inter (μ := volume) (c.interval s t0) hY
  rw [hun, hc.2.2 s b (hs.trans hb), hc.2.2 s t0 hs, hc.2.2 t0 b hb] at h
  have h2 : ENNReal.ofReal (t0-s) + ENNReal.ofReal (b-t0) = ENNReal.ofReal (b-s) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hs) (sub_nonneg.2 hb)]
    congr 1
    ring
  rw [h2] at h
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)

/-- The future side is met in every later time interval. -/
theorem dense_future {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) :
    ∀ a b : ℝ, c.through z ≤ a → a < b →
      ∃ t ∈ Ioo a b, c.η t ∈ points (c.openSide z .right) := by
  intro a b ha hab
  by_contra hcon
  have hcont : Continuous c.η := hc.1.1
  set a' := a + (b-a)/3 with ha'
  set b' := a + 2*(b-a)/3 with hb'
  have haa : a < a' := by rw [ha']; linarith
  have hab' : a' < b' := by rw [ha', hb']; linarith
  have hbb : b' < b := by rw [hb']; linarith
  have hsub : c.interval a' b' ⊆
      ⋃ n : ℕ, c.interval (c.through z - n) (c.through z) ∩ c.interval (c.through z) b := by
    rintro _ ⟨t, ht, rfl⟩
    have hta : a < t := haa.trans_le ht.1
    have htb : t < b := ht.2.trans_lt hbb
    have ht0 : c.through z ≤ t := ha.trans hta.le
    have hni : c.η t ∉ interior (c.side z .right).finiteTrace := by
      intro h
      exact hcon ⟨t, ⟨hta, htb⟩, h⟩
    have hcl : c.η t ∈ closure (c.side z .right).finiteTrace := by
      refine subset_closure ?_
      change pt (c.η t) ∈ (c.side z .right).trace
      rw [side_trace hc.1 z .right]
      exact mem_sideRun_right c z ht0
    have hfr : c.η t ∈ frontier (pt ⁻¹' (c.side z .right).trace) := ⟨hcl, hni⟩
    have hopen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
    rw [← hopen.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe] at hfr
    have hS : pt (c.η t) ∈ frontier (c.side z .left).trace := by
      rw [hcb.2.1 .left, ← hcb.2.1 .right]
      exact hfr
    have hclosed : IsClosed (c.side z .left).trace := by
      rw [side_trace hc.1 z .left]
      exact (isCompact_Icc.image_of_continuousOn
        (continuousOn_sideRun hc.1 z (Or.inr rfl))).isClosed
    have hl : pt (c.η t) ∈ (c.side z .left).trace := hclosed.frontier_subset hS
    rw [side_trace hc.1 z .left] at hl
    rcases sideRun_left c z hl with h | ⟨w, ⟨s, hs, hsw⟩, hw⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    have hwt : w = c.η t := OnePoint.coe_injective hw
    obtain ⟨n, hn⟩ := exists_nat_ge (c.through z - s)
    refine mem_iUnion.2 ⟨n, ⟨s, ⟨by linarith, hs⟩, hsw.trans hwt⟩,
      ⟨t, ⟨ht0, htb.le⟩, rfl⟩⟩
  have hnull : volume (⋃ n : ℕ,
      c.interval (c.through z - n) (c.through z) ∩ c.interval (c.through z) b) = 0 := by
    refine measure_iUnion_null fun n => volume_past_future hc ?_ (ha.trans hab.le)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h0 := measure_mono_null hsub hnull
  rw [hc.2.2 a' b' hab'.le, ENNReal.ofReal_eq_zero] at h0
  linarith

variable {Ω : Type} [MeasurableSpace Ω]

theorem Future (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, let c := ordinaryContour k (h x)
      c.atArea ∧ c.atMark z ∧
      c.commonBoundary z (planeBranch z (L x)) (planeBranch z (R x)) ∧
      ∀ a b : ℝ, c.through z ≤ a → a < b →
        ∃ t ∈ Ioo a b, c.η t ∈ points (c.openSide z .right) := by
  obtain ⟨hflow, _, hper, _⟩ := Parameters k hk hu
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hrpos : 0 < period k := by
    have := N21_2.seed_r_pos hgood
    rwa [hper] at this
  have hlaw : HasLawOn P h (Background.plane (period k)).law := hl.2.1
  have hbg : (Background.plane (period k)).law = (wpField (period k)).map (fun x => x.rep) := by
    rw [← hper]
    exact N28_3.plane_background_law hgood
  have hrep : Measurable (fun x : WPField (period k) => x.rep) := N21_2.measurable_rep hrpos
  have hred : Measurable (reduceField (period k)) := N21_2.measurable_reduce _
  have hm : AEMeasurable (fun x => reduceField (period k) (h x)) P :=
    hred.comp_aemeasurable hlaw.1
  have hY : P.map (fun x => reduceField (period k) (h x)) = wpField (period k) := by
    have h1 : (P.map h).map (reduceField (period k)) =
        P.map (fun x => reduceField (period k) (h x)) :=
      AEMeasurable.map_map_of_aemeasurable hred.aemeasurable hlaw.1
    have h2 : P.map h = (wpField (period k)).map (fun x => x.rep) := hlaw.2.trans hbg
    have h3 : ((wpField (period k)).map (fun x => x.rep)).map (reduceField (period k)) =
        wpField (period k) := by
      rw [Measure.map_map hred hrep]
      conv_rhs => rw [← Measure.map_id (μ := wpField (period k))]
      congr 1
      funext x
      exact N21_2.reduce_rep hrpos x
    exact h1.symm.trans ((congrArg (Measure.map (reduceField (period k))) h2).trans h3)
  obtain ⟨hver, hae⟩ := h32_2 k hflow
  have harea : ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea := by
    have h1 : ∀ᵐ c ∂(wpField (period k)).map (planeContour k), c.atArea ∧ c.centered := hae
    have h2 := ae_of_ae_map hver.1.aemeasurable h1
    rw [← hY] at h2
    filter_upwards [ae_of_ae_map hm h2] with x hx
    exact hx.1
  have hcb := (h32_3 k P z h L R hflow hp hl hr).1
  filter_upwards [harea, hcb] with x ha hb
  exact ⟨ha, hb.1, hb, dense_future ha z _ _ hb⟩

end IGBlueprint.Lib.N34_3
