import IGBlueprint.Lib.N78_MxtFix
import IGBlueprint.Lib.N78_MxtStp
import IGBlueprint.Lib.N77_5RayCode
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 78.1, `HeadStep`: the capacity of a joined piece is a Borel function

`c₀` is a fixed curve from `0`, `f` a map of the closed half plane which is continuous there and takes `0` to the end of `c₀`. For a curve `y` of the half plane from
`0` the set `K y` is `c₀` with `f ∘ y`. `D f c₀ s`: the curves `y` for which `K` reaches the capacity `s` at the end of `y`, not before. `code`: this is a code of a
prefix stop. `mem_code`: how a piece of a ray gets into `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts denseSeq)

namespace IGBlueprint.Lib.N78_Myw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N77_5RayCode (cap measurable_cap cap_eq capacity_mono)

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- A dense sequence of times. -/
def qq (n : ℕ) : ℝ := (denseSeq I n : ℝ)

theorem qq_mem (n : ℕ) : qq n ∈ I := (denseSeq I n).2

theorem qq_dense {S : Set ℝ} (hS : IsOpen S) (h : (S ∩ I).Nonempty) : ∃ n, qq n ∈ S := by
  obtain ⟨t, ht, hI⟩ := h
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open (hS.preimage continuous_subtype_val) ⟨⟨t, hI⟩, ht⟩
  exact ⟨n, hn⟩

/-- A closed condition on the dense times holds at all times. -/
theorem qq_closed {X : Type*} [TopologicalSpace X] {u : ℝ → X} (hu : ContinuousOn u I) {C : Set X} (hC : IsClosed C) (h : ∀ n, u (qq n) ∈ C) :
    ∀ t ∈ I, u t ∈ C := by
  have hc : Continuous fun t : I => u t := continuousOn_iff_continuous_domRestrict.1 hu
  have h1 : ∀ t : I, u t ∈ C := by
    have hcl : IsClosed {t : I | u t ∈ C} := hC.preimage hc
    have hsub : range (denseSeq I) ⊆ {t : I | u t ∈ C} := by rintro _ ⟨n, rfl⟩; exact h n
    intro t
    exact hcl.closure_subset_iff.2 hsub ((TopologicalSpace.denseRange_denseSeq I) t)
  exact fun t ht => h1 ⟨t, ht⟩

/-! ### Capacity of the initial pieces of a ray -/

theorem hull_of_paths {K : NonemptyCompacts ℂ} {G G' : ℝ → Sph} (hG : ContinuousOn G I) (hG' : ContinuousOn G' I) (h1 : G 1 = G' 0)
    (e : pt '' (K : Set ℂ) = G '' I ∪ G' '' I) (h0 : (0 : ℂ) ∈ (K : Set ℂ)) (hn : (pt '' (K : Set ℂ)).Nontrivial) : K ∈ N23_1.ExteriorHull := by
  have cI : IsConnected I := isConnected_Icc zero_le_one
  refine N23_1.mem_exteriorHull_of_continuum h0 ?_ hn ?_
  · rw [e]
    exact (cI.image _ hG).union ⟨G 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h1.symm⟩⟩ (cI.image _ hG')
  · rw [e]
    have c1 : Continuous fun t : I => G t := continuousOn_iff_continuous_domRestrict.1 hG
    have c2 : Continuous fun t : I => G' t := continuousOn_iff_continuous_domRestrict.1 hG'
    let Φ : I ⊕ I → (G '' I ∪ G' '' I : Set Sph) :=
      Sum.elim (fun t => ⟨G t, Or.inl ⟨t, t.2, rfl⟩⟩) (fun t => ⟨G' t, Or.inr ⟨t, t.2, rfl⟩⟩)
    have hΦ : Continuous Φ := (c1.subtype_mk _).sumElim (c2.subtype_mk _)
    have hs : Function.Surjective Φ := by
      rintro ⟨_, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
      · exact ⟨Sum.inl ⟨t, ht⟩, rfl⟩
      · exact ⟨Sum.inr ⟨t, ht⟩, rfl⟩
    have hq : IsQuotientMap Φ := IsQuotientMap.of_surjective_continuous hs hΦ
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact hq.locallyConnectedSpace

theorem proper_open {B : Curve} (hp : B ∈ properCurves) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : B.run t ≠ pole ∧ B.run t ≠ pt 0 := by
  have h : B.run t ∈ B.openTrace := ⟨t, ht, rfl⟩
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · exact hp.2.2.le_bot ⟨h, by rw [h0]; exact Or.inr rfl⟩
  · exact hp.2.2.le_bot ⟨h, by rw [h0]; exact Or.inl rfl⟩

theorem cap_prefix {B : Curve} (hp : B ∈ properCurves) (hg : stubGeometry B) {s : ℝ} {K : NonemptyCompacts ℂ}
    (e : pt '' (K : Set ℂ) = (B.part 0 ((coordinateRay B).capTime B s)).trace) : K ∈ N23_1.ExteriorHull ∧ N23_1.hullCapacity K = s := by
  have hT := N77_5RayMeas.capTime_mem hg s
  have hTI := Ioo_subset_Icc_self hT
  have hK : (K : Set ℂ) = (coordinateRay B).trace s := by
    rw [← N26_1.prefixTo_finiteTrace_eq (hg.2.1 s), ← prefix_cap hp hg s, Curve.finiteTrace, ← e]
    exact (preimage_image_eq _ OnePoint.coe_injective).symm
  have h0 : (0 : ℂ) ∈ (K : Set ℂ) := by rw [hK]; exact mem_insert _ _
  have hE : K ∈ N23_1.ExteriorHull := by
    have hc := (N17_2Window.continuous_run (B.part 0 ((coordinateRay B).capTime B s))).continuousOn (s := I)
    refine hull_of_paths hc (G' := fun _ => (B.part 0 ((coordinateRay B).capTime B s)).run 1) continuousOn_const rfl ?_ h0 ?_
    · rw [e, (nonempty_Icc.2 zero_le_one : (I : Set ℝ).Nonempty).image_const]
      refine (union_eq_left.2 ?_).symm
      rintro _ rfl
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · refine ⟨pt 0, ⟨0, h0, rfl⟩, B.run ((coordinateRay B).capTime B s), ?_, (proper_open hp hT).2.symm⟩
      rw [e, N15_1.trace_part _ le_rfl hT.1.le hT.2.le]
      exact ⟨_, ⟨hT.1.le, le_rfl⟩, rfl⟩
  refine ⟨hE, ?_⟩
  have h1 := N23_1.reciprocal_hullChart hE
  have h2 := ((hg.2.1 s).2.2.2 s le_rfl).2.1.1
  rw [← hK] at h2
  exact N26_1.reciprocalDisk_time_unique h0 h1 h2

/-! ### The compact set of a curve -/

variable (f : Sph → Sph) (c₀ : Curve)

/-- The curve stays in the closed half plane and its image is bounded. -/
def Ok (y : Curve) : Prop := (∀ n, y.run (qq n) ∈ closure half) ∧ ∃ N : ℕ, ∀ n, f (y.run (qq n)) ∈ pt '' closedBall (0 : ℂ) N

structure Fits : Prop where
  cont : ContinuousOn f (closure half)
  meas : Measurable f
  start : c₀.start = pt 0
  fin : c₀.finish = f (pt 0)
  pole : pole ∉ c₀.trace

theorem closed_ball (N : ℝ) : IsClosed (pt '' closedBall (0 : ℂ) N : Set Sph) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {z : Sph} (h : z ≠ pole) : pt (value z) = z := by
  induction z using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

theorem value_cont : ContinuousOn value {z : Sph | z ≠ pole} := by
  rintro z hz
  induction z using OnePoint.rec with
  | infty => exact (hz rfl).elim
  | coe z =>
    refine ContinuousAt.continuousWithinAt ?_
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

variable {f c₀} (h : Fits f c₀)
include h

theorem ok_iff {y : Curve} : Ok f y ↔ y.trace ⊆ closure half ∧ pole ∉ f '' y.trace := by
  have hc := (N17_2Window.continuous_run y).continuousOn (s := I)
  constructor
  · rintro ⟨h1, N, h2⟩
    have k1 := qq_closed hc isClosed_closure h1
    have k2 := qq_closed (h.cont.comp hc fun t ht => k1 t ht) (closed_ball N) h2
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; exact k1 t ht
    · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
      obtain ⟨z, -, hz⟩ := k2 t ht
      exact OnePoint.coe_ne_infty z (hz.trans e)
  · rintro ⟨h1, h2⟩
    have m1 : ∀ t ∈ I, y.run t ∈ closure half := fun t ht => h1 ⟨t, ht, rfl⟩
    have m2 : ∀ t ∈ I, f (y.run t) ≠ pole := fun t ht e => h2 ⟨_, ⟨t, ht, rfl⟩, e⟩
    have hc2 : ContinuousOn (fun t => value (f (y.run t))) I := value_cont.comp (h.cont.comp hc m1) m2
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hc2).isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ⟨fun n => m1 _ (qq_mem n), N, fun n => ⟨value (f (y.run (qq n))), closedBall_subset_closedBall hN (hR ⟨_, qq_mem n, rfl⟩), pt_value (m2 _ (qq_mem n))⟩⟩

theorem ok_cont {y : Curve} (hy : Ok f y) : ContinuousOn (fun t => value (f (y.run t))) I := by
  obtain ⟨h1, h2⟩ := (ok_iff h).1 hy
  exact value_cont.comp (h.cont.comp (N17_2Window.continuous_run y).continuousOn fun t ht => h1 ⟨t, ht, rfl⟩) fun t ht e => h2 ⟨_, ⟨t, ht, rfl⟩, e⟩

theorem c₀_cont : ContinuousOn (fun t => value (c₀.run t)) I :=
  value_cont.comp (N17_2Window.continuous_run c₀).continuousOn fun t ht e => h.pole ⟨t, ht, e⟩

omit h in
theorem ok_meas (hf : Measurable f) : MeasurableSet {y | Ok f y} := by
  have e : {y | Ok f y} = (⋂ n, {y : Curve | y.run (qq n) ∈ closure half}) ∩
      ⋃ N : ℕ, ⋂ n, {y : Curve | f (y.run (qq n)) ∈ pt '' closedBall (0 : ℂ) N} := by
    ext y; simp [Ok]
  rw [e]
  refine (MeasurableSet.iInter fun n => N10_9Fin.measurable_run _ isClosed_closure.measurableSet).inter
    (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_)
  exact (hf.comp (N10_9Fin.measurable_run (qq n))) (closed_ball N).measurableSet

/-- The points of the first curve. -/
def K₀ : NonemptyCompacts ℂ := ⟨⟨(fun t => value (c₀.run t)) '' I, isCompact_Icc.image_of_continuousOn (c₀_cont h)⟩, ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩

/-- The finite approximations. -/
def Lk (y : Curve) : ℕ → NonemptyCompacts ℂ
  | 0 => K₀ h
  | n + 1 => Lk y n ⊔ {value (f (y.run (qq n)))}

theorem Lk_coe (y : Curve) (n : ℕ) : (Lk h y n : Set ℂ) = (K₀ h : Set ℂ) ∪ (fun k => value (f (y.run (qq k)))) '' Iio n := by
  induction n with
  | zero => simp [Lk]
  | succ n ih =>
    rw [Lk, NonemptyCompacts.coe_sup, ih, NonemptyCompacts.coe_singleton, union_assoc]
    congr 1
    rw [show Iio (n + 1) = Iio n ∪ {n} by ext k; simp only [mem_Iio, mem_union, mem_singleton_iff]; omega, image_union, image_singleton]

theorem Lk_meas (n : ℕ) : Measurable fun y => Lk h y n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have m1 : Measurable fun y : Curve => ({value (f (y.run (qq n)))} : NonemptyCompacts ℂ) :=
      NonemptyCompacts.continuous_singleton.measurable.comp (N1_1.measurable_value.comp (h.meas.comp (N10_9Fin.measurable_run (qq n))))
    exact continuous_sup.measurable.comp (ih.prodMk m1)

open Classical in
/-- The set `K y`. -/
def Kf (y : Curve) : NonemptyCompacts ℂ :=
  if hy : Ok f y then ⟨⟨(K₀ h : Set ℂ) ∪ (fun t => value (f (y.run t))) '' I, (K₀ h).isCompact.union (isCompact_Icc.image_of_continuousOn (ok_cont h hy))⟩,
    (K₀ h).nonempty.mono subset_union_left⟩ else K₀ h

theorem Kf_coe {y : Curve} (hy : Ok f y) : (Kf h y : Set ℂ) = (K₀ h : Set ℂ) ∪ (fun t => value (f (y.run t))) '' I := by
  unfold Kf; rw [dite_eq_left hy]; rfl

theorem Kf_pt {y : Curve} (hy : Ok f y) : pt '' (Kf h y : Set ℂ) = c₀.trace ∪ f '' y.trace := by
  obtain ⟨-, h2⟩ := (ok_iff h).1 hy
  rw [Kf_coe h hy, image_union]
  congr 1
  · show pt '' ((fun t => value (c₀.run t)) '' I) = c₀.run '' I
    rw [image_image]
    exact image_congr fun t ht => pt_value fun e => h.pole ⟨t, ht, e⟩
  · show _ = f '' (y.run '' I)
    rw [image_image, image_image]
    exact image_congr fun t ht => pt_value fun e => h2 ⟨_, ⟨t, ht, rfl⟩, e⟩

theorem Lk_tendsto {y : Curve} (hy : Ok f y) : Tendsto (Lk h y) atTop (𝓝 (Kf h y)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hsub : ∀ n, (Lk h y n : Set ℂ) ⊆ Kf h y := fun n => by
    rw [Lk_coe, Kf_coe h hy]
    refine union_subset_union_right _ ?_
    rintro _ ⟨k, -, rfl⟩; exact ⟨_, qq_mem k, rfl⟩
  have hmono : Monotone fun n => (Lk h y n : Set ℂ) := fun m n hmn => by
    simp only [Lk_coe]
    exact union_subset_union_right _ (image_mono (Iio_subset_Iio hmn))
  have hcov : (Kf h y : Set ℂ) ⊆ ⋃ n, thickening (ε / 2) (Lk h y n : Set ℂ) := by
    rw [Kf_coe h hy]
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact mem_iUnion.2 ⟨0, self_subset_thickening (by positivity) _ hz⟩
    · have hc := ok_cont h hy
      have ho := (continuousOn_iff_continuous_domRestrict.1 hc).isOpen_preimage _ (isOpen_ball (x := value (f (y.run t))) (ε := ε / 2))
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open ho ⟨⟨t, ht⟩, mem_ball_self (by positivity)⟩
      refine mem_iUnion.2 ⟨n + 1, mem_thickening_iff.2 ⟨value (f (y.run (qq n))), ?_, ?_⟩⟩
      · rw [Lk_coe]; exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩
      · rw [dist_comm]; exact hn
  obtain ⟨N, hN⟩ := (Kf h y).isCompact.elim_directed_cover _ (fun n => isOpen_thickening) hcov
    (Monotone.directed_le fun m n hmn => thickening_subset_of_subset _ (hmono hmn))
  refine ⟨N, fun n hn => lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist (by positivity) (fun z hz => ⟨z, hsub n hz, by rw [dist_self]; positivity⟩) fun z hz => ?_
  obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 (hN hz)
  exact ⟨w, hmono hn hw, hd.le⟩

theorem Kf_meas : Measurable (Kf h) := by
  classical
  refine measurable_of_tendsto_metrizable (f := fun n y => if Ok f y then Lk h y n else K₀ h)
    (fun n => Measurable.ite (ok_meas h.meas) (Lk_meas h n) measurable_const) ?_
  refine tendsto_pi_nhds.2 fun y => ?_
  by_cases hy : Ok f y
  · simpa only [ite_eq_left hy] using Lk_tendsto h hy
  · simp only [ite_eq_right hy]
    rw [show Kf h y = K₀ h from dite_eq_right hy]
    exact tendsto_const_nhds

end IGBlueprint.Lib.N78_Myw
