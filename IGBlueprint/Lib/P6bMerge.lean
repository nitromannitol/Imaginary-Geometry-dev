import IGBlueprint.Lib.N35_1Merge
import IGBlueprint.Lib.P6bDefs

/-!
Two escaping lines agree near infinity (`MergeStmt`).

An escaping line never leaves the part of the domain whose image under `v ↦ (v - a)⁻¹` lies in one
window of the inverted domain, so it is the union of its exit paths from windows of that part. These
paths are read from the inverted field, where it is compared with the whole-plane field. There the
lines are flow lines of one angle, whose tails merge. This is the argument of `N35_1Merge` for the
round exterior; the statements about rays and about the whole plane are taken from there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N35_1
open IGBlueprint.Lib.N28_4Fin (sd plaw ray ln)
open private finiteTrace_exit mem_trace_of_le exhaust Inc measurable_meets mem_of_inc plane_setup
  plane_inc cover hit_bdd bdd_shrink finiteTrace_dilation from IGBlueprint.Lib.N35_1Merge
open private neg_pullAdd reduce_pullAdd_congr reduce_neg_congr pullAdd_restrictField
  from IGBlueprint.Lib.N35_1Boundary

/-! ### Sets -/

private theorem conn_punct {E : Set ℂ} (hE : IsOpen E) (hc : IsConnected E) (h0 : (0:ℂ) ∈ E) :
    IsConnected (E \ {0}) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hE 0 h0
  refine ⟨⟨((r/2 : ℝ) : ℂ), hb ?_, ?_⟩,
    InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hc.isPreconnected hr hb⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [mem_singleton_iff, Complex.ofReal_eq_zero]
    exact (half_pos hr).ne'

/-- The points of the domain that the inversion sends into a compact set. -/
private theorem isClosed_sent {a : ℂ} {K : Set ℂ} (hK : IsCompact K) :
    IsClosed {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ K} := by
  obtain ⟨B, hB0, hB⟩ := hK.isBounded.exists_pos_norm_le
  have e : {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ K}
      = {v : ℂ | B⁻¹ ≤ ‖v - a‖} ∩ (fun v => (v - a)⁻¹) ⁻¹' K := by
    ext v
    refine ⟨fun ⟨hv, hm⟩ => ⟨?_, hm⟩, fun ⟨hv, hm⟩ => ⟨fun h => ?_, hm⟩⟩
    · have h := hB _ hm
      rw [norm_inv] at h
      exact inv_le_of_inv_le₀ (norm_pos_iff.2 (sub_ne_zero.2 hv)) h
    · rw [mem_ofPred_eq, h, sub_self, norm_zero] at hv
      exact absurd hv (not_le.2 (inv_pos.2 hB0))
  rw [e]
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm) hK.isClosed
  refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun v hv h => ?_
  rw [mem_ofPred_eq, show v - a = 0 from h, norm_zero] at hv
  exact absurd hv (not_le.2 (inv_pos.2 hB0))

private theorem inv_facts {a w : ℂ} {O : Set ℂ} (hO : ∀ u ∈ O, u + w - a ≠ 0) :
    DifferentiableOn ℂ (fun u => (u + w - a)⁻¹) O ∧ InjOn (fun u => (u + w - a)⁻¹) O := by
  refine ⟨((differentiableOn_id.add_const w).sub_const a).inv hO, fun u _ v _ h => ?_⟩
  have h' := inv_injective h
  linear_combination h'

/-! ### The local field on the two sides -/

/-- The local field near a seed, read from the field of the inverted domain. -/
theorem dom_local {U : Window} {a : ℂ} (hop : IsOpen (dt U a)) {V A O : Window} {w : ℂ}
    {r s c : ℝ} (hA : A ≤ Dt U a) (hOV : O ≤ V) (hV : ∀ u ∈ points V, u + w ∈ points U)
    (hO : ∀ u ∈ points O, u + w - a ≠ 0)
    (hOA : MapsTo (fun u => (u + w - a)⁻¹) (points O) (points A))
    (field : Fld U) (inv : Fld (Dt U a))
    (hrel : PullAdd (back a) (fun _ => s) (-field) (restrictField (punct U a) inv)) :
    localOf r A O (fun u => (u + w - a)⁻¹) (s + c) (restrictDist A inv)
      = reduceField r (restrictField O (moveField V w c field)) := by
  obtain ⟨hfd, hfi⟩ := inv_facts (a := a) (w := w) hO
  have hpts : points (punct U a) = dt U a \ {0} :=
    (hop.sdiff isClosed_singleton).interior_eq
  have hpun : punct U a ≤ Dt U a := fun v hv => by
    have hv' : v ∈ points (punct U a) := hv
    rw [hpts] at hv'
    change v ∈ interior (dt U a)
    rw [hop.interior_eq]
    exact hv'.1
  have h0 : ∀ v ∈ points (punct U a), v ≠ 0 := fun v hv => by
    rw [hpts] at hv
    exact hv.2
  have hed : DifferentiableOn ℂ (back a) (points (punct U a)) :=
    (differentiableOn_const a).add (differentiableOn_id.inv h0)
  have hei : InjOn (back a) (points (punct U a)) := fun u _ v _ huv =>
    inv_injective (add_left_cancel huv)
  have hem : MapsTo (back a) (points (punct U a)) (points U) := fun v hv => by
    rw [hpts] at hv
    exact hv.1.resolve_left hv.2
  have hfp : MapsTo (fun u => (u + w - a)⁻¹) (points O) (points (punct U a)) := fun u hu => by
    rw [hpts]
    refine ⟨Or.inr ?_, inv_ne_zero (hO u hu)⟩
    have e : back a ((u + w - a)⁻¹) = u + w := by
      unfold back
      rw [inv_inv]
      ring
    rw [e]
    exact hV u (hOV hu)
  have hder : ∀ z ∈ points (punct U a), deriv (back a) z ≠ 0 := by
    intro z hz
    have hz0 := h0 z hz
    have h : HasDerivAt (back a) (-(z^2)⁻¹) z := (hasDerivAt_inv hz0).const_add a
    rw [h.deriv]
    exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hz0))
  have hres : restrictField (punct U a) inv
      = pullAdd (punct U a) (back a) (fun _ => s) (-field) :=
    N4_1.pullAdd_unique hder hrel (Classical.epsilon_spec
      (p := PullAdd (back a) (fun _ => s) (-field)) ⟨_, hrel⟩)
  have hneg : -(restrictField (punct U a) inv)
      = pullAdd (punct U a) (back a) (fun _ => -s) field := by
    rw [hres, neg_pullAdd hed hei hem continuousOn_const, neg_neg]
  have h1 : pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => s + c) (-(restrictDist A inv))
      = pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => s + c)
          (-(restrictField (punct U a) inv)) := by
    have eA : -(restrictDist A inv) = restrictField A (-inv) := by
      rw [N25_2.restrictField_eq hA]; rfl
    have ep : -(restrictField (punct U a) inv) = restrictField (punct U a) (-inv) := by
      rw [N25_2.restrictField_eq hpun, N25_2.restrictField_eq hpun]; rfl
    rw [eA, ep, pullAdd_restrictField hfd hfi hOA continuousOn_const hA,
      pullAdd_restrictField hfd hfi hfp continuousOn_const hpun]
  have h2 : pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => s + c) (-(restrictDist A inv))
      = restrictField O (moveField V w c field) := by
    rw [h1, hneg, N4_6FieldCompose.pullAdd_comp hed hei hem continuousOn_const hfd hfi hfp
      continuousOn_const]
    unfold moveField
    rw [N21_2.restrictField_pullAdd (f := fun u => u + w) (b := fun _ => c) hOV
      (differentiableOn_id.add_const w) (add_left_injective w).injOn hV continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on field (fun u _ => ?_) (fun u _ => ?_)
    · change a + ((u + w - a)⁻¹)⁻¹ = u + w
      rw [inv_inv]
      ring
    · ring
  unfold localOf
  rw [h2]

/-- The local field near a seed on the side of the whole plane. -/
theorem pl_local {a : ℂ} {A O : Window} {w : ℂ} {r σ c c' : ℝ} (hc : -(σ*π) + c = c')
    (hO : ∀ u ∈ points O, u + w - a ≠ 0)
    (hOA : MapsTo (fun u => (u + w - a)⁻¹) (points O) (points A))
    (D F h : PlaneField) (hF : reduceField r F = reduceField r h)
    (hD : reduceField r (restrictField deletedPlane D)
      = reduceField r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => σ*π) (-F))) :
    localOf r A O (fun u => (u + w - a)⁻¹) c (restrictDist A D)
      = reduceField r (restrictField O
          (pullAdd ⊤ (fun u => ((1:ℝ):ℂ)⁻¹*u) (fun _ => 0) (moveField ⊤ (w-a) c' h))) := by
  obtain ⟨hfd, hfi⟩ := inv_facts (a := a) (w := w) hO
  have hid : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (points deletedPlane) := by
    rw [points_deletedPlane]; exact differentiableOn_inv
  have hii : InjOn (fun z : ℂ => z⁻¹) (points deletedPlane) := inv_injective.injOn
  have him : MapsTo (fun z : ℂ => z⁻¹) (points deletedPlane) (points (⊤ : Window)) :=
    fun _ _ => trivial
  have hfp : MapsTo (fun u => (u + w - a)⁻¹) (points O) (points deletedPlane) := fun u hu => by
    rw [points_deletedPlane]
    exact inv_ne_zero (hO u hu)
  have h1 : pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => c) (-(restrictDist A D))
      = pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => c) (-(restrictField deletedPlane D)) := by
    have eA : -(restrictDist A D) = restrictField A (-D) := by
      rw [N25_2.restrictField_eq (show A ≤ ⊤ from le_top)]; rfl
    have ep : -(restrictField deletedPlane D) = restrictField deletedPlane (-D) := by
      rw [N25_2.restrictField_eq (show deletedPlane ≤ ⊤ from le_top),
        N25_2.restrictField_eq (show deletedPlane ≤ ⊤ from le_top)]
      rfl
    rw [eA, ep, pullAdd_restrictField hfd hfi hOA continuousOn_const le_top,
      pullAdd_restrictField hfd hfi hfp continuousOn_const le_top]
  have h2 : reduceField r (pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => c)
        (-(restrictField deletedPlane D)))
      = reduceField r (pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => c)
          (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(σ*π)) F)) := by
    have e : -(pullAdd deletedPlane (fun z => z⁻¹) (fun _ => σ*π) (-F))
        = pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(σ*π)) F := by
      rw [neg_pullAdd hid hii him continuousOn_const, neg_neg]
    rw [← e]
    exact reduce_pullAdd_congr hfd hfi hfp continuousOn_const (reduce_neg_congr hD)
  have hr1 : ((1:ℝ):ℂ)⁻¹ = 1 := by rw [Complex.ofReal_one, inv_one]
  have hsh : DifferentiableOn ℂ (fun u : ℂ => u + (w-a)) (points O) :=
    differentiableOn_id.add_const _
  have hsi : InjOn (fun u : ℂ => u + (w-a)) (points O) := (add_left_injective _).injOn
  have hsm : MapsTo (fun u : ℂ => u + (w-a)) (points O) (points (⊤ : IGBlueprint.Window)) :=
    fun _ _ => trivial
  have h3 : pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => c)
        (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => -(σ*π)) F)
      = pullAdd O (fun u => u + (w-a)) (fun _ => c') F := by
    rw [N4_6FieldCompose.pullAdd_comp hid hii him continuousOn_const hfd hfi hfp
      continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on F (fun u _ => ?_) (fun u _ => hc)
    change ((u + w - a)⁻¹)⁻¹ = u + (w-a)
    rw [inv_inv]
    ring
  have h4 : restrictField O (pullAdd ⊤ (fun u => ((1:ℝ):ℂ)⁻¹*u) (fun _ => 0)
      (moveField ⊤ (w-a) c' h)) = pullAdd O (fun u => u + (w-a)) (fun _ => c') h := by
    simp only [hr1, one_mul]
    rw [N21_2.restrictField_pullAdd (f := fun u => u) (b := fun _ => (0:ℝ))
      (show O ≤ ⊤ from le_top)
      (show DifferentiableOn ℂ (fun u : ℂ => u) (points (⊤ : Window)) from differentiableOn_id)
      (injOn_id _)
      (show MapsTo (fun u : ℂ => u) (points (⊤ : Window)) (points (⊤ : Window)) from
        fun _ _ => trivial)
      continuousOn_const]
    unfold moveField
    rw [N4_6FieldCompose.pullAdd_comp (f := fun u => u + (w-a)) (a := fun _ => c')
      (differentiableOn_id.add_const _) (add_left_injective _).injOn
      (show MapsTo (fun u => u + (w-a)) (points (⊤ : Window)) (points (⊤ : Window)) from
        fun _ _ => trivial) continuousOn_const
      (show DifferentiableOn ℂ (fun u : ℂ => u) (points O) from differentiableOn_id) (injOn_id _)
      (show MapsTo (fun u : ℂ => u) (points O) (points (⊤ : Window)) from fun _ _ => trivial)
      continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) (fun _ _ => ?_)
    ring
  change reduceField r (pullAdd O (fun u => (u + w - a)⁻¹) (fun _ => c)
    (-(restrictDist A D))) = _
  rw [h1, h2, h3, h4]
  exact reduce_pullAdd_congr hsh hsi hsm continuousOn_const hF

/-! ### The property compared between the two fields -/

/-- If all paths of the two families stay in their sets, then each family is included in the other
near infinity. -/
private def Merged2 (a : ℂ) (β β' : ℕ → Curve) (w w' : ℂ) (K K' : Set ℂ) : Prop :=
  (∀ k, ∀ u ∈ (β k).finiteTrace, u ∈ K) → (∀ k, ∀ u ∈ (β' k).finiteTrace, u ∈ K') →
    ∃ ρ : ℕ, Inc a β β' w w' ρ ∧ Inc a β' β w' w ρ

private theorem measurableSet_merged2 {α : Type} [MeasurableSpace α] (a : ℂ)
    {β β' : α → ℕ → Curve} (hβ : ∀ k, Measurable fun x => β x k)
    (hβ' : ∀ k, Measurable fun x => β' x k) (w w' : ℂ) {K K' : Set ℂ} (hK : IsClosed K)
    (hK' : IsClosed K') : MeasurableSet {x | Merged2 a (β x) (β' x) w w' K K'} := by
  have hst : ∀ (γ : α → ℕ → Curve), (∀ k, Measurable fun x => γ x k) → ∀ L : Set ℂ,
      IsClosed L → Measurable fun x => ∀ k, ∀ u ∈ (γ x k).finiteTrace, u ∈ L := by
    intro γ hγ L hL
    have e : (fun x => ∀ k, ∀ u ∈ (γ x k).finiteTrace, u ∈ L)
        = fun x => ∀ k, ¬ ∃ u ∈ (γ x k).finiteTrace, u ∈ Lᶜ := by
      funext x
      refine propext (forall_congr' fun k => ?_)
      simp only [mem_compl_iff, not_exists, not_and, not_not]
    rw [e]
    exact Measurable.forall fun k => Measurable.not (measurable_meets (hγ k) hL.isOpen_compl)
  have hm : ∀ (γ : α → ℕ → Curve), (∀ k, Measurable fun x => γ x k) → ∀ (v : ℂ) (k n l : ℕ),
      Measurable fun x => ∃ u ∈ (γ x k).finiteTrace,
        u+v ∈ ball (TopologicalSpace.denseSeq ℂ n) (1/((l:ℝ)+1)) := by
    intro γ hγ v k n l
    exact measurable_meets (hγ k)
      (O := (fun u => u+v) ⁻¹' ball (TopologicalSpace.denseSeq ℂ n) (1/((l:ℝ)+1)))
      (isOpen_ball.preimage (continuous_id.add continuous_const))
  have hinc : ∀ (γ γ' : α → ℕ → Curve), (∀ k, Measurable fun x => γ x k) →
      (∀ k, Measurable fun x => γ' x k) → ∀ (v v' : ℂ) (ρ : ℕ),
      Measurable fun x => Inc a (γ x) (γ' x) v v' ρ := by
    intro γ γ' hγ hγ' v v' ρ
    refine Measurable.forall fun k => Measurable.exists fun k' => Measurable.forall fun n =>
      Measurable.forall fun l => ?_
    exact measurable_const.imp ((hm γ hγ v k n l).imp (hm γ' hγ' v' k' n l))
  rw [measurableSet_setOfPred]
  refine (hst β hβ K hK).imp ((hst β' hβ' K' hK').imp (Measurable.exists fun ρ => ?_))
  exact (hinc β β' hβ hβ' w w' ρ).and (hinc β' β hβ' hβ w' w ρ)

/-! ### The theorem -/

/-- **Two escaping lines agree near infinity.** -/
theorem mergeStmt (h1 : DomainStmt) : MergeStmt := by
  intro Ω _ U a m θ P z w A B d C hC
  have hv := hC.1
  have hlaw := hC.2.1
  obtain ⟨hop, hprop, -⟩ := h1 U a m d.dom
  set c0 := shift351 θ with hc0
  set nu0 := nu a m c0 with hnu0
  have hprop0 : properData (Dt U a) nu0 := hprop c0
  have hDt : points (Dt U a) = dt U a := hop.interior_eq
  set E : ℕ → Window := exhauster (Dt U a) with hEd
  have hex : Exhausts (Dt U a) E := exhausts_of hprop0.2.1 hprop0.2.2.1
  have hEc : ∀ n, IsCompact (closure (points (E n))) := fun n => (hex.1 n).1.2.2.1
  have hEdt : ∀ n, closure (points (E n)) ⊆ dt U a := fun n => hDt ▸ (hex.1 n).1.2.2.2
  have hEE : ∀ n, closure (points (E n)) ⊆ points (E (n+1)) := fun n => (hex.1 n).2.2
  have hEm : Monotone fun n => points (E n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hEE n)
  set p := ordinaryInversion 2 with hpd
  have hp : p.good := good_inversion
  have hflow : (Seed.flow 2 0 0).good := PlaneTurn.flow_good (by norm_num [flowing])
  have hpr : p.r = (Seed.flow 2 0 0).r := inversion_r
  have hσ : p.σ = -(Seed.flow 2 0 0).σ := inversion_sigma
  have hn := n22_1 p (Dt U a) nu0 hp hprop0
  have hmax : Maximal p (Dt U a) nu0 E (maximal p (Dt U a) nu0) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hpres : ∀ M, ExitPrescription p nu0 (E M) (exitJoint p nu0 (E M) (Dt U a)) :=
    fun M => Classical.epsilon_spec (hn.1 _ (hex.1 M).1).1.exists
  -- the windows at the seeds
  set Uw : ℕ → Window := fun i => around U (w i) with hUd
  obtain ⟨hGr, htop, hcon, hharm⟩ := hv.1
  have hwi : ∀ i, w i ∈ points U := fun i => (hv.2.2.2.2.2.2.2 i).1
  have hptU : ∀ i u, u ∈ points (Uw i) ↔ u + w i ∈ points U := by
    intro i u
    have h : points (win {u | u + w i ∈ points U}) = {u | u + w i ∈ points U} :=
      (U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
    simp only [hUd, around]
    rw [ite_eq_right htop, h, mem_ofPred_eq]
  set mm : ℕ → ℂ → ℝ := fun i u => m (u + w i) + θ * (Seed.flow 2 0 0).σ with hmm
  have hpdU : ∀ i, properData (Uw i) (mm i) := by
    intro i
    have hb : (Background.proper U m).valid := Or.inl ⟨hGr, htop, hharm, rfl⟩
    exact N25_1.properData_around hb hcon htop (hwi i) (θ * (Seed.flow 2 0 0).σ)
  have hexU : ∀ i, Exhausts (Uw i) (exhauster (Uw i)) := fun i =>
    exhausts_of (hpdU i).2.1 (hpdU i).2.2.1
  set W : ℕ → ℕ → Window := fun i n => exhauster (Uw i) n with hWd
  have hWm : ∀ i, Monotone fun n => points (W i n) := fun i =>
    monotone_nat_of_le_succ fun n => subset_closure.trans ((hexU i).1 n).2.2
  have hW0 : ∀ i n, 0 ∈ points (W i n) := fun i n => ((hexU i).1 n).1.1
  have hmaxU : ∀ i, Maximal (Seed.flow 2 0 0) (Uw i) (mm i) (W i)
      (maximal (Seed.flow 2 0 0) (Uw i) (mm i)) := fun i =>
    Classical.epsilon_spec
      ((n22_1 (Seed.flow 2 0 0) (Uw i) (mm i) hflow (hpdU i)).2.2.1 _ (hexU i)).exists
  -- the law of a line of the sample
  have hsl : ∀ i, HasLawOn P (fun x => (C.sample.extra x i, moveField (Uw i) (w i)
        (θ * (Seed.flow 2 0 0).σ) (C.sample.field x)))
      (maximal (Seed.flow 2 0 0) (Uw i) (mm i)) := by
    intro i
    have hray := hv.2.2.2.2.2.2.2 i
    have hl := hray.2.2
    dsimp only at hl
    rw [ite_eq_right (c := (Background.proper U m).U = ⊤) htop] at hl
    exact hl
  have hsample : ∀ i, ∀ᵐ x ∂P, Ray.consistent (W i) (C.sample.extra x i) ∧
      ∀ n, Continuous (C.sample.extra x i n).η ∧
        Tendsto (C.sample.extra x i n).η atBot (𝓝 0) := by
    intro i
    have hni := n22_1 (Seed.flow 2 0 0) (Uw i) (mm i) hflow (hpdU i)
    obtain ⟨-, hcons, hlev⟩ := hmaxU i
    have hreg : ∀ n, ∀ᵐ y ∂maximal (Seed.flow 2 0 0) (Uw i) (mm i),
        Continuous (y.1 n).η ∧ Tendsto (y.1 n).η atBot (𝓝 0) := by
      intro n
      have hpn : ExitPrescription (Seed.flow 2 0 0) (mm i) (W i n)
          (exitJoint (Seed.flow 2 0 0) (mm i) (W i n) (Uw i)) :=
        Classical.epsilon_spec (hni.1 _ ((hexU i).1 n).1).1.exists
      have h : ∀ᵐ q ∂exitJoint (Seed.flow 2 0 0) (mm i) (W i n) (Uw i),
          Continuous q.1.η ∧ Tendsto q.1.η atBot (𝓝 0) := by
        filter_upwards [hpn.2.1, N22_1.exit_continuous hpn] with q h2 h3
        exact ⟨h3.1.2, h2.2.1.1.1⟩
      rw [← (hlev n).2] at h
      exact ae_of_ae_map (hlev n).1 h
    have hall : ∀ᵐ y ∂maximal (Seed.flow 2 0 0) (Uw i) (mm i),
        Ray.consistent (W i) y.1 ∧
          ∀ n, Continuous (y.1 n).η ∧ Tendsto (y.1 n).η atBot (𝓝 0) := by
      filter_upwards [hcons, ae_all_iff.2 hreg] with y h1 h2
      exact ⟨h1, h2⟩
    rw [← (hsl i).2] at hall
    exact ae_of_ae_map (hsl i).1 hall
  -- the plane
  set zz : ℕ → ℂ := fun i => w i - a with hzz
  obtain ⟨Y, Dd, F, hPl, hY, hDm, hDmap, hFx, hpl⟩ := plane_setup zz
  have hz : ∀ i, w i - a = ((1:ℝ):ℂ) * zz i := fun i => by
    rw [Complex.ofReal_one, one_mul]
  set cc := shift351 θ + θ * (Seed.flow 2 0 0).σ with hcc
  -- one window of the inverted domain
  have key : ∀ q : ℕ, ∀ᵐ x ∂P, ∀ i j,
      (∀ n, ∀ u ∈ ((C.sample.extra x i n).exitPath (W i n)).finiteTrace,
        u + w i ∈ {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ closure (points (E q))}) →
      (∀ n, ∀ u ∈ ((C.sample.extra x j n).exitPath (W j n)).finiteTrace,
        u + w j ∈ {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ closure (points (E q))}) →
      ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v-a‖ →
        ((∃ n, v - w i ∈ ((C.sample.extra x i n).exitPath (W i n)).finiteTrace) ↔
          ∃ n, v - w j ∈ ((C.sample.extra x j n).exitPath (W j n)).finiteTrace) := by
    intro q
    set Kd : Set ℂ := {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ closure (points (E q))} with hKd
    have hKdc : IsClosed Kd := isClosed_sent (hEc q)
    set Kw : ℕ → Set ℂ := fun i => {u | u + w i ∈ Kd} with hKw
    have hKwc : ∀ i, IsClosed (Kw i) := fun i =>
      hKdc.preimage (continuous_id.add continuous_const)
    set Ds : ℕ → Set ℂ := fun i =>
      {u | u + w i ≠ a ∧ (u + w i - a)⁻¹ ∈ points (E (q+1))} with hDs
    have hDso : ∀ i, IsOpen (Ds i) := by
      intro i
      have h : ContinuousOn (fun u : ℂ => (u + w i - a)⁻¹) {u | u + w i ≠ a} :=
        ((continuous_id.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun u hu => sub_ne_zero.2 hu
      exact h.isOpen_inter_preimage
        (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const) (E (q+1)).isOpen
    set D : ℕ → Window := fun i => win (Ds i) with hDd
    have hptD : ∀ i, points (D i) = Ds i := fun i => (hDso i).interior_eq
    have hKD : ∀ i, Kw i ⊆ points (D i) := fun i u hu => by
      rw [hptD]
      exact ⟨hu.1, hEE q hu.2⟩
    have hDU : ∀ i, points (D i) ⊆ points (Uw i) := by
      intro i u hu
      rw [hptD] at hu
      rw [hptU]
      have h := hEdt (q+1) (subset_closure hu.2)
      have h2 := h.resolve_left (inv_ne_zero (sub_ne_zero.2 hu.1))
      unfold back at h2
      rwa [inv_inv, show a + (u + w i - a) = u + w i by ring] at h2
    set V : ℕ → ℕ → Window := fun i k => exhauster (D i) k with hVd
    set cond : ℕ → Prop := fun i => w i ∈ Kd with hcd
    have hD0 : ∀ i, cond i → 0 ∈ points (D i) := fun i hi =>
      hKD i (show (0:ℂ) + w i ∈ Kd by rwa [zero_add])
    have hDc : ∀ i, IsConnected (points (D i)) := by
      intro i
      have e : points (D i) = (fun y : ℂ => a + y⁻¹ - w i) '' (points (E (q+1)) \ {0}) := by
        rw [hptD]
        ext u
        constructor
        · rintro ⟨hu, hm⟩
          refine ⟨(u + w i - a)⁻¹, ⟨hm, inv_ne_zero (sub_ne_zero.2 hu)⟩, ?_⟩
          change a + ((u + w i - a)⁻¹)⁻¹ - w i = u
          rw [inv_inv]
          ring
        · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
          have e1 : a + y⁻¹ - w i + w i - a = y⁻¹ := by ring
          refine ⟨fun h => ?_, ?_⟩
          · rw [h, sub_self] at e1
            exact inv_ne_zero hy0 e1.symm
          · rw [e1, inv_inv]
            exact hy
      rw [e]
      refine (conn_punct (E (q+1)).isOpen (hex.1 (q+1)).1.2.1 (hex.1 (q+1)).1.1).image _ ?_
      refine (continuousOn_const.add (continuousOn_id.inv₀ fun y hy => ?_)).sub continuousOn_const
      exact hy.2
    have hexD : ∀ i, cond i → Exhausts (D i) (V i) := fun i hi =>
      exhausts_of (hDc i) (hD0 i hi)
    have hVD : ∀ i, cond i → ∀ k, IsCompact (closure (points (V i k))) ∧
        closure (points (V i k)) ⊆ points (D i) := fun i hi k => ((hexD i hi).1 k).1.2.2
    have hVU : ∀ i, cond i → ∀ k, exitWindow (V i k) (Uw i) := fun i hi k =>
      ⟨((hexD i hi).1 k).1.1, ((hexD i hi).1 k).1.2.1, (hVD i hi k).1,
        (hVD i hi k).2.trans (hDU i)⟩
    -- one window of the inverted domain for all small windows
    obtain ⟨Aw, hAd, hAV, htr⟩ := disk_of_plane p hp (Dt U a) (E (q+2)) nu0 hprop0
      (hex.1 (q+2)).1
    have hOD : ∀ i, cond i → ∀ k, ∀ u ∈ points (V i k),
        u + w i ≠ a ∧ (u + w i - a)⁻¹ ∈ points (E (q+1)) := fun i hi k u hu => by
      have h := (hVD i hi k).2 (subset_closure hu)
      rwa [hptD] at h
    have hO : ∀ i, cond i → ∀ k, ∀ u ∈ points (V i k), u + w i - a ≠ 0 := fun i hi k u hu =>
      sub_ne_zero.2 (hOD i hi k u hu).1
    have hOA : ∀ i, cond i → ∀ k,
        MapsTo (fun u => (u + w i - a)⁻¹) (points (V i k)) (points Aw) := fun i hi k u hu =>
      hAV (subset_closure (hEE (q+1) (subset_closure (hOD i hi k u hu).2)))
    have hdf := fun i (hi : cond i) k => inv_facts (a := a) (w := w i) (hO i hi k)
    -- the line as a function of the field of the inverted domain
    have side : ∀ i, cond i → ∃ (β : ℕ → Fld Aw → Curve) (N : ℕ → ℕ),
        (∀ k, Measurable (β k)) ∧
        (∀ k, k ≤ N k ∧ points (V i k) ⊆ points (W i (N k))) ∧
        (∀ᵐ x ∂P, ∀ k, (C.sample.extra x i (N k)).exitPath (V i k)
          = β k (restrictDist Aw (C.inv x))) ∧
        (∀ᵐ x ∂plaw (sd 2), ∀ k k', points (shrink 1 (V i k)) ⊆ points (exhauster ⊤ k') →
          ((Y i x k').exitPath (shrink 1 (V i k))).map (dilation 1)
            = β k (restrictDist Aw (Dd x).rep)) ∧
        ∀ k (g g' : PlaneField), reduceField p.r g = reduceField p.r g' →
          β k (restrictDist Aw g) = β k (restrictDist Aw g') := by
      intro i hi
      have hN : ∀ k, ∃ n, k ≤ n ∧ insideCompactly (V i (k+1)) (W i n) := by
        intro k
        have hsub : closure (points (V i (k+1))) ⊆ ⋃ n, points (W i n) := by
          rw [(hexU i).2]
          exact (hVU i hi (k+1)).2.2.2
        obtain ⟨n, hn⟩ := (hVU i hi (k+1)).2.2.1.elim_directed_cover (fun n => points (W i n))
          (fun n => (W i n).isOpen) hsub (hWm i).directed_le
        exact ⟨max k n, le_max_left _ _, (hVU i hi (k+1)).2.2.1,
          hn.trans (hWm i (le_max_right _ _))⟩
      choose N hNk hNW using hN
      have hbw := fun k => branch_window (Uw i) (mm i) (hpdU i) (V i k) (V i (k+1))
        (hVU i hi k) (hVU i hi (k+1)) ((hexD i hi).1 k).2
      choose G hGm hGdisk hGentr hGplane using hbw
      refine ⟨fun k g => G k (localOf (Seed.flow 2 0 0).r Aw (V i (k+1))
          (fun u => (u + w i - a)⁻¹) cc g),
        N, fun k => ?_, fun k => ⟨hNk k, ?_⟩, ?_, ?_, fun k g g' h => ?_⟩
      · exact (hGm k).comp (measurable_localOf _ _ (hdf i hi (k+1)).1 (hdf i hi (k+1)).2
          (hOA i hi (k+1)))
      · exact (subset_closure.trans ((hexD i hi).1 k).2.2).trans
          (subset_closure.trans (hNW k).2)
      · have h1 : ∀ k, ∀ᵐ x ∂P, (C.sample.extra x i (N k)).exitPath (V i k)
            = G k (reduceField (Seed.flow 2 0 0).r (restrictField (V i (k+1))
              (moveField (Uw i) (w i) (θ * (Seed.flow 2 0 0).σ) (C.sample.field x)))) := by
          intro k
          have h := hGdisk k (N k) (hNW k)
          rw [← (hsl i).2] at h
          exact ae_of_ae_map (hsl i).1 h
        filter_upwards [ae_all_iff.2 h1, hC.2.2] with x hx hrel k
        have hloc := dom_local (a := a) (U := U) hop (V := Uw i) (A := Aw) (O := V i (k+1))
          (w := w i) (r := (Seed.flow 2 0 0).r) (s := shift351 θ)
          (c := θ * (Seed.flow 2 0 0).σ) hAd
          ((subset_closure.trans (hVD i hi (k+1)).2).trans (hDU i))
          (fun u hu => (hptU i u).1 hu) (hO i hi (k+1)) (hOA i hi (k+1))
          (C.sample.field x) (C.inv x) hrel
        rw [hx k]
        exact congrArg (G k) hloc.symm
      · have h1 : ∀ k, ∀ᵐ x ∂plaw (sd 2), ∀ g : PlaneField,
            reduceField (Seed.flow 2 0 0).r g = reduceField (Seed.flow 2 0 0).r
              (pullAdd ⊤ (fun u => ((1:ℝ):ℂ)⁻¹*u) (fun _ => 0)
                (moveField ⊤ (zz i) (π/2 * (Seed.flow 2 0 0).σ) x)) →
            ∀ k', points (shrink 1 (V i k)) ⊆ points (exhauster ⊤ k') →
              ((Y i x k').exitPath (shrink 1 (V i k))).map (dilation 1) =
                G k (reduceField (Seed.flow 2 0 0).r (restrictField (V i (k+1)) g)) :=
          fun k => hGplane k (plaw (sd 2)) (zz i) id (Y i) (hY i) 1 one_pos
        filter_upwards [ae_all_iff.2 h1, hpl] with x hx hxp k k' hk'
        have hloc : localOf (Seed.flow 2 0 0).r Aw (V i (k+1)) (fun u => (u + w i - a)⁻¹) cc
              (restrictDist Aw (Dd x).rep)
            = reduceField (Seed.flow 2 0 0).r (restrictField (V i (k+1))
                (pullAdd ⊤ (fun u => ((1:ℝ):ℂ)⁻¹*u) (fun _ => 0)
                  (moveField ⊤ (zz i) (π/2 * (Seed.flow 2 0 0).σ) x))) := by
          refine pl_local (σ := p.σ) ?_ (hO i hi (k+1)) (hOA i hi (k+1)) (Dd x).rep (F x) x
            (by rw [← hpr]; exact hFx x) (by rw [← hpr]; exact hxp.1)
          have hsf : (Seed.flow 2 0 0).σ = chi 2 := rfl
          rw [hσ, hcc]
          unfold shift351
          rw [hsf]
          ring
        rw [hx k _ rfl k' hk']
        exact congrArg (G k) hloc.symm
      · refine congrArg (G k) (localOf_congr _ _ (hdf i hi (k+1)).1 (hdf i hi (k+1)).2
          (hOA i hi (k+1)) ?_)
        rw [← restrictQuot_reduce, ← restrictQuot_reduce]
        congr 1
        rw [← hpr]
        exact h
    choose β N hβm hNW hβs hβp hβc using side
    -- comparison of two seeds, on the plane and then in the inverted domain
    have pair : ∀ i j (hi : cond i) (hj : cond j), ∀ᵐ x ∂P,
        Merged2 a (fun k => β i hi k (restrictDist Aw (C.inv x)))
          (fun k => β j hj k (restrictDist Aw (C.inv x))) (w i) (w j) (Kw i) (Kw j) := by
      intro i j hi hj
      set S : Set (Fld Aw) := {g | Merged2 a (fun k => β i hi k g) (fun k => β j hj k g)
        (w i) (w j) (Kw i) (Kw j)} with hS
      have hSm : MeasurableSet S :=
        measurableSet_merged2 a (hβm i hi) (hβm j hj) (w i) (w j) (hKwc i) (hKwc j)
      have hplane : ∀ᵐ x ∂plaw (sd 2), restrictDist Aw (Dd x).rep ∈ S := by
        filter_upwards [hβp i hi, hβp j hj, hpl] with x hxi hxj hx
        obtain ⟨-, e, he, hmrg⟩ := hx
        -- the paths are traces of the flow lines
        have htrace : ∀ l (hl : cond l),
            (∀ k k', points (shrink 1 (V l k)) ⊆ points (exhauster ⊤ k') →
              ((Y l x k').exitPath (shrink 1 (V l k))).map (dilation 1)
                = β l hl k (restrictDist Aw (Dd x).rep)) →
            ∀ k, (β l hl k (restrictDist Aw (Dd x).rep)).finiteTrace
              = (fun u => ((1:ℝ):ℂ)*u) '' (e l).trace ((e l).exitTime (shrink 1 (V l k))) := by
          intro l hl hx k
          obtain ⟨hnice, jj, hj'⟩ := he l
          have hec : Continuous (e l).η := hnice.cont
          have he0 : Tendsto (e l).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto hnice.full.st
          have hsub := shrink_subset_exhauster one_pos (W := V l k) (hVD l hl k).1
          obtain ⟨k', hk'⟩ := hsub.exists
          have hs0 : (0:ℂ) ∈ points (shrink 1 (V l k)) := by
            rw [points_shrink]
            change ((1:ℝ):ℂ)*0 ∈ points (V l k)
            rw [mul_zero]
            exact ((hexD l hl).1 k).1.1
          have hpath : (Y l x k').exitPath (shrink 1 (V l k))
              = (e l).exitPath (shrink 1 (V l k)) := by
            have hex' : Exhausts ⊤ (exhauster ⊤) :=
              exhausts_of (U := ⊤) (show IsConnected (univ : Set ℂ) from isConnected_univ) trivial
            have hhit : ∃ t, (e l).η t ∉ points (exhauster ⊤ k') :=
              hit_bdd hnice (((hex'.1 k').2.1).isBounded.subset subset_closure)
            rw [hj']
            exact exitPath_exitRay (e := (e l).addIndex jj) hs0 hk' hec he0 hhit
          rw [← hx k k' hk', finiteTrace_dilation one_ne_zero, hpath,
            finiteTrace_exit hec he0]
        have hti := htrace i hi hxi
        have htj := htrace j hj hxj
        intro hfi hfj
        -- the windows exhaust the flow lines
        have hinc : ∀ l (hl : cond l),
            (∀ k, (β l hl k (restrictDist Aw (Dd x).rep)).finiteTrace
              = (fun u => ((1:ℝ):ℂ)*u) '' (e l).trace ((e l).exitTime (shrink 1 (V l k)))) →
            (∀ k, ∀ u ∈ (β l hl k (restrictDist Aw (Dd x).rep)).finiteTrace, u ∈ Kw l) →
            ∀ s, ∀ᶠ k in atTop, s < (e l).exitTime (shrink 1 (V l k)) := by
          intro l hl ht hf s
          obtain ⟨hnice, -⟩ := he l
          have hec : Continuous (e l).η := hnice.cont
          have he0 : Tendsto (e l).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto hnice.full.st
          have hRm : Continuous (fun u : ℂ => ((1:ℝ):ℂ)*u) := continuous_const.mul continuous_id
          have hexs := exhaust (E := fun _ => e l) (T := fun _ => s) (N := fun k => k)
            (V := fun k => shrink 1 (V l k)) (D := shrink 1 (D l))
            (K := {u | ((1:ℝ):ℂ)*u ∈ Kw l})
            (by
              rw [points_shrink]
              change ((1:ℝ):ℂ)*0 ∈ points (D l)
              rw [mul_zero]
              exact hD0 l hl)
            ((hKwc l).preimage hRm)
            (fun u hu => by
              rw [points_shrink]
              exact hKD l hu)
            (by
              intro k k' hkk u hu
              change u ∈ points (shrink 1 (V l k)) at hu
              change u ∈ points (shrink 1 (V l k'))
              rw [points_shrink] at hu ⊢
              exact (monotone_nat_of_le_succ (f := fun k => points (V l k)) fun k =>
                subset_closure.trans ((hexD l hl).1 k).2.2) hkk hu)
            (by
              ext u
              simp only [mem_iUnion, points_shrink, mem_ofPred_eq]
              rw [← mem_iUnion (s := fun k => points (V l k)), (hexD l hl).2])
            (fun k => by
              rw [points_shrink]
              change ((1:ℝ):ℂ)*0 ∈ points (V l k)
              rw [mul_zero]
              exact ((hexD l hl).1 k).1.1)
            (fun _ => hec) (fun _ => he0) (fun _ _ _ _ _ => rfl)
            (fun n => eventually_ge_atTop n)
            (fun k => hit_bdd hnice (bdd_shrink one_pos (hVD l hl k).1))
            (fun k t htt => hf k (((1:ℝ):ℂ)*(e l).η t) (by
              rw [ht k]
              exact ⟨_, mem_trace_of_le htt, rfl⟩))
            0 s le_rfl
          exact hexs.mono fun k hk => hk.1
        obtain ⟨hni, -⟩ := he i
        obtain ⟨hnj, -⟩ := he j
        obtain ⟨ρi, hρi⟩ := plane_inc (a := a) (w := w i) (w' := w j) one_pos hni.cont
          (N22_1Fin.Starts.tendsto hni.full.st) hnj.cont (N22_1Fin.Starts.tendsto hnj.full.st)
          (hz i) (hz j) (hmrg i j) hti htj (hinc j hj htj hfj)
        obtain ⟨ρj, hρj⟩ := plane_inc (a := a) (w := w j) (w' := w i) one_pos hnj.cont
          (N22_1Fin.Starts.tendsto hnj.full.st) hni.cont (N22_1Fin.Starts.tendsto hni.full.st)
          (hz j) (hz i) (hmrg j i) htj hti (hinc i hi hti hfi)
        refine ⟨⌈max ρi ρj⌉₊, hρi _ ?_, hρj _ ?_⟩
        · exact (le_max_left _ _).trans (Nat.le_ceil _)
        · exact (le_max_right _ _).trans (Nat.le_ceil _)
      have hm : Measurable (fun h : WPField p.r => restrictDist Aw h.rep) :=
        (measurable_restrictTop Aw).comp (N21_2.measurable_rep (N21_2.seed_r_pos hp))
      have hwp : ∀ᵐ h ∂wpField p.r, restrictDist Aw h.rep ∈ S := by
        rw [← hDmap, ae_map_iff (p := fun h => restrictDist Aw h.rep ∈ S) hDm (hSm.preimage hm)]
        exact hplane
      have hentr : ∀ᵐ q' ∂entrance p, restrictDist Aw q'.2.rep ∈ S := by
        rw [← N22_1Fin.entrance_snd hp] at hwp
        exact ae_of_ae_map measurable_snd.aemeasurable hwp
      have hJ := htr (Prod.snd ⁻¹' S) (hSm.preimage measurable_snd) (by
        filter_upwards [hentr] with q' hq j' g hg
        have hgg : reduceField p.r g = reduceField p.r q'.2.rep :=
          hg.trans (N21_2.reduce_rep (N21_2.seed_r_pos hp) q'.2).symm
        show Merged2 a (fun k => β i hi k (restrictDist Aw g))
          (fun k => β j hj k (restrictDist Aw g)) (w i) (w j) (Kw i) (Kw j)
        rw [show (fun k => β i hi k (restrictDist Aw g))
            = fun k => β i hi k (restrictDist Aw q'.2.rep) from
          funext fun k => hβc i hi k _ _ hgg,
          show (fun k => β j hj k (restrictDist Aw g))
            = fun k => β j hj k (restrictDist Aw q'.2.rep) from
          funext fun k => hβc j hj k _ _ hgg]
        exact hq) _ (hpres (q+2))
      rw [← (hlevel (q+2)).2] at hJ
      have hmax := ae_of_ae_map (hlevel (q+2)).1 hJ
      rw [← hlaw.2] at hmax
      exact ae_of_ae_map hlaw.1 hmax
    filter_upwards [ae_all_iff.2 hsample,
      ae_all_iff.2 fun i => eventually_all.2 fun hi : cond i => hβs i hi,
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_all.2 fun hi : cond i =>
        eventually_all.2 fun hj : cond j => pair i j hi hj] with x hx hβx hmx i j hfi hfj
    have hc0' : ∀ l, (∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace,
        u + w l ∈ Kd) → cond l := by
      intro l hl
      have h := hl 0 0 (by
        rw [finiteTrace_exit ((hx l).2 0).1 ((hx l).2 0).2]
        exact mem_insert _ _)
      rwa [zero_add] at h
    have hi := hc0' i hfi
    have hj := hc0' j hfj
    have hcov : ∀ l (hl : cond l),
        (∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace, u + w l ∈ Kd) →
        (∀ k, (β l hl k (restrictDist Aw (C.inv x))).finiteTrace
            ⊆ ((C.sample.extra x l (N l hl k)).exitPath (W l (N l hl k))).finiteTrace) ∧
          (∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace,
            ∀ᶠ k in atTop, u ∈ (β l hl k (restrictDist Aw (C.inv x))).finiteTrace) ∧
          ∀ k, ∀ u ∈ (β l hl k (restrictDist Aw (C.inv x))).finiteTrace, u ∈ Kw l := by
      intro l hl hf
      have hsubW : ∀ k, ((C.sample.extra x l (N l hl k)).exitPath (V l k)).finiteTrace
          ⊆ ((C.sample.extra x l (N l hl k)).exitPath (W l (N l hl k))).finiteTrace := by
        intro k
        have hc := ((hx l).2 (N l hl k)).1
        have h0 := ((hx l).2 (N l hl k)).2
        have hout := ((hx l).1 (N l hl k)).1.1
        have hsub := (hNW l hl k).2
        obtain ⟨-, h2⟩ := first_hit ((hexD l hl).1 k).1.1 hc h0 ⟨_, fun h => hout (hsub h)⟩
        rw [finiteTrace_exit hc h0, finiteTrace_exit hc h0]
        exact insert_subset_insert (image_mono (Iic_subset_Iic.2
          (le_of_not_gt fun h => hout (hsub (h2 _ h)))))
      have hfarV : ∀ k, ∀ u ∈ ((C.sample.extra x l (N l hl k)).exitPath (V l k)).finiteTrace,
          u ∈ Kw l := fun k u hu => hf _ u (hsubW k hu)
      obtain ⟨-, hsup⟩ := cover (E := C.sample.extra x l) (W := W l) (V := V l) (D := D l)
        (N := N l hl) (K := Kw l) (hD0 l hl) (hKwc l) (hKD l)
        (hexD l hl) (hW0 l) (hWm l) (hx l).1 (fun n => ((hx l).2 n).1)
        (fun n => ((hx l).2 n).2) (hNW l hl) hfarV
      refine ⟨fun k => ?_, fun n u hu => ?_, fun k u hu => ?_⟩
      · rw [← hβx l hl k]
        exact hsubW k
      · exact (hsup n u hu).mono fun k hk => by rwa [← hβx l hl k]
      · rw [← hβx l hl k] at hu
        exact hfarV k u hu
    obtain ⟨hsubi, hsupi, hFi⟩ := hcov i hi hfi
    obtain ⟨hsubj, hsupj, hFj⟩ := hcov j hj hfj
    obtain ⟨ρ, hρij, hρji⟩ := hmx i j hi hj hFi hFj
    refine ⟨ρ, fun v hvρ => ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩⟩
    · obtain ⟨k, hk⟩ := (hsupi n _ hn).exists
      obtain ⟨k', hk'⟩ := mem_of_inc a hρij k
      have h := hk' _ hk (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      exact ⟨_, hsubj k' h⟩
    · obtain ⟨k, hk⟩ := (hsupj n _ hn).exists
      obtain ⟨k', hk'⟩ := mem_of_inc a hρji k
      have h := hk' _ hk (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      exact ⟨_, hsubi k' h⟩
  -- the lines
  filter_upwards [ae_all_iff.2 key] with x hx i j hOi hOj
  have hmem : ∀ l (v : ℂ), v ∈ branch (C.sample.additional w x l) ↔
      ∃ n, v - w l ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace := by
    intro l v
    unfold branch
    rw [mem_iUnion]
    refine exists_congr fun n => ?_
    change v ∈ (((C.sample.extra x l n).exitPath (W l n)).map (translate (w l))).finiteTrace ↔ _
    rw [N8_2Cap.finiteTrace_translate]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [add_sub_cancel_right]
    · exact fun h => ⟨_, h, sub_add_cancel _ _⟩
  obtain ⟨Ki, hKic, hKid, hKi⟩ := hOi
  obtain ⟨Kj, hKjc, hKjd, hKj⟩ := hOj
  obtain ⟨q, hq⟩ : ∃ q, Ki ∪ Kj ⊆ points (E q) := by
    refine (hKic.union hKjc).elim_directed_cover (fun n => points (E n)) (fun n => (E n).isOpen)
      ?_ hEm.directed_le
    rw [hex.2, hDt]
    exact union_subset hKid hKjd
  have hfar : ∀ l (L : Set ℂ), L ⊆ points (E q) →
      (∀ n, ∀ v ∈ (C.sample.additional w x l n).finiteTrace, v ≠ a ∧ push a v ∈ L) →
      ∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace,
        u + w l ∈ {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ closure (points (E q))} := by
    intro l L hL h n u hu
    have hm : u + w l ∈ (C.sample.additional w x l n).finiteTrace := by
      change u + w l ∈ (((C.sample.extra x l n).exitPath (W l n)).map (translate (w l))).finiteTrace
      rw [N8_2Cap.finiteTrace_translate]
      exact ⟨u, hu, rfl⟩
    have h' := h n _ hm
    exact ⟨h'.1, subset_closure (hL h'.2)⟩
  obtain ⟨ρ, hρ⟩ := hx q i j (hfar i Ki (subset_union_left.trans hq) hKi)
    (hfar j Kj (subset_union_right.trans hq) hKj)
  refine ⟨ρ, fun v hv => ?_⟩
  rw [hmem, hmem]
  exact hρ v hv

end IGBlueprint.Lib.P6b
