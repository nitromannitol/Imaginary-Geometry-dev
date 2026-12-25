import IGBlueprint.Lib.N76_5InitBase
import IGBlueprint.Lib.N76_5Tail

/-! Initial side agreement: a field which pulls back to the fields of the bridge beads agrees with
the cone field, read through the chart of the initial side. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function TopologicalSpace
open scoped NNReal ENNReal Real Classical ContDiff Distributions

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.N76_5Tail IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (pt_continuous pt_injective)
open LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N4_1
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- A field which pulls back to the fields of the bridge beads agrees with the cone field. -/
theorem fieldAgrees_of_chart {γ T : ℝ} {D' : BeadSequence} {E : ℕ → QuantumBead} {A : Curve}
    {n₁ : ℕ} (X : Bridge T D' E A n₁) {D : BeadSequence} {B : Curve} {h : PlaneField}
    (G : Good γ D B h) {m n : ℕ} {yL yR : ℝ} {f : SphereMap}
    (S : SideChart γ T D' E A D B m yL yR f n) {H : PlaneField}
    (sob : NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) H))
    (pull : ∀ i, (D' i).1 ∈ Ioo 0 T → (E i).pullsField γ A H) :
    FieldAgrees γ 1 f (initSide (E m) yL yR) H h := by
  unfold FieldAgrees
  set U' : Set Sph := initSide (E m) yL yR with hU'
  set V : Window := win {z : ℂ | pt z ∈ U' ∧ z ≠ 0} with hV
  set g : ℂ → ℂ := localCoord f with hg
  have hUo : IsOpen U' := S.unif.1.1
  have hVp : points V = {z : ℂ | pt z ∈ U' ∧ z ≠ 0} :=
    points_win ((hUo.preimage pt_continuous).inter isOpen_ne)
  have hmem : ∀ z ∈ points V, pt z ∈ U' ∧ z ≠ 0 := fun z hz => by
    rw [hVp] at hz
    exact hz
  have h0U : pt 0 ∈ U' :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 S.unif.1.2.nonempty)
  have hne : ∀ z : ℂ, pt z ∈ U' → f (pt z) ≠ pole := fun z hz e =>
    S.pole (e ▸ S.unif.2.2.1.mapsTo hz)
  have hfg : ∀ z : ℂ, pt z ∈ U' → pt (g z) = f (pt z) := fun z hz => pt_value (hne z hz)
  have hgd : DifferentiableOn ℂ g (points V) := fun z hz =>
    (S.unif.2.2.2.2 z (hmem z hz).1 (hne z (hmem z hz).1)).differentiableWithinAt
  have hgi : InjOn g (points V) := by
    intro z hz w hw e
    have e' : f (pt z) = f (pt w) := by
      rw [← hfg z (hmem z hz).1, ← hfg w (hmem w hw).1, e]
    exact pt_injective (S.unif.2.2.1.injOn (hmem z hz).1 (hmem w hw).1 e')
  have hg0 : ∀ z ∈ points V, deriv g z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn V.isOpen hgd hgi hz
  have gne : ∀ z ∈ points V, g z ≠ 0 := by
    intro z hz e
    refine (hmem z hz).2 (pt_injective (S.unif.2.2.1.injOn (hmem z hz).1 h0U ?_))
    rw [S.zero, ← hfg z (hmem z hz).1, e]
  -- the bead charts of the two sides
  have facts : ∀ i, (D' i).1 ∈ Ioo 0 T →
      DifferentiableOn ℂ (localCoord (E i).strip) stripArea ∧
      InjOn (localCoord (E i).strip) stripArea ∧
      (∀ z ∈ stripArea, (E i).strip (pt z) = pt (localCoord (E i).strip z)) ∧
      pt '' (localCoord (E i).strip '' stripArea) = (E i).openDisk := fun i hi => by
    have := strip_conformal X.M i
    rwa [diag_in hi] at this
  have comp : ∀ i, (D' i).1 ∈ Ioo 0 T → (E i).openDisk ∈ componentsOf A.traceᶜ := fun i hi => by
    have := X.M.comp i
    rwa [diag_in hi] at this
  obtain ⟨M'⟩ := maps_exist G.chain
  set ι := {i : ℕ // (D' i).1 ∈ Ioo 0 T ∧ (D' i).1 ≤ (D' m).1} with hι
  have mate : ∀ i : ι, ∃ i', (D i').1 = (D' i.1).1 ∧ (D i').2.field = (D' i.1).2.field :=
    fun i => S.beads i.1 i.2.1 i.2.2
  choose σ hσ1 hσ2 using mate
  have Cd : ∀ i : ι, Chart (localCoord (E i.1).strip) :=
    fun i => ⟨(facts i.1 i.2.1).1, (facts i.1 i.2.1).2.1⟩
  have Cc : ∀ i : ι, Chart (localCoord (D (σ i)).2.strip) :=
    fun i => ⟨(strip_conformal M' (σ i)).1, (strip_conformal M' (σ i)).2.1⟩
  -- the two fields are equal
  have key : restrictField V H = pulled hgd hgi (dens γ g) h := by
    have sobA : NegSobolev (1/8) (restrictField V H) :=
      neg_restrict (show V ≤ win {z : ℂ | z ≠ 0} from interior_mono fun z hz => hz.2) sob
    have sobB : NegSobolev (1/8) (pulled hgd hgi (dens γ g) h) := by
      refine pulled_sob (γ := γ) hgd hgi G.sob V le_rfl gne _ fun φ => ?_
      have e : testIncl V V φ = φ := by
        ext y
        rw [coe_testIncl le_rfl]
      rw [e]
    refine eq_of_beads (γ := γ) (E := pt ⁻¹' A.trace) (O := V) ?_ (neg_sub sobA sobB)
      (fun i : ι => localCoord (E i.1).strip) (fun i : ι => (E i.1).field) Cd ?_ ?_ ?_ ?_
    · intro d sobd van
      refine null_transport G.null hgd hgi (E' := pt ⁻¹' A.trace) (fun z hz hzA => ?_) d sobd van
      show pt (g z) ∈ B.trace
      rw [hfg z (hmem z hz).1]
      exact S.trace _ (hmem z hz).1 hzA
    · exact fun i => beadOn_of_pull (Cd i) (pull i.1 i.2.1).2 V
    · intro i
      have P : PullAdd (localCoord (D (σ i)).2.strip) (dens γ (localCoord (D (σ i)).2.strip)) h
          (E i.1).field := by
        have e : (D (σ i)).2.field = (E i.1).field := (hσ2 i).trans (X.field i.1 i.2.1).symm
        exact e ▸ (G.res (σ i)).1.2
      refine pulled_bead hgd hgi (Cd i) (Cc i) P fun z hz hzV => ?_
      have es : (E i.1).strip (pt z) = pt (localCoord (E i.1).strip z) :=
        (facts i.1 i.2.1).2.2.1 z hz
      have hU : (E i.1).strip (pt z) ∈ U' := es ▸ (hmem _ hzV).1
      have hf := S.strip i.1 (σ i) (hσ1 i).symm i.2.2 z (subset_closure hz) (subset_closure hU)
      show value (f (pt (localCoord (E i.1).strip z))) = value ((D (σ i)).2.strip (pt z))
      rw [← es, hf]
    · intro i j
      by_cases hd : Disjoint (localCoord (E i.1).strip '' stripArea)
          (localCoord (E j.1).strip '' stripArea)
      · exact Or.inr hd
      left
      obtain ⟨w, hwi, hwj⟩ := not_disjoint_iff.1 hd
      have ei := (facts i.1 i.2.1).2.2.2
      have ej := (facts j.1 j.2.1).2.2.2
      have e : (E i.1).openDisk = (E j.1).openDisk :=
        disk_eq (comp i.1 i.2.1) (comp j.1 j.2.1) (p := pt w)
          (ei ▸ mem_image_of_mem pt hwi) (ej ▸ mem_image_of_mem pt hwj)
      exact pt_injective.image_injective (ei.trans (e.trans ej.symm))
    · intro w hw hwA
      obtain ⟨k, hk, hle, hd⟩ := S.cover (pt w) (hmem w hw).1 hwA
      rw [← (facts k hk).2.2.2] at hd
      obtain ⟨w', hw', e⟩ := hd
      exact ⟨⟨k, hk, hle⟩, pt_injective e ▸ hw'⟩
  -- read the equality as the pull of the plane field
  have dd : (fun z => quantumQ γ*Real.log ‖deriv g z‖ - 2/γ*Real.log 1) = dens γ g := by
    funext z
    simp [dens]
  rw [dd, key]
  intro φ
  refine ⟨testIncl (imgWin V g hgd hgi) ⊤ (confPushTest (bij_imgWin hgd hgi) φ), ?_,
    fun z hz => ?_, pulled_apply hgd hgi h φ⟩
  · rw [coe_testIncl le_top]
    exact (confPushTest (bij_imgWin hgd hgi) φ).tsupport_subset
  · rw [coe_testIncl le_top]
    exact confPush_apply_image hgd hgi hg0 φ hz

end IGBlueprint.Lib.N76_5Tail.Init
