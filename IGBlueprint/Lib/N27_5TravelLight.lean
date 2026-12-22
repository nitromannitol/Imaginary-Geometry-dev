import IGBlueprint.Lib.N27_5TravelMove
import IGBlueprint.Lib.N27_5TravelChart
import IGBlueprint.Lib.N30_1Subparts

/-!
# A recorded subcurve of a travelling curve is recorded in the image field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The window of the point set of a window is that window. -/
theorem win_points (V : Window) : win (points V) = V :=
  TopologicalSpace.Opens.ext V.isOpen.interior_eq

/-- The closure of an image of a relatively compact set. -/
theorem closure_image_compact {F : ℂ → ℂ} {s U : Set ℂ} (hc : IsCompact (closure s))
    (hsU : closure s ⊆ U) (hF : ContinuousOn F U) :
    closure (F '' s) ⊆ F '' closure s ∧ IsCompact (closure (F '' s)) := by
  have h1 : IsCompact (F '' closure s) := hc.image_of_continuousOn (hF.mono hsU)
  have h2 : closure (F '' s) ⊆ F '' closure s :=
    closure_minimal (image_mono subset_closure) h1.isClosed
  exact ⟨h2, h1.of_isClosed_subset isClosed_closure h2⟩

/-- The image of a nested pair of windows under a univalent map is again a nested pair. -/
theorem nest_image {F : ℂ → ℂ} {U B O : Window} (hFd : DifferentiableOn ℂ F (points U))
    (hFi : InjOn F (points U)) (hF0 : F 0 = 0) (h0 : (0 : ℂ) ∈ points B)
    (hc : IsConnected (points B)) (hBO : insideCompactly B O)
    (hOc : IsCompact (closure (points O))) (hOU : closure (points O) ⊆ points U) :
    points (win (F '' points B)) = F '' points B ∧
    points (win (F '' points O)) = F '' points O ∧
    (0 ∈ points (win (F '' points B)) ∧ IsConnected (points (win (F '' points B))) ∧
      insideCompactly (win (F '' points B)) (win (F '' points O)) ∧
      Bornology.IsBounded (points (win (F '' points O)))) := by
  have hOsub : points O ⊆ points U := subset_closure.trans hOU
  have hBsub : points B ⊆ points U := subset_closure.trans (hBO.2.trans hOsub)
  have hpB : points (win (F '' points B)) = F '' points B :=
    (QuantumZipper.CA.univalentOPH B.isOpen (hFd.mono hBsub)
      (hFi.mono hBsub)).open_target.interior_eq
  have hpO : points (win (F '' points O)) = F '' points O :=
    (QuantumZipper.CA.univalentOPH O.isOpen (hFd.mono hOsub)
      (hFi.mono hOsub)).open_target.interior_eq
  have h1 := closure_image_compact hBO.1 (hBO.2.trans hOsub) hFd.continuousOn
  refine ⟨hpB, hpO, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hpB]; exact ⟨0, h0, hF0⟩
  · rw [hpB]; exact hc.image F (hFd.continuousOn.mono hBsub)
  · rw [hpB]; exact h1.2
  · rw [hpB, hpO]; exact h1.1.trans (image_mono hBO.2)
  · rw [hpO]
    exact (hOc.image_of_continuousOn (hFd.continuousOn.mono hOU)).isBounded.subset
      (image_mono subset_closure)

/-- A disk between a disk and a window containing its closure. -/
theorem buffer_disk {A B : Window} (hA : Disk A) (hAB : insideCompactly A B) :
    ∃ U : Window, Disk U ∧ insideCompactly A U ∧ insideCompactly U B := by
  obtain ⟨c, r, hr, hb⟩ := hA
  have hcl : closure (points A) = closedBall c r := by rw [hb, closure_ball c hr.ne']
  obtain ⟨δ, hδ, hsub⟩ := hAB.1.exists_cthickening_subset_open B.isOpen hAB.2
  rw [hcl, cthickening_closedBall hδ.le hr.le] at hsub
  have hp : points (win (ball c (r + δ / 2))) = ball c (r + δ / 2) := isOpen_ball.interior_eq
  have hcl2 : closure (points (win (ball c (r + δ / 2)))) = closedBall c (r + δ / 2) := by
    rw [hp, closure_ball c (by linarith : r + δ / 2 ≠ 0)]
  refine ⟨win (ball c (r + δ / 2)), ⟨c, r + δ / 2, by linarith, hp⟩, ⟨hAB.1, ?_⟩, ?_, ?_⟩
  · rw [hcl, hp]; exact closedBall_subset_ball (by linarith)
  · rw [hcl2]; exact isCompact_closedBall _ _
  · rw [hcl2]; exact (closedBall_subset_closedBall (by linarith)).trans hsub

/-- A function which is continuous on a set of the plane is continuous at infinity extended on
its copy in the sphere. -/
theorem continuousOn_atInfinity {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (atInfinity f) (pt '' s) := by
  refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff.2 ?_
  refine (OnePoint.continuous_coe.comp_continuousOn hf).congr fun w _ => ?_
  rfl

theorem injOn_atInfinity {f : ℂ → ℂ} {s : Set ℂ} (hf : InjOn f s) :
    InjOn (atInfinity f) (pt '' s) := by
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ he
  have : (f w : Sph) = (f w' : Sph) := he
  rw [hf hw hw' (OnePoint.coe_injective this)]

/-- At a fixed seed, a curve recorded in the pulled field is recorded in the field itself, with
every subcurve, after mapping by the coordinate change. -/
theorem travel_fixed {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) {A E W B : Window}
    (hA : Disk A) (hE : Disk E) (hW : Disk W) (hEW' : insideCompactly E W)
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hAB : insideCompactly A B)
    (hf : DifferentiableOn ℂ f (points B)) (hfi : InjOn f (points B))
    (hfm : MapsTo f (points B) (points E)) (hl : Lift (points B) f α) {z : ℂ}
    (hz : z ∈ points A) :
    ∀ᵐ h ∂gffLaw W (fun _ => 0), ∀ J : Curve, J.Simple → J.Nontrivial → J.trace ⊆ onSphere A →
      R A (coordField A f α (chi k) (restrictField E h)) z J →
      ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        R E (restrictField E h) (f z) ((J.part u v).map (atInfinity f)) := by
  classical
  have hEW : E ≤ W := fun w hw => hEW'.2 (subset_closure hw)
  have hAsB : points A ⊆ points B := fun w hw => hAB.2 (subset_closure hw)
  obtain ⟨U, hU, hAU, hUB⟩ := buffer_disk hA hAB
  have hzB : z ∈ points B := hAsB hz
  have hzU : z ∈ points U := hAU.2 (subset_closure hz)
  have hAUs : points A ⊆ points U := fun w hw => hAU.2 (subset_closure hw)
  -- the source family
  obtain ⟨Bf, Of, hBO, hcov⟩ := exists_window_family
  have hp : (Seed.flow k 0 0).good := PlaneTurn.flow_good hk
  choose A0 hA0O hBA0 κ0 hκ0 hκc0 hgiv0 using fun n =>
    local_kernel hp (hBO n).1 (hBO n).2.1 (hBO n).2.2.1 (hBO n).2.2.2
  have hAO0 : ∀ n, A0 n ≤ Of n := fun n w hw => (hA0O n).2 (subset_closure hw)
  -- the chart at the seed
  obtain ⟨T, g, hgood, hTpts, hFd, hFi, ha, hTW, hTp⟩ :=
    seed_chart hU hUB hEW hf hfi hfm hl hzU
  let F : ℂ → ℂ := fun w => f (w + z) - f z
  let a : ℂ → ℝ := fun w => α (w + z)
  let c : InteriorChart := ⟨T, around U z, g, F, a⟩
  have hgood' : c.good := hgood
  have hinv : InvOn F g (points T) (points (around U z)) := hgood.2.2.2.2.2.1
  have hF0 : F 0 = 0 := by
    show f (0 + z) - f z = 0
    rw [zero_add, sub_self]
  have hFm : MapsTo F (points (around U z)) (points T) := by
    rw [hTpts]; exact mapsTo_image _ _
  have hVU : around A z ≤ around U z := fun w hw =>
    points_around_iff.2 (hAUs (points_around_iff.1 hw))
  have hcA : IsCompact (closure (points (around A z))) :=
    disk_compact_closure (disk_around hA z)
  have hcAU : closure (points (around A z)) ⊆ points (around U z) := by
    refine (closure_minimal (t := (fun w => w + z) ⁻¹' closure (points A)) ?_
      (isClosed_closure.preimage (continuous_id.add continuous_const))).trans ?_
    · exact fun w hw => subset_closure (points_around_iff.1 hw)
    · exact fun w hw => points_around_iff.2 (hAU.2 hw)
  -- the target family
  let good : ℕ → Prop := fun n => ∀ w ∈ closure (points (Of n)), w + z ∈ points A
  have hOfA : ∀ n, good n → closure (points (Of n)) ⊆ points (around A z) := fun n hn w hw =>
    points_around_iff.2 (hn w hw)
  have hOfc : ∀ n, IsCompact (closure (points (Of n))) := fun n =>
    (hBO n).2.2.2.isCompact_closure
  let Bi : ℕ → Window := fun n => if good n then win (F '' points (Bf n)) else Bf n
  let Oi : ℕ → Window := fun n => if good n then win (F '' points (Of n)) else Of n
  have hnest := fun n (hn : good n) => nest_image (U := around U z) hFd hFi hF0 (hBO n).1
    (hBO n).2.1 (hBO n).2.2.1 (hOfc n) ((hOfA n hn).trans (subset_closure.trans hcAU))
  have hBOi : ∀ n, 0 ∈ points (Bi n) ∧ IsConnected (points (Bi n)) ∧
      insideCompactly (Bi n) (Oi n) ∧ Bornology.IsBounded (points (Oi n)) := by
    intro n
    by_cases hn : good n
    · simp only [Bi, Oi, if_pos hn]; exact (hnest n hn).2.2
    · simp only [Bi, Oi, if_neg hn]; exact hBO n
  let enc := Equiv.natSumNatEquivNat
  let Bt : ℕ → Window := fun m => Sum.elim Bf Bi (enc.symm m)
  let Ot : ℕ → Window := fun m => Sum.elim Of Oi (enc.symm m)
  have hBOt : ∀ m, 0 ∈ points (Bt m) ∧ IsConnected (points (Bt m)) ∧
      insideCompactly (Bt m) (Ot m) ∧ Bornology.IsBounded (points (Ot m)) := by
    intro m
    simp only [Bt, Ot]
    rcases enc.symm m with n | n
    · exact hBO n
    · exact hBOi n
  have hcovt : ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
      ∃ m, K ⊆ points (Bt m) ∧ closure (points (Ot m)) ⊆ G := by
    intro K G hK hKc h0 hG hKG
    obtain ⟨n, h1, h2⟩ := hcov K G hK hKc h0 hG hKG
    refine ⟨enc (Sum.inl n), ?_⟩
    simp only [Bt, Ot, Equiv.symm_apply_apply, Sum.elim_inl]
    exact ⟨h1, h2⟩
  choose At hAtO hBAt κt hκt hκct hgivt using fun m =>
    local_kernel hp (hBOt m).1 (hBOt m).2.1 (hBOt m).2.2.1 (hBOt m).2.2.2
  have hAOt : ∀ m, At m ≤ Ot m := fun m w hw => (hAtO m).2 (subset_closure hw)
  -- the source reading
  let X : Fld W → Fld (around A z) := fun h =>
    moveField (around A z) z 0 (coordField A f α (chi k) (restrictField E h))
  have hmA : MapsTo (fun w => w + z) (points (around A z)) (points A) := fun w hw =>
    points_around_iff.1 hw
  have hXm : Measurable X :=
    (N25_1.measurable_moveField z 0 hmA).comp
      ((N27_1.CorridorPlace.measurable_coordField (chi k) (hf.mono hAsB) (hfi.mono hAsB)
        (hfm.mono_left hAsB) (hl.1.mono hAsB)).comp (measurable_restrict_window hEW))
  have hread := read_ac hk hr Bf Of A0 hBO hcov hAO0 κ0 hκ0 hκc0 hgiv0 (U := U) (D := A) hU hA
    hAU hz (P := gffLaw W fun _ => 0) (X := X) hXm.aemeasurable
    (source_ac hk hA hU hW hAU hUB hEW hf hfi hfm hl hz)
  -- the target reading
  have hfzE : f z ∈ points E := hfm hzB
  let Y : Fld W → Fld (around E (f z)) := fun h =>
    moveField (around E (f z)) (f z) 0 (restrictField E h)
  have hmE : MapsTo (fun w => w + f z) (points (around E (f z))) (points E) := fun w hw =>
    points_around_iff.1 hw
  have hYm : Measurable Y :=
    (N25_1.measurable_moveField (f z) 0 hmE).comp (measurable_restrict_window hEW)
  have hmW : MapsTo (fun w => w + f z) (points (around W (f z))) (points W) := fun w hw =>
    points_around_iff.1 hw
  have hrE : around E (f z) ≤ around W (f z) := fun w hw =>
    points_around_iff.2 (hEW (points_around_iff.1 hw))
  have hlaw : (gffLaw W fun _ => 0).map Y =
      (gffLaw (around W (f z)) fun _ => 0).map (restrictField (around E (f z))) := by
    rw [← gffLaw_moveField hW (f z), Measure.map_map (measurable_restrict_window hrE)
      (N25_1.measurable_moveField (f z) 0 hmW)]
    exact congrArg (fun φ => Measure.map φ (gffLaw W fun _ => 0))
      (funext fun h => (restrict_moveField hEW (f z) h).symm)
  have hread2 := read_ac hk hr Bt Ot At hBOt hcovt hAOt κt hκt hκct hgivt (U := W) (D := E)
    hW hE hEW' hfzE (P := gffLaw W fun _ => 0) (X := Y) hYm.aemeasurable
    (Measure.absolutelyContinuous_of_le hlaw.le)
  -- the comparison of the two charts
  let Vt : Window := win (F '' points (around A z))
  have hFdA : DifferentiableOn ℂ F (points (around A z)) := hFd.mono hVU
  have hFiA : InjOn F (points (around A z)) := hFi.mono hVU
  have hVtp : points Vt = F '' points (around A z) :=
    (QuantumZipper.CA.univalentOPH (around A z).isOpen hFdA hFiA).open_target.interior_eq
  have hVtT : Vt ≤ T := fun w hw => by
    have h1 : w ∈ F '' points (around A z) := hVtp ▸ hw
    show w ∈ points T
    rw [hTpts]
    exact image_mono hVU h1
  have hFAm : MapsTo F (points (around A z)) (points Vt) := by
    rw [hVtp]; exact mapsTo_image _ _
  have hVtc := closure_image_compact (F := F) hcA hcAU hFd.continuousOn
  have hVtc1 : IsCompact (closure (points Vt)) := by rw [hVtp]; exact hVtc.2
  have hVtT' : closure (points Vt) ⊆ points T := by
    rw [hVtp, hTpts]; exact hVtc.1.trans (image_mono hcAU)
  have hTne : (points T).Nonempty := ⟨0, hTp.2.2.1⟩
  have hEQ := N25_2.proper_equiv_ref (U := around W (f z)) (W := T) (V := Vt)
    (disk_facts (disk_around hW (f z))).2.1 (m := fun _ => 0)
    (fun x _ => InnerProductSpace.harmonicAt_const 0) hTW hVtc1 hVtT' hTne
  let FA : Fld Vt → Fld (around A z) := coordField (around A z) F a (chi k)
  have haA : ContinuousOn a (points (around A z)) := ha.mono hVU
  have hFAme : Measurable FA :=
    N27_1.CorridorPlace.measurable_coordField (chi k) hFdA hFiA hFAm haA
  let x : Fld W → Fld Vt := fun h =>
    restrictField Vt (moveField (around W (f z)) (f z) 0 h)
  have htrans : ∀ n, good n → ∃ M : Curve → Curve, Measurable M ∧
      (∀ y : Curve, y.trace ⊆ pt '' closure (points (Bi n)) → M y = y.map (atInfinity g)) ∧
      ∀ᵐ h ∂gffLaw W (fun _ => 0),
        (∀ᵐ e ∂κt (enc (Sum.inr n)) (restrictDist (At (enc (Sum.inr n))) (x h)),
          (pathAt (Bi n) e).trace ⊆ pt '' closure (points (Bi n))) ∧
        (κ0 n (restrictDist (A0 n) (FA (x h)))).map (pathAt (Bf n))
          = (κt (enc (Sum.inr n)) (restrictDist (At (enc (Sum.inr n))) (x h))).map
              (fun e => M (pathAt (Bi n) e)) := by
    intro n hn
    set idx := enc (Sum.inr n) with hidx
    have hBti : Bt idx = Bi n := by
      simp only [Bt, hidx, Equiv.symm_apply_apply, Sum.elim_inr]
    have hOti : Ot idx = Oi n := by
      simp only [Ot, hidx, Equiv.symm_apply_apply, Sum.elim_inr]
    have hp1 : points (Bi n) = F '' points (Bf n) := by
      simp only [Bi, if_pos hn]; exact (hnest n hn).1
    have hp2 : points (Oi n) = F '' points (Of n) := by
      simp only [Oi, if_pos hn]; exact (hnest n hn).2.1
    have hBfA : closure (points (Bf n)) ⊆ points (around A z) :=
      (hBO n).2.2.1.2.trans (subset_closure.trans (hOfA n hn))
    have hBiT : exitWindow (Bi n) T := by
      have hc1 := closure_image_compact (F := F) (hBO n).2.2.1.1
        (hBfA.trans (subset_closure.trans hcAU)) hFd.continuousOn
      refine ⟨(hBOi n).1, (hBOi n).2.1, ?_, ?_⟩
      · rw [hp1]; exact hc1.2
      · rw [hp1, hTpts]
        exact hc1.1.trans (image_mono (hBfA.trans (subset_closure.trans hcAU)))
    have hOiT : Ot idx ≤ Vt := by
      intro w hw
      rw [hOti] at hw
      have h1 : w ∈ F '' points (Of n) := hp2 ▸ hw
      show w ∈ points Vt
      rw [hVtp]
      exact image_mono (subset_closure.trans (hOfA n hn)) h1
    have hs := hgivt idx T (fun _ => 0) hTp (hOiT.trans hVtT)
    rw [hBti] at hs
    have hOfU : Of n ≤ around U z := fun w hw =>
      hcAU (subset_closure (hOfA n hn (subset_closure hw)))
    have ht := hgiv0 n (around U z) (c.imageMean k (fun _ => 0))
      (N24_3.image_properData hgood' hTp k) hOfU
    have hcim : c.image (Bi n) = Bf n := by
      show win (g '' points (Bi n)) = Bf n
      have h1 : g '' points (Bi n) = points (Bf n) := by
        rw [hp1, image_image]
        refine (image_congr fun w hw => ?_).trans (image_id' _)
        exact hinv.2 (hBfA.trans (subset_closure.trans hcAU) (subset_closure hw))
      rw [h1, win_points]
    have ht' : Given (exitJoint (Seed.flow k 0 0) (c.imageMean k fun _ => 0) (c.image (Bi n)) c.V)
        Prod.snd Prod.fst (fun h => κ0 n (restrictDist (A0 n) h)) := by
      rw [hcim]; exact ht
    haveI := hκt idx
    haveI := hκ0 n
    obtain ⟨M, hM, hMy, hae⟩ := chart_exit_kernel (c := c) hgood' hk (m := fun _ => 0) hTp hBiT
      (κt idx) (κ0 n) hs ht'
    simp only [hcim] at hae
    refine ⟨M, hM, hMy, ?_⟩
    have hAtV : At idx ≤ Vt := fun w hw => hOiT ((hAtO idx).2 (subset_closure hw))
    have hA0A : A0 n ≤ around A z := fun w hw => hOfA n hn (subset_closure (hAO0 n hw))
    let Q : Fld Vt → Prop := fun y =>
      (∀ᵐ e ∂κt idx (restrictDist (At idx) y),
        (pathAt (Bi n) e).trace ⊆ pt '' closure (points (Bi n))) ∧
      (κ0 n (restrictDist (A0 n) (FA y))).map (pathAt (Bf n))
        = (κt idx (restrictDist (At idx) y)).map (fun e => M (pathAt (Bi n) e))
    have hQT : ∀ᵐ h ∂gffLaw T (fun _ => 0), Q (restrictField Vt h) := by
      refine hae.mono fun h' hh => ?_
      have e1 : restrictDist (At idx) (restrictField Vt h') = restrictDist (At idx) h' :=
        restrictDist_of_restrict hAtV hVtT h'
      have e2 : restrictDist (A0 n) (FA (restrictField Vt h'))
          = restrictDist (A0 n) (c.write k h') := by
        have e3 : FA (restrictField Vt h') = restrictField (around A z) (c.write k h') :=
          seed_write_restrict hVU hFd hFi hFm ha hFAm hVtT (chi k) h'
        rw [e3]
        exact restrictDist_of_restrict hA0A hVU _
      refine ⟨?_, ?_⟩
      · rw [e1]; exact hh.1
      · rw [e1, e2]; exact hh.2
    have hQm : MeasurableSet {y | Q y} := by
      have hr1 : Measurable fun y : Fld Vt => restrictDist (At idx) y :=
        measurable_restrictDist _
      have hr0 : Measurable fun y : Fld Vt => restrictDist (A0 n) (FA y) :=
        (measurable_restrictDist _).comp hFAme
      have hm1 : Measurable fun e => M (pathAt (Bi n) e) := hM.comp (measurable_pathAt _)
      let K0 : Kernel (Fld Vt) Curve := ((κ0 n).comap _ hr0).map (pathAt (Bf n))
      let K1 : Kernel (Fld Vt) Curve :=
        ((κt idx).comap _ hr1).map (fun e => M (pathAt (Bi n) e))
      haveI : IsMarkovKernel K0 :=
        Kernel.IsMarkovKernel.map _ (measurable_pathAt (Bf n))
      haveI : IsMarkovKernel K1 := Kernel.IsMarkovKernel.map _ hm1
      have hZ : MeasurableSet {e : PlaneRay |
          ¬ (pathAt (Bi n) e).trace ⊆ pt '' closure (points (Bi n))} :=
        ((N17_2Chart.isClosed_traceIn (hBiT.2.2.1.image OnePoint.continuous_coe).isClosed
          ).measurableSet.preimage (measurable_pathAt _)).compl
      have e : {y | Q y} = {y | κt idx (restrictDist (At idx) y)
            {e | ¬ (pathAt (Bi n) e).trace ⊆ pt '' closure (points (Bi n))} = 0}
          ∩ {y | K0 y = K1 y} := by
        ext y
        refine and_congr ae_iff ?_
        show _ ↔ K0 y = K1 y
        rw [show K0 y = (κ0 n (restrictDist (A0 n) (FA y))).map (pathAt (Bf n)) by
            rw [Kernel.map_apply _ (measurable_pathAt _), Kernel.comap_apply],
          show K1 y = (κt idx (restrictDist (At idx) y)).map (fun e => M (pathAt (Bi n) e)) by
            rw [Kernel.map_apply _ hm1, Kernel.comap_apply]]
      rw [e]
      exact ((measurableSet_singleton 0).preimage ((Kernel.measurable_coe (κt idx) hZ).comp
        hr1)).inter (measurableSet_kernel_eq K0 K1)
    have hR : Measurable (restrictField (U := T) Vt) := measurable_restrict_window hVtT
    have hR2 : Measurable (restrictField (U := around W (f z)) Vt) :=
      measurable_restrict_window (hVtT.trans hTW)
    have hQ1 : ∀ᵐ y ∂(gffLaw T fun _ => 0).map (restrictField Vt), Q y :=
      (ae_map_iff hR.aemeasurable hQm).2 hQT
    have hQ2 : ∀ᵐ y ∂(gffLaw (around W (f z)) fun _ => 0).map (restrictField Vt), Q y :=
      hEQ.1.ae_le hQ1
    have hQ3 := ae_of_ae_map hR2.aemeasurable hQ2
    rw [← gffLaw_moveField hW (f z)] at hQ3
    exact ae_of_ae_map (N25_1.measurable_moveField (f z) 0 hmW).aemeasurable hQ3
  choose M hMm hMy hMae using htrans
  have hae' : ∀ᵐ h ∂gffLaw W (fun _ => 0), ∀ n (hn : good n),
      (∀ᵐ e ∂κt (enc (Sum.inr n)) (restrictDist (At (enc (Sum.inr n))) (x h)),
          (pathAt (Bi n) e).trace ⊆ pt '' closure (points (Bi n))) ∧
        (κ0 n (restrictDist (A0 n) (FA (x h)))).map (pathAt (Bf n))
          = (κt (enc (Sum.inr n)) (restrictDist (At (enc (Sum.inr n))) (x h))).map
              (fun e => M n hn (pathAt (Bi n) e)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : good n
    · exact (hMae n hn).mono fun h hh _ => hh
    · exact ae_of_all _ fun h hn' => absurd hn' hn
  filter_upwards [hread, hread2, hae'] with h h1 h2 h3
  intro J hJs hJn hJA hRA u v hu huv hv
  have e1 : moveField A (-z) 0 (X h) = coordField A f α (chi k) (restrictField E h) := by
    show moveField A (-z) 0 (moveField (around A z) z 0 _) = _
    rw [moveField_restrict le_rfl, restrictField_self]
  rw [← e1] at hRA
  obtain ⟨n, hn0, hpos⟩ := (h1 J hJs hJn).1 hRA
  have hn : good n := hn0
  obtain ⟨hsup, heq⟩ := h3 n hn
  have hXx : X h = FA (x h) :=
    seed_comp hEW hf hfi hfm hl hAsB Vt hFAm (hVtT.trans hTW) (chi k) h
  rw [hXx] at hpos
  set S : Set Curve := {y | Runs A (y.map (translate z)) J} with hSdef
  have hSm : MeasurableSet S := by
    have hm : Measurable fun y : Curve => (y, z, J) := measurable_id.prodMk measurable_const
    have hSe : S = (fun y : Curve => (y, z, J)) ⁻¹' {p : Curve × ℂ × Curve |
        p.2.2.Simple ∧ Runs A (p.1.map (translate p.2.1)) p.2.2} := by
      ext y
      exact ⟨fun hy => ⟨hJs, hy⟩, fun hy => hy.2⟩
    rw [hSe]
    exact (measurableSet_runs A).preimage hm
  rw [show {e : PlaneRay | Runs A ((pathAt (Bf n) e).map (translate z)) J}
      = pathAt (Bf n) ⁻¹' S from rfl, ← Measure.map_apply (measurable_pathAt _) hSm, heq,
    Measure.map_apply (f := fun e => M n hn (pathAt (Bi n) e))
      ((hMm n hn).comp (measurable_pathAt _)) hSm] at hpos
  -- the subcurve
  have hKA : (fun w => w + z) '' closure (points (Bf n)) ⊆ points A := by
    rintro _ ⟨w, hw, rfl⟩
    exact hn w (subset_closure ((hBO n).2.2.1.2 hw))
  have hfA : ContinuousOn (atInfinity f) (onSphere A) :=
    continuousOn_atInfinity (hf.continuousOn.mono hAsB)
  have hfiA : InjOn (atInfinity f) (onSphere A) := injOn_atInfinity (hfi.mono hAsB)
  set J' : Curve := (J.part u v).map (atInfinity f) with hJ'
  have hpart : (J.part u v).trace ⊆ onSphere A :=
    (N30_1Subparts.trace_part_subset hu huv.le hv).trans hJA
  have hJ's : J'.Simple :=
    (N27_4.map_simple_trace (N19_2.isCompact_trace (J.part u v)) (subset_refl _)
      (hfA.mono hpart) (hfiA.mono hpart) (N4_5B.simple_part hJs hu huv hv)).1
  have hposE : 0 < κt (enc (Sum.inr n)) (restrictDist (At (enc (Sum.inr n))) (x h))
      {e | Runs E ((pathAt (Bi n) e).map (translate (f z))) J'} := by
    refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
    filter_upwards [hsup] with e he
    intro hS
    have hS' : Runs A ((M n hn (pathAt (Bi n) e)).map (translate z)) J := hS
    rw [hMy n hn _ he] at hS'
    show Runs E ((pathAt (Bi n) e).map (translate (f z))) J'
    set y := pathAt (Bi n) e with hy
    have hp1 : points (Bi n) = F '' points (Bf n) := by
      simp only [Bi, if_pos hn]; exact (hnest n hn).1
    have hBfA : closure (points (Bf n)) ⊆ points (around A z) :=
      (hBO n).2.2.1.2.trans (subset_closure.trans (hOfA n hn))
    have hBfU : closure (points (Bf n)) ⊆ points (around U z) :=
      hBfA.trans (subset_closure.trans hcAU)
    have hc1 := closure_image_compact (F := F) (hBO n).2.2.1.1 hBfU hFd.continuousOn
    have hclBi : closure (points (Bi n)) ⊆ F '' closure (points (Bf n)) := by
      rw [hp1]; exact hc1.1
    set K1 : Set Sph := pt '' closure (points (Bi n)) with hK1def
    set K2 : Set Sph := pt '' closure (points (Bf n)) with hK2def
    set K3 : Set Sph := pt '' ((fun w => w + z) '' closure (points (Bf n))) with hK3def
    have hK1 : IsCompact K1 := by
      refine IsCompact.image ?_ OnePoint.continuous_coe
      rw [hp1]; exact hc1.2
    have hK2 : IsCompact K2 := (hBO n).2.2.1.1.image OnePoint.continuous_coe
    have hK3 : IsCompact K3 :=
      ((hBO n).2.2.1.1.image (continuous_id.add continuous_const)).image OnePoint.continuous_coe
    have hclT : closure (points (Bi n)) ⊆ points T := by
      refine hclBi.trans ?_
      rw [hTpts]; exact image_mono hBfU
    have hgc : ContinuousOn (atInfinity g) K1 :=
      continuousOn_atInfinity ((hgood.2.2.2.1).continuousOn.mono hclT)
    have hgK : MapsTo (atInfinity g) K1 K2 := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hclBi hw
      refine ⟨t, ht, ?_⟩
      show (t : Sph) = (g (F t) : Sph)
      rw [hinv.2 (hBfU ht)]
    have htz : ContinuousOn (translate z) K2 :=
      continuousOn_atInfinity (continuous_id.add continuous_const).continuousOn
    have htzK : MapsTo (translate z) K2 K3 := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w + z, ⟨w, hw, rfl⟩, rfl⟩
    have hK3A : K3 ⊆ onSphere A := image_mono hKA
    set cur : Curve := (y.map (atInfinity g)).map (translate z) with hcur
    have m1 : cur = y.map (translate z ∘ atInfinity g) :=
      N17_2Chart.map_map hK1 hK2 he hgc hgK htz
    have htg : ContinuousOn (translate z ∘ atInfinity g) K1 := htz.comp hgc hgK
    have htgK : MapsTo (translate z ∘ atInfinity g) K1 K3 := htzK.comp hgK
    have hcurK : cur.trace ⊆ K3 := by
      rw [m1, N4_1.trace_map_compact hK1 he htg]
      exact (image_mono he).trans htgK.image_subset
    have hfK3 : ContinuousOn (atInfinity f) K3 := hfA.mono hK3A
    have m2 : cur.map (atInfinity f) = y.map (atInfinity f ∘ (translate z ∘ atInfinity g)) := by
      rw [m1]
      exact N17_2Chart.map_map hK1 hK3 he htg htgK hfK3
    have m3 : y.map (atInfinity f ∘ (translate z ∘ atInfinity g)) = y.map (translate (f z)) := by
      refine N17_2Chart.ofFun_congr fun s => ?_
      have hs : y.run s ∈ K1 := by
        refine he ?_
        exact ⟨s, s.2, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hs
      obtain ⟨t, ht, rfl⟩ := hclBi hw
      show atInfinity f (translate z (atInfinity g (y.run s))) = translate (f z) (y.run s)
      rw [← hwe]
      show (f (g (F t) + z) : Sph) = ((F t + f z : ℂ) : Sph)
      rw [hinv.2 (hBfU ht)]
      show (f (t + z) : Sph) = ((f (t + z) - f z + f z : ℂ) : Sph)
      rw [sub_add_cancel]
    have hmap : MapsTo (atInfinity f) (K3 ∩ onSphere A) (onSphere E) := by
      rintro _ ⟨⟨w, hw, rfl⟩, -⟩
      exact ⟨f w, hfm (hAsB (hKA hw)), rfl⟩
    have hrun := runs_map (D := A) (E := E) (c := cur) (J := J) hJn (g := atInfinity f) hK3 hfK3
      (hfiA.mono hK3A) hcurK hmap hS' hu huv hv
    rwa [m2, m3] at hrun
  have htar := (h2 J' hJ's (simple_nontrivial hJ's)).2
  have hBti : Bt (enc (Sum.inr n)) = Bi n := by
    simp only [Bt, Equiv.symm_apply_apply, Sum.elim_inr]
  have hOti : Ot (enc (Sum.inr n)) = Oi n := by
    simp only [Ot, Equiv.symm_apply_apply, Sum.elim_inr]
  have hp2 : points (Oi n) = F '' points (Of n) := by
    simp only [Oi, if_pos hn]; exact (hnest n hn).2.1
  have hres : moveField E (-f z) 0 (Y h) = restrictField E h := by
    show moveField E (-f z) 0 (moveField (around E (f z)) (f z) 0 _) = _
    rw [moveField_restrict le_rfl, restrictField_self]
  rw [hres] at htar
  refine htar ⟨enc (Sum.inr n), ?_, ?_⟩
  · intro w hw
    rw [hOti, hp2] at hw
    have hOfU : closure (points (Of n)) ⊆ points (around U z) :=
      (hOfA n hn).trans (subset_closure.trans hcAU)
    obtain ⟨t, ht, rfl⟩ := (closure_image_compact (F := F) (hOfc n) hOfU hFd.continuousOn).1 hw
    show f (t + z) - f z + f z ∈ points E
    rw [sub_add_cancel]
    exact hfm (hAsB (hn t ht))
  · have hOiV : Ot (enc (Sum.inr n)) ≤ Vt := by
      intro w hw
      rw [hOti] at hw
      have h4 : w ∈ F '' points (Of n) := hp2 ▸ hw
      show w ∈ points Vt
      rw [hVtp]
      exact image_mono (subset_closure.trans (hOfA n hn)) h4
    have hAtV : At (enc (Sum.inr n)) ≤ Vt := fun w hw =>
      hOiV ((hAtO _).2 (subset_closure hw))
    have hVtE : Vt ≤ around E (f z) := fun w hw => by
      have h4 : w ∈ F '' points (around A z) := hVtp ▸ hw
      obtain ⟨t, ht, rfl⟩ := h4
      refine points_around_iff.2 ?_
      show f (t + z) - f z + f z ∈ points E
      rw [sub_add_cancel]
      exact hfm (hAsB (points_around_iff.1 ht))
    have hr2 : restrictDist (At (enc (Sum.inr n))) (Y h)
        = restrictDist (At (enc (Sum.inr n))) (x h) := by
      have h4 : Y h = restrictField (around E (f z))
          (moveField (around W (f z)) (f z) 0 h) := (restrict_moveField hEW (f z) h).symm
      rw [h4, restrictDist_of_restrict (hAtV.trans hVtE) hrE]
      exact (restrictDist_of_restrict hAtV (hVtT.trans hTW) _).symm
    rw [hr2, hBti]
    exact hposE

end IGBlueprint.Lib.N27_5
