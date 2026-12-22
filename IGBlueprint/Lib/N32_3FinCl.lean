import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 32.3: the statement for the canonical sample

The sample space is the space of fields with the law of the whole-plane field and `L`, `R` are the two rays from `z`. `Good`: the
properties which hold almost surely. `bdry`, `past`, `field_read`, `sides_known`, `sides_law`: the clauses of the frozen statement
from the steps of `N32_3FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full Thru zero_mem_dy rays_rep orderStep)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

theorem std_plaw (k : ℝ) : StdAe (plaw (sd k)) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact N26_1Fin.stdAe_std _

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ} {L R : PlaneField → Ray}

/-- **What holds almost surely.** -/
structure Good (k : ℝ) (F : WPField (sd k).r → PlaneRay) (z : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : Prop where
  world : World k (rays F (π / 2) h) (rays F (-π / 2) h) (seeds z)
  full : Full (rays F (π / 2) h) (rays F (-π / 2) h) (seeds z) (ctr k h) (ctr k h).through
  left : ∃ j : ℤ, L h = ((rays F (π / 2) h z).addIndex j).sequence
  right : ∃ j : ℤ, R h = ((rays F (-π / 2) h z).addIndex j).sequence

abbrev Smp (k : ℝ) (z : ℂ) (θ : ℝ) (L : PlaneField → Ray) : Prop :=
  ordinarySample (plaw (sd k)) (.plane (period k)) k z θ id L

theorem Smp.ray {θ : ℝ} (hk : flowing k) (h : Smp k z θ L) : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id L := by
  rw [sd_r hk]; exact h.2.2

theorem id_law (k : ℝ) : HasLawOn (plaw (sd k)) id (plaw (sd k)) := ⟨aemeasurable_id, Measure.map_id⟩

theorem good_ae (hk : flowing k) (hF : PlaneVersion (sd k) F) (hl : Smp k z (π / 2) L) (hr : Smp k z (-π / 2) R) :
    ∀ᵐ h ∂plaw (sd k), Good k F z L R h := by
  filter_upwards [good_ctr hk hF z, sample_ray hk hF (id_law k) (hl.ray hk), sample_ray hk hF (id_law k) (hr.ray hk)]
    with h h1 h2 h3 using ⟨h1.1, h1.2, h2, h3⟩

namespace Good

variable {h h' : PlaneField}

theorem mem_z : z ∈ seeds z := mem_insert _ _

theorem branchL (g : Good k F z L R h) : planeBranch z (L h) = cv (rays F (π / 2) h) z := by
  obtain ⟨j, hj⟩ := g.left
  unfold planeBranch
  rw [hj]; exact (g.world.nL z mem_z).limitPath j z

theorem branchR (g : Good k F z L R h) : planeBranch z (R h) = cv (rays F (-π / 2) h) z := by
  obtain ⟨j, hj⟩ := g.right
  unfold planeBranch
  rw [hj]; exact (g.world.nR z mem_z).limitPath j z

theorem mark (g : Good k F z L R h) : (ctr k h).atMark z := by
  show (ctr k h).η ⁻¹' {z} = _
  ext t
  exact ⟨fun ht => g.full.once z mem_z t ht, fun ht => by rw [mem_singleton_iff.1 ht]; exact g.full.thru.val z mem_z⟩

/-- The two sides, for any numbering of the walls. -/
theorem sides (s1 : SideStep) (g : Good k F z L R h) {d : ℤ} (hd : Alt (rays F (π / 2) h z) (rays F (-π / 2) h z) d) :
    type_of% (s1 k _ _ _ g.world (dy_sub z) _ _ g.full z mem_z d hd) :=
  s1 k _ _ _ g.world (dy_sub z) _ _ g.full z mem_z d hd

/-- The order on one side, from the side. -/
theorem on_iff (s1 : SideStep) (g : Good k F z L R h) (s : Side) {u w : ℂ} (hu : u ∈ dyadicSeeds ⊤) (hw : w ∈ dyadicSeeds ⊤) :
    On (rays F (π / 2) h) z s u w ↔ Lt (rays F (π / 2) h) u w ∧ u ∈ points ((ctr k h).openSide z s) ∧
      w ∈ points ((ctr k h).openSide z s) := by
  obtain ⟨d, hd⟩ := g.world.alt z mem_z
  obtain ⟨a1, a2, -⟩ := g.sides s1 hd
  have hu' := dy_sub z hu
  have hw' := dy_sub z hw
  have W := g.world
  cases s with
  | left =>
    rw [a1]
    show Lt _ u w ∧ Lt _ w z ↔ _
    exact ⟨fun ⟨b1, b2⟩ => ⟨b1, lf_of_lt W hu' mem_z hd (transStep k _ _ _ W u hu' w hw' z mem_z b1 b2),
      lf_of_lt W hw' mem_z hd b2⟩, fun ⟨b1, _, b2⟩ => ⟨b1, lt_of_lf W hw' mem_z hd b2⟩⟩
  | right =>
    rw [a2]
    show Lt _ z u ∧ Lt _ u w ↔ _
    exact ⟨fun ⟨b1, b2⟩ => ⟨b2, rt_of_lt W hu' mem_z hd b1,
      rt_of_lt W hw' mem_z hd (transStep k _ _ _ W z mem_z u hu' w hw' b1 b2)⟩,
      fun ⟨b1, b2, _⟩ => ⟨lt_of_rt W hu' mem_z hd b2, b1⟩⟩

/-- The sides depend on the two rays from `z` only. -/
theorem side_congr (s1 : SideStep) (g : Good k F z L R h) (g' : Good k F z L R h')
    (h1 : (rays F (π / 2) h z, rays F (-π / 2) h z) = (rays F (π / 2) h' z, rays F (-π / 2) h' z)) (s : Side) :
    (ctr k h).openSide z s = (ctr k h').openSide z s := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h1
  obtain ⟨d, hd⟩ := g.world.alt z mem_z
  obtain ⟨a1, a2, -⟩ := g.sides s1 hd
  rw [e1, e2] at hd
  obtain ⟨b1, b2, -⟩ := g'.sides s1 hd
  refine TopologicalSpace.Opens.ext ?_
  cases s with
  | left =>
    show points _ = points _
    rw [a1, b1]; unfold Lf; rw [e1, e2]
  | right =>
    show points _ = points _
    rw [a2, b2]; unfold Rt; rw [e1, e2]

end Good

/-! ### The first four clauses -/

section Clauses

variable (hk : flowing k) (hF : PlaneVersion (sd k) F) (hl : Smp k z (π / 2) L) (hr : Smp k z (-π / 2) R)
include hk hF hl hr

theorem bdry (s1 : SideStep) : ∀ᵐ h ∂plaw (sd k), (ctr k h).commonBoundary z (planeBranch z (L h)) (planeBranch z (R h)) := by
  filter_upwards [good_ae hk hF hl hr] with h g
  obtain ⟨d, hd⟩ := g.world.alt z Good.mem_z
  rw [g.branchL, g.branchR]
  exact (g.sides s1 hd).2.2.1

theorem side_meas (s3 : MeasStep) (s : Side) : AEMeasurable (fun h => (ctr k h).side z s) (plaw (sd k)) ∧
    AEMeasurable (fun h => (ctr k h).openSide z s) (plaw (sd k)) :=
  s3 _ (ctr k) z (measurable_ctr hk).aemeasurable ((good_ae hk hF hl hr).mono fun _ g => ⟨g.full.area, g.mark⟩) s

omit hF hl hr in
theorem branch_meas {θ : ℝ} (hl : Smp k z θ L) : AEMeasurable (fun h => planeBranch z (L h)) (plaw (sd k)) := by
  have h1 := aem_geometry (b := .plane (sd k).r) hk (fits_plane hk) (isProb_plaw (good hk)) (id_law k) (hl.ray hk)
  exact CurveMeas.measurable_limitCurve.comp_aemeasurable h1

/-- **The past curve gives both rays.** -/
theorem past (s2 : PastStep) (s3 : MeasStep) : Recovers (plaw (sd k)) (fun h => (ctr k h).side z .left)
    (fun h => (planeBranch z (L h), planeBranch z (R h))) := by
  have hP := isProb_plaw (good hk)
  refine recovers_std (std_plaw k) (side_meas hk hF hl hr s3 .left).1
    ((branch_meas hk hl).prodMk (branch_meas hk hr)) (good_ae hk hF hl hr) fun h g h' g' e => ?_
  obtain ⟨e1, e2⟩ := s2 k _ _ _ _ _ g.world g'.world (dy_sub z) _ _ _ _ g.full g'.full z Good.mem_z e
  show (planeBranch z (L h), planeBranch z (R h)) = (planeBranch z (L h'), planeBranch z (R h'))
  rw [g.branchL, g.branchR, g'.branchL, g'.branchR]
  show (crv (pos _ _) _, crv (pos _ _) _) = (crv (pos _ _) _, crv (pos _ _) _)
  rw [e1, e2]

/-- **The contour gives the field.** -/
theorem field_read (s2 : PastStep) : Recovers (plaw (sd k)) (ctr k) (reduceField (period k)) := by
  have hP := isProb_plaw (good hk)
  obtain ⟨q, -, hq⟩ := N31_7Fin.exists_enum_inj
  have hqm : ∀ i, q i ∈ dyadicSeeds ⊤ := fun i => by
    have : q i ∈ N31_2Fin.dy := hq ▸ mem_range_self i
    exact this
  choose A _ hA hA' using fun i => exists_ray_sample hk hF (π / 2) (q i)
  let G : PlaneField → ℕ → OpenPath := fun h => geometries ⊤ q fun i => A i h
  have hGm : AEMeasurable G (plaw (sd k)) := aemeasurable_pi_iff.2 fun i =>
    aem_geometry (b := .plane (sd k).r) hk (fits_plane hk) hP (id_law k) (hA i)
  let ev : Contour → ℚ → ℂ := fun c t => c.η t
  have hev : Measurable ev := measurable_pi_iff.2 fun t =>
    (measurable_pi_apply (t : ℝ)).comp (measurable_fst.comp (comap_measurable fun c : Contour => (c.η, _)))
  have hc := measurable_ctr hk
  have h1 : Recovers (plaw (sd k)) (ctr k) (fun h => ev (ctr k h)) :=
    ⟨hc.aemeasurable, ev, hev, ae_of_all _ fun _ => rfl⟩
  have h2 : Recovers (plaw (sd k)) (fun h => ev (ctr k h)) G := by
    refine recovers_std (std_plaw k) (hev.comp hc).aemeasurable hGm ((good_ae hk hF hl hr).and (ae_all_iff.2 hA'))
      fun h ⟨g, hj⟩ h' ⟨g', hj'⟩ e => ?_
    have e1 : ctr k h = ctr k h' := by
      have : (ctr k h).η = (ctr k h').η :=
        Continuous.ext_on Rat.denseRange_cast g.full.thru.cont g'.full.thru.cont (by
          rintro _ ⟨t, rfl⟩
          exact congrFun e t)
      calc ctr k h = ⟨(ctr k h).η⟩ := rfl
        _ = ⟨(ctr k h').η⟩ := by rw [this]
        _ = _ := rfl
    funext i
    obtain ⟨j, hj⟩ := hj i
    obtain ⟨j', hj'⟩ := hj' i
    have hm := dy_sub z (hqm i)
    have e2 := (s2 k _ _ _ _ _ g.world g'.world (dy_sub z) _ _ _ _ g.full g'.full (q i) hm (by rw [e1])).1
    have e3 : ray F (π / 2) (q i) h = ray F (π / 2) (q i) h' := e2
    show Ray.geometry ⊤ (q i) (A i h) = Ray.geometry ⊤ (q i) (A i h')
    rw [hj, hj', e3]
    funext n
    have hN : Nice (ray F (π / 2) (q i) h') := g'.world.nL _ hm
    rw [hN.geometry, hN.geometry]
  have h3 : Recovers (plaw (sd k)) G id := by
    refine clause_three (b := .plane (sd k).r) (h := id) (γ := fun h i => A i h) (θ := π / 2)
      ⟨hk, fits_plane hk, hP, id_law k, hA⟩ rfl ⟨fun _ _ => trivial, ?_⟩
    rw [hq]; exact fun x _ => dense_dy x
  exact Recovers.trans (Recovers.trans (Recovers.trans h1 h2) h3) ⟨aemeasurable_id, _, N21_2.measurable_reduce _,
    ae_of_all _ fun _ => rfl⟩

end Clauses

end IGBlueprint.Lib.N32_3Fin
