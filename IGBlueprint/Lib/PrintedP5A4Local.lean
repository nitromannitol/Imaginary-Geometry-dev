import IGBlueprint.Lib.PrintedP5A4Def
import IGBlueprint.Lib.PrintedP5Record
import IGBlueprint.Lib.N27_1FieldRead
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N35_1Reverse
import IGBlueprint.Lib.N21_3FinMean
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N21_2FinModA

/-!
# IG IV, Theorem 1.7: statement S1 of piece A4

The stopped ray from a seed is a local set with a mean (`seed_ray_local`).

Two good plane fields which agree up to the period on a window have the same ray from a seed up to any time before
which the ray of the first one stays in the window (`ray_agree`): the start of the ray is read from the field near its
past, and the capacity clock is read from the past. Hence the stopped curve is a function of the field on the disk
with the double radius, and it is determined by the field on any window which contains it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N22_1Fin (Leaves leaves_of exitTime_le)

/-! ### Two fields which agree near the past of the ray -/

section Agree

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ} {hk : flowing k} {hG : PlaneGraph (sd k)}
  {g g' : PlaneField}

theorem ray_agree (h : Rd hk hG F θ z g) (h' : Rd hk hG F θ z g') {N : Window}
    (hN : fieldCongr (sd k).r (restrictField N g) (restrictField N g')) (hz : z ∈ points N) {t : ℝ}
    (ht : ∀ s ≤ t, (ray F θ z g).η s + z ∈ points N) :
    ∀ s ≤ t, (ray F θ z g').η s = (ray F θ z g).η s := by
  obtain ⟨T, T', hT, e, he⟩ := start_same h h' hN hz (t := t) ht
  have he' : ∀ r : Iic T, (ray F θ z g').η (e r) = (ray F θ z g).η r := fun r => add_right_cancel (he r)
  have hx : ∀ s, (ray F θ z g).geometricTo s := fun s => (h.nice.full.can.2 s).1
  have hy : ∀ s, (ray F θ z g').geometricTo s := fun s => (h'.nice.full.can.2 s).1
  have hclock : ∀ r : Iic T, (e r : ℝ) = r := by
    intro r
    have htr : (ray F θ z g').trace (e r : ℝ) = (ray F θ z g).trace (r : ℝ) := by
      unfold PlaneRay.trace
      congr 1
      ext v
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hs' : s ∈ Iic T' := mem_Iic.2 (le_trans hs (e r).2)
        obtain ⟨a, ha⟩ := e.surjective ⟨s, hs'⟩
        have har : a ≤ r := e.le_iff_le.1 (by rw [ha]; exact hs)
        refine ⟨a, har, ?_⟩
        rw [← he' a, ha]
      · rintro ⟨s, hs, rfl⟩
        have hsT : s ∈ Iic T := mem_Iic.2 (le_trans hs r.2)
        refine ⟨e ⟨s, hsT⟩, ?_, he' ⟨s, hsT⟩⟩
        exact e.monotone (show (⟨s, hsT⟩ : Iic T) ≤ r from hs)
    have h1 := ((hx r).2.2.2 r le_rfl).2.1.1
    have h2 := ((hy (e r)).2.2.2 (e r) le_rfl).2.1.1
    rw [htr] at h2
    exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert _ _) h2 h1
  intro s hs
  have := he' ⟨s, hs.trans hT.le⟩
  rwa [hclock] at this

end Agree

/-! ### The stopped curve of a plane ray -/

/-- The plane ray from `z`, run to the clock `o` or to its exit from the disk with radius `ρ`, moved to `z`. -/
def seedCut (q : ℚ × ℚ) (ρ : ℚ) (z : ℂ) (o : Option ℝ) (e : PlaneRay) : Curve :=
  (e.prefixTo (seedStop q ρ z o e)).map (translate z)

section Cut

variable {q : ℚ × ℚ} {ρ : ℚ} {z : ℂ} {o : Option ℝ} {e e' : PlaneRay}

theorem mem_seedWin {w : ℂ} :
    w ∈ points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) ↔ w + z ∈ Metric.ball (ratC q) (ρ : ℝ) := by
  rw [N25_1Fin.mem_around]
  show w + z ∈ points (ballWin (ratC q) (ρ : ℝ)) ↔ _
  rw [N28_2Fin.points_ball]

theorem seedStop_le : seedStop q ρ z o e ≤ e.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := by
  unfold seedStop
  cases o with
  | none => exact le_rfl
  | some r => exact min_le_right _ _

theorem leaves_seed (h : N28_4Fin.Nice e) (hz : z ∈ Metric.ball (ratC q) (ρ : ℝ)) :
    Leaves (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) e := by
  refine leaves_of (mem_seedWin.2 (by rwa [zero_add])) (N22_1Fin.Starts.tendsto h.full.st) h.cont ?_
  have hb : Bornology.IsBounded (points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z)) := by
    refine (Metric.isBounded_ball (x := ratC q - z) (r := (ρ : ℝ))).subset fun w hw => ?_
    have h1 := mem_seedWin.1 hw
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    rwa [sub_sub_eq_add_sub]
  exact (h.top.eventually (Bornology.isBounded_def.1 hb)).exists

theorem seed_closed (h : N28_4Fin.Nice e) (hz : z ∈ Metric.ball (ratC q) (ρ : ℝ)) :
    ∀ s ≤ seedStop q ρ z o e, e.η s + z ∈ Metric.closedBall (ratC q) (ρ : ℝ) := by
  have h1 : Iio (seedStop q ρ z o e) ⊆ (fun s => e.η s + z) ⁻¹' Metric.closedBall (ratC q) (ρ : ℝ) :=
    fun s hs => Metric.ball_subset_closedBall
      (mem_seedWin.1 ((leaves_seed h hz).2 s (lt_of_lt_of_le hs seedStop_le)))
  have h2 := closure_minimal h1 (Metric.isClosed_closedBall.preimage (h.cont.add continuous_const))
  rw [closure_Iio] at h2
  exact fun s hs => h2 hs

theorem seedCut_trace (h : N28_4Fin.Nice e) :
    (seedCut q ρ z o e).finiteTrace = (fun w => w + z) '' e.trace (seedStop q ρ z o e) := by
  unfold seedCut
  rw [N30_1RayPrefix.finiteTrace_prefixTo_map ((h.full.can.2 _).1)]
  unfold PlaneRay.trace
  rw [image_insert_eq, image_image, zero_add]

/-- The stopped curve is compact and connected, lies in the closed disk, contains the start and another point. -/
theorem seedCut_facts (h : N28_4Fin.Nice e) (hz : z ∈ Metric.ball (ratC q) (ρ : ℝ)) :
    IsCompact (seedCut q ρ z o e).finiteTrace ∧ IsConnected (seedCut q ρ z o e).finiteTrace ∧
      (seedCut q ρ z o e).finiteTrace ⊆ Metric.closedBall (ratC q) (ρ : ℝ) ∧ z ∈ (seedCut q ρ z o e).finiteTrace ∧
      ∃ x ∈ (seedCut q ρ z o e).finiteTrace, ∃ y ∈ (seedCut q ρ z o e).finiteTrace, y ≠ x := by
  have hc : Continuous fun w : ℂ => w + z := continuous_id.add continuous_const
  have hzt : z ∈ (seedCut q ρ z o e).finiteTrace := by
    rw [seedCut_trace h]
    exact ⟨0, mem_insert _ _, zero_add z⟩
  refine ⟨?_, ?_, ?_, hzt, ?_⟩
  · rw [seedCut_trace h]
    exact (N26_3Fin.compact_trace h.full.st _).image hc
  · rw [seedCut_trace h]
    exact (connected_trace (N22_1Fin.Starts.tendsto h.full.st) h.cont _).image _ hc.continuousOn
  · rw [seedCut_trace h]
    rintro _ ⟨w, hw | ⟨s, hs, rfl⟩, rfl⟩
    · rw [hw]
      show (0 : ℂ) + z ∈ _
      rw [zero_add]
      exact Metric.ball_subset_closedBall hz
    · exact seed_closed h hz s hs
  · have hne : ∃ s ≤ seedStop q ρ z o e, e.η s ≠ 0 := by
      by_contra hcon
      have h0 : ∀ T ≤ seedStop q ρ z o e, e.trace T = {0} := by
        intro T hT
        refine Set.Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
        rintro w (rfl | ⟨s, hs, rfl⟩)
        · exact mem_singleton _
        · exact by_contra fun h' => hcon ⟨s, le_trans hs hT, h'⟩
      have hg : ∀ s, e.geometricTo s := fun s => (h.full.can.2 s).1
      have h1 := ((hg (seedStop q ρ z o e)).2.2.2 _ le_rfl).2.1.1
      have h2 := ((hg (seedStop q ρ z o e - 1)).2.2.2 _ le_rfl).2.1.1
      rw [h0 _ le_rfl] at h1
      rw [h0 _ (by linarith)] at h2
      have := Lib.N26_1.reciprocalDisk_time_unique (mem_singleton _) h1 h2
      linarith
    obtain ⟨s, hs, hs0⟩ := hne
    refine ⟨z, hzt, e.η s + z, ?_, fun h' => hs0 (add_right_cancel (h'.trans (zero_add z).symm))⟩
    rw [seedCut_trace h]
    exact ⟨e.η s, Or.inr ⟨s, hs, rfl⟩, rfl⟩

theorem seedStop_agree (h : N28_4Fin.Nice e) (h' : N28_4Fin.Nice e') (hz : z ∈ Metric.ball (ratC q) (ρ : ℝ))
    (hη : ∀ s ≤ seedStop q ρ z o e, e'.η s = e.η s) : seedStop q ρ z o e' = seedStop q ρ z o e := by
  have L := leaves_seed h hz
  have L' := leaves_seed h' hz
  have h0 : (0 : ℂ) ∈ points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := mem_seedWin.2 (by rwa [zero_add])
  have hle : seedStop q ρ z o e ≤ e'.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := by
    by_contra hcon
    have hlt := not_le.1 hcon
    apply L'.1
    rw [hη _ hlt.le]
    exact L.2 _ (lt_of_lt_of_le hlt seedStop_le)
  have hex : e.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) ≤ seedStop q ρ z o e →
      e'.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) =
        e.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := by
    intro hE
    have heq := le_antisymm seedStop_le hE
    refine le_antisymm (exitTime_le h0 (N22_1Fin.Starts.tendsto h'.full.st) ?_) (heq ▸ hle)
    rw [hη _ hE]
    exact L.1
  cases o with
  | none =>
      exact hex le_rfl
  | some r =>
      show min r (e'.exitTime _) = min r (e.exitTime _)
      by_cases hE : e.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) ≤ r
      · rw [hex (le_min hE le_rfl)]
      · have hr := (not_le.1 hE).le
        have h1 : r ≤ e'.exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) :=
          le_trans (le_of_eq (min_eq_left hr).symm) hle
        rw [min_eq_left h1, min_eq_left hr]

end Cut

section Read

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ} {hk : flowing k} {hG : PlaneGraph (sd k)}
  {g g' : PlaneField} {q : ℚ × ℚ} {ρ : ℚ} {o : Option ℝ}

/-- Two good fields which agree on a window which contains the stopped curve of the first have the same stopped
curve. -/
theorem seedCut_agree (h : Rd hk hG F θ z g) (h' : Rd hk hG F θ z g') (hz : z ∈ Metric.ball (ratC q) (ρ : ℝ))
    {N : Window} (hN : fieldCongr (sd k).r (restrictField N g) (restrictField N g'))
    (hsub : (seedCut q ρ z o (ray F θ z g)).finiteTrace ⊆ points N) :
    seedCut q ρ z o (ray F θ z g') = seedCut q ρ z o (ray F θ z g) := by
  have hzN : z ∈ points N := hsub (seedCut_facts h.nice hz).2.2.2.1
  have hη := ray_agree h h' hN hzN (t := seedStop q ρ z o (ray F θ z g)) fun s hs => by
    refine hsub ?_
    rw [seedCut_trace h.nice]
    exact ⟨(ray F θ z g).η s, Or.inr ⟨s, hs, rfl⟩, rfl⟩
  unfold seedCut
  rw [seedStop_agree h.nice h'.nice hz hη]
  congr 1
  exact N29_6Fin.prefixTo_congr hη le_rfl

end Read

/-! ### The stopped curve is a measurable function of the field -/

theorem aemeasurable_seedCut {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) (q : ℚ × ℚ) (ρ : ℚ) (o : Option ℝ) :
    AEMeasurable (fun g => seedCut q ρ z o (ray F θ z g)) (plaw (sd k)) := by
  have hR : Measurable fun g => ray F θ z g := hF.1.comp (measurable_nf _ _ _)
  have hc : ∀ᵐ g ∂plaw (sd k), ray F θ z g ∈ N20_0.planeCont :=
    N28_4Fin.ae_read (good hk) hF z (θ * (sd k).σ) (Q := fun y => y.1 ∈ N20_0.planeCont)
      (Lib.N35_1.entrance_planeCont (sd k) (good hk))
  have hE := Lib.N22_1.aemeasurable_exitTime hR hc (around (TravelDisk.inside ⟨ratC q, ρ⟩) z)
  have hT : AEMeasurable (fun g => seedStop q ρ z o (ray F θ z g)) (plaw (sd k)) := by
    cases o with
    | none => exact hE
    | some r => exact aemeasurable_const.min hE
  have e : (fun g => seedCut q ρ z o (ray F θ z g)) =ᵐ[plaw (sd k)] fun g =>
      (Lib.N22_1.prefixRead (seedStop q ρ z o (ray F θ z g), ray F θ z g)).map (translate z) := by
    filter_upwards [ae_rd hk hG hF θ z, hc] with g h hg
    rw [Lib.N22_1.prefixRead_eq (Lib.N22_1.prefixRegular_of_cont hg ((h.nice.full.can.2 0).1).1)]
    rfl
  exact ((N29_12Fin.measurable_translated z).comp_aemeasurable
    (Lib.N22_1.measurable_prefixRead.comp_aemeasurable (hT.prodMk hR.aemeasurable))).congr e.symm

/-- A map which is constant on the fibres of a measurable map on a conull set is a measurable function of it. -/
theorem factor_fibres {Ω E Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {pr : Ω → E} (hpr : Measurable pr) {X : Ω → Y} (hX : AEMeasurable X P) {G : Set Ω}
    (hG : ∀ᵐ x ∂P, x ∈ G) (h : ∀ x ∈ G, ∀ y ∈ G, pr x = pr y → X x = X y) :
    ∃ Φ : E → Y, Measurable Φ ∧ ∀ᵐ x ∂P, X x = Φ (pr x) := by
  obtain ⟨j, hj⟩ := exists_measurableEmbedding_real Y
  obtain ⟨f, hf, e⟩ := Lib.N21_3Fin.factor_abs pr (μ := P) (f := fun x => j (X x)) fun r => by
    refine read_of_fibres hpr hG (S := {x | j (X x) < (r : ℝ)}) ?_ fun x hx y hy exy => ?_
    · exact (hj.measurable.comp_aemeasurable hX).nullMeasurable measurableSet_Iio
    · show j (X x) < (r : ℝ) ↔ j (X y) < (r : ℝ)
      rw [h x hx y hy exy]
  refine ⟨fun c => hj.invFun (f c), hj.measurable_invFun.comp hf, e.mono fun x hx => ?_⟩
  show X x = hj.invFun (f (pr x))
  rw [← hx]
  exact (hj.leftInverse_invFun (X x)).symm

/-! ### Windows left by a curve -/

theorem measurableSet_awayTrace {G W : Set ℂ} (hG : IsOpen G) (hW : IsOpen W) :
    MeasurableSet {c : Curve | Disjoint c.finiteTrace (G \ W)} := by
  obtain ⟨K, hK, -, hKG, -⟩ := hG.exists_iUnion_isClosed
  have e : {c : Curve | Disjoint c.finiteTrace (G \ W)} =
      ⋂ n, {c : Curve | Disjoint c.finiteTrace (K n \ W)} := by
    ext c
    rw [mem_iInter]
    show Disjoint c.finiteTrace (G \ W) ↔ ∀ n, Disjoint c.finiteTrace (K n \ W)
    rw [← hKG, iUnion_sdiff, disjoint_iUnion_right]
  rw [e]
  exact MeasurableSet.iInter fun n => N4_1.measurableSet_disjoint_finiteTrace ((hK n).sdiff hW)

theorem measurable_traceWin (U : Window) : Measurable fun c : Curve => win (points U \ c.finiteTrace) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : (fun c : Curve => win (points U \ c.finiteTrace)) ⁻¹' {W : Window | (G \ points W).Nonempty} =
      {_c | (G \ points U).Nonempty} ∪ {c : Curve | Disjoint c.finiteTrace ((G ∩ points U) \ ∅)}ᶜ := by
    ext c
    show (G \ interior (points U \ c.finiteTrace)).Nonempty ↔
      (G \ points U).Nonempty ∨ ¬ Disjoint c.finiteTrace ((G ∩ points U) \ ∅)
    have e1 : interior (points U \ c.finiteTrace) = points U ∩ (closure c.finiteTrace)ᶜ := by
      rw [sdiff_eq, interior_inter, interior_compl, show interior (points U) = points U from U.isOpen.interior_eq]
    rw [e1, sdiff_empty, not_disjoint_iff_nonempty_inter]
    constructor
    · rintro ⟨z, hz, hzc⟩
      by_cases hzU : z ∈ points U
      · refine Or.inr ((closure_inter_open_nonempty_iff (hG.inter U.isOpen)).1 ⟨z, ?_, hz, hzU⟩)
        by_contra h
        exact hzc ⟨hzU, h⟩
      · exact Or.inl ⟨z, hz, hzU⟩
    · rintro (⟨z, hz, hzU⟩ | ⟨z, hz, hzG, hzU⟩)
      · exact ⟨z, hz, fun h => hzU h.1⟩
      · exact ⟨z, hzG, fun h => h.2 (subset_closure hz)⟩
  rw [e]
  exact (MeasurableSet.const _).union (measurableSet_awayTrace (hG.inter U.isOpen) isOpen_empty).compl

/-! ### S1 -/

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}

/-- **S1.** The stopped ray is measurable and is a local set with a mean. -/
theorem seed_ray_local (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ) :
    ∃ C : Fld b.U → Curve, Measurable C ∧ (∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h)) ∧
      let A := fun h => win (points b.U \ (C h).finiteTrace)
      (∀ᵐ h ∂b.law, IsCompact (C h).finiteTrace ∧ IsConnected (C h).finiteTrace ∧
        (C h).finiteTrace ⊆ Metric.closedBall (ratC q) ρ ∧ b.allowed (A h)) ∧
      Containment b b.law id A ∧
      ∃ M : Fld b.U → Fld b.U, LocalRecord b C A M := by
  have hbg : Bgd b p := hb.imp And.left id
  have := hbg.isProb hp hk
  have hval : b.valid := valid_of_core hb hk
  have hr : 0 < (sd p.q).r := N21_2.seed_r_pos (good hk)
  have hzρ : sk w i ∈ Metric.ball (ratC q) (ρ : ℝ) := by
    have h1 : sk w i ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  have hρ : 0 < (ρ : ℝ) := Metric.pos_of_mem_ball hzρ
  have hWpts : points (cl q ρ N).win = Metric.ball (ratC q) ((2 * ρ : ℚ) : ℝ) := Lab.points_win _
  have h2ρ : (ρ : ℝ) < ((2 * ρ : ℚ) : ℝ) := by push_cast; linarith
  have hDW : Metric.closedBall (ratC q) (ρ : ℝ) ⊆ points (cl q ρ N).win := by
    rw [hWpts]
    exact Metric.closedBall_subset_ball h2ρ
  have hDU : Metric.closedBall (ratC q) (ρ : ℝ) ⊆ points b.U := fun x hx =>
    (hL.2 (Metric.closedBall_subset_closedBall h2ρ.le hx)).1
  have hWU : (cl q ρ N).win ≤ b.U := hL.le
  -- the local field on the large disk, seen from the field of the background and from a plane field
  set A0 : Fld b.U → Fld (cl q ρ N).win := fun h =>
    (reduceField (sd p.q).r ((cl q ρ N).sh.field (cl q ρ N).win p h)).rep with hA0
  set pr : PlaneField → Fld (cl q ρ N).win := fun g =>
    (reduceField (sd p.q).r (restrictField (cl q ρ N).win g)).rep with hpr
  have : Fact (points (cl q ρ N).win).Nonempty := ⟨Lab.ok.ne hL⟩
  have hA0m : Measurable A0 :=
    (N21_2Fin.measurable_rep hr).comp ((N22_1Fin.measurable_reduceField _).comp
      ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hWU)))
  have hprm : Measurable pr :=
    (N21_2Fin.measurable_rep hr).comp ((N22_1Fin.measurable_reduceField _).comp
      (N25_2.measurable_restrictField le_top))
  have hcongr : ∀ g g' : PlaneField, pr g = pr g' →
      fieldCongr (sd p.q).r (restrictField (cl q ρ N).win g) (restrictField (cl q ρ N).win g') := by
    intro g g' e
    have h1 := congrArg (reduceField (sd p.q).r) e
    simp only [hpr, N21_2Fin.reduce_rep hr] at h1
    exact (N25_2Pin.fieldCongr_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h1)
  set X : PlaneField → Curve := fun g => seedCut q ρ (sk w i) o (ray F φ (sk w i) g) with hX
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have := LQGMetric.standardBorelSpace_distOn (cl q ρ N).win
  have := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨Curve.const (pt 0)⟩
  have := isProb_plaw (good hk)
  obtain ⟨Φ, hΦm, hΦ⟩ : ∃ Φ : Fld (cl q ρ N).win → Curve, Measurable Φ ∧ ∀ᵐ g ∂plaw (sd p.q), X g = Φ (pr g) := by
    refine factor_fibres hprm (aemeasurable_seedCut hk hG hF φ _ q ρ o)
      (G := {g | Rd hk hG F φ (sk w i) g}) (ae_rd hk hG hF φ _) fun g h g' h' e => ?_
    exact (seedCut_agree h h' hzρ (hcongr g g' e) ((seedCut_facts h.nice hzρ).2.2.1.trans hDW)).symm
  set C : Fld b.U → Curve := fun h => Φ (A0 h) with hC
  have hCm : Measurable C := hΦm.comp hA0m
  have hgood : ∀ᵐ h ∂b.law, ∃ g, Rd hk hG F φ (sk w i) g ∧ Fits p.q p h (cl q ρ N) g ∧ C h = X g := by
    have hQ : ∀ᵐ g ∂plaw (sd p.q), Rd hk hG F φ (sk w i) g ∧ X g = Φ (pr g) := (ae_rd hk hG hF φ _).and hΦ
    filter_upwards [hbg.lift hp hk hQ] with h hh
    obtain ⟨g, ⟨h1, h2⟩, hfit⟩ := hh (cl q ρ N) hL
    refine ⟨g, h1, hfit, ?_⟩
    have e : A0 h = pr g := by
      have e0 : reduceField (sd p.q).r ((cl q ρ N).sh.field (cl q ρ N).win p h) =
          reduceField (sd p.q).r (restrictField (cl q ρ N).win g) := Quot.sound hfit
      show (reduceField (sd p.q).r ((cl q ρ N).sh.field (cl q ρ N).win p h)).rep =
        (reduceField (sd p.q).r (restrictField (cl q ρ N).win g)).rep
      rw [e0]
    show Φ (A0 h) = X g
    rw [h2, e]
  set G : Set (Fld b.U) := {h | ∃ g, Rd hk hG F φ (sk w i) g ∧ Fits p.q p h (cl q ρ N) g ∧ C h = X g} with hGdef
  have hfacts : ∀ h ∈ G, IsCompact (C h).finiteTrace ∧ IsConnected (C h).finiteTrace ∧
      (C h).finiteTrace ⊆ Metric.closedBall (ratC q) ρ ∧ sk w i ∈ (C h).finiteTrace ∧
      b.allowed (win (points b.U \ (C h).finiteTrace)) := by
    rintro h ⟨g, h1, -, e⟩
    rw [e]
    obtain ⟨f1, f2, f3, f4, f5⟩ := seedCut_facts (q := q) (ρ := ρ) (o := o) h1.nice hzρ
    exact ⟨f1, f2, f3, f4, allowed_win f1 f2 f5⟩
  have R : SeenRecord b C (fun c => c.finiteTrace) G := by
    refine
      { meas := hCm.aemeasurable
        window := measurable_traceWin b.U
        away := fun W => measurableSet_awayTrace b.U.isOpen W.isOpen
        ae := hgood
        wall := fun h hh => wall_win (hfacts h hh).1.isClosed ((hfacts h hh).2.2.1.trans hDU)
        nonempty := fun h hh => ⟨_, (hfacts h hh).2.2.2.1⟩
        allowed := fun h hh => (hfacts h hh).2.2.2.2
        read := fun W hW h hh h' hh' e hd => ?_ }
    have hsubD := (hfacts h hh).2.2.1
    obtain ⟨g, h1, hfit, ec⟩ := hh
    obtain ⟨g', h1', hfit', ec'⟩ := hh'
    have hsub : (X g).finiteTrace ⊆ points ((cl q ρ N).win ⊓ W) := by
      rw [← ec]
      exact fun x hx => ⟨hDW (hsubD hx), by_contra fun h' => Set.disjoint_left.1 hd hx ⟨hDU (hsubD hx), h'⟩⟩
    have hal := Alike.sheet (alike_of_localize hb hk e) (N := (cl q ρ N).win ⊓ W) inf_le_right hW (cl q ρ N).sh
    have r1 := Fits.restrict hfit hL (N := (cl q ρ N).win ⊓ W) inf_le_left
    have r2 := Fits.restrict hfit' hL (N := (cl q ρ N).win ⊓ W) inf_le_left
    rw [ec, ec']
    exact seedCut_agree h1 h1' hzρ (fc_trans (fc_symm r1) (fc_trans hal r2)) hsub
  refine ⟨C, hCm, ?_, ?_, ?_, R.exists_mean hval (plane_of_core hb hk)⟩
  · filter_upwards [hgood] with h hh
    obtain ⟨g', h1, hfit', e⟩ := hh
    intro g hgd _ hfit
    have h0 := hgd.rd i
    show C h = X g
    rw [e]
    exact seedCut_agree h0 h1 hzρ (fc_trans (fc_symm hfit) hfit') ((seedCut_facts h0.nice hzρ).2.2.1.trans hDW)
  · filter_upwards [R.ae] with h hh
    exact ⟨(hfacts h hh).1, (hfacts h hh).2.1, (hfacts h hh).2.2.1, (hfacts h hh).2.2.2.2⟩
  · intro O hO B hB E Y
    set S : Set (Option Curve) := some '' ((fun c : Curve => win (points b.U \ c.finiteTrace)) ⁻¹' B) with hS
    have hSm : MeasurableSet S := N25_1.measurableSet_option_some_image (hB.preimage (measurable_traceWin b.U))
    obtain ⟨c1, c2⟩ := R.condExp_seenIn hval hO hSm
    set Q : Set (Fld b.U) := {f | seenIn b.U O (fun c => c.finiteTrace) (C f) ∈ S} with hQdef
    have e : Y =ᵐ[b.law] Q.indicator fun _ => (1 : ℝ) := by
      refine indicator_ae_eq_of_ae_eq_set (eventuallyEqSet_iff.2 ?_)
      filter_upwards [R.ae] with f hf
      show (b.wall (win (points b.U \ (C f).finiteTrace)) ⊆ points O ∧ win (points b.U \ (C f).finiteTrace) ∈ B) ↔
        seenIn b.U O (fun c => c.finiteTrace) (C f) ∈ S
      rw [R.wall f hf]
      have hKU : (C f).finiteTrace ⊆ points b.U := (hfacts f hf).2.2.1.trans hDU
      have hiff : (C f).finiteTrace ⊆ points O ↔ Disjoint (C f).finiteTrace (points b.U \ points O) :=
        ⟨fun h => Set.disjoint_left.2 fun x hx hx' => hx'.2 (h hx),
          fun h x hx => by_contra fun hx' => Set.disjoint_left.1 h hx ⟨hKU hx, hx'⟩⟩
      rw [hiff]
      unfold seenIn
      by_cases hd : Disjoint (C f).finiteTrace (points b.U \ points O)
      · rw [ite_eq_left hd, hS, (Option.some_injective _).mem_set_image]
        exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
      · rw [ite_eq_right hd]
        exact ⟨fun h => absurd h.1 hd, fun ⟨_, _, h⟩ => (Option.some_ne_none _ h).elim⟩
    exact (condExp_congr_ae e).trans (c1.trans (c2.symm.trans (condExp_congr_ae e).symm))

end IGBlueprint.PrintedP5

#print axioms IGBlueprint.PrintedP5.seed_ray_local
