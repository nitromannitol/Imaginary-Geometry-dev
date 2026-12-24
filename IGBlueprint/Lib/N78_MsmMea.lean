import IGBlueprint.Lib.N78_MsmTxt
import IGBlueprint.Lib.N78_Gpz
import IGBlueprint.Lib.N78_MofRay
import IGBlueprint.Lib.N77_3FinMea

/-!
# Node 78.1, `success_merged`: the two events are measurable

`merged_meas`: `Merged` is a Borel relation of the two curves. `lands_null`: for the law of the ray of a side the landing with gap zero is null measurable. The ray is
almost surely regular, the landing point is then a Borel function of it, and the index is read at rational times (`N78_GpzIdx`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Gpz (Reg measurableSet_reg maximal_reg reg_nice land Idx idx_seed measurable_land measurableSet_idx)
open IGBlueprint.Lib.N27_1Fin (Nice)

attribute [-instance] curveTopology
attribute [local instance] CurveMeas.sph_borel
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-- `Merged`, read at rational times. -/
theorem merged_iff (X L : Curve) : Merged X L ↔ ∃ r : ℚ, (r : ℝ) ∈ Ico (0:ℝ) 1 ∧ L.run r ≠ L.run (1:ℝ) ∧
    ∀ s : ℚ, (s : ℝ) ∈ Icc (r:ℝ) 1 → infEDist (L.run s) X.trace = 0 := by
  have hc := N17_2Window.continuous_run L
  have hX : IsClosed X.trace := (N4_1.isCompact_trace X).isClosed
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    have hU : IsOpen {s : ℝ | L.run s ≠ L.finish} := isOpen_ne_fun hc continuous_const
    obtain ⟨u, hu, h3⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds h1) ⟨1, ht.2⟩
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show t < min u 1 from lt_min hu ht.2)
    refine ⟨r, ⟨ht.1.trans hr.le, hr'.trans_le (min_le_right _ _)⟩, h3 ⟨hr.le, hr'.trans_le (min_le_left _ _)⟩, fun s hs => ?_⟩
    rw [← mem_closure_iff_infEDist_zero, hX.closure_eq]
    exact h2 ⟨s, ⟨hr.le.trans hs.1, hs.2⟩, rfl⟩
  · rintro ⟨r, hr, h1, h2⟩
    refine ⟨r, hr, h1, ?_⟩
    have h3 : Icc (r:ℝ) 1 ⊆ closure (Icc (r:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
      have h4 : Icc (r:ℝ) 1 = closure (Ioo (r:ℝ) 1) := (closure_Ioo hr.2.ne).symm
      conv_lhs => rw [h4]
      refine closure_minimal ?_ isClosed_closure
      exact (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo |>.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
    have h5 : closure (Icc (r:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) ⊆ L.run ⁻¹' X.trace := by
      refine closure_minimal ?_ (hX.preimage hc)
      rintro _ ⟨hs, s, rfl⟩
      show L.run s ∈ X.trace
      rw [← hX.closure_eq, mem_closure_iff_infEDist_zero]
      exact h2 s hs
    exact image_subset_iff.2 (h3.trans h5)

theorem run_meas (s : ℝ) : Measurable fun z : Curve × Curve => z.2.run s := (N1_1.measurable_run s).comp measurable_snd

theorem dist_meas (s : ℝ) : Measurable fun z : Curve × Curve => infEDist (z.2.run s) z.1.trace := by
  have h : Measurable fun z : Curve × Curve => (z.1, z.2.run s) := measurable_fst.prodMk (run_meas s)
  have h' := Measurable.comp (g := fun x : Curve × Sph => infEDist x.2 x.1.trace) N77_3Fin.Sup.trace_meas h
  exact h'

theorem run_eq_meas (s t : ℝ) : MeasurableSet {z : Curve × Curve | z.2.run s = z.2.run t} := measurableSet_eq_fun (run_meas s) (run_meas t)

theorem dist_eq_meas (s : ℝ) : MeasurableSet {z : Curve × Curve | infEDist (z.2.run s) z.1.trace = 0} := measurableSet_eq_fun (dist_meas s) measurable_const

theorem merged_set : {z : Curve × Curve | Merged z.1 z.2} = ⋃ (r : ℚ) (_ : (r:ℝ) ∈ Ico (0:ℝ) 1), ({z | z.2.run (r:ℝ) = z.2.run (1:ℝ)}ᶜ ∩
      ⋂ (s : ℚ) (_ : (s:ℝ) ∈ Icc (r:ℝ) 1), {z | infEDist (z.2.run (s:ℝ)) z.1.trace = 0}) := by
  ext z
  simp only [mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
  exact merged_iff z.1 z.2

/-- **`Merged` is a Borel relation.** -/
theorem merged_meas : MeasurableSet {z : Curve × Curve | Merged z.1 z.2} := by
  rw [merged_set]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => (run_eq_meas r 1).compl.inter
    (MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => dist_eq_meas s)

/-- The rays of the side of flag `σ` are regular. -/
theorem side_reg {p : PairParameters} (hp : p.good) (σ c : Bool) {u : ℂ} (hu : u.im = 1) :
    ∀ᵐ γ ∂sideRayLaw p σ c u, γ ∈ Reg p.q ∧ ∀ i, γ i ∈ N22_1.PrefixRegular := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have huH : u ∈ H := by show 0 < u.im; rw [hu]; exact one_pos
  refine Eventually.and ?_ ?_
  · set c' := rayAngle p σ c * (Seed.flow p.q 0 0).σ with hc
    set M : ℂ → ℝ := fun w => lensMean (bankL p σ) (bankR p σ) w + c' with hM
    have hH : Harmonic H M := fun z hz => (RayW.lens_harmonicAt _ _ hz).add (InnerProductSpace.harmonicAt_const c')
    have hU := N25_6Fin.proper_around hH huH
    have key : ∀ V : Window, V = Vw → properData V (fun w => M (w + u)) →
        ∀ᵐ γ ∂(maximal (Seed.flow p.q 0 0) V (fun w => M (w + u))).map Prod.fst, γ ∈ Reg p.q := by
      rintro _ rfl hV
      exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_reg hk)).2 (maximal_reg hk hV)
    exact key _ (around_height hu) hU
  · have hb : (N78_Mof.bnk p σ).valid := N63_3Fin.two_valid _ _
    rw [N78_Mof.sideLaw_eq hk σ c huH]
    exact (ae_map_iff (N43_2Fin.version (θ := rayAngle p σ c) hk hb huH).1.aemeasurable RayW.measurableSet_regular).2
      (N78_Mpk.ae_regular (θ := rayAngle p σ c) hk hb huH)

/-- The landing point of a nice ray. -/
theorem land_seed {γ : Ray} {u : ℂ} (hu : u.im = 1) (h : Nice Vw γ) {y : ℝ} (hy : Ray.lands hWin u γ (realPt y)) : land γ + u.re = y := by
  have hV : around hWin u = Vw := around_height hu
  have hzI : u = Complex.I + ((u.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hu]
  have h1 : Tendsto (fun t => pt (N25_6Fin.posAt (around hWin u) γ t + u)) (late (N25_6Fin.Alive (around hWin u) γ)) (𝓝 (realPt y)) := N25_6Fin.tendsto_of_lands hy
  have h2 : Tendsto (fun t => N25_6Fin.posAt (around hWin u) γ t + u) (late (N25_6Fin.Alive (around hWin u) γ)) (𝓝 (y : ℂ)) :=
    (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp h1
  rw [hV] at h2
  have h3 : Tendsto (N78_Gpz.psg γ).pos (late (N78_Gpz.psg γ).I) (𝓝 ((y - u.re : ℝ) : ℂ)) := by
    have h4 := h2.sub_const ((u.re : ℝ) : ℂ)
    rw [← Complex.ofReal_sub] at h4
    refine h4.congr' (mem_of_superset (N25_6Fin.late_mem (N25_6Fin.endTime_alive 0)) fun t ht => ?_)
    show N25_6Fin.posAt Vw γ t + u - _ = (N78_Gpz.psg γ).pos t
    rw [show (N78_Gpz.psg γ).pos t = N25_6Fin.posAt Vw γ t + Complex.I from h.fine.pos_eq ht.1]
    conv_lhs => rw [hzI]
    simp
    ring
  rw [N78_Gpz.land_eq h h3]; ring

/-- **The landing with gap zero is null measurable.** -/
theorem lands_null {p : PairParameters} (hp : p.good) (σ c pos : Bool) {u : ℂ} (hu : u.im = 1) :
    NullMeasurableSet {γ | LandsGapZero u pos γ} (sideRayLaw p σ c u) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hY : Measurable fun γ : Ray => land γ + u.re := measurable_land.add_const _
  have hZ : Measurable fun γ : Ray => (γ, u, realPt (land γ + u.re)) :=
    measurable_id.prodMk (measurable_const.prodMk (OnePoint.continuous_coe.measurable.comp (Complex.measurable_ofReal.comp hY)))
  have h1 : MeasurableSet {γ : Ray | (if pos then 0 < land γ + u.re else land γ + u.re < 0) ∧
      LandsQ (fun i => exhauster (around hWin u) i) γ u (realPt (land γ + u.re)) ∧ Idx (if pos then 0 else 1) γ} := by
    refine N78_Bon.meas_and ?_ (N78_Bon.meas_and (hZ (measurableSet_landsQ _)) (measurableSet_idx _))
    cases pos
    · exact measurableSet_lt hY measurable_const
    · exact measurableSet_lt measurable_const hY
  refine h1.nullMeasurableSet.congr ?_
  filter_upwards [side_reg hp σ c hu] with γ hγ
  have hn := reg_nice hk hγ.1
  have hl := fun w => lands_iff (V := fun i => exhauster (around hWin u) i) (u := u) (fun _ => rfl) (fun i => (hγ.2 i).1) w
  have hi : ∀ y : ℝ, (if pos then 0 < y else y < 0) → (if 0 < y then (0:ℤ) else 1) = if pos then 0 else 1 := fun y hy => by
    cases pos
    · rw [ite_eq_right (not_lt.2 (le_of_lt (show y < 0 from hy)))]; rfl
    · rw [ite_eq_left (show 0 < y from hy)]; rfl
  refine propext ⟨fun ⟨a1, a2, a3⟩ => ?_, fun ⟨y, a1, a2, a3⟩ => ?_⟩
  · have a4 := (hl _).2 a2
    exact ⟨_, a1, a4, by rw [hi _ a1]; exact (idx_seed hu hn a4 _).2 a3⟩
  · have e := land_seed hu hn a2
    show (if pos then 0 < land γ + u.re else land γ + u.re < 0) ∧ LandsQ _ γ u (realPt (land γ + u.re)) ∧ Idx _ γ
    rw [e]
    exact ⟨a1, (hl _).1 a2, by rw [hi _ a1] at a3; exact (idx_seed hu hn a2 _).1 a3⟩

end IGBlueprint.Lib.N78_Msm
