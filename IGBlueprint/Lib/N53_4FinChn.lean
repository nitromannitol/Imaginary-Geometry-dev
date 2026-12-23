import IGBlueprint.Lib.N53_4FinMrk
import IGBlueprint.Lib.N46_2FinCrB
import IGBlueprint.Lib.N46_3FinChn

/-!
# Node 53.4: the filling is an inward chain

`ell Y u`: the logarithm of the area at the time `u`. `Fil`: what is used of one field.
`Fil.chain`: the filling with the clock of capacity is a chain of 34.2. `Fil.visit`: the visits are those of the node 53.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (ar ar_strict ar_zero ar_cont sTime_eq sPath_at lab_near lab_in)
open IGBlueprint.Lib.N45_1Fin (time_phys phys_time points_dom)

/-- The logarithm of the area of the past. -/
def ell (Y : Curve) (u : ℝ) : ℝ := Real.log (Y.sTime u)

section Path
variable {Y : Curve} {z : SeedList}

theorem area_pos (h : Y.cellFilling z) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : 0 < Y.sTime u := by
  have hI : u ∈ unitInterval := ⟨hu.1.le, hu.2⟩
  rw [sTime_eq Y hI, ← ar_zero h]; exact ar_strict h ⟨le_rfl, zero_le_one⟩ hI hu.1

theorem exp_ell (h : Y.cellFilling z) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : Real.exp (ell Y u) = Y.sTime u := Real.exp_log (area_pos h hu)

theorem ell_strict (h : Y.cellFilling z) : StrictMonoOn (ell Y) (Ioc 0 1) := fun a ha b hb hab => by
  refine Real.log_lt_log (area_pos h ha) ?_
  rw [sTime_eq Y ⟨ha.1.le, ha.2⟩, sTime_eq Y ⟨hb.1.le, hb.2⟩]
  exact ar_strict h ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab

theorem ell_lt (h : Y.cellFilling z) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : ell Y u < ell Y 1 :=
  ell_strict h (Ioo_subset_Ioc_self hu) ⟨one_pos, le_rfl⟩ hu.2

theorem ell_onto (h : Y.cellFilling z) {t : ℝ} (ht : t < ell Y 1) : ∃ u ∈ Ioo (0:ℝ) 1, ell Y u = t := by
  have h1 : Real.exp t < Y.sTime 1 := by rw [← exp_ell h ⟨one_pos, le_rfl⟩]; exact Real.exp_lt_exp.2 ht
  have h1I : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  rw [sTime_eq Y h1I] at h1
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo zero_le_one (ar_cont Y) (show Real.exp t ∈ Ioo (ar Y 0) (ar Y 1) from ⟨by rw [ar_zero h]; exact Real.exp_pos _, h1⟩)
  exact ⟨u, hu, by unfold ell; rw [sTime_eq Y (Ioo_subset_Icc_self hu), e, Real.log_exp]⟩

/-- The path in the logarithm of the area. -/
def pth (Y : Curve) (t : ℝ) : ℂ := value (Y.sPath (Real.exp t))

theorem Flow.pth_ell (h : Y.cellFilling z) (hY : Flow Y) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : pt (pth Y (ell Y u)) = Y.run u := by
  unfold pth
  rw [exp_ell h (Ioo_subset_Ioc_self hu), sPath_at h (Ioo_subset_Icc_self hu)]
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hY.mid u hu).1
  rw [← hw]; rfl

theorem Flow.pth_ne (h : Y.cellFilling z) (hY : Flow Y) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : pth Y (ell Y u) ≠ 0 := fun e =>
  (hY.mid u hu).2 (by rw [← hY.pth_ell h hu, e])

theorem Flow.pt_pth (h : Y.cellFilling z) (hY : Flow Y) {t : ℝ} (ht : t < ell Y 1) : pt (pth Y t) = Y.sPath (Real.exp t) := by
  obtain ⟨u, hu, rfl⟩ := ell_onto h ht
  rw [hY.pth_ell h hu, exp_ell h (Ioo_subset_Ioc_self hu), sPath_at h (Ioo_subset_Icc_self hu)]

theorem Flow.pth_cont (h : Y.cellFilling z) (hr : Y.areaRegular) (hY : Flow Y) : ContinuousOn (pth Y) (Iio (ell Y 1)) := by
  have h1 : ContinuousOn (pt ∘ pth Y) (Iio (ell Y 1)) :=
    (hr.2.2.1.comp Real.continuous_exp).continuousOn.congr fun t ht => hY.pt_pth h ht
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 h1

theorem Flow.pth_bot (h : Y.cellFilling z) (hr : Y.areaRegular) (hY : Flow Y) : Tendsto (pt ∘ pth Y) atBot (𝓝 pole) := by
  have h1 : Tendsto (fun t => Y.sPath (Real.exp t)) atBot (𝓝 (Y.sPath 0)) := (hr.2.2.1.tendsto 0).comp Real.tendsto_exp_atBot
  have h2 : Y.sPath 0 = pole := by unfold Curve.sPath; rw [ite_eq_left le_rfl]; exact hY.start
  rw [h2] at h1
  exact h1.congr' ((eventually_lt_atBot (ell Y 1)).mono fun t ht => (hY.pt_pth h ht).symm)

/-- The past in the logarithm of the area. -/
theorem Flow.past (h : Y.cellFilling z) (hY : Flow Y) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (w : ℂ) :
    pt w ∈ (Y.part 0 u).trace ↔ w ∈ pth Y '' Iic (ell Y u) := by
  rw [N15_1.trace_part _ le_rfl hu.1.le hu.2.le]
  constructor
  · rintro ⟨r, hr, e⟩
    have h0 : 0 < r := lt_of_le_of_ne hr.1 fun e' => by rw [← e', hY.start] at e; exact OnePoint.infty_ne_coe _ e
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨h0, hr.2.trans_lt hu.2⟩
    exact ⟨ell Y r, (ell_strict h).monotoneOn (Ioo_subset_Ioc_self hr') (Ioo_subset_Ioc_self hu) hr.2,
      OnePoint.coe_injective ((hY.pth_ell h hr').trans e)⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := ell_onto h ((mem_Iic.1 ht).trans_lt (ell_lt h hu))
    exact ⟨r, ⟨hr.1.le, ((ell_strict h).le_iff_le (Ioo_subset_Ioc_self hr) (Ioo_subset_Ioc_self hu)).1 ht⟩, (hY.pth_ell h hr).symm⟩

theorem Flow.comp (h : Y.cellFilling z) (hY : Flow Y) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    pt '' connectedComponentIn (pth Y '' Iic (ell Y u))ᶜ 0 = zeroComponent (Y.part 0 u).trace := by
  refine zero_img (hY.past h hu) ?_ fun h1 => hY.zero_off hu ((hY.past h hu 0).2 h1)
  rw [N15_1.trace_part _ le_rfl hu.1.le hu.2.le]
  exact ⟨0, ⟨le_rfl, hu.1.le⟩, hY.start⟩

end Path

/-! ### One field -/

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h : WPField p.r} {i j : ℕ}

/-- The driver and the separator of one field. -/
theorem Geo.marks (H : Geo K p h) : (strp K p h).drives (drv (strp K p h)) ∧ (strp K p h).separator (drv (strp K p h)) (sep (strp K p h)) := by
  obtain ⟨-, ⟨w, hw, -⟩, h3⟩ := N45_1Fin.n45_1 _ H.valid
  have h1 : (strp K p h).drives (drv (strp K p h)) := Classical.epsilon_spec ⟨w, hw⟩
  obtain ⟨v, hv, -⟩ := (h3 _ h1).2 (H.mark _ h1)
  exact ⟨h1, Classical.epsilon_spec (p := (strp K p h).separator (drv (strp K p h))) ⟨v, hv⟩⟩

/-- What is used of one field in the survey. -/
structure Fil (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (h : WPField p.r) : Prop where
  lab : Labels z
  fld : Fld K G p z h
  geo : Geo K p h
  link : ∃ θ, Lnk (strp K p h) ((lowVisits K G p z).path h) θ

theorem Fld.fil (hK : narrow K) (hz : Labels z) (H : Fld K G p z h) (hg : Geo K p h) : Fil K G p z h := ⟨hz, H, hg, H.links hK⟩

/-- The path of the field. -/
abbrev Yp (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (h : WPField p.r) : Curve := (lowVisits K G p z).path h

namespace Fil
variable (H : Fil K G p z h)
include H

theorem clock : (strp K p h).clock := H.geo.marks.1.1

theorem area : (Yp K G p z h).areaRegular := H.fld.cone.1

/-- **The clock of capacity along the filling.** -/
theorem clk_eq {θ : ℝ → ℝ} (hθ : Lnk (strp K p h) (Yp K G p z h) θ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    connectedComponentIn (eta K G p z h '' Iic (ell (Yp K G p z h) u))ᶜ 0 = (strp K p h).dom (θ u) ∧
      clk K G p z h (ell (Yp K G p z h) u) = (strp K p h).time (θ u) := by
  have h1 : connectedComponentIn (eta K G p z h '' Iic (ell (Yp K G p z h) u))ᶜ 0 = (strp K p h).dom (θ u) := by
    have h2 := (H.fld.flow.comp H.fld.fill hu).trans (hθ.dom u hu)
    exact image_injective.2 OnePoint.coe_injective h2
  refine ⟨h1, ?_⟩
  unfold clk
  rw [h1]; rfl

theorem reg_clk {t : ℝ} (ht : t < ell (Yp K G p z h) 1) :
    (strp K p h).regionAt (clk K G p z h t) = connectedComponentIn (eta K G p z h '' Iic t)ᶜ 0 := by
  obtain ⟨θ, hθ⟩ := H.link
  obtain ⟨u, hu, rfl⟩ := ell_onto H.fld.fill ht
  obtain ⟨h1, h2⟩ := H.clk_eq hθ hu
  rw [h1, h2]; unfold InwardLift.regionAt; rw [phys_time H.clock]

theorem clk_mono : MonotoneOn (clk K G p z h) (Iio (ell (Yp K G p z h) 1)) := fun s hs t ht hst => by
  obtain ⟨θ, hθ⟩ := H.link
  obtain ⟨u, hu, rfl⟩ := ell_onto H.fld.fill hs
  obtain ⟨v, hv, rfl⟩ := ell_onto H.fld.fill ht
  rw [(H.clk_eq hθ hu).2, (H.clk_eq hθ hv).2]
  exact H.clock.1.monotone (hθ.mono hu hv (((ell_strict H.fld.fill).le_iff_le (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self hv)).1 hst))

theorem clk_image : clk K G p z h '' Iio (ell (Yp K G p z h) 1) = univ := by
  obtain ⟨θ, hθ⟩ := H.link
  refine eq_univ_of_forall fun s => ?_
  obtain ⟨r, rfl⟩ := H.clock.2.2.1 s
  obtain ⟨u, hu, rfl⟩ := hθ.surj (mem_univ r)
  exact ⟨_, ell_lt H.fld.fill hu, (H.clk_eq hθ hu).2⟩

theorem clk_cont : ContinuousOn (clk K G p z h) (Iio (ell (Yp K G p z h) 1)) := fun t ht => by
  have hn : Iio (ell (Yp K G p z h) 1) ∈ 𝓝 t := isOpen_Iio.mem_nhds ht
  exact (continuousAt_of_monotoneOn_of_image_mem_nhds H.clk_mono hn (by rw [H.clk_image]; exact univ_mem)).continuousWithinAt

/-- **The filling is a chain.** -/
theorem chain : (chn K G p z h).chain := by
  obtain ⟨hw, hv⟩ := H.geo.marks
  obtain ⟨-, c2, c3, c4, c5⟩ := N46_3Fin.chain_of H.geo.valid hw hv
  refine ⟨⟨isOpen_Iio, fun t ht s hs => (mem_Iic.1 hs).trans_lt ht, H.fld.flow.pth_cont H.fld.fill H.area, H.fld.flow.pth_bot H.fld.fill H.area,
    H.clk_cont, H.clk_mono, H.clk_image, fun t ht => ⟨?_, ?_⟩⟩, c2, c3, c4, c5⟩
  · obtain ⟨u, hu, rfl⟩ := ell_onto H.fld.fill ht
    exact H.fld.flow.pth_ne H.fld.fill hu
  · show points (win ((strp K p h).regionAt (clk K G p z h t))) = _
    rw [N45_1Fin.points_region H.geo.valid, H.reg_clk ht]; rfl

/-! ### The visits -/

omit H in
theorem visit_of {e : Inward} {w : ℂ} {t : ℝ} (h : IsLeast {t ∈ e.I | e.η t = w} t) : e.occurs w ∧ e.visit w = t := by
  have h1 : e.visit w = t := h.csInf_eq
  exact ⟨by unfold Inward.occurs; rw [h1]; exact h, h1⟩

theorem least (hi : h ∈ (lowVisits K G p z).visited i) :
    IsLeast {t ∈ (chn K G p z h).I | (chn K G p z h).η t = z i} (ell (Yp K G p z h) ((lowVisits K G p z).time h i)) := by
  obtain ⟨h1, h2⟩ := H.fld.time_in H.lab hi
  refine ⟨⟨ell_lt H.fld.fill h1, OnePoint.coe_injective ((H.fld.flow.pth_ell H.fld.fill h1).trans h2)⟩, fun t ht => ?_⟩
  obtain ⟨u, hu, rfl⟩ := ell_onto H.fld.fill ht.1
  refine (ell_strict H.fld.fill).monotoneOn (Ioo_subset_Ioc_self h1) (Ioo_subset_Ioc_self hu) (N37_3.firstTime_le (Ioo_subset_Icc_self hu) ?_)
  show (Yp K G p z h).run u = pt (z i)
  rw [← H.fld.flow.pth_ell H.fld.fill hu]; exact congrArg pt ht.2

/-- **The visits.** -/
theorem visit : ((chn K G p z h).occurs (z i) ↔ h ∈ (lowVisits K G p z).visited i) ∧
    (h ∈ (lowVisits K G p z).visited i → tm K G p z i h = ell (Yp K G p z h) ((lowVisits K G p z).time h i)) := by
  refine ⟨⟨fun h1 => ?_, fun h1 => (visit_of (H.least h1)).1⟩, fun h1 => (visit_of (H.least h1)).2⟩
  obtain ⟨u, hu, e⟩ := ell_onto H.fld.fill h1.1.1
  refine ⟨u, Ioo_subset_Icc_self hu, ?_⟩
  rw [← H.fld.flow.pth_ell H.fld.fill hu, e]; exact congrArg pt h1.1.2

theorem tm_lt (hi : h ∈ (lowVisits K G p z).visited i) : tm K G p z i h < ell (Yp K G p z h) 1 := by
  rw [H.visit.2 hi]; exact ell_lt H.fld.fill (H.fld.time_in H.lab hi).1

theorem eta_tm (hi : h ∈ (lowVisits K G p z).visited i) : eta K G p z h (tm K G p z i h) = z i := by
  rw [H.visit.2 hi]; exact (H.least hi).1.2

/-- The order of the visits. -/
theorem prior_iff (hi : h ∈ (lowVisits K G p z).visited i) (hj : h ∈ (lowVisits K G p z).visited j) :
    tm K G p z j h ≤ tm K G p z i h ↔ (lowVisits K G p z).prior h j i := by
  rw [H.visit.2 hi, H.visit.2 hj, (ell_strict H.fld.fill).le_iff_le (Ioo_subset_Ioc_self (H.fld.time_in H.lab hj).1)
    (Ioo_subset_Ioc_self (H.fld.time_in H.lab hi).1)]
  exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩

/-- The domain at a visit. -/
theorem target (hi : h ∈ (lowVisits K G p z).visited i) :
    win ((strp K p h).regionAt (clk K G p z h (tm K G p z i h))) = (lowVisits K G p z).target h i := by
  obtain ⟨θ, hθ⟩ := H.link
  have h1 := (H.fld.time_in H.lab hi).1
  rw [H.visit.2 hi, (H.clk_eq hθ h1).2, target_dom hθ h1]; unfold InwardLift.regionAt; rw [phys_time H.clock]

/-- The capacity time of a view is the capacity time of the visit. -/
theorem view_clk (hi : h ∈ (lowVisits K G p z).visited i) {s : ℝ} (hs : win ((strp K p h).regionAt s) = (lowVisits K G p z).target h i) :
    s = clk K G p z h (tm K G p z i h) := by
  obtain ⟨θ, hθ⟩ := H.link
  have h1 := (H.fld.time_in H.lab hi).1
  rw [H.visit.2 hi, (H.clk_eq hθ h1).2]
  exact view_time H.geo.valid H.clock hθ h1 hs

/-- **The visits are dense.** -/
theorem dense {a b : ℝ} (hb : b < ell (Yp K G p z h) 1) (hab : a < b) : ∃ i, h ∈ (lowVisits K G p z).visited i ∧ tm K G p z i h ∈ Ioo a b := by
  obtain ⟨a', h1, h2⟩ := exists_between hab
  obtain ⟨b', h3, h4⟩ := exists_between h2
  obtain ⟨u, hu, rfl⟩ := ell_onto H.fld.fill (h2.trans hb)
  obtain ⟨v, hv, rfl⟩ := ell_onto H.fld.fill (h4.trans hb)
  have huv := ((ell_strict H.fld.fill).lt_iff_lt (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self hv)).1 h3
  obtain ⟨i, hi, hi'⟩ := lab_in H.lab.1 H.fld.fill hu.1.le huv hv.2.le
  have h5 := (H.fld.time_in H.lab hi).1
  refine ⟨i, hi, ?_⟩
  rw [H.visit.2 hi]
  exact ⟨h1.trans_le ((ell_strict H.fld.fill).monotoneOn (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self h5) hi'.1),
    ((ell_strict H.fld.fill).monotoneOn (Ioo_subset_Ioc_self h5) (Ioo_subset_Ioc_self hv) hi'.2).trans_lt h4⟩

/-- The visits are dense in the clock of capacity. -/
theorem dense_clk {a b : ℝ} (hab : a < b) : ∃ i, h ∈ (lowVisits K G p z).visited i ∧ clk K G p z h (tm K G p z i h) ∈ Ioo a b := by
  obtain ⟨θ, hθ⟩ := H.link
  obtain ⟨i, hi, h1, h2⟩ := H.fld.dense H.lab hθ (N45_1Fin.phys_mono H.clock hab)
  refine ⟨i, hi, ?_⟩
  rw [H.visit.2 hi, (H.clk_eq hθ (H.fld.time_in H.lab hi).1).2]
  have h3 := H.clock.1 h1
  have h4 := H.clock.1 h2
  rw [time_phys H.clock] at h3 h4
  exact ⟨h3, h4⟩

end Fil

end IGBlueprint.Lib.N53_4Fin
