import IGBlueprint.Lib.N78_1GapIdx
import IGBlueprint.Lib.N27_1_ClockReader
import IGBlueprint.Lib.N27_1_AngleReader
import IGBlueprint.Lib.N27_1_DecisionMeas
import IGBlueprint.Lib.N22_1ChgRec

/-! The integer of a landing is a measurable function of the curves and the first lift (78.1, GapZero). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N22_1Fin (RayPath rayDecode rayCode rayDecode_rayCode measurable_rayDecode
  measurable_rayCode Good)
open IGBlueprint.Lib.N22_1Chg (measurable_exitD)
open IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N27_1.Q025.Items.WallReadout

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

variable {R : Reader} {A : Ang} {v w : Ray}

/-! ### The readers on a fine ray -/

theorem end_late (hu : WallReadout.usable Vw v) :
    Tendsto (Ray.endTime Vw v) atTop (late {t | Ray.live Vw v t}) := by
  have hmono : StrictMono (Ray.endTime Vw v) :=
    strictMono_nat_of_lt_succ fun m => (hu.2.2.1 m).1
  unfold late
  refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2 ?_
  obtain ⟨n, hn⟩ := hs
  filter_upwards [eventually_gt_atTop n] with m hm
  exact ⟨⟨m, le_rfl⟩, hn.trans_lt (hmono hm)⟩

theorem pos_tendsto {u : ℂ} (hu1 : u.im = 1) (hu : WallReadout.usable Vw v) {y : ℝ}
    (hl : Ray.lands hWin u v (realPt y)) :
    Tendsto (Passage.ray hWin u v 1 0).pos (late {t | Ray.live Vw v t}) (𝓝 (y:ℂ)) := by
  have hpos : ∀ t, Ray.live Vw v t →
      (Passage.ray hWin u v 1 0).pos t = path v t + (u - Complex.I) := by
    intro t ht
    obtain ⟨-, -, -, -, -, -, hexp⟩ := hu.1
    have h2 : Complex.exp (Ray.logPath Vw v t) = (Ray.atClock Vw v t).η t := hexp t ht
    have h3 : path v t = (Ray.atClock Vw v t).η t + Complex.I := rfl
    rw [ray_position, around_eq hu1, h2, h3]
    ring
  have hne : ({t | Ray.live Vw v t} : Set ℝ).Nonempty := hu.1.2.1
  have h1 : Tendsto (fun t => pt ((Passage.ray hWin u v 1 0).pos t))
      (late {t | Ray.live Vw v t}) (𝓝 (pt (y:ℂ))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨i, hi⟩ := (lands_iff hu1 v _).1 hl ε hε
    have hi' : sS v i ∈ {t | Ray.live Vw v t} := ⟨i, le_rfl⟩
    refine mem_of_superset (N27_1.TermIndex.tail_mem_late hi') fun t ht => ?_
    have h := hi t ht.1 ht.2
    show dist (pt ((Passage.ray hWin u v 1 0).pos t)) (pt (y:ℂ)) < ε
    rw [hpos t ht.1]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt h
  exact (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff
    (f := (Passage.ray hWin u v 1 0).pos)).2 h1

theorem xR_eq (hr : correct Vw R) (hu : WallReadout.usable Vw v) (hg : GoodRay v) {y : ℝ}
    (hl : Ray.lands hWin Complex.I v (realPt y)) : xR R v = y := by
  have hT : R.T v = Ray.endTime Vw v := (hr.2.2 v hu).1
  have h := (pos_tendsto Complex.I_im hu hl).comp (end_late hu)
  have h' : Tendsto (fun m => (pointR R v (R.T v m)).re) atTop (𝓝 y) := by
    have h2 := (Complex.continuous_re.tendsto (y:ℂ)).comp h
    rw [Complex.ofReal_re] at h2
    refine h2.congr fun m => ?_
    show ((Passage.ray hWin Complex.I v 1 0).pos (Ray.endTime Vw v m)).re = _
    have hm : Ray.live Vw v (Ray.endTime Vw v m) := ⟨m, le_rfl⟩
    rw [hT, pointR_live hr hu hm, ray_position, around_eq Complex.I_im]
  exact h'.limUnder_eq

theorem exists_index (hex : Exhausts Vw (exhauster Vw)) (hu : WallReadout.usable Vw v) (hg : GoodRay v)
    {y : ℝ} (hl : Ray.lands hWin Complex.I v (realPt y)) :
    ∃ j : ℤ, (Passage.ray hWin Complex.I v 1 0).terminalIndex y j := by
  have hv : deck 0 ∘ Ray.logPath Vw v = Ray.logPath Vw v := by
    funext t
    simp [deck]
  obtain ⟨hJo, hJne, hJd, hc, hinj, hlo, -⟩ := hu.1
  have hlim := pos_tendsto Complex.I_im hu hl
  refine N27_1.LiveSecants.exists_terminalIndex_project
    (b := Passage.logLine Vw v (Seed.flow 1 0 0) 0 0) (z := Complex.I) hJo hJne hJd
    ?_ ?_ ?_ rfl ?_ ?_ ?_
  · show ContinuousOn (deck 0 ∘ Ray.logPath Vw v) _
    rw [hv]
    exact hc
  · show InjOn (deck 0 ∘ Ray.logPath Vw v) _
    rw [hv]
    exact hinj
  · show Tendsto (Complex.re ∘ (deck 0 ∘ Ray.logPath Vw v)) atBot atBot
    rw [hv]
    exact hlo
  · obtain ⟨s, hs⟩ := hJne
    refine (N27_1.TermIndex.mem_late_iff ⟨s, hs⟩).2 ⟨s, hs, fun t ht' => ?_⟩
    have h1 := path_H hex hg ht'.1
    obtain ⟨-, -, -, -, -, -, hexp⟩ := hu.1
    have h2 : Complex.exp (Ray.logPath Vw v t) = (Ray.atClock Vw v t).η t := hexp t ht'.1
    show (Passage.ray hWin Complex.I v 1 0).pos t ∈ IGBlueprint.H
    rw [ray_position, around_eq Complex.I_im, h2]
    exact h1
  · intro h0
    have := congrArg Complex.im h0
    simp at this
  · rw [around_eq Complex.I_im] at hlim
    exact hlim

theorem passage_I (v : Ray) :
    (Passage.ray hWin Complex.I v 1 0).I = {t | Ray.live Vw v t} := by
  rw [ray_I, around_eq Complex.I_im]

theorem test_iff (hex : Exhausts Vw (exhauster Vw)) (hr : correct Vw R) (ha : angles Vw A)
    (hu : WallReadout.usable Vw v) (hg : GoodRay v) {y : ℝ}
    (hl : Ray.lands hWin Complex.I v (realPt y)) (j : ℤ) :
    indexTest R A v j ↔ (Passage.ray hWin Complex.I v 1 0).terminalIndex y j := by
  have ha' : around hWin Complex.I = Vw := rfl
  have hT : R.T v = Ray.endTime Vw v := (hr.2.2 v hu).1
  have hmono : StrictMono (Ray.endTime Vw v) :=
    strictMono_nat_of_lt_succ fun m => (hu.2.2.1 m).1
  have hx := xR_eq hr hu hg hl
  have hAeq : ∀ m, (fun l => A (v, R.T v m, R.T v l)) =ᶠ[atTop] fun l =>
      (Passage.ray hWin Complex.I v 1 0).arg (Ray.endTime Vw v m) (Ray.endTime Vw v l) := by
    intro m
    filter_upwards [eventually_gt_atTop m] with l hl
    rw [hT, ray_arg, around_eq Complex.I_im]
    exact ha.2 v hu _ _ (hmono hl) ⟨l, le_rfl⟩
  have hpR : ∀ m, pointR R v (R.T v m) =
      (Passage.ray hWin Complex.I v 1 0).pos (Ray.endTime Vw v m) := by
    intro m
    have hm : Ray.live Vw v (Ray.endTime Vw v m) := ⟨m, le_rfl⟩
    rw [hT, pointR_live hr hu hm, ray_position, around_eq Complex.I_im]
  have hI := passage_I v
  have hTl : Tendsto (Ray.endTime Vw v) atTop (late (Passage.ray hWin Complex.I v 1 0).I) := by
    rw [hI]
    exact end_late hu
  have fwd : ∀ i : ℤ, (Passage.ray hWin Complex.I v 1 0).terminalIndex y i →
      indexTest R A v i := by
    intro i hi
    unfold indexTest
    rw [hx]
    filter_upwards [hTl.eventually hi.2] with m hm
    rw [hpR m]
    exact (hm.2.comp hTl).congr' (hAeq m).symm
  refine ⟨fun h => ?_, fwd j⟩
  obtain ⟨j', hj'⟩ := exists_index hex hu hg hl
  have h' := fwd j' hj'
  unfold indexTest at h h'
  obtain ⟨m, h1, h2⟩ := (h.and h').exists
  have h3 := add_left_cancel (tendsto_nhds_unique h1 h2)
  have h4 := mul_right_cancel₀ (show fullTurn ≠ 0 by unfold fullTurn; positivity) h3
  have h5 : j = j' := by exact_mod_cast h4
  rw [h5]
  exact hj'

/-! ### The integer of the landing is a function of the curves and of the first lift -/

/-- The number of turns in the driving lift at the first window exit. -/
def num (v : Ray) : ℤ := ⌊(v (jn 0)).U (tT v 0) / fullTurn⌋

theorem landIdx_iff (hex : Exhausts Vw (exhauster Vw)) (hr : correct Vw R) (ha : angles Vw A)
    (hv : FineRay v) (hev : dseq v ∈ event) (j : ℤ) :
    LandIdx Complex.I v j ↔ indexTest R A v j := by
  obtain ⟨y, -, hl, -⟩ := mem_near hex hv.good hev
  refine ⟨fun h => (test_iff hex hr ha hv.use hv.good hl j).2 (h y hl), fun h y' hl' => ?_⟩
  exact (test_iff hex hr ha hv.use hv.good hl' j).1 h

theorem landIdx_same (hex : Exhausts Vw (exhauster Vw)) (hv : FineRay v) (hw : FineRay w)
    (h : dseq v = dseq w) (hev : dseq v ∈ event) {k : ℤ}
    (hk : LandIdx Complex.I v (k + num v)) : LandIdx Complex.I w (k + num w) := by
  obtain ⟨y, -, hl, -⟩ := mem_near hex hv.good hev
  obtain ⟨hlive, d, hlog, hU⟩ := same_rays hex hv hw h hev
  have hj := same_index hex hv hw h hev hlive hlog (hk y hl)
  have hnum : num w = num v + d := by
    have hT := (same_stage hex hv.good hw.good h 0).1
    unfold num
    rw [← hT, hU, add_div, mul_div_assoc, div_self (show fullTurn ≠ 0 by
      unfold fullTurn; positivity), mul_one, Int.floor_add_intCast]
  have e : k + num v + d = k + num w := by rw [hnum]; ring
  rw [e] at hj
  intro y' hl'
  have h1 := pos_tendsto Complex.I_im hw.use hl'
  have h2 := hj.1
  rw [passage_I] at h2
  have := late_nb hw.use.1.1 hw.use.1.2.1
  have e2 : y' = y := by exact_mod_cast tendsto_nhds_unique h1 h2
  rw [e2]
  exact hj

/-! ### Codes of rays -/

abbrev Code := ℕ → RayPath

def dec (c : Code) : Ray := fun n => rayDecode (c n)

def enc (v : Ray) : Code := fun n => rayCode (v n)

theorem measurable_dec : Measurable dec :=
  measurable_pi_iff.2 fun n => measurable_rayDecode.comp (measurable_pi_apply n)

theorem measurable_enc : Measurable enc :=
  measurable_pi_iff.2 fun n => measurable_rayCode.comp (measurable_pi_apply n)

theorem dec_enc (hg : GoodRay v) : dec (enc v) = v := by
  funext n
  exact rayDecode_rayCode ⟨(hg.reg n).1.1.1, (hg.reg n).1.1.2, (hg.reg n).1.2⟩

theorem measurable_num_dec : Measurable fun c : Code => num (dec c) := by
  have h : Measurable fun s : RayPath =>
      (rayDecode s).U ((rayDecode s).exitTime (Wn 0)) := by
    have h1 : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
    exact h1.comp (measurable_fst.prodMk (measurable_exitD (Wn 0)))
  exact Int.measurable_floor.comp ((h.comp (measurable_pi_apply (jn 0))).div_const _)

theorem measurableSet_test (hr : correct Vw R) (ha : angles Vw A) (k : ℤ) :
    MeasurableSet {c : Code | indexTest R A (dec c) (k + num (dec c))} := by
  have h : ∀ j : ℤ, MeasurableSet {v : Ray | indexTest R A v j} := by
    intro j
    have hT (m) : Measurable fun v : Ray => R.T v m := (measurable_pi_apply m).comp hr.1
    have hp (f : Ray → ℝ) (hf : Measurable f) : Measurable fun v => pointR R v (f v) :=
      ((hr.2.1.comp (measurable_id.prodMk hf)).cexp).add_const _
    have hxr : Measurable fun v : Ray => xR R v := by
      have h (m) : Measurable fun v => (pointR R v (R.T v m)).re :=
        Complex.measurable_re.comp (hp _ (hT m))
      exact (StronglyMeasurable.limUnder fun m => (h m).stronglyMeasurable).measurable
    have hxc : Measurable fun v : Ray => (xR R v : ℂ) := Complex.measurable_ofReal.comp hxr
    have h (m) : MeasurableSet {v : Ray | Tendsto (fun l => A (v, R.T v m, R.T v l)) atTop
        (𝓝 (((xR R v : ℂ) - pointR R v (R.T v m)).arg + (j:ℝ)*fullTurn))} :=
      measurableSet_tendsto_fun
        (fun l => ha.1.comp (measurable_id.prodMk ((hT m).prodMk (hT l))))
        ((Complex.measurable_arg.comp (hxc.sub (hp _ (hT m)))).add_const _)
    unfold indexTest
    simp only [eventually_atTop]
    exact measurableSet_setOfPred.2 (Measurable.exists fun N => Measurable.forall fun m =>
      Measurable.imp measurable_const (measurableSet_setOfPred.1 (h m)))
  have e : {c : Code | indexTest R A (dec c) (k + num (dec c))} =
      ⋃ n : ℤ, {c | num (dec c) = n} ∩ dec ⁻¹' {v | indexTest R A v (k + n)} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (measurable_num_dec (measurableSet_singleton n)).inter (measurable_dec (h (k + n)))

/-- **Lusin**: on a full set, the integer minus the first lift is a function of the curves. -/
theorem separate {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (hex : Exhausts Vw (exhauster Vw)) (hr : correct Vw R) (ha : angles Vw A)
    (M : Measure (Ray × Y)) (hM : ∀ᵐ x ∂M, FineRay x.1) (k : ℤ) :
    ∃ B : Set (ℕ → Curve), MeasurableSet B ∧ ∀ᵐ x ∂M, dseq x.1 ∈ event →
      (LandIdx Complex.I x.1 (k + num x.1) ↔ dseq x.1 ∈ B) := by
  obtain ⟨G, hGsub, hGm, hGae⟩ : ∃ G : Set (Ray × Y), G ⊆ {x | FineRay x.1} ∧ MeasurableSet G ∧
      ∀ᵐ x ∂M, x ∈ G := by
    have h0 : M {x | FineRay x.1}ᶜ = 0 := hM
    refine ⟨(toMeasurable M {x | FineRay x.1}ᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · exact compl_subset_comm.1 (subset_toMeasurable _ _)
    · refine compl_mem_ae_iff.2 ?_
      rw [measure_toMeasurable]
      exact h0
  have hpair : Measurable fun q : Code × Y => (dec q.1, q.2) :=
    (measurable_dec.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable fun q : Code × Y => dseq (dec q.1) :=
    measurable_dseq.comp (measurable_dec.comp measurable_fst)
  let base : Set (Code × Y) := (fun q => (dec q.1, q.2)) ⁻¹' G ∩
    (fun q => dseq (dec q.1)) ⁻¹' event
  let T : Set (Code × Y) := (fun q => q.1) ⁻¹' {c | indexTest R A (dec c) (k + num (dec c))}
  have hbase : MeasurableSet base := (hpair hGm).inter (hf measurableSet_event)
  have hT : MeasurableSet T := measurable_fst (measurableSet_test hr ha k)
  have h1 := (hbase.inter hT).analyticSet_image hf
  have h2 := (hbase.diff hT).analyticSet_image hf
  have hd : Disjoint ((fun q : Code × Y => dseq (dec q.1)) '' (base ∩ T))
      ((fun q : Code × Y => dseq (dec q.1)) '' (base \ T)) := by
    refine Set.disjoint_left.2 ?_
    rintro d ⟨c, ⟨⟨hcG, hcE⟩, hcT⟩, rfl⟩ ⟨c', ⟨⟨hcG', hcE'⟩, hcT'⟩, he⟩
    have hv : FineRay (dec c.1) := hGsub hcG
    have hw : FineRay (dec c'.1) := hGsub hcG'
    have hl : LandIdx Complex.I (dec c.1) (k + num (dec c.1)) :=
      (landIdx_iff hex hr ha hv hcE _).2 hcT
    have hl' := landIdx_same hex hv hw he.symm hcE hl
    exact hcT' ((landIdx_iff hex hr ha hw hcE' _).1 hl')
  obtain ⟨B, hB1, hB2, hBm⟩ := h1.measurablySeparable h2 hd
  refine ⟨B, hBm, ?_⟩
  filter_upwards [hGae, hM] with x hxG hv hev
  have hde : dec (enc x.1) = x.1 := dec_enc hv.good
  have hc : (enc x.1, x.2) ∈ base := ⟨by show (dec (enc x.1), x.2) ∈ G; rwa [hde],
    by show dseq (dec (enc x.1)) ∈ event; rwa [hde]⟩
  rw [landIdx_iff hex hr ha hv hev]
  constructor
  · intro ht
    refine hB1 ⟨(enc x.1, x.2), ⟨hc, ?_⟩, by show dseq (dec (enc x.1)) = _; rw [hde]⟩
    show indexTest R A (dec (enc x.1)) (k + num (dec (enc x.1)))
    rwa [hde]
  · intro hB
    by_contra ht
    refine Set.disjoint_left.1 hB2 ⟨(enc x.1, x.2), ⟨hc, ?_⟩,
      by show dseq (dec (enc x.1)) = _; rw [hde]⟩ hB
    show ¬ indexTest R A (dec (enc x.1)) (k + num (dec (enc x.1)))
    rwa [hde]

end IGBlueprint.Lib.N78_1
