import IGBlueprint.Lib.N29_4SurvivingMean
import IGBlueprint.Lib.N29_4LocalDriven
import IGBlueprint.Lib.N29_4CapacityLoewner
import QuantumZipper.Proofs.Zipper.F1Side
import QuantumZipper.Proofs.Loewner.ForwardFlow

/-! Deterministic facts about one valid driven half path up to a fixed time: a
continuous local driver, continuity of the force mean, and formulas reading the
argument branch and the driver from the path up to that time. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_8
open IGBlueprint InteractingSLE QuantumZipper IGBlueprint.Lib.N29_4

variable {a : HalfPath}

/-- The driving function agrees up to a time with a globally continuous one. -/
theorem local_driver (ha : a.valid) {V : ℝ≥0 → ℝ} (hd : a.driven V) (T : ℝ≥0) :
    ∃ w : ℝ≥0 → ℝ, Continuous w ∧ w 0 = 0 ∧ (∀ t ≤ T, V t = w (a.cap t)) ∧
      ∀ t ≤ T, a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) := by
  obtain ⟨h0, ⟨c, hc, hVc⟩, _⟩ := id hd
  have hmono := (n29_3 a ha).2.2.2.1
  refine ⟨fun s => c (min s (a.cap T)), ?_, ?_, ?_, ?_⟩
  · refine hc.comp_continuous (continuous_id.min continuous_const) fun s => ?_
    obtain ⟨u, _, hu⟩ := cap_range_Icc ha (min_le_right s (a.cap T))
    exact ⟨u, hu⟩
  · have h1 : V 0 = c (a.cap 0) := congrFun hVc 0
    rw [(n29_3 a ha).2.1, h0] at h1
    change c (min 0 (a.cap T)) = 0
    rw [min_eq_left zero_le]
    exact h1.symm
  · intro t ht
    change V t = c (min (a.cap t) (a.cap T))
    rw [min_eq_left (hmono ht)]
    exact congrFun hVc t
  · intro t ht
    rw [exterior_eq_fill ha, ← clamped_hull_of_driven ha hd hc hVc T ht]

/-- The normalized actual map is the forward map plus the driver. -/
theorem map_eq_at (ha : a.valid) {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {t : ℝ≥0}
    (hK : a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t)) :
    EqOn (a.g t) (fun z => fwdMap (fun r : ℝ => w r.toNNReal) (a.cap t) z+w (a.cap t))
      (a.exterior t) := by
  have hk := hK
  rw [exterior_eq_fill ha] at hk
  have hk' : fillH (a.track t) = fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) := by
    ext z
    by_cases hz : z ∈ H
    · have h := Set.ext_iff.1 hk z
      simp only [Set.mem_sdiff,hz,true_and] at h
      exact not_iff_not.mp h
    · exact iff_of_false (fun h => hz h.1) (fun h => hz h.1)
  have hg := isMapOut_fwdMap (hw.comp continuous_real_toNNReal) (by simpa using hw0)
    (a.cap t).coe_nonneg
  change IsMapOut (fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t))
    (fun z => fwdMap (fun r : ℝ => w r.toNNReal) (a.cap t) z+(w ((a.cap t : ℝ).toNNReal):ℂ)) at hg
  rw [Real.toNNReal_coe,←hk'] at hg
  rw [exterior_eq_fill ha]
  exact IsMapOut.eqOn (prefix_hull ha t) (actual_mapOut ha t) hg

/-- The argument branch is the Loewner logarithmic winding, using the driver only
up to the time considered. -/
theorem arg_eq_log (ha : a.valid) {w : ℝ≥0 → ℝ} (hW : Continuous w) (hW0 : w 0 = 0) (T : ℝ≥0)
    (hK : ∀ t ≤ T, a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t))
    {z : ℂ} (hz : z ∈ a.exterior T) :
    a.argDeriv T z = (logDerivFwd (fun r : ℝ => w r.toNNReal) (a.cap T) z).im := by
  let v := fun r : ℝ => w r.toNNReal
  have hv : Continuous v := hW.comp continuous_real_toNNReal
  have hder (t : ℝ≥0) (ht : t ≤ T) (u : ℂ) (hu : u ∈ a.exterior t) :
      deriv (a.g t) u = deriv (fwdMap v (a.cap t)) u := by
    have he := map_eq_at ha hW hW0 (hK t ht)
    have hef : a.g t =ᶠ[𝓝 u] fun z => fwdMap v (a.cap t) z+(w (a.cap t):ℂ) := by
      filter_upwards [(exterior_open ha t).mem_nhds hu] with z hz
      exact he hz
    rw [hef.deriv_eq]
    have hu' : u ∈ H \ fwdHull v (a.cap t) := by exact (hK t ht) ▸ hu
    exact ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hv (a.cap t).coe_nonneg).differentiableAt
      ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hv (a.cap t).coe_nonneg).mem_nhds hu')).hasDerivAt.add_const _ |>.deriv
  have hspec (t : ℝ≥0) (ht : t ≤ T) (u : ℂ) (hu : u ∈ a.exterior t) :
      ArgOf (logDerivFwd v (a.cap t) u).im (deriv (a.g t) u) := by
    have h := (isDerivLog_fwdMap hv (a.cap t).coe_nonneg).2 u ((hK t ht) ▸ hu)
    rw [hder t ht u hu,←h]
    refine ⟨exp_ne_zero _,?_⟩
    rw [norm_exp,cis,exp_mul_I,ofReal_exp]
    exact exp_eq_exp_re_mul_sin_add_cos _
  have hphase (t : ℝ≥0) (ht : t ≤ T) (u : ℂ) (hu : u ∈ a.exterior t) :
      Circle.exp (a.argDeriv t u) = Circle.exp (logDerivFwd v (a.cap t) u).im := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    have h1 := (actual_arg_spec ha t).1.2 u hu
    have h2 := hspec t ht u hu
    exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h1.1 : (‖deriv (a.g t) u‖:ℂ) ≠ 0) (h1.2.symm.trans h2.2)
  obtain ⟨R,hR⟩ := (prefix_hull ha T).2.1.subset_closedBall (0:ℂ)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r := 8*R'+3
  have hr : 8*R' < r := by dsimp [r]; linarith
  let u := (r:ℂ)*I
  have hrad (t : ℝ≥0) (ht : t ≤ T) : fillH (a.track t) ⊆ closedBall 0 R' :=
    (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have hu : u ∈ a.exterior T := highBump_survives ha hR' (hrad T le_rfl) (by dsimp [r]; linarith) le_rfl (mem_closedBall_self zero_le_one)
  have hanchorC : Continuous (fun t : Iic T => a.argDeriv t.1 u) :=
    (high_read_continuous ha hR' (hrad T le_rfl) hr).2.domRestrict
  have hlogC : Continuous (fun t : Iic T => (logDerivFwd v (a.cap t.1) u).im) := by
    have hh := Ito.continuousOn_logDerivFwd hv (a.cap T).coe_nonneg (by exact (hK T le_rfl) ▸ hu)
    exact continuous_im.comp (hh.comp_continuous (NNReal.continuous_coe.comp ((n29_3 a ha).2.2.1.comp continuous_subtype_val))
      (fun t => ⟨(a.cap t.1).coe_nonneg,by exact_mod_cast (n29_3 a ha).2.2.2.1 t.2⟩))
  have ht0 : a.argDeriv 0 u = (logDerivFwd v (a.cap 0) u).im := by
    have harg := high_arg_eq ha 0 hR' (hrad 0 zero_le) hr
    rw [(n29_3 a ha).2.1]
    simp only [NNReal.coe_zero,logDerivFwd,intervalIntegral.integral_same,neg_zero,zero_im]
    rw [harg]
    have hz := (exterior_antitone ha zero_le hu).1
    have he : a.g 0 =ᶠ[𝓝 u] id := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with z hz
      exact actual_map_zero ha hz
    rw [he.deriv_eq,deriv_id,arg_one]
  letI : PreconnectedSpace (Iic T) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Iic
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hanchorC hlogC
    (funext fun t : Iic T => hphase t.1 t.2 u (exterior_antitone ha t.2 hu)) ⟨0,by simp⟩ ht0
  have hanchor := congrFun heq ⟨T,by simp⟩
  have hconn : IsPreconnected (a.exterior T) := by
    rw [exterior_eq_fill ha]
    exact HalfPlaneSep.isPreconnected_H_diff_fillH (N29_3.isCompact_image ha.1 T).isClosed (N29_3.isCompact_image ha.1 T).isBounded
  letI : PreconnectedSpace (a.exterior T) := isPreconnected_iff_preconnectedSpace.mp hconn
  have heq' := Circle.isCoveringMap_exp.eq_of_comp_eq (actual_arg_spec ha T).1.1.domRestrict
    ((continuous_im.comp_continuousOn ((continuousOn_liveLog hv).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨(a.cap T).coe_nonneg,by exact (hK T le_rfl) ▸ hy⟩))).domRestrict)
    (funext fun u : a.exterior T => hphase T le_rfl u.1 u.2) ⟨u,hu⟩ hanchor
  exact congrFun heq' ⟨z,hz⟩

/-- At a surviving point the argument branch is continuous in time. -/
theorem arg_continuous (ha : a.valid) {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) (T : ℝ≥0)
    (hK : ∀ t ≤ T, a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t))
    {z : ℂ} (hz : z ∈ a.exterior T) : ContinuousOn (fun t => a.argDeriv t z) (Iic T) := by
  have hv : Continuous (fun r : ℝ => w r.toNNReal) := hw.comp continuous_real_toNNReal
  have hlog : Continuous (fun t : Iic T =>
      (logDerivFwd (fun r : ℝ => w r.toNNReal) (a.cap t.1) z).im) := by
    have hh := Ito.continuousOn_logDerivFwd hv (a.cap T).coe_nonneg (by exact (hK T le_rfl) ▸ hz)
    exact continuous_im.comp (hh.comp_continuous (NNReal.continuous_coe.comp
      ((n29_3 a ha).2.2.1.comp continuous_subtype_val))
      (fun t => ⟨(a.cap t.1).coe_nonneg,by exact_mod_cast (n29_3 a ha).2.2.2.1 t.2⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  refine hlog.congr fun t => ?_
  exact (arg_eq_log ha hw hw0 t.1 (fun s hs => hK s (hs.trans t.2))
    (exterior_antitone ha t.2 hz)).symm

/-- Joint continuity of the force mean up to a time, for marks on their own sides. -/
theorem force_continuous (ha : a.valid) {w : ℝ≥0 → ℝ} (hW : Continuous w) (hW0 : w 0 = 0)
    (T : ℝ≥0)
    (hK : ∀ t ≤ T, a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t))
    (q : ℝ) (wd : Word)
    (hm : ∀ s : Side, ∀ i : Fin (wd.atSide s).length, 0 ≤ s.sign*((wd.atSide s).get i).1)
    (b : ℝ) :
    Continuous (fun p : Iic T × a.exterior T =>
      a.forceMean q wd b p.1 (w (a.cap p.1)) 0 p.2) := by
  let u := fun (p : Iic T × a.exterior T) => (p.1 : ℝ≥0)
  let z := fun (p : Iic T × a.exterior T) => (p.2 : ℂ)
  have hu : Continuous u := continuous_subtype_val.comp continuous_fst
  have hz : Continuous z := continuous_subtype_val.comp continuous_snd
  have hg := (actual_joint_read ha T).1
  have hc : Continuous (fun p => (a.cap (u p) : ℝ)) :=
    NNReal.continuous_coe.comp ((n29_3 a ha).2.2.1.comp hu)
  have hv : ∀ p : Iic T × a.exterior T, z p ∈ a.exterior (u p) :=
    fun p => exterior_antitone ha p.1.2 p.2.2
  have harg (v : (Iic T × a.exterior T) → ℝ) (hvc : Continuous v) :
      Continuous (fun p => (a.g (u p) (z p)-(v p:ℂ)).arg) := by
    apply continuousOn_arg.comp_continuous (hg.sub (continuous_ofReal.comp hvc))
    intro p
    have hG := (actual_mapOut ha (u p)).1.2.mapsTo (by rw [←exterior_eq_fill ha]; exact hv p : z p ∈ H \ fillH (a.track (u p)))
    exact Or.inr (by simpa using (ne_of_gt (show 0 < (a.g (u p) (z p)).im from hG)))
  have hsum (s : Side) : Continuous (fun p => a.weightedArgs wd s (u p) (a.g (u p) (z p))) := by
    unfold HalfPath.weightedArgs
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (harg _ ((mark_continuous ha (hm s i)).comp hu))
  have hlog : Continuous (fun p => a.argDeriv (u p) (z p)) := by
    have hL := (continuousOn_liveLog (hW.comp continuous_real_toNNReal)).comp_continuous (hc.prodMk hz)
      (fun p => ⟨(a.cap (u p)).coe_nonneg,by exact (hK (u p) p.1.2) ▸ hv p⟩)
    exact (continuous_im.comp hL).congr fun p =>
      (arg_eq_log ha hW hW0 (u p) (fun s hs => hK s (hs.trans p.1.2)) (hv p)).symm
  have hD := harg (fun p => w (a.cap (u p))) (hW.comp ((n29_3 a ha).2.2.1.comp hu))
  have hres : Continuous (fun p : Iic T × a.exterior T => b - (Real.sqrt q)⁻¹ *
      (2*(a.g (u p) (z p)-(w (a.cap (u p)):ℂ)).arg +
        (a.weightedArgs wd .left (u p) (a.g (u p) (z p)) + a.weightedArgs wd .right (u p) (a.g (u p) (z p)))) -
      chi q * a.argDeriv (u p) (z p)) :=
    (continuous_const.sub (continuous_const.mul ((continuous_const.mul hD).add ((hsum .left).add (hsum .right))))).sub
      (continuous_const.mul hlog)
  simpa [HalfPath.forceMean,u,z] using hres

/-- The tested force mean is continuous in time while the test survives. -/
theorem test_continuous (ha : a.valid) {V : ℝ≥0 → ℝ} (hd : a.driven V) (q : ℝ) (wd : Word)
    (hm : ∀ s : Side, ∀ i : Fin (wd.atSide s).length, 0 ≤ s.sign*((wd.atSide s).get i).1)
    (b : ℝ) (T : ℝ≥0) (φ : HTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ a.exterior T) :
    ContinuousOn (fun t => ∫ z, a.forceMean q wd b t (V t) 0 z * φ z) (Iic T) := by
  obtain ⟨w, hw, hw0, hVw, hK⟩ := local_driver ha hd T
  let f := fun (t : ℝ≥0) (z : ℂ) => a.forceMean q wd b t (w (a.cap t)) 0 z * φ z
  have hC : Continuous (fun p : Iic T × a.exterior T => f p.1 p.2) :=
    (force_continuous ha hw hw0 T hK q wd hm b).mul
      (φ.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hc := continuous_restrict_second (A := Iic T) (K := tsupport (φ : ℂ → ℝ))
    (E := a.exterior T) (f := fun t z => f t z) hφ hC
  have h := compact_test_integral φ.hasCompactSupport hc
    (fun t z hz => by simp [f,image_eq_zero_of_notMem_tsupport hz])
  refine h.congr fun t ht => ?_
  simp only [f, hVw t ht]

/-- The argument branch is read from the derivatives at finitely many earlier
times. -/
theorem arg_sum (ha : a.valid) {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) (s : ℝ≥0)
    (hK : ∀ t ≤ s, a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t))
    {z : ℂ} (hz : z ∈ a.exterior s) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
      (deriv (a.g (s*(((k+1 : ℕ) : ℝ≥0)/((n+1 : ℕ) : ℝ≥0)))) z /
        deriv (a.g (s*((k : ℝ≥0)/((n+1 : ℕ) : ℝ≥0)))) z).arg) atTop
      (𝓝 (a.argDeriv s z)) := by
  let A := fun t : ℝ≥0 => a.argDeriv t z
  have hA : ContinuousOn A (Iic s) := arg_continuous ha hw hw0 s hK hz
  have hcomp : IsCompact (Iic s) := by
    rw [←show Icc (0:ℝ≥0) s = Iic s from by ext t; simp]
    exact isCompact_Icc
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hcomp.uniformContinuousOn_of_continuous hA) Real.pi Real.pi_pos
  have hsmall : ∀ᶠ n : ℕ in atTop, (s : ℝ)/((n : ℝ)+1) < δ := by
    have h : Tendsto (fun n : ℕ => (s : ℝ)*(1/((n : ℝ)+1))) atTop (𝓝 ((s : ℝ)*0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const hδ] with n hn
    rwa [mul_one_div] at hn
  have h0 : A 0 = 0 := by
    have h := arg_eq_log ha hw hw0 0 (fun t ht => hK t (ht.trans zero_le))
      (exterior_antitone ha zero_le hz)
    change a.argDeriv 0 z = 0
    rw [h, (n29_3 a ha).2.1]
    simp [logDerivFwd]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hsmall] with n hn
  let u := fun k : ℕ => s*((k : ℝ≥0)/((n+1 : ℕ) : ℝ≥0))
  have hn0 : ((n+1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  have hule : ∀ k ≤ n+1, u k ≤ s := by
    intro k hk
    refine mul_le_of_le_one_right zero_le ?_
    exact div_le_one_of_le₀ (by exact_mod_cast hk) zero_le
  have hstep : ∀ k ∈ Finset.range (n+1),
      (deriv (a.g (u (k+1))) z / deriv (a.g (u k)) z).arg = A (u (k+1)) - A (u k) := by
    intro k hk
    have hk' : k < n+1 := Finset.mem_range.1 hk
    have h1 := hule (k+1) (by omega)
    have h2 := hule k (by omega)
    have hd : dist (u (k+1)) (u k) < δ := by
      rw [NNReal.dist_eq]
      have he : (u (k+1) : ℝ) - u k = (s : ℝ)/((n : ℝ)+1) := by
        simp only [u]
        push_cast
        ring
      rw [he, abs_of_nonneg (by positivity)]
      exact hn
    have hA' := hunif _ h1 _ h2 hd
    rw [Real.dist_eq, abs_lt] at hA'
    have z1 := (actual_arg_spec ha (u (k+1))).1.2 z (exterior_antitone ha h1 hz)
    have z0 := (actual_arg_spec ha (u k)).1.2 z (exterior_antitone ha h2 hz)
    have hr : 0 < ‖deriv (a.g (u (k+1))) z‖ / ‖deriv (a.g (u k)) z‖ :=
      div_pos (norm_pos_iff.2 z1.1) (norm_pos_iff.2 z0.1)
    have hq : deriv (a.g (u (k+1))) z / deriv (a.g (u k)) z =
        ((‖deriv (a.g (u (k+1))) z‖ / ‖deriv (a.g (u k)) z‖ : ℝ) : ℂ) *
          (Complex.cos ((A (u (k+1)) - A (u k) : ℝ)) +
            Complex.sin ((A (u (k+1)) - A (u k) : ℝ)) * I) := by
      rw [←exp_mul_I]
      conv_lhs => rw [z1.2, z0.2]
      rw [cis, cis, ofReal_sub, sub_mul, Complex.exp_sub, ofReal_div]
      simp only [A]
      ring
    rw [hq, arg_real_mul _ hr, arg_cos_add_sin_mul_I ⟨hA'.1, hA'.2.le⟩]
  have hsum : ∑ k ∈ Finset.range (n+1),
      (deriv (a.g (u (k+1))) z / deriv (a.g (u k)) z).arg = A s := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => A (u k))]
    have e1 : u (n+1) = s := by simp only [u, div_self hn0, mul_one]
    have e0 : u 0 = 0 := by simp [u]
    rw [e1, e0, h0, sub_zero]
  exact hsum.symm

/-- The driver at a positive time is read from the maps at earlier times. -/
theorem driver_limit (ha : a.valid) (hs : StrictMono a.cap) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (hw0 : w 0 = 0) {s : ℝ≥0} (hs0 : 0 < s)
    (hK : ∀ t ≤ s, a.exterior t = H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t))
    {z : ℂ} (hz : z ∈ a.exterior s) :
    Tendsto (fun n : ℕ => (a.g s z - 2*(((a.cap s : ℝ) - a.cap (s*(1-((n : ℝ≥0)+2)⁻¹)) : ℝ) : ℂ)/
      (a.g s z - a.g (s*(1-((n : ℝ≥0)+2)⁻¹)) z)).re) atTop (𝓝 (w (a.cap s))) := by
  let v := fun r : ℝ => w r.toNNReal
  let C : ℝ := a.cap s
  have hC0 : 0 ≤ C := (a.cap s).coe_nonneg
  have hz' : z ∈ H \ fwdHull v C := (hK s le_rfl) ▸ hz
  obtain ⟨y, hy⟩ := exists_isForwardSol_of_not_mem_fwdHull hC0 hz'.1 hz'.2
  have hy0 : ∀ r ∈ Icc (0 : ℝ) C, y r ≠ 0 := fun r hr => (hy.2 r hr).1
  have hf : ContinuousOn (fun r => (2 : ℂ)/y r) (Icc 0 C) :=
    continuousOn_const.div hy.1 hy0
  have hint : ∀ r ∈ Icc (0 : ℝ) C, IntervalIntegrable (fun r => (2 : ℂ)/y r) volume 0 r := by
    intro r hr
    refine ContinuousOn.intervalIntegrable (hf.mono ?_)
    rw [uIcc_of_le hr.1]
    exact Icc_subset_Icc_right hr.2
  let u := fun n : ℕ => s*(1-((n : ℝ≥0)+2)⁻¹)
  have hlt1 : ∀ n : ℕ, (1 : ℝ≥0)-((n : ℝ≥0)+2)⁻¹ < 1 := fun n =>
    tsub_lt_self zero_lt_one (by positivity)
  have hu : ∀ n, u n < s := fun n => mul_lt_of_lt_one_right hs0 (hlt1 n)
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0)+2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (((n+2 : ℕ) : ℝ≥0))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa using h
  have hut : Tendsto u atTop (𝓝 s) := by
    have h := (tendsto_const_nhds (x := s)).mul
      ((tendsto_const_nhds (x := (1 : ℝ≥0))).sub hinv)
    simpa using h
  let r := fun n => (a.cap (u n) : ℝ)
  have hr : ∀ n, r n ∈ Icc (0 : ℝ) C := fun n =>
    ⟨(a.cap (u n)).coe_nonneg, by exact_mod_cast (hs (hu n)).le⟩
  have hrlt : ∀ n, r n < C := fun n => by exact_mod_cast hs (hu n)
  have hrt : Tendsto r atTop (𝓝 C) :=
    (NNReal.continuous_coe.tendsto _).comp (((n29_3 a ha).2.2.1.tendsto s).comp hut)
  have hg : ∀ t ≤ s, a.g t z = z + ∫ x in (0 : ℝ)..(a.cap t : ℝ), (2 : ℂ)/y x := by
    intro t ht
    have hct : (a.cap t : ℝ) ∈ Icc (0 : ℝ) C :=
      ⟨(a.cap t).coe_nonneg, by exact_mod_cast hs.monotone ht⟩
    have h1 := map_eq_at ha hw hw0 (hK t ht) (exterior_antitone ha ht hz)
    have h2 : fwdMap v (a.cap t) z = y (a.cap t) := fwdMap_eq_of_isForwardSol (hw.comp continuous_real_toNNReal) hy hct
    have h3 := (hy.2 (a.cap t) hct).2
    have h4 : v (a.cap t) = w (a.cap t) := by simp only [v, Real.toNNReal_coe]
    change a.g t z = fwdMap v (a.cap t) z + (w (a.cap t) : ℂ) at h1
    rw [h1, h2, h3, h4]
    ring
  have hslope : Tendsto (fun n => (a.g s z - a.g (u n) z)/(((C - r n : ℝ)) : ℂ)) atTop
      (𝓝 (2/y C)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcw := hf C ⟨hC0, le_rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcw (ε/2) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.1 hrt) δ hδ] with n hn
    have hsub : a.g s z - a.g (u n) z = ∫ x in (r n)..C, (2 : ℂ)/y x := by
      rw [hg s le_rfl, hg (u n) (hu n).le, add_sub_add_left_eq_sub]
      exact intervalIntegral.integral_interval_sub_left (hint C ⟨hC0, le_rfl⟩) (hint _ (hr n))
    have hb : ‖∫ x in (r n)..C, ((2 : ℂ)/y x - 2/y C)‖ ≤ ε/2*|C - r n| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le (hrlt n).le] at hx
      have hx' : x ∈ Icc (0 : ℝ) C := ⟨(hr n).1.trans hx.1.le, hx.2⟩
      rw [←dist_eq_norm]
      refine (hball hx' ?_).le
      rw [Real.dist_eq] at hn ⊢
      refine lt_of_le_of_lt ?_ hn
      rw [abs_sub_comm x, abs_sub_comm (r n), abs_of_nonneg (by linarith [hx.2]),
        abs_of_nonneg (by linarith [hrlt n])]
      linarith [hx.1]
    have hii : IntervalIntegrable (fun r => (2 : ℂ)/y r) volume (r n) C :=
      (hint _ (hr n)).symm.trans (hint C ⟨hC0, le_rfl⟩)
    rw [intervalIntegral.integral_sub hii intervalIntegrable_const,
      intervalIntegral.integral_const, ←hsub, Complex.real_smul] at hb
    have hpos : 0 < C - r n := by linarith [hrlt n]
    have hne : (((C - r n : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [dist_eq_norm, div_sub' hne, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, div_lt_iff₀ hpos]
    rw [abs_of_pos hpos] at hb
    exact hb.trans_lt (by nlinarith)
  have hyC : y C ≠ 0 := hy0 C ⟨hC0, le_rfl⟩
  have h2 : (2 : ℂ)/y C ≠ 0 := div_ne_zero two_ne_zero hyC
  have hlim : Tendsto (fun n => a.g s z - 2/((a.g s z - a.g (u n) z)/(((C - r n : ℝ)) : ℂ))) atTop
      (𝓝 (a.g s z - 2/(2/y C))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div hslope h2)
  have hval : a.g s z - 2/(2/y C) = (w (a.cap s) : ℂ) := by
    have h1 := map_eq_at ha hw hw0 (hK s le_rfl) hz
    have h3 : fwdMap v C z = y C := fwdMap_eq_of_isForwardSol (hw.comp continuous_real_toNNReal) hy ⟨hC0, le_rfl⟩
    change a.g s z = fwdMap v C z + (w (a.cap s) : ℂ) at h1
    rw [div_div_cancel₀ two_ne_zero, h1, h3]
    ring
  rw [hval] at hlim
  have h := (Complex.continuous_re.tendsto _).comp hlim
  rw [ofReal_re] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, div_div_eq_mul_div]
  rfl

end IGBlueprint.Lib.N29_8
end
