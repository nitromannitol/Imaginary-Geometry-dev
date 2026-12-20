import IGBlueprint.Lib.N29_4OrdinaryStage
import IGBlueprint.Lib.N29_4JointRead
import IGBlueprint.Lib.N4_1LiveChart
import InteractingSLE.Foundations.Complex.DerivLog
import InteractingSLE.Spec.Ito.Loewner

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE QuantumZipper

/-- The canonical log has joint continuity on the open surviving flow. -/
theorem continuousOn_liveLog {W : ℝ → ℝ} (hW : Continuous W) :
    ContinuousOn (fun p : ℝ × ℂ => logDerivFwd W p.1 p.2) (Lib.N4_1.LiveFlow W) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  obtain ⟨-,S,hTS,v,hv⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).1 hz
  have hS : 0 ≤ S := ht.trans hTS.le
  obtain ⟨δ,hδ,hl⟩ := exists_two_mul_le_norm_of_isForwardSol hS hv
  have hr : 0 < ZhanGT4.aliveRad S δ := ZhanGT4.aliveRad_pos hδ
  have hc := ZhanGT4.continuousOn_logDerivFwd_aliveDisc hW hv hδ hl (t,z)
    ⟨⟨ht,hTS.le⟩,mem_ball_self hr⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  have ht' : ∀ᶠ p : ℝ × ℂ in 𝓝[Lib.N4_1.LiveFlow W] (t,z), p.1 < S :=
    ((continuous_fst.tendsto (t,z)).eventually (Iio_mem_nhds hTS)).filter_mono nhdsWithin_le_nhds
  have hz' : ∀ᶠ p : ℝ × ℂ in 𝓝[Lib.N4_1.LiveFlow W] (t,z), p.2 ∈ ball z (ZhanGT4.aliveRad S δ) :=
    ((continuous_snd.tendsto (t,z)).eventually (ball_mem_nhds z hr)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht',hz',self_mem_nhdsWithin] with p hp hz hq
  exact ⟨⟨hq.1,hp.le⟩,hz⟩

/-- The actual hydrodynamic map is the Loewner map plus the real driver. -/
theorem actual_map_eq_fwd {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : ∀ t, a.exterior t = H \ fwdHull (fun r : ℝ => W r.toNNReal) (a.cap t))
    (t : ℝ≥0) : EqOn (a.g t) (fun z => fwdMap (fun r : ℝ => W r.toNNReal) (a.cap t) z+W (a.cap t)) (a.exterior t) := by
  have hk := hK t
  rw [exterior_eq_fill ha] at hk
  have hk' : fillH (a.track t) = fwdHull (fun r : ℝ => W r.toNNReal) (a.cap t) := by
    ext z
    by_cases hz : z ∈ H
    · have h := Set.ext_iff.1 hk z
      simp only [Set.mem_sdiff,hz,true_and] at h
      exact not_iff_not.mp h
    · exact iff_of_false (fun h => hz h.1) (fun h => hz h.1)
  have hg := isMapOut_fwdMap (hW.comp continuous_real_toNNReal) (by simpa using hW0) (a.cap t).coe_nonneg
  change IsMapOut (fwdHull (fun r : ℝ => W r.toNNReal) (a.cap t)) (fun z => fwdMap (fun r : ℝ => W r.toNNReal) (a.cap t) z+(W ((a.cap t : ℝ).toNNReal):ℂ)) at hg
  rw [Real.toNNReal_coe,←hk'] at hg
  rw [exterior_eq_fill ha]
  exact IsMapOut.eqOn (prefix_hull ha t) (actual_mapOut ha t) hg

/-- The normalized argument of the actual derivative equals the canonical
Loewner logarithmic winding. Equality is first fixed at a common high
anchor in time, then extended by uniqueness of a continuous argument lift
on the connected surviving domain. -/
theorem actual_arg_eq_log {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : ∀ t, a.exterior t = H \ fwdHull (fun r : ℝ => W r.toNNReal) (a.cap t))
    (T : ℝ≥0) {z : ℂ} (hz : z ∈ a.exterior T) :
    a.argDeriv T z = (logDerivFwd (fun r : ℝ => W r.toNNReal) (a.cap T) z).im := by
  let w := fun r : ℝ => W r.toNNReal
  have hw : Continuous w := hW.comp continuous_real_toNNReal
  have hder (t : ℝ≥0) (u : ℂ) (hu : u ∈ a.exterior t) :
      deriv (a.g t) u = deriv (fwdMap w (a.cap t)) u := by
    have he := actual_map_eq_fwd ha hW hW0 hK t
    have hef : a.g t =ᶠ[𝓝 u] fun z => fwdMap w (a.cap t) z+(W (a.cap t):ℂ) := by
      filter_upwards [(exterior_open ha t).mem_nhds hu] with z hz
      exact he hz
    rw [hef.deriv_eq]
    have hu' : u ∈ H \ fwdHull w (a.cap t) := by exact (hK t) ▸ hu
    exact ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hw (a.cap t).coe_nonneg).differentiableAt
      ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hw (a.cap t).coe_nonneg).mem_nhds hu')).hasDerivAt.add_const _ |>.deriv
  have hspec (t : ℝ≥0) (u : ℂ) (hu : u ∈ a.exterior t) :
      ArgOf (logDerivFwd w (a.cap t) u).im (deriv (a.g t) u) := by
    have h := (isDerivLog_fwdMap hw (a.cap t).coe_nonneg).2 u ((hK t) ▸ hu)
    rw [hder t u hu,←h]
    refine ⟨exp_ne_zero _,?_⟩
    rw [norm_exp,cis,exp_mul_I,ofReal_exp]
    exact exp_eq_exp_re_mul_sin_add_cos _
  have hphase (t : ℝ≥0) (u : ℂ) (hu : u ∈ a.exterior t) :
      Circle.exp (a.argDeriv t u) = Circle.exp (logDerivFwd w (a.cap t) u).im := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    have h1 := (actual_arg_spec ha t).1.2 u hu
    have h2 := hspec t u hu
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
  have hlogC : Continuous (fun t : Iic T => (logDerivFwd w (a.cap t.1) u).im) := by
    have hh := Ito.continuousOn_logDerivFwd hw (a.cap T).coe_nonneg (by exact (hK T) ▸ hu)
    exact continuous_im.comp (hh.comp_continuous (NNReal.continuous_coe.comp ((n29_3 a ha).2.2.1.comp continuous_subtype_val))
      (fun t => ⟨(a.cap t.1).coe_nonneg,by exact_mod_cast (n29_3 a ha).2.2.2.1 t.2⟩))
  have ht0 : a.argDeriv 0 u = (logDerivFwd w (a.cap 0) u).im := by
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
    (funext fun t : Iic T => hphase t.1 u (exterior_antitone ha t.2 hu)) ⟨0,by simp⟩ ht0
  have hanchor := congrFun heq ⟨T,by simp⟩
  have hconn : IsPreconnected (a.exterior T) := by
    rw [exterior_eq_fill ha]
    exact HalfPlaneSep.isPreconnected_H_diff_fillH (N29_3.isCompact_image ha.1 T).isClosed (N29_3.isCompact_image ha.1 T).isBounded
  letI : PreconnectedSpace (a.exterior T) := isPreconnected_iff_preconnectedSpace.mp hconn
  have heq' := Circle.isCoveringMap_exp.eq_of_comp_eq (actual_arg_spec ha T).1.1.domRestrict
    ((continuous_im.comp_continuousOn ((continuousOn_liveLog hw).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨(a.cap T).coe_nonneg,by exact (hK T) ▸ hv⟩))).domRestrict)
    (funext fun u : a.exterior T => hphase T u.1 u.2) ⟨u,hu⟩ hanchor
  exact congrFun heq' ⟨z,hz⟩

end IGBlueprint.Lib.N29_4
