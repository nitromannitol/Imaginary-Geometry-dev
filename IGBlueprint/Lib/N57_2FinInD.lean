import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N51_1FinAsm
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N1_1LiftCut

/-!
# Node 57.2, `InRootStep`

`tail_curve` (deterministic): the parts of the image of a radial path before and after the time `T`. `inRoot_of`: if the driver after the fusion
is the turned driver of the branch of the root word to `i`, the path after the fusion is the image of the rooted branch. `inRootStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N51_1Fin

/-- The time of the path at the parameter `s` of its rest after `T`. -/
def rs (T s : ℝ) : ℝ := (T * (1 - s) + s) / (1 + T * (1 - s))

theorem rs_den {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ 1) : 0 < 1 + T * (1 - s) := by
  have := mul_nonneg hT (sub_nonneg.2 hs); linarith

theorem rs_one (T : ℝ) : rs T 1 = 1 := by unfold rs; simp

theorem rs_sub {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ 1) : 1 - rs T s = (1 - s) / (1 + T * (1 - s)) := by
  have := (rs_den hT hs).ne'
  unfold rs; field_simp; ring

theorem rs_lt {T s : ℝ} (hT : 0 ≤ T) (hs : s < 1) : rs T s < 1 := by
  have h1 := rs_sub hT hs.le
  have h2 := div_pos (sub_pos.2 hs) (rs_den hT hs.le)
  linarith

theorem rs_mem {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc (0:ℝ) 1) : rs T s ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hT (sub_nonneg.2 hs.2)) hs.1) (rs_den hT hs.2).le, ?_⟩
  have h1 := rs_sub hT hs.2
  have h2 := div_nonneg (sub_nonneg.2 hs.2) (rs_den hT hs.2).le
  linarith

theorem rs_frac {T s : ℝ} (hT : 0 ≤ T) (hs : s < 1) : rs T s / (1 - rs T s) = T + s / (1 - s) := by
  have h1 := (rs_den hT hs.le).ne'
  have h2 := (sub_pos.2 hs).ne'
  rw [rs_sub hT hs.le]
  unfold rs; field_simp

theorem rs_cont {T : ℝ} (hT : 0 ≤ T) : ContinuousOn (rs T) (Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (rs_den hT hs.2).ne'

theorem rs_mono {T : ℝ} (hT : 0 ≤ T) : MonotoneOn (rs T) (Icc 0 1) := by
  intro s hs t ht hst
  have h1 := rs_sub hT hs.2
  have h2 := rs_sub hT ht.2
  have h3 : (1 - t) / (1 + T * (1 - t)) ≤ (1 - s) / (1 + T * (1 - s)) := by
    rw [div_le_div_iff₀ (rs_den hT ht.2) (rs_den hT hs.2)]; nlinarith
  linarith

/-- The rest of the path after the time `T`. -/
def rst (r : Radial) (T : ℝ≥0) (s : ℝ) : Sph := if s < 1 then pt (r.tip (T + (s / (1 - s)).toNNReal)) else pt 0

theorem rst_eq (r : Radial) (T : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : pathF r (rs T s) = rst r T s := by
  unfold pathF rst
  rcases hs.2.lt_or_eq with h | h
  · rw [ite_eq_left (rs_lt T.coe_nonneg h), ite_eq_left h, rs_frac T.coe_nonneg h, Real.toNNReal_add T.coe_nonneg
      (div_nonneg hs.1 (sub_pos.2 h).le), Real.toNNReal_coe]
  · subst h; rw [rs_one]; simp

/-- **The parts of the image of a radial path** before and after the time `T`. -/
theorem tail_curve {r : Radial} (hr : Whole r) (T : ℝ≥0) {Φ : SphereMap} (hΦ : Continuous Φ) : ∃ t ∈ Icc (0:ℝ) 1,
    (r.path.map Φ).part 0 t = (r.arc T).map Φ ∧ (r.path.map Φ).part t 1 = Curve.ofFun fun s => Φ (rst r T s) := by
  have hF := hr.cont_path
  have hX : r.path.map Φ = Curve.ofFun (Φ ∘ pathF r) := by
    rw [path_def]; exact N47_2Fin.map_ofFun hF hΦ.continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (hΦ.comp_continuousOn hF)
  rw [hX]
  set X := Curve.ofFun (Φ ∘ pathF r) with hXd
  have hT := T.coe_nonneg
  have hg : ∀ x ∈ Icc (0:ℝ) T, x / (1 + x) ∈ Icc (0:ℝ) 1 := fun x hx =>
    ⟨div_nonneg hx.1 (by linarith [hx.1]), (div_le_one (by linarith [hx.1])).2 (by linarith)⟩
  have hgc : ContinuousOn (fun x : ℝ => x / (1 + x)) (Icc 0 T) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by linarith [hx.1]
  have h1 := N47_2Fin.part_of (d := X) (G := fun x => Φ (pt (r.tip x.toNNReal))) (σ := fun x => φ (x / (1 + x))) (a := 0) (b := T) hT
    (hφ.cont.comp hgc hg) (fun x hx y hy hxy => hφ.mono (hg x hx) (hg y hy) (by
      rw [div_le_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])]; nlinarith)) fun x hx => by
    rw [hφ.run _ (hg x hx)]
    have h2 : x / (1 + x) < 1 := (div_lt_one (by linarith [hx.1])).2 (by linarith)
    have h3 : x / (1 + x) / (1 - x / (1 + x)) = x := by
      have : (1:ℝ) + x ≠ 0 := by linarith [hx.1]
      field_simp; ring
    show Φ (if _ then _ else _) = _
    rw [ite_eq_left h2, h3]
  have h2 := N47_2Fin.part_of (d := X) (G := fun s => Φ (rst r T s)) (σ := fun s => φ (rs T s)) (a := 0) (b := 1) zero_le_one
    (hφ.cont.comp (rs_cont hT) fun s hs => rs_mem hT hs) (fun x hx y hy hxy => hφ.mono (rs_mem hT hx) (rs_mem hT hy) (rs_mono hT hx hy hxy))
    fun s hs => by
      rw [hφ.run _ (rs_mem hT hs)]
      exact congrArg Φ (rst_eq r T hs)
  have e0 : φ (0 / (1 + 0)) = 0 := by rw [zero_div]; exact hφ.zero
  have e1 : rs T 0 = T / (1 + T) := by unfold rs; simp
  rw [e0] at h1
  rw [rs_one, hφ.one, e1] at h2
  refine ⟨φ (T / (1 + T)), hφ.maps (hg T ⟨hT, le_rfl⟩), h1.trans ?_, h2.trans ?_⟩
  · unfold Radial.arc
    rw [N47_2Fin.map_ofFun (F := fun v => pt (r.tip ((T:ℝ) * v).toNNReal)) (OnePoint.continuous_coe.comp (hr.tip_cont.comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn hΦ.continuousOn]
    congr 1; funext s; simp
  · congr 1; funext s; simp

/-! ### The chart of the fusion on the branch -/

section Chart

open IGBlueprint.Lib.N49_2Fin (FineR chart_clos cont_rootMap turn_clos)
open IGBlueprint.Lib.N36_2Fin.Rad (cis_add cis_zero)
open IGBlueprint.Lib.N51_1Fin.Tre (fused_ck Ck)

variable {d : Fusion} {r' : Radial}

/-- The chart of the fusion in the disc of the root. -/
theorem chart_root {z : ℂ} (hz : z ∈ closure D) : Fusion.chart d (rootMap 0 (diskToHalf Complex.I (pt z))) =
    diskToHalf d.u (pt ((Fusion.r d).inv (Fusion.time d) (cis (Fusion.W d - π) * z))) := by
  have hI := I_mem
  have h1 := chart_clos 0 hI (turn_clos (-π) hz)
  rw [arg_I, bk_I, ← mul_assoc, ← cis_add, show 2 * (π / 2) + -π = 0 by ring, cis_zero, one_mul] at h1
  rw [h1]
  show diskToHalf d.u (atInfinity _ (atInfinity (fun z => cis (Fusion.W d) * z) (roundIn Complex.I (diskToHalf Complex.I (pt (cis (-π) * z)))))) = _
  have h2 : pt (cis (-π) * z) ∈ closure disc := by
    rw [show closure disc = pt '' closure D by
      rw [N47_2Fin.cdisc_eq, show closure D = Metric.closedBall (0:ℂ) 1 from closure_ball _ one_ne_zero]]
    exact ⟨_, turn_clos _ hz, rfl⟩
  rw [N47_2Fin.roundIn_dth hI h2]
  show diskToHalf d.u (pt ((Fusion.r d).inv (Fusion.time d) (cis (Fusion.W d) * (cis (-π) * z)))) = _
  rw [← mul_assoc, ← cis_add, ← sub_eq_add_neg]

/-- The tip of the rest. -/
theorem tip_rest (hR : N49_3Fin.Run d.a (Fusion.r d)) (hc : Continuous r'.W) (hg : ∀ t, diskGenerated r'.W t)
    (h : ∀ t, (Fusion.r d).W (Fusion.time d + t) - Fusion.W d = r'.W t - π) (t : ℝ≥0) :
    (Fusion.r d).inv (Fusion.time d) (cis (Fusion.W d - π) * r'.tip t) = (Fusion.r d).tip (Fusion.time d + t) := by
  have hA := hR.gen
  have e : RadSew.shiftW (Fusion.r d).W (Fusion.time d) = fun s => (Fusion.W d - π) + r'.W s := funext fun s => by
    show (Fusion.r d).W (Fusion.time d + s) = _
    linarith [h s]
  have h1 := N20_1.radialTip_rotate hc (hg t) (Fusion.W d - π) (by rw [← e]; exact hA.gen _ _)
  rw [← e] at h1
  have h2 := RadSew.radialInv_add_closure hA.cont (hA.gen0 (Fusion.time d)).1 (hA.gen (Fusion.time d) t).1
    (RadSew.mem_closure_D_cis ((Fusion.r d).W (Fusion.time d + t)))
  exact (congrArg (radialInv (Fusion.r d).W (Fusion.time d)) h1.symm).trans h2.symm

/-- **The path after the fusion**, for one field. -/
theorem inRoot_of (hu : d.u ∈ H) (hR : N49_3Fin.Run d.a (Fusion.r d)) {s : Side} (F : FineR s Complex.I r')
    (h : ∀ t, (Fusion.r d).W (Fusion.time d + t) - Fusion.W d = r'.W t - π) :
    let X := (Fusion.r d).path.map (diskToHalf d.u)
    Fusion.marked d ∧ (Fusion.past d).StrictPrefix X ∧
      X.after (Fusion.past d) = ((r'.path.map (diskToHalf Complex.I)).map (rootMap 0)).map (Fusion.chart d) := by
  intro X
  have hm := Tre.marked_of hu hR
  have hT := N59_2Fin.continuous_diskToHalf d.u hu
  have hI := N59_2Fin.continuous_diskToHalf Complex.I I_mem
  obtain ⟨t, ht, h1, h2⟩ := tail_curve hR.whole (Fusion.time d) hT
  have h1 : X.part 0 t = Fusion.past d := h1
  have hfin : X.finish = pt d.u := by
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hR.whole.cont_path
    rw [N6_3Fin.map_finish_of hT, path_def, hφ.finish]
    show diskToHalf d.u (if (1:ℝ) < 1 then _ else pt 0) = _
    rw [ite_eq_right (lt_irrefl _)]
    exact toH_zero d.u
  have hcell := hm.1.2.2.1
  have hnot : pt d.u ∉ (Fusion.past d).trace := fun h0 => (connectedComponentIn_subset _ _ hcell).2 h0
  have hne : Fusion.past d ≠ X := fun e => hnot (by rw [e, ← hfin]; exact N15_8Fin.finish_mem _)
  have hLc : 0 < N1_1.Lc X := by
    refine N1_1.Lc_pos_of_ne fun e => ?_
    refine hnot ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← h1, N1_1.part_run X ht ⟨le_rfl, zero_le_one⟩, mul_zero, ← hfin]
    exact e
  refine ⟨hm, ⟨⟨t, ht, h1⟩, hne⟩, ?_⟩
  rw [← h1, N1_1.after_part X ht hLc, h2]
  have hW' : Whole r' := ⟨F.life, F.valid, F.tends, F.cW⟩
  have hP := hW'.cont_path
  have hcl : ∀ s ∈ Icc (0:ℝ) 1, ∃ z ∈ closure D, pathF r' s = pt z := fun s _ => by
    unfold pathF
    split_ifs
    · exact ⟨_, N23_1Fin.tip_mem_closure F.cW (F.gen _), rfl⟩
    · exact ⟨0, subset_closure (Metric.mem_ball_self one_pos), rfl⟩
  have hrc : Continuous (rootMap 0 ∘ diskToHalf Complex.I) := (cont_rootMap 0).comp hI
  have hQ : ContinuousOn (rootMap 0 ∘ diskToHalf Complex.I ∘ pathF r') (Icc 0 1) := (cont_rootMap 0).comp_continuousOn (hI.comp_continuousOn hP)
  have hch : ContinuousOn (Fusion.chart d) ((rootMap 0 ∘ diskToHalf Complex.I ∘ pathF r') '' Icc 0 1) := by
    refine hm.2.1.2.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, e⟩ := hcl s hs
    show rootMap 0 (diskToHalf Complex.I (pathF r' s)) ∈ closure half
    have h3 := chart_clos 0 I_mem (turn_clos (-π) hz)
    rw [arg_I, bk_I, ← mul_assoc, ← cis_add, show 2 * (π / 2) + -π = 0 by ring, cis_zero, one_mul] at h3
    rw [e, h3]
    refine N47_2Fin.dth_mem I_mem ?_
    have := turn_clos (-π) hz
    rwa [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at this
  rw [path_def, N47_2Fin.map_ofFun hP hI.continuousOn, N47_2Fin.map_ofFun (hI.comp_continuousOn hP) (cont_rootMap 0).continuousOn,
    N47_2Fin.map_ofFun hQ hch]
  congr 1
  funext s
  show diskToHalf d.u (rst (Fusion.r d) (Fusion.time d) s) = Fusion.chart d (rootMap 0 (diskToHalf Complex.I (pathF r' s)))
  unfold rst pathF
  split_ifs with hs
  · exact ((chart_root (N23_1Fin.tip_mem_closure F.cW (F.gen _))).trans
      (congrArg (fun z => diskToHalf d.u (pt z)) (tip_rest hR F.cW F.gen h _))).symm
  · rw [chart_root (subset_closure (Metric.mem_ball_self one_pos)), mul_zero]
    show _ = diskToHalf d.u (pt (radialInv (Fusion.r d).W (Fusion.time d) 0))
    rw [radialInv_zero (hR.gen.cont.comp continuous_real_toNNReal).continuousOn]

/-- **After the full fusion the branch is the rooted branch of the unsigned field.** -/
theorem inRootStep : InRootStep := by
  intro h35 K w hK hw u hu
  filter_upwards [fused_rest h35 hK hw hu, N49_3Fin.runStep (diskLaw h35) K w hK hw u hu] with g h1 h2
  obtain ⟨F, h⟩ := h1
  have h3 := inRoot_of (d := fusedAt K w g u) hu h2 F h
  refine ⟨h3.1, h3.2.1, h3.2.2.trans ?_⟩
  congr 1
  show _ = (targetBranch K ((Fusion.side (fusedAt K w g u)).rootWord K) (rootBack 0 (pt Complex.I)) (rootSigned K 0 (Fusion.unsigned (fusedAt K w g u)))).map (rootMap 0)
  rw [N49_2Fin.rootBack_pt 0 I_mem, bk_I, N49_2Fin.branch_int I_mem]
  rfl

end Chart

end IGBlueprint.Lib.N57_2Fin
