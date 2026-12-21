import IGBlueprint.Lib.N4_1TargetChart
import InteractingSLE.Spec.ZhanGT4.A1GoodHull

/-! An actual stopped ordinary Loewner prefix has a normalized
passive-target change and then a conformal-image capacity clock in
the common outer cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem exists_passive_pullData_beyond {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) (hd : (a : ℂ) ∉ closure (QuantumZipper.fwdHull W T)) :
    ∃ S : ℝ≥0, T < S ∧ ∃ vk : ℝ≥0 → ℝ, PullData (fun t => W t) vk a (S : ℝ≥0∞) := by
  obtain ⟨ε,hε,R,hR,hdisj⟩ := ZhanGT4.A1Good.exists_ball_disjoint_closure_fwdHull_beyond hW
    (by exact_mod_cast hT) hd
  let S := R.toNNReal
  have hR0 : 0 ≤ R := T.coe_nonneg.trans hR.le
  have hS : (S : ℝ) = R := Real.coe_toNNReal _ hR0
  have hTS : T < S := by exact_mod_cast (show (T : ℝ) < S by rw [hS];exact hR)
  have hdS : (a : ℂ) ∉ closure (QuantumZipper.fwdHull W S) :=
    Set.disjoint_left.1 (hdisj S (by rw [hS])) (mem_ball_self hε)
  obtain ⟨vk,hvk,-,-⟩ := exists_passive_pullData hW hW0 ha hdS
  exact ⟨S,hTS,vk,hvk⟩

theorem launch_actual_target_rate {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ≥0} (hT : 0 < T)
    (hfill : QuantumZipper.fwdHull W T = fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) :
    let a := A.wall x
    let K := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    ∃ (S : ℝ≥0) (vk : ℝ≥0 → ℝ) (V : ℝ → ℝ), T < S ∧
      PullData (fun t => W t) vk a (S : ℝ≥0∞) ∧ Continuous V ∧ V 0 = 0 ∧
      (∀ r ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V r = newDrv a (fun t => W t) vk r.toNNReal) ∧
      QuantumZipper.fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' QuantumZipper.fwdHull W T ∧
      IsHPHull K ∧ Disjoint (closure K)
        (insert 0 (closure (QuantumZipper.fwdHull V (clk (rate a (fun t => W t) vk) T)))) := by
  intro a K
  have hap : 0 < a := right_anchor_wall_pos hN hA hx
  have hclear : (a : ℂ) ∉ closure (QuantumZipper.fwdHull W T) := by
    rw [hfill]
    exact launch_anchor_off_filled_prefix hN hA hx h0 hc
  obtain ⟨S,hTS,vk,hP⟩ := exists_passive_pullData_beyond hW hW0 hap hT hclear
  obtain ⟨R,hTR,hRS⟩ := exists_between hTS
  have hRS' : (R : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hRS
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  obtain ⟨U,V,hUc,hVc,hU0,hV0,hUeq,hVeq,-⟩ := hP.local_hull hRS'
  have hRate := (hP.sep.isSep_of_lt hRS').isRate hap
  have htR : (T : ℝ) < R := by exact_mod_cast hTR
  have hclock : clk (rate a (fun t => W t) vk) T < clk (rate a (fun t => W t) vk) R :=
    hRate.clk_lt ⟨T.coe_nonneg,htR.le⟩ ⟨R.coe_nonneg,le_rfl⟩ htR
  have hreal : QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal) T = QuantumZipper.fwdHull W T :=
    InteractingSLE.fwdHull_eq_of_eqOn T.coe_nonneg htR fun r hr => by rw [Real.coe_toNNReal _ hr.1]
  have hret := hP.fwdHull_newDrv_eq hTS'
  have heq : QuantumZipper.fwdHull V (clk (rate a (fun t => W t) vk) T) =
      QuantumZipper.fwdHull (fun r : ℝ => newDrv a (fun t => W t) vk r.toNNReal) (clk (rate a (fun t => W t) vk) T) :=
    InteractingSLE.fwdHull_eq_of_eqOn (hRate.clk_nonneg ⟨T.coe_nonneg,htR.le⟩) hclock hVeq
  have hVhull := heq.trans (hret.trans (congrArg (fun K => Sec7.targetChange a '' K) hreal))
  obtain ⟨hK,hd⟩ := launch_target_hull_data hN hA hx h0 hc
  refine ⟨S,vk,V,hTS,hP,hVc,hV0,fun r hr => hVeq _ ⟨hr.1,hr.2.trans hclock.le⟩,hVhull,hK,?_⟩
  rw [hVhull,hfill]
  exact hd

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_passive_pullData_beyond
#print axioms IGBlueprint.Lib.N4_1.launch_actual_target_rate
