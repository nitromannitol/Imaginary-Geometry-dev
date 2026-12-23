import IGBlueprint.Lib.N64_5FinDefs
import IGBlueprint.Lib.N57_2FinLat
import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N57_2FinPrj
import IGBlueprint.Lib.N65_2FinOld

/-!
# Node 64.5: the lifted path (`LiftStep`)

`lift_cut`: the lifted path is cut at the time `T`; the beginning is the lift of the beginning of the path, the end is the image of the lift of the shifted path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole arc_def)
open IGBlueprint.Lib.N57_2Fin (wp Ph lc liftC liftF Later lc_cont lc_zero lc_exp lc_im wp_up liftF_cont)
open IGBlueprint.Lib.N57_2Fin (rs rs_mem rs_one rs_cont rs_mono)

section Det

variable {r : Radial} {T : ℝ≥0}

/-- The lift of the beginning of the path up to the time `T`. -/
theorem arc_lift (hA : AllGen r.W) {u : ℂ} (h0 : r.W 0 = 2 * u.arg) :
    coverTrace u (r.arc T) = Curve.ofFun fun s => wp (lc r ((T : ℝ) * s).toNNReal) := by
  set E : ℝ → ℂ := fun s => Complex.I * lc r ((T : ℝ) * s).toNNReal with hE
  have hEc : ContinuousOn E (Icc 0 1) := (continuous_const.mul ((lc_cont hA).comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn
  have hE0 : E 0 = 0 := by simp only [hE, mul_zero, Real.toNNReal_zero]; rw [lc_zero hA, mul_zero]
  have harc : r.arc T = Curve.ofFun fun s => pt (cis (2 * u.arg) * Complex.exp (E s)) := by
    rw [arc_def]
    refine N1_2.ofFun_congr fun s _ => ?_
    show pt (r.tip _) = _
    rw [lc_exp hA u h0]
  have hl := N60_2Fin.lift_is (u := u) hEc hE0 fun s _ => by
    have := lc_im hA ((T : ℝ) * s).toNNReal
    show (Complex.I * lc r ((T : ℝ) * s).toNNReal).re ≤ 0
    rw [Complex.mul_re, Complex.I_re, Complex.I_im]; linarith
  rw [← harc] at hl
  have h1 : (coverTrace u (r.arc T)).liftsFrom u (r.arc T) := Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom u (r.arc T)) ⟨_, hl⟩
  rw [harc] at h1 ⊢
  rw [N60_2Fin.lift_eq hEc hE0 h1]
  exact N1_2.ofFun_congr fun s _ => (wp_up _).symm

/-- **The lifted path is cut at the time `T`.** -/
theorem lift_cut {r' : Radial} (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' T) (h : Whole r) (h' : Whole r') {u : ℂ} (h0 : r.W 0 = 2 * u.arg) :
    liftC r = (coverTrace u (r.arc T)).join ((liftC r').map (Ph r.W T)) := by
  have hF := liftF_cont h hA
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hT := T.coe_nonneg
  -- the end
  have h2 := N47_2Fin.part_of (d := liftC r) (G := fun s => liftF r (rs T s)) (σ := fun s => φ (rs T s)) (a := 0) (b := 1) zero_le_one
    (hφ.cont.comp (rs_cont hT) fun s hs => rs_mem hT hs) (fun x hx y hy hxy => hφ.mono (rs_mem hT hx) (rs_mem hT hy) (rs_mono hT hx hy hxy))
    fun s hs => hφ.run _ (rs_mem hT hs)
  have e1 : rs T 0 = T / (1 + T) := by unfold rs; simp
  rw [rs_one, hφ.one, e1] at h2
  have h3 : (liftC r').map (Ph r.W T) = Curve.ofFun fun s => liftF r (rs T (0 + (1 - 0) * s)) := by
    have hc : ContinuousOn (fun s => Ph r.W T (liftF r' s)) (Icc 0 1) :=
      (N57_2Fin.Ph_cont hA).comp (liftF_cont h' hA') fun s _ => N57_2Fin.liftF_mem hA' s
    unfold liftC
    rw [N62_7Fin.map_ofFun (liftF_cont h' hA') hc]
    refine N1_2.ofFun_congr fun s hs => ?_
    rw [N57_2Fin.later_liftF hA hA' hL hs]
    congr 1; ring_nf
  -- the beginning
  have hg : ∀ x : ℝ, 0 ≤ x → x / (1 + x) ∈ Icc (0:ℝ) 1 ∧ liftF r (x / (1 + x)) = wp (lc r x.toNNReal) := fun x hx => by
    have h0 : (0:ℝ) < 1 + x := by linarith
    have h1 : x / (1 + x) < 1 := (div_lt_one h0).2 (by linarith)
    refine ⟨⟨div_nonneg hx h0.le, h1.le⟩, ?_⟩
    unfold liftF
    rw [ite_eq_left h1, show x / (1 + x) / (1 - x / (1 + x)) = x by field_simp; ring]
  have hTs : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (T : ℝ) * s := fun s hs => mul_nonneg hT hs.1
  have h4 := N47_2Fin.part_of (d := liftC r) (G := fun s => wp (lc r ((T : ℝ) * s).toNNReal)) (σ := fun s => φ ((T * s) / (1 + T * s))) (a := 0) (b := 1)
    zero_le_one
    (hφ.cont.comp (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by have := hTs s hs; positivity) fun s hs => (hg _ (hTs s hs)).1)
    (fun x hx y hy hxy => hφ.mono (hg _ (hTs x hx)).1 (hg _ (hTs y hy)).1 (by
      have a1 := hTs x hx
      have a2 := hTs y hy
      have a3 : (T : ℝ) * x ≤ T * y := mul_le_mul_of_nonneg_left hxy hT
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith))
    fun s hs => (hφ.run _ (hg _ (hTs s hs)).1).trans (hg _ (hTs s hs)).2
  simp only [mul_zero, zero_div, mul_one, hφ.zero] at h4
  have hT1 := hφ.maps (hg T hT).1
  rw [arc_lift hA h0, h3, ← h2]
  refine Eq.trans ?_ (congrArg (fun C : Curve => C.join _) (h4.trans (N1_2.ofFun_congr fun s _ => by ring_nf)))
  rw [N60_4Fin.join_adj _ hT1.1 hT1.2, N60_4Fin.part_all]

end Det

/-- **The path of the intrinsic cover** is the lift of the radial path of the root word. -/
theorem root_ae (h35 : Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    let d := fusedAt K w g u
    let r' := N57_2Fin.rI K (Fusion.side d) (Fusion.unsigned d)
    Whole r' ∧ AllGen r'.W ∧ Later (Fusion.r d) r' (Fusion.time d) ∧ liftY d = liftC r' ∧ (liftY d).start = pole ∧ (liftY d).finish = pt 0 := by
  have hJ : ∀ s : Side, ∀ᵐ h ∂s.rootLaw K, AllGen (N57_2Fin.rI K s h).W := fun s => by
    have hK0 : 0 < K := by linarith [hK.1]
    have h2 := N57_2Fin.good_ae h35 hK s N65_2Fin.I_mem
    rw [← (N49_2Fin.law_root hK0 0).2] at h2
    exact (ae_of_ae_map (N49_2Fin.law_root hK0 0).1 h2).mono fun h hh => hh.2
  filter_upwards [N57_2Fin.fused_rest h35 hK hw hu, N57_2Fin.avg_ae h35 hK hw hu hJ] with g ⟨hR, hWT⟩ hA'
  have e : liftY (fusedAt K w g u) = liftC (N57_2Fin.rI K (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))) :=
    N57_2Fin.trace_eq hR.whole' hA' _ hR.start
  obtain ⟨-, l2, -, l4, -⟩ := N57_2Fin.lift_ok hR.whole' hA' _ hR.start
  exact ⟨hR.whole', hA', ⟨π - Fusion.W (fusedAt K w g u), fun t => by linarith [hWT t]⟩, e, e ▸ l4, e ▸ l2⟩

/-- **`LiftStep`.** -/
theorem liftStep : LiftStep := by
  intro h35 K w u hK hw hu
  filter_upwards [root_ae h35 hK hw hu] with g ⟨hW', hA', hL, e, _⟩ d hB
  have hR := hB.good.run
  have eX : liftX (fusedAt K w g u) = liftC (Fusion.r (fusedAt K w g u)) := N57_2Fin.trace_eq hR.whole hR.gen _ hB.good.start
  refine ⟨eX ▸ (N57_2Fin.lift_ok hR.whole hR.gen _ hB.good.start).1, ?_⟩
  rw [eX, lift_cut hR.gen hA' hL hR.whole hW' hB.good.start, e]
  have h1 : (liftC (N57_2Fin.rI K (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u)))).trace ⊆ closure half := by
    rw [← e]; intro x hx
    refine hB.inn.2.2.1 ?_
    rw [hB.inn.2.1]
    exact fun hx' => (connectedComponentIn_subset _ _ hx') hx
  rw [N60_4Fin.map_congr fun x hx => (hB.good.incl (h1 hx)).symm]
  rfl

end IGBlueprint.Lib.N64_5Fin
