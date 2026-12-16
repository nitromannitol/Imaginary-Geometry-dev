import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N1_1Stage

/-!
# Node 6.1: the two words along a stage, before the entry

For a comparison `L.comparison w v δ` and a generated stage `a` whose trace has not entered
`L.union` by a time `t` before its lifetime, with `g = a.realDriver`:

* `thr_iff`: the threshold condition of the geometric images of `v` holds iff it holds for `w`;
* `energy_le`: `∫₀ᵗ (D_w − D_v)² ≤ 4 K M² δ²`, where `D_u = ∑ ρ/(g − V)` is the drift of the
  word `u` with geometric images (`wdrift`) and `M = massTot w v` the total absolute weight.

The left side is the right side of the reflected stage (`N1_1.reflStage`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE MartChar MartChar.RealFlow

/-- The geometric image of a left position `x ≤ 0`. -/
def limg (g : ℝ → ℝ) (x t : ℝ) : ℝ := -rightImg (fun s => -g s) (-x) t

/-- The drift `∑ ρ/(g − V)` of a word with geometric images. -/
def wdrift (u : Word) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  msum u.left (fun x => (g s - limg g x s)⁻¹) + msum u.right (fun x => gapInv g x s)

/-- The total absolute weight of two words. -/
def massTot (w v : Word) : ℝ :=
  absMass w.left + absMass w.right + absMass v.left + absMass v.right

theorem absMass_negM (l : Marks) : absMass (negM l) = absMass l := by
  unfold absMass
  refine Fintype.sum_equiv (finCongr (length_negM l)) _ _ fun i => ?_
  rw [get_negM]
  rfl

/-! ### Avoiding the balls -/

section Avoid

variable {L : Boxes} {a : Stage}

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_mem_closure_half' {z : ℂ} (h : 0 ≤ z.im) : pt z ∈ closure half := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hz : z ∈ closure QuantumZipper.H := by
    rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
    exact h
  rw [hind.closure_eq_preimage_closure_image] at hz
  exact hz

theorem avoids_of_union (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hU : ∀ s ≤ t, pt (a.η s) ∉ L.union) : Avoids a L.x L.r t := by
  intro s hs i hi
  apply hU s hs
  refine ⟨pt_mem_closure_half' (hg.2.1 s ((ENNReal.coe_le_coe.2 hs).trans ht.le)),
    OnePoint.coe_ne_infty _, i, ?_⟩
  rw [value_pt, ← dist_eq_norm]
  exact hi

theorem avoids_refl {n : ℕ} {c r : Fin n → ℝ} {t : ℝ≥0} (h : Avoids a c r t) :
    Avoids (N1_1.reflStage a) (fun i => -c i) r t := by
  intro s hs i hi
  apply h s hs i
  have e : (N1_1.reflStage a).η s = -(starRingEnd ℂ) (a.η s) := rfl
  rw [e, mem_closedBall, dist_eq_norm] at hi
  rw [mem_closedBall, dist_eq_norm]
  have : -(starRingEnd ℂ) (a.η s) - ((-c i : ℝ) : ℂ) = -(starRingEnd ℂ) (a.η s - (c i : ℂ)) := by
    simp only [map_sub, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rwa [this, norm_neg, Complex.norm_conj] at hi

theorem realDriver_refl : (N1_1.reflStage a).realDriver = fun s => -a.realDriver s := rfl

end Avoid

/-! ### Threshold sums as weighted sums -/

open Classical in
theorem sum_filter_eq_msum (l : Marks) (V : Fin l.length → ℝ) (w : ℝ) (φ : ℝ → ℝ)
    (hV : ∀ i, V i = φ (l.get i).1) :
    ∑ i ∈ Finset.univ.filter (fun i => V i = w), (l.get i).2 =
      msum l (fun x => if φ x = w then 1 else 0) := by
  rw [Finset.sum_filter, msum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hV i]
  split_ifs <;> simp

section Thr

variable {L : Boxes} {w v : Word} {δ : ℝ} {a : Stage}

open Classical in
theorem rsum_eq (u : Word) (g : ℝ → ℝ) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => rightImg g (u.xR i) t = g t), u.ρR i =
      msum u.right (fun x => if rightImg g x t = g t then 1 else 0) :=
  sum_filter_eq_msum u.right _ (g t) (fun x => rightImg g x t) fun _ => rfl

open Classical in
theorem lsum_eq (u : Word) (g : ℝ → ℝ) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => limg g (u.xL i) t = g t), u.ρL i =
      msum (negM u.left) (fun y => if rightImg (fun s => -g s) y t = -g t then 1 else 0) := by
  refine (sum_filter_eq_msum u.left (fun i => limg g (u.xL i) t) (g t) (fun x => limg g x t)
    fun _ => rfl).trans ?_
  rw [msum_negM]
  refine msum_congr fun p _ => ?_
  simp only [limg, neg_neg]
  congr 1
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

open Classical in
/-- **The threshold condition is the same for the two words before the entry.** -/
theorem thr_iff (h : L.comparison w v δ) (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    ForceWord.ThresholdCondition v.ρL v.ρR (a.realDriver t) (fun i => limg a.realDriver (v.xL i) t)
        (fun i => rightImg a.realDriver (v.xR i) t) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (a.realDriver t) (fun i => limg a.realDriver (w.xL i) t)
        (fun i => rightImg a.realDriver (w.xR i) t) := by
  have hav := avoids_of_union hg ht hU
  have hR := thr_msum_eq (sideCmp_right h) hg hW hW0 ht hav
  have hL := thr_msum_eq (sideCmp_left h) (N1_1.generated_refl hg) (hW.neg) (by
    show -a.W 0 = 0; rw [hW0, neg_zero]) ht (avoids_refl hav)
  rw [realDriver_refl] at hL
  unfold ForceWord.ThresholdCondition
  rw [rsum_eq, rsum_eq, lsum_eq, lsum_eq, hR, hL]

end Thr

/-! ### The energy of the drift difference -/

section Energy

variable {L : Boxes} {w v : Word} {δ : ℝ} {a : Stage}

theorem left_term_eq (u : Word) (g : ℝ → ℝ) (s : ℝ) :
    msum u.left (fun x => (g s - limg g x s)⁻¹) =
      -msum (negM u.left) (fun y => gapInv (fun s => -g s) y s) := by
  rw [msum_negM, ← neg_one_mul, ← msum_mul_const]
  refine msum_congr fun p _ => ?_
  simp only [limg, gapInv, Function.comp]
  set R := rightImg (fun s => -g s) (-p.1) s
  have e : g s - -R = -(-g s - R) := by ring
  rw [e, inv_neg]
  ring

theorem aemeasurable_msum_gapInv (hW : Continuous a.W) (l : Marks) (t : ℝ) :
    AEMeasurable (fun s => msum l (fun x => gapInv a.realDriver x s)) (volume.restrict (Ioc (0 : ℝ) t)) :=
  Finset.aemeasurable_fun_sum _ fun i _ => (aemeasurable_gapInv hW _ t).const_mul _

/-- **The energy of the drift difference before the entry.** -/
theorem energy_le {K : ℝ} (hK : Distortion K) (hK0 : 0 ≤ K) (h : L.comparison w v δ)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((wdrift w a.realDriver s - wdrift v a.realDriver s) ^ 2) ≤
      ENNReal.ofReal (4 * K * massTot w v ^ 2 * δ ^ 2) := by
  have hav := avoids_of_union hg ht hU
  set a' := N1_1.reflStage a
  have hg' : a'.generated := N1_1.generated_refl hg
  have hW' : Continuous a'.W := hW.neg
  have hW0' : a'.W 0 = 0 := by show -a.W 0 = 0; rw [hW0, neg_zero]
  have hR := lintegral_sq_le hK hK0 (sideCmp_right h) hg hW hW0 ht hav
  have hL := lintegral_sq_le hK hK0 (sideCmp_left h) hg' hW' hW0' ht (avoids_refl hav)
  set g := a.realDriver
  set R : ℝ → ℝ := fun s => msum w.right (fun x => gapInv g x s) - msum v.right (fun x => gapInv g x s)
  set Lf : ℝ → ℝ := fun s => msum (negM w.left) (fun x => gapInv a'.realDriver x s) -
    msum (negM v.left) (fun x => gapInv a'.realDriver x s)
  have hpt : ∀ s, (wdrift w g s - wdrift v g s) ^ 2 ≤ 2 * Lf s ^ 2 + 2 * R s ^ 2 := by
    intro s
    have e : wdrift w g s - wdrift v g s = -Lf s + R s := by
      have hra : a'.realDriver = fun s => -g s := realDriver_refl
      simp only [wdrift, left_term_eq, Lf, R, hra]
      ring
    rw [e]
    nlinarith [sq_nonneg (Lf s + R s)]
  have hLm : AEMeasurable (fun s => ENNReal.ofReal (2 * Lf s ^ 2)) (volume.restrict (Ioc (0 : ℝ) t)) :=
    ((((aemeasurable_msum_gapInv hW' _ t).sub (aemeasurable_msum_gapInv hW' _ t)).pow_const 2).const_mul
      2).ennreal_ofReal
  have hM : absMass (negM w.left) + absMass (negM v.left) + (absMass w.right + absMass v.right) =
      massTot w v := by
    rw [absMass_negM, absMass_negM, massTot]; ring
  have hMl : 0 ≤ absMass (negM w.left) + absMass (negM v.left) :=
    add_nonneg (absMass_nonneg _) (absMass_nonneg _)
  have hMr : 0 ≤ absMass w.right + absMass v.right := add_nonneg (absMass_nonneg _) (absMass_nonneg _)
  calc ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((wdrift w g s - wdrift v g s) ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, (ENNReal.ofReal (2 * Lf s ^ 2) + ENNReal.ofReal (2 * R s ^ 2)) := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt s)
    _ = 2 * (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Lf s ^ 2)) +
          2 * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (R s ^ 2) := by
        rw [lintegral_add_left' hLm]
        have e2 : ∀ x : ℝ, ENNReal.ofReal (2 * x ^ 2) = 2 * ENNReal.ofReal (x ^ 2) := fun x => by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        simp only [e2]
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * ENNReal.ofReal ((absMass (negM w.left) + absMass (negM v.left)) ^ 2 * (2 * K * δ ^ 2)) +
          2 * ENNReal.ofReal ((absMass w.right + absMass v.right) ^ 2 * (2 * K * δ ^ 2)) :=
        add_le_add (mul_le_mul' le_rfl hL) (mul_le_mul' le_rfl hR)
    _ = ENNReal.ofReal (4 * K * ((absMass (negM w.left) + absMass (negM v.left)) ^ 2 +
          (absMass w.right + absMass v.right) ^ 2) * δ ^ 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (4 * K * massTot w v ^ 2 * δ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hM]
        have : (absMass (negM w.left) + absMass (negM v.left)) ^ 2 + (absMass w.right + absMass v.right) ^ 2 ≤
            (absMass (negM w.left) + absMass (negM v.left) + (absMass w.right + absMass v.right)) ^ 2 := by
          nlinarith
        have hK' : 0 ≤ 4 * K := by positivity
        have := mul_le_mul_of_nonneg_left this hK'
        nlinarith [sq_nonneg δ]

end Energy

end IGBlueprint.Lib.N6_1
