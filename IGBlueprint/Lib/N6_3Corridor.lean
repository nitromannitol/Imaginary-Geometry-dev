import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N15_4CrosscutTube

/-!
# Node 6.3: the corridor through the excursion disk

IG.tex 2396-2400: "Since `κ/2-4 < -2 < κ/2-2`, Lemma fixedcorridor gives positive probability to
meet the chosen subarc through that disk, confining earlier real contacts near `y` off `I`."

In the launch coordinates of the local pocket word, the chosen subarc of the excursion is an open
interval `J` beyond the bank vertex `-x`, where the left reading is `-2`. This file applies the
strict corridor lemma 5.4 (`N5_4.n5_4_of_launch41`, with the launch hypothesis discharged by the
strict experiment equivalence of node 4.1, as in the body of `n5_4`):

* `launch41`: the launch hypothesis of 5.4 for every flowing parameter.
* `exists_semicircle`: a half-plane crosscut from `0` to any nonzero real point.
* **`corridor_pos`**: with positive chordal probability the curve lands in `J` with every earlier
  real contact inside a prescribed neighborhood `U` of the launch.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Real
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N6_3Corridor
open IGBlueprint

/-- The launch hypothesis of the corridor lemma, from the strict experiment equivalence. -/
theorem launch41 : ∀ q, flowing q → N4_6.Launch41 q := fun q hq _ _ _ hN hA hB hAB => by
  have hE := N4_1.experiment_equiv_actual_record hq.1 hN hA hB hAB
  exact ⟨hE, N4_1.agreement_common hq.1 hN hA hB hE⟩

/-- The semicircle from `0` to the real point `z`. -/
def semi (z : ℝ) (s : ℝ) : ℂ :=
  ((z / 2 * (1 - Real.cos (π * s)) : ℝ) : ℂ) + ((|z| / 2 * Real.sin (π * s) : ℝ) : ℂ) * I

theorem semi_re (z s : ℝ) : (semi z s).re = z / 2 * (1 - Real.cos (π * s)) := by
  simp only [semi, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem semi_im (z s : ℝ) : (semi z s).im = |z| / 2 * Real.sin (π * s) := by
  simp only [semi, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_one, mul_zero, zero_mul, add_zero, zero_add]

/-- **A half-plane crosscut from `0` to any nonzero real point.** -/
theorem exists_semicircle {z : ℝ} (hz : z ≠ 0) :
    ∃ a : Curve, Crosscut half a ∧ a.start = pt 0 ∧ a.finish = realPt z := by
  have hc : Continuous (semi z) := by unfold semi; fun_prop
  have hz2 : 0 < |z| / 2 := by positivity
  have hinj : InjOn (semi z) unitInterval := by
    intro s hs t ht he
    have hre := congrArg Complex.re he
    rw [semi_re, semi_re] at hre
    have hcos : Real.cos (π * s) = Real.cos (π * t) := by
      have hz' : z / 2 ≠ 0 := by positivity
      have := mul_left_cancel₀ hz' hre
      linarith
    have hs' : π * s ∈ Icc 0 π := ⟨by nlinarith [hs.1, pi_pos], by nlinarith [hs.2, pi_pos]⟩
    have ht' : π * t ∈ Icc 0 π := ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
    have := injOn_cos hs' ht' hcos
    exact mul_left_cancel₀ pi_pos.ne' this
  have h0 : semi z 0 = 0 := by
    apply Complex.ext <;> simp [semi_re, semi_im]
  have h1 : semi z 1 = (z : ℂ) := by
    apply Complex.ext
    · rw [semi_re]; simp; ring
    · rw [semi_im]; simp
  have hH : MapsTo (semi z) (Ioo 0 1) H := by
    intro s hs
    change 0 < (semi z s).im
    rw [semi_im]
    exact mul_pos hz2 (sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, pi_pos])
      (by nlinarith [hs.2, pi_pos]))
  have hpre : ∀ s ∈ unitInterval, ((id : ℂ → ℂ) (semi z s)).im ≤ |z| / 2 := by
    intro s _
    rw [id, semi_im]
    nlinarith [Real.sin_le_one (π * s)]
  obtain ⟨a, ha, ha0, ha1, -⟩ := N15_4.crosscut_tube hc.continuousOn hinj h0 h1 hH
    continuousOn_id (show |z| / 2 < |z| / 2 + 1 by linarith) hpre
  exact ⟨a, ha, ha0, ha1⟩

/-- **The corridor through the excursion disk.** For a ready word whose left reading is `-2` from
the bank vertex `-x` on, with every left mark at or before that vertex, the chordal curve lands
with positive probability in any open interval `J` beyond the vertex, with all earlier real
contacts inside a prescribed neighborhood `U` of the launch. -/
theorem corridor_pos {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {x : ℝ} (hx : 0 < x)
    (hcum : ∀ r, x ≤ r → w.cum .left r = -2) (hmk : ∀ i : Fin w.left.length, -w.xL i ≤ x)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsConnected J) (hJ : J ⊆ Iio (-x))
    {U : Region} (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {l | ConfinedLanding l J univ U (∀ e, w.cum e 0 = 0)} := by
  obtain ⟨z, hzJ⟩ := hJc.nonempty
  have hzx : z < -x := hJ hzJ
  obtain ⟨a, ha, ha0, ha1⟩ := exists_semicircle (show z ≠ 0 by linarith)
  have hread : OpenReading w .left J (-2) := by
    refine ⟨hJo, hJc, fun t ht => ?_, fun t ht => ?_⟩
    · have := hJ ht
      change 0 < Side.left.sign * t
      simp only [Side.sign]
      simp only [mem_Iio] at this
      linarith
    · have htx : t < -x := hJ ht
      apply hcum
      rw [abs_of_neg (by linarith)]
      linarith
  have hdis : Disjoint J w.marks := by
    rw [Set.disjoint_left]
    intro t ht hm
    have htx : t < -x := hJ ht
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union] at hm
    rcases hm with h0 | ⟨i, hi⟩ | ⟨j, hj⟩
    · linarith
    · have := hmk i
      change w.xL i = t at hi
      linarith
    · have := hw.1.2.2.2 j
      change w.xR j = t at hj
      linarith
  have hr : (-2 : ℝ) ∈ Ioo (crit k) (avoid k) := by
    unfold crit avoid
    constructor <;> linarith [hk.1, hk.2]
  exact N5_4.n5_4_of_launch41 k w hk hw launch41 .left J (-2) hread hdis hr a ha ha0
    ⟨z, hzJ, ha1.symm⟩ univ U isOpen_univ (subset_univ _) hU

end IGBlueprint.Lib.N6_3Corridor
