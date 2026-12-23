import IGBlueprint.Lib.N18_1FinArcStage

/-!
# Node 18.1: the flow of a simple stage at a point of a pocket

`arcLeft`, `arcRight`: at a point of a left (right) pocket of a simple stage the angle of the flow tends to
`π` (to `0`), the argument of the derivative tends to minus the argument of the pocket chart, and on the
left the angle seen from the image of `0⁻` never falls below its limit, the angle of the coordinate.

The limits are the frozen value of node 4.5 for the words `adjacent 0 0` and `adjacent 1 0` at `k = 4`, where the
winding term vanishes, and `adjacent 0 0` at `k = 1`. The lower bound holds since the angle decreases in time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.StrongMarkov (GoodSt continuous_realDriver realDriver_zero)
open QuantumZipper (fwdHull fwdMap logDerivFwd IsForwardSol)
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace Arc

theorem chi_four : chi 4 = 0 := by
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  show 2 / √4 - √4 / 2 = 0
  rw [h]; norm_num

theorem chi_one : chi 1 = 3 / 2 := by
  show 2 / √1 - √1 / 2 = 3 / 2
  rw [Real.sqrt_one]; norm_num

theorem lam_four : lam 4 = π / 2 := by
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  show π / √4 = π / 2
  rw [h]

theorem lam_one : lam 1 = π := by
  show π / √1 = π
  rw [Real.sqrt_one, div_one]

/-- The trajectory of a real point is real. -/
theorem real_sol {W : ℝ → ℝ} (hW : Continuous W) {y t : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol W (y : ℂ) t v) :
    IsForwardSol W (y : ℂ) t (fun s => (((v s).re : ℝ) : ℂ)) := by
  have e : ∀ s ∈ Icc (0 : ℝ) t, v s = (((v s).re : ℝ) : ℂ) := fun s hs =>
    Complex.ext (by simp) (by simp [im_eq_zero_of_isForwardSol_real hW hv hs])
  refine ⟨hv.1.congr fun s hs => (e s hs).symm, fun s hs => ?_⟩
  have h1 := hv.2 s hs
  refine ⟨show (((v s).re : ℝ) : ℂ) ≠ 0 by rw [← e s hs]; exact h1.1, ?_⟩
  show (((v s).re : ℝ) : ℂ) = y - W s + ∫ r in (0 : ℝ)..s, 2 / (((v r).re : ℝ) : ℂ)
  rw [← e s hs]
  refine h1.2.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs.1] at hr
  show 2 / v r = 2 / (((v r).re : ℝ) : ℂ)
  rw [← e r ⟨hr.1, hr.2.trans hs.2⟩]

theorem lEnd_mem {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q y : ℝ} (hq : 0 ≤ q) (hy : y < 0)
    (h : Alive W (y : ℂ) q) : (fwdMap W q y).re ≤ lEnd W q := by
  refine le_csSup ⟨0, ?_⟩ ⟨y, hy, h, rfl⟩
  rintro _ ⟨x, hx, ⟨v, hv⟩, rfl⟩
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨hq, le_rfl⟩]
  exact (InteractingSLE.re_neg_of_isForwardSol hW hW0 hx hv q ⟨hq, le_rfl⟩).le

/-- **The angle seen from the image of `0⁻` decreases in time.** -/
theorem end_anti {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {z : ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : z ∈ QuantumZipper.H \ fwdHull W t) :
    (fwdMap W t z - lEnd W t).arg ≤ (fwdMap W s z - lEnd W s).arg := by
  have ht := hs.trans hst
  have hzs : z ∈ QuantumZipper.H \ fwdHull W s := ⟨hz.1, fun h => hz.2 (QuantumZipper.fwdHull_mono.1 hst h)⟩
  obtain ⟨u, hu⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht hz.1 hz.2
  have hue : ∀ r ∈ Icc (0 : ℝ) t, fwdMap W r z = u r := fun r hr =>
    InteractingSLE.fwdMap_eq_of_isForwardSol hW hu hr
  have huH : ∀ r ∈ Icc (0 : ℝ) t, 0 < (u r).im := fun r hr => by
    rw [← hue r hr]
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW hr.1
      ⟨hz.1, fun h => hz.2 (QuantumZipper.fwdHull_mono.1 hr.2 h)⟩
  have htH : fwdMap W t z ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht hz
  have hsH : fwdMap W s z ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs hzs
  have hc : ContinuousAt (fun x : ℝ => (fwdMap W t z - x).arg) (lEnd W t) := by
    have h1 : fwdMap W t z - (lEnd W t : ℂ) ∈ Complex.slitPlane := Or.inr (ne_of_gt (sub_mem_H htH _))
    exact (Complex.continuousAt_arg h1).comp (f := fun x : ℝ => fwdMap W t z - (x : ℂ)) (by fun_prop)
  by_contra hcon
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds (not_le.1 hcon)))
  have h0 := hball (y := lEnd W t - e / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hne : {c : ℝ | ∃ y : ℝ, y < 0 ∧ Alive W (y : ℂ) t ∧ c = (fwdMap W t (y : ℂ)).re}.Nonempty := by
    obtain ⟨y₀, hy₀, hal₀⟩ := exists_alive_left hW hW0 ht
    exact ⟨_, y₀, hy₀, hal₀, rfl⟩
  obtain ⟨_, ⟨y, hy, ⟨v, hv⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show lEnd W t - e / 2 < lEnd W t by linarith)
  have hve : ∀ r ∈ Icc (0 : ℝ) t, fwdMap W r y = v r := fun r hr =>
    InteractingSLE.fwdMap_eq_of_isForwardSol hW hv hr
  have h1 := arg_anti hu (real_sol hW hv) huH (InteractingSLE.re_neg_of_isForwardSol hW hW0 hy hv) hs hst le_rfl
  rw [← hue t ⟨ht, le_rfl⟩, ← hue s ⟨hs, hst⟩, ← hve t ⟨ht, le_rfl⟩, ← hve s ⟨hs, hst⟩] at h1
  have h2 := arg_mono htH hlt.le
  have h3 := arg_mono hsH (lEnd_mem hW hW0 hs hy (Alive.mono ⟨v, hv⟩ hs hst))
  linarith

/-- From times in `ℝ≥0` to real times. -/
theorem to_real {F : ℝ → ℝ} {c : ℝ} (h : Tendsto (fun s : ℝ≥0 => F s) atTop (𝓝 c)) : Tendsto F atTop (𝓝 c) := by
  refine (h.comp tendsto_real_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [Real.coe_toNNReal t ht]

section
variable {b : Stage} (hb : b ∈ GoodSt) (hinj : Function.Injective b.η) (hpos : ∀ t, 0 < t → 0 < (b.η t).im)
  {p : Pocket} (hp : p.ofChord b.path) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H)
include hb hinj hpos hp hζ

/-- The limit of the means in terms of angles. -/
theorem angle_lim (k l : ℝ) :
    let W := b.toDrive.realDriver
    let z := localCoord p.chart ζ
    Tendsto (fun s : ℝ≥0 => 1 / √k * (π - 2 * (fwdMap W s z).arg - l * (fwdMap W s z - lEnd W s).arg) -
        chi k * (logDerivFwd W s z).im) atTop
      (𝓝 (p.side.select (-lam k - lam k * l * (ζ.arg / π)) (lam k) + chi k * p.arg ζ)) := by
  intro W z
  have h := mean_lim hb hinj hpos hp k l 0 hζ
  have e : p.side.select (N9_5Fin.two (-lam k) (-(lam k * (1 + l))) ζ) (N9_5Fin.two (lam k * (1 + 0)) (lam k) ζ) =
      p.side.select (-lam k - lam k * l * (ζ.arg / π)) (lam k) := by
    cases p.side <;> (simp only [Side.select, N9_5Fin.two]; simp <;> ring)
  rw [e] at h
  refine h.congr fun s => ?_
  rw [mean_eq hb k l 0 s (pocket_out hb hinj hpos hp hζ s.coe_nonneg)]
  simp only [add_zero, mul_one, zero_mul, sub_zero]
  rfl

/-- The angle of the flow. -/
theorem arg_lim : Tendsto (fun t : ℝ => (fwdMap b.toDrive.realDriver t (localCoord p.chart ζ)).arg) atTop
    (𝓝 (p.side.select π 0)) := by
  refine to_real (F := fun t => (fwdMap b.toDrive.realDriver t (localCoord p.chart ζ)).arg) ?_
  have h := angle_lim hb hinj hpos hp hζ 4 0
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [chi_four, lam_four, h4, zero_mul, sub_zero, add_zero, mul_zero] at h
  have h' := h.const_sub (π / 2)
  convert h' using 2
  · ring
  · cases p.side <;> simp [Side.select]

/-- The argument of the derivative of the flow. -/
theorem deriv_lim : Tendsto (fun t : ℝ => (logDerivFwd b.toDrive.realDriver t (localCoord p.chart ζ)).im) atTop
    (𝓝 (-p.arg ζ)) := by
  refine to_real (F := fun t => (logDerivFwd b.toDrive.realDriver t (localCoord p.chart ζ)).im) ?_
  have h := angle_lim hb hinj hpos hp hζ 1 0
  have hA : Tendsto (fun s : ℝ≥0 => (fwdMap b.toDrive.realDriver s (localCoord p.chart ζ)).arg) atTop
      (𝓝 (p.side.select π 0)) := (arg_lim hb hinj hpos hp hζ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simp only [chi_one, lam_one, Real.sqrt_one, zero_mul, sub_zero, mul_zero, div_one, one_mul] at h
  have h' := ((hA.const_mul 2).const_sub π |>.sub h).const_mul (2 / 3)
  convert h' using 2
  · ring
  · cases p.side <;> simp [Side.select] <;> ring

/-- The angle seen from the image of `0⁻`, at a point of a left pocket. -/
theorem end_lim (hs : p.side = .left) : Tendsto (fun s : ℝ≥0 => (fwdMap b.toDrive.realDriver s (localCoord p.chart ζ) -
    lEnd b.toDrive.realDriver s).arg) atTop (𝓝 ζ.arg) := by
  have h := angle_lim hb hinj hpos hp hζ 4 1
  have hA : Tendsto (fun s : ℝ≥0 => (fwdMap b.toDrive.realDriver s (localCoord p.chart ζ)).arg) atTop
      (𝓝 (p.side.select π 0)) := (arg_lim hb hinj hpos hp hζ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [chi_four, lam_four, h4, zero_mul, sub_zero, add_zero, one_mul, mul_one, hs, Side.select, ite_true] at h hA
  have h' := ((hA.const_mul 2).const_sub π).sub (h.const_mul 2)
  convert h' using 2
  · ring
  · have := Real.pi_ne_zero
    field_simp
    ring

end

end Arc

/-- **The flow of a simple stage at a point of a left pocket.** -/
theorem arcLeft : ArcLeft := by
  intro b hb hinj hpos p hp hs ζ hζ W z
  have hout : ∀ t : ℝ, 0 ≤ t → z ∈ QuantumZipper.H \ fwdHull W t := fun t ht =>
    Arc.pocket_out hb hinj hpos hp hζ ht
  refine ⟨hout, ?_, Arc.deriv_lim hb hinj hpos hp hζ, fun t ht => ?_⟩
  · have h := Arc.arg_lim hb hinj hpos hp hζ
    rwa [hs] at h
  · refine le_of_tendsto (Arc.end_lim hb hinj hpos hp hζ hs) ?_
    filter_upwards [eventually_ge_atTop t.toNNReal] with s hts
    exact Arc.end_anti (continuous_realDriver hb) (realDriver_zero hb) ht (Real.toNNReal_le_iff_le_coe.1 hts)
      (hout s s.coe_nonneg)

/-- **The flow of a simple stage at a point of a right pocket.** -/
theorem arcRight : ArcRight := by
  intro b hb hinj hpos p hp hs ζ hζ W z
  refine ⟨fun t ht => Arc.pocket_out hb hinj hpos hp hζ ht, ?_, Arc.deriv_lim hb hinj hpos hp hζ⟩
  have h := Arc.arg_lim hb hinj hpos hp hζ
  rwa [hs] at h

end IGBlueprint.Lib.N18_1Fin
