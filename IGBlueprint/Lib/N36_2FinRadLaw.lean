import IGBlueprint.Lib.N36_2FinRadTrn
import IGBlueprint.Lib.N36_2FinWidCod

/-!
# Node 36.2, `RadStep`: the disk kernel at the word of the chain

`turns_mk`: the map `mk'` takes the radial law of the word of the target to the one of the word of the chain, with all that
`kernel_image` needs. `read_target`: at almost every field of the chain, the radial path read from the turned field at the word of the
target is the path of the chain, turned back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

variable {α K θ q μ β : ℝ} {r : Radial}

/-- The map `mk` with a guard. -/
def mk' (θ : ℝ) (r : Radial) : Radial := if r ∈ Cset then mk θ r else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem mk'_eq (h : r ∈ Cset) : mk' θ r = mk θ r := ite_eq_left h

theorem measurable_mk' (θ : ℝ) : Measurable (mk' θ) := by
  refine N35_2Fin.measurable_of_mem (fun t => ?_) (fun i t => ?_) ?_ fun r => ?_
  · have : (fun x => (mk' θ x).W t) = fun x => if x ∈ Cset then x.W t + θ else 0 := by
      funext x; unfold mk'; split_ifs <;> rfl
    rw [this]; exact ((N35_2Fin.measurable_W t).add_const _).ite measurableSet_Cset measurable_const
  · have : (fun x => (mk' θ x).V i t) = fun x => if x ∈ Cset then (if i = 0 then x.V 1 t + (θ - 2 * π) else 0) else 0 := by
      funext x; unfold mk'; split_ifs with h h' <;> first | rfl | (subst h'; rfl) | exact congrFun (mk_V h') t
    rw [this]
    refine Measurable.ite measurableSet_Cset ?_ measurable_const
    split_ifs
    · exact (N35_2Fin.measurable_V 1 t).add_const _
    · exact measurable_const
  · have : (fun x => (mk' θ x).life) = fun x => if x ∈ Cset then x.life else ⊤ := by
      funext x; unfold mk'; split_ifs <;> rfl
    rw [this]; exact OneUnique.measurable_life.ite measurableSet_Cset measurable_const
  · unfold mk'
    split_ifs with h
    · exact cont_mk h
    · exact ⟨continuous_const, fun _ => continuous_const⟩

/-- The type of the past. -/
abbrev Hst := (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞

/-- The map on the past. -/
def mkQ (θ : ℝ) (z : Hst) : Hst :=
  (fun s => z.1 s + θ, fun i s => if i = 0 then z.2.1 1 s + (θ - 2 * π) else 0, z.2.2)

theorem measurable_mkQ (θ : ℝ) : Measurable (mkQ θ) := by
  refine (Measurable.of_eval fun s => ((measurable_pi_apply s).comp measurable_fst).add_const _).prodMk
    (Measurable.prodMk ?_ measurable_snd.snd)
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact ((measurable_pi_apply s).comp ((measurable_pi_apply 1).comp measurable_snd.fst)).add_const _
  · simp only [hi, ite_false]; exact measurable_const

theorem past_mk (t : ℝ≥0) : (mk θ r).past t = mkQ θ (r.past t) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i s
  by_cases hi : i = 0
  · subst hi; rfl
  · show (if i = 0 then _ else _) = (if i = 0 then _ else _)
    rw [ite_eq_right hi, ite_eq_right hi]

/-- The word of the chain has the image of the law. -/
theorem radial_mk (hq : 0 < q) (hK : 4 < K) (h : α ∈ Ioo 0 π) : radial q μ (rcw θ α K) = (radial q μ (cw α K)).map (mk' θ) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq (legal_cw hK h).1 (live_cw hK)
  refine N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (ordered_rcw h)) ⟨⟨_, _, P⟩, F, mk' θ ∘ X, _, ⟨hP,
    (measurable_mk' θ).comp hX, hB, fun t => ?_, ?_⟩, ((measurable_mk' θ).comp hX).aemeasurable, ?_⟩
  · have : (fun ω => (mk' θ (X ω)).past t) = mkQ θ ∘ fun ω => (X ω).past t := by
      funext ω; rw [mk'_eq (hXc ω), past_mk]; rfl
    show Measurable[F t] (fun ω => (mk' θ (X ω)).past t)
    rw [this]; exact (measurable_mkQ θ).comp (hA t)
  · filter_upwards [hs] with ω hω
    show (mk' θ (X ω)).solves _ _ _ _
    rw [mk'_eq (hXc ω)]; exact solves_mk hK hω
  · rw [← hL, Measure.map_map (measurable_mk' θ) hX]

/-! ### The Poisson kernel -/

theorem map_turn (W : Angle) (t : ℝ≥0) (c : ℝ) {z : ℂ} (hz : z ∈ radialDomain W t) :
    radialMap (fun s => W s + c) t (cis c * z) = cis c * radialMap W t z := by
  obtain ⟨y, hy⟩ := hz
  have h1 := N20_1.DiskSol.rotate hy c
  rw [show (fun s => W s + c) = fun s => c + W s from funext fun s => add_comm _ _, radialMap_eq h1, radialMap_eq hy]

theorem dom_turn (W : Angle) (t : ℝ≥0) (c : ℝ) (w : ℂ) : w ∈ radialDomain (fun s => W s + c) t ↔ cis (-c) * w ∈ radialDomain W t := by
  rw [show (fun s => W s + c) = fun s => c + W s from funext fun s => add_comm _ _, N20_1.radialDomain_rotate]
  constructor
  · rintro ⟨z, hz, rfl⟩
    show cis (-c) * (cis c * z) ∈ _
    rwa [← mul_assoc, cis_neg_mul, one_mul]
  · exact fun h => ⟨_, h, by show cis c * (cis (-c) * w) = w; rw [← mul_assoc, cis_mul_neg, one_mul]⟩

theorem poisson_mk (t : ℝ≥0) (w : ℂ) : (mk θ r).poisson t w = r.poisson t (cis (-θ) * w) := by
  unfold Radial.poisson
  show (if w ∈ radialDomain (fun s => r.W s + θ) t then (radQ (radialMap (fun s => r.W s + θ) t w * cis (-(r.W t + θ)))).re else 0) =
    if cis (-θ) * w ∈ radialDomain r.W t then (radQ (radialMap r.W t (cis (-θ) * w) * cis (-r.W t))).re else 0
  by_cases h : cis (-θ) * w ∈ radialDomain r.W t
  · rw [ite_eq_left ((dom_turn _ _ _ _).2 h), ite_eq_left h]
    have h1 := map_turn r.W t θ h
    rw [← mul_assoc, cis_mul_neg, one_mul] at h1
    rw [h1, neg_add, cis_add]
    congr 2
    linear_combination (radialMap r.W t (cis (-θ) * w) * cis (-r.W t)) * cis_mul_neg θ
  · rw [ite_eq_right (mt (dom_turn _ _ _ _).1 h), ite_eq_right h]

theorem inn_mk (t : ℝ≥0) : (mk θ r).innovation (rcw θ α K) q β t = r.innovation (cw α K) q β t := by
  unfold Radial.innovation
  rw [force_mk]
  show (r.W t + θ - (θ + 2 * α) + _) / _ - _ = (r.W t - 2 * α + _) / _ - _
  ring

theorem turns_mk (hq : 0 < q) (hK : 4 < K) (h : α ∈ Ioo 0 π) : Turns q β θ (cw α K) (rcw θ α K) (mk' θ) :=
  ⟨measurable_mk' θ, radial_mk hq hK h, fun r hr t => by rw [mk'_eq hr, inn_mk], fun r hr t w => by rw [mk'_eq hr, poisson_mk],
    fun r hr => by rw [mk'_eq hr]; rfl⟩

/-! ### The mean -/

theorem chi_eq (hK : 0 < K) : chi K = (4 - K) / (2 * Real.sqrt K) := by
  have h1 := Real.mul_self_sqrt hK.le
  have h2 := (Real.sqrt_pos.2 hK).ne'
  show 2 / Real.sqrt K - Real.sqrt K / 2 = _
  field_simp
  nlinarith

theorem harm_cw (C : ℝ) (z : ℂ) : (cw α K).harmonic K C z = C - (2 * α + (K - 6) * π) / Real.sqrt K -
    2 / Real.sqrt K * (1 - z * cis (-(2 * α))).arg - (K - 6) / Real.sqrt K * (1 - z).arg := by
  have h1 : cis (-(2 * π)) = 1 := by
    have := N34_5FinDsk.cis_turn 0 (-1)
    rw [cis_zero] at this
    rw [← this]; congr 1; push_cast; ring
  unfold CircleWord.harmonic
  rw [sum_cw, sum_cw]
  show C - (2 * α + (0 * _ + (K - 6) * (2 * π) + 0 * _) / 2) / _ - 2 / _ * (1 - z * cis (-(2 * α))).arg -
    (0 / _ * _ + (K - 6) / _ * (1 - z * cis (-(2 * π))).arg + 0 / _ * _) = _
  rw [h1, mul_one]
  ring

/-- The constant of the chain. -/
def cc (K : ℝ) : ℝ := (ordinaryInversion (dual K)).C + (ordinaryInversion (dual K)).P

theorem harm_eq (hK : 4 < K) {y : ℂ} (hy : y ∈ H) (w : ℂ) : (rcw θ y.arg K).harmonic K (cc K) w =
    (cw y.arg K).harmonic K (Word.bare.diskConstant K y) (cis (-θ) * w) + chi K * θ := by
  have hK0 : 0 < K := by linarith
  have hdd : dual (dual K) = K := N18_1Fin.dual_dual hK0
  have hC : cc K = -(3 * π * chi K / 2) - (K - 6) * π / (2 * Real.sqrt K) := by
    show π * chi (dual (dual K)) / 2 - (dual (dual K) - 6) * π / (2 * Real.sqrt (dual (dual K))) + 2 * π * chi (dual (dual (dual K))) = _
    rw [hdd]
    have : chi (dual K) = -chi K := by
      have h1 := N72_10Fin.chi_neg_dual hK0
      linarith
    rw [this]; ring
  have hm : Word.bare.mean K y = lam K - 2 * lam K * (y.arg / π) := by
    rw [N36_2Fin.bare_mean K hy]; unfold N9_5Fin.two; ring
  have hD : Word.bare.diskConstant K y = Word.bare.mean K y - chi K * (π / 2) - (cw y.arg K).harmonic K 0 0 := by
    unfold Word.diskConstant; rw [circ_eq]
  unfold rcw
  rw [N34_5FinDsk.harm_rec, harm_cw, hD, harm_cw, hm, hC]
  have e1 : cis (-θ) * w * cis (-(2 * y.arg)) = w * cis (-(θ + 2 * y.arg)) := by
    rw [neg_add, cis_add]; ring
  rw [e1, mul_comm (cis (-θ)) w]
  simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero]
  have h2 := (Real.sqrt_pos.2 hK0).ne'
  have h3 := Real.pi_pos.ne'
  rw [chi_eq hK0, show lam K = π / Real.sqrt K from rfl]
  field_simp
  ring

end IGBlueprint.Lib.N36_2Fin.Rad
