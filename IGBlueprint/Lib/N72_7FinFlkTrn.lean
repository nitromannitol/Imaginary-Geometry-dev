import IGBlueprint.Lib.N72_7FinFlkDefs
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N57_2FinLat

/-!
# Node 72.7, `FlankStep`: from the path of one mark to the path after the collision

`cov_turn`: the map of the cover turns with the driver. `fla_nor`: so the conclusion `Fla` does not see the turn to the angle `0`. `fut_ae`: what holds almost surely for the
path with one mark at the driver `0` holds for the turned path after the full fusion (ADAPTED COPY of a part of `meetStep` of 72.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverLog radialCoverLog_spec radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop fus_eq fusV_idx fus_mem)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

variable {W : Angle} {t : ℝ≥0}

theorem log_turn (hA : AllGen W) (c : ℝ) {z : ℂ} (hz : z ∈ closure D) :
    radialCoverLog (fun s => c + W s) t (cis c * z) = radialCoverLog W t z := by
  have hA' := N68_3Fin.allGen_turn hA c
  obtain ⟨a1, a2, a3⟩ := radialCoverLog_spec hA'.cont (hA'.gen0 t)
  obtain ⟨b1, b2, b3⟩ := radialCoverLog_spec hA.cont (hA.gen0 t)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * z ∈ closure D := fun s hs => by
    rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.1, hs.2, norm_nonneg z]
  have hc : Continuous fun s : ℝ => (s : ℂ) * z := by fun_prop
  have h := N49_3Fin.lift_const (θ := fun s : ℝ => radialCoverLog W t (s * z)) (θ' := fun s : ℝ => radialCoverLog (fun s => c + W s) t (cis c * (s * z))) zero_le_one
    (b1.comp hc.continuousOn hs) (a1.comp (continuous_const.mul hc).continuousOn fun s h => N68_3Fin.closure_turn (hs s h) c) (fun s h => ?_) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  · simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, mul_zero] at h
    rw [a2, b2, sub_self] at h
    exact sub_eq_zero.1 h
  · have hne : cis c ≠ 0 := N60_2Fin.cis_ne _
    by_cases h0 : (s : ℂ) * z = 0
    · simp only [h0, mul_zero]; rw [a2, b2]
    · rw [b3 _ (hs s h), a3 _ (N68_3Fin.closure_turn (hs s h) c), ite_eq_right h0, ite_eq_right (mul_ne_zero hne h0),
        N68_3Fin.inv_turn hA.cont (hA.gen0 t) c (N68_3Fin.closure_turn (hs s h) c), N68_3Fin.cis_back', mul_div_mul_left _ _ hne]

/-- **The map of the cover turns with the driver.** -/
theorem cov_turn (hA : AllGen W) (c : ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) : Lap.em (fun s => c + W s) t ζ = c + Lap.em W t ζ := by
  unfold Lap.em N23_1.radialCoverInv
  have e : Complex.exp (Complex.I * (((c + W t : ℝ) : ℂ) + 2 * π * ζ)) = cis c * Complex.exp (Complex.I * ((W t : ℂ) + 2 * π * ζ)) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, log_turn hA c]
  · push_cast; ring
  · rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp, Real.exp_le_one_iff]
    have : (Complex.I * ((W t : ℂ) + 2 * π * ζ)).re = -(2 * π * ζ.im) := by simp [Complex.mul_re]
    rw [this]; have := mul_nonneg Real.two_pi_pos.le hζ; linarith

/-- **The conclusion does not see the turn.** -/
theorem fla_nor {c : ℝ} {u : Radial} (hA : AllGen u.W) (hC : u ∈ Cset) (h : Fla (nor c u)) : Fla u := by
  have hW := nor_W (c := c) hC
  have hW0 : (nor c u).W 0 = 0 := by rw [hW]; ring
  have hA' : AllGen (nor c u).W := by rw [hW]; exact N68_3Fin.allGen_turn hA _
  have hV : ∀ t, (nor c u).V 0 t = u.V 0 t - u.W 0 := fun t => by
    unfold nor
    rw [fus_eq _ hC, N21_2Fin.turnR_V0]
    have h3 := fusV_idx (.one 0 0 c) (u.V 0) ⟨0, Nat.zero_lt_one⟩ t
    have h4 : (CircleWord.one 0 0 c).offset ⟨0, Nat.zero_lt_one⟩ = 0 := by unfold CircleWord.offset CircleWord.turns; simp [CircleWord.one]
    rw [h4, sub_zero] at h3
    have h5 : (N35_2Fin.fusR (.one 0 0 c) u).V 0 t = u.V 0 t := h3
    rw [h5]; ring
  have hg : (nor c u).oneGap = u.oneGap := by
    funext t; unfold Radial.oneGap; rw [hV, hW]; ring
  have hcv : cv (nor c u) = cv u := by
    funext t; unfold cv
    rw [N57_2Fin.coverTip_turn hA hA' (c := -u.W 0) (fun t => congrFun hW t) t, hW0]; push_cast; ring
  have hE : ∀ (t : ℝ≥0) (ζ : ℂ), 0 ≤ ζ.im → Fnr.Et (nor c u) t (pt ζ) = Fnr.Et u t (pt ζ) := fun t ζ hζ => by
    unfold Fnr.Et
    rw [ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), N59_2Fin.value_pt, hW0, hW, cov_turn hA _ hζ]; congr 2; push_cast; ring
  have hR : ∀ (t : ℝ≥0) (θ : ℝ), Fnr.Et (nor c u) t (realPt θ) = Fnr.Et u t (realPt θ) := fun t θ => hE t θ (by simp)
  obtain ⟨h1, h2⟩ := h
  refine ⟨hg ▸ h1, fun s hs t ht => ?_⟩
  have ht' : Fnr.Lan (nor c u) s t := by unfold Fnr.Lan; rw [hcv]; exact ht
  obtain ⟨a1, a2, a3, a4, ν, a5, a6⟩ := h2 s hs t ht'
  rw [hcv] at a4
  rw [hg] at a1 a2 a5 a6
  refine ⟨a1, fun x hx y hy e => a2 hx hy ?_, fun ζ hζ e => a3 ζ hζ ?_, a4, ν, a5, fun θ hθ => ?_⟩
  · obtain ⟨ζ, rfl, hζ, -⟩ := hx
    obtain ⟨ξ, rfl, hξ, -⟩ := hy
    rw [hE t ζ hζ, hE t ξ hξ]; exact e
  · rw [hE t ζ hζ, hE t 0 (by simp)]; exact e
  · rw [← hR]; exact a6 θ hθ

/-- **From the path of one mark to the path after the full fusion.** -/
theorem fut_ae {p : ConeProfile} (hp : Fit p) {A : Radial → Prop} (h : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), A r) :
    ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → A (nor p.c (r.rest (T p r))) := by
  have hP := prob_rad hp
  have ho := marked_ordered hp.1
  have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sound' p hp).mono fun r h => h.life
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / √p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (hlife.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hS := ae_sol hp hlife
  let R : Set Rec := {z | Fsd p.c z.2.2}
  let N : Set (Rec × Radial) := {x | nor p.c x.2 ∈ N₀}
  have hN : MeasurableSet N := ((measurable_nor _).comp measurable_snd) hN₂
  have h0 : ∀ z ∈ R, ∀ᵐ f ∂radial p.K (-p.b / √p.K) z.2.2, (z, f) ∉ N := fun z h1 =>
    nor_ae (hK0 hp) (N72_3Fin.low hp) h1 hN₂.compl (measure_eq_zero_iff_ae_notMem.1 hN₃)
  have hM : ∀ᵐ r ∂rad p, ∀ n : ℕ, (visitStop (meets p) 0 0 n r : ℝ≥0∞) < r.life → r.record (markedWord p) (visitStop (meets p) 0 0 n r) ∈ R →
      (r.record (markedWord p) (visitStop (meets p) 0 0 n r), r.rest (visitStop (meets p) 0 0 n r)) ∉ N := by
    rw [ae_all_iff]
    intro n
    have hτ : RecordStop (rad p) Radial.past (visitStop (meets p) 0 0 n) := recordStop_visitStop (obs_meets p) (hS.mono fun r h => h.meets_cont) 0 zero_le
    have h2 := (radialMarkov_all (μ := -p.b / √p.K) (hK0 hp) ho _ hτ).2
    have hP' : IsProbabilityMeasure (radial p.K (-p.b / √p.K) (markedWord p)) := hP
    exact ae_imp_of_ae_restrict (giv_out h2 hN h0)
  filter_upwards [hS, sound' p hp, hM, ae_radial_live_cuts (μ := -p.b / √p.K) (hK0 hp) ho hk] with r a2 a3 a4 a5 hf
  obtain ⟨n, hn⟩ := exists_nat_ge (T p r)
  have a6 := a4 n (by rw [a3.life]; exact ENNReal.coe_lt_top)
  rw [a2.visit_eq a3.fuse hn] at a6
  have hd : Fsd p.c (r.atCut (markedWord p) (T p r)) := fsd_cut (a5.2.2 _ (by rw [a3.life]; exact le_top)) hf
  by_contra h1
  exact a6 hd (hN₁ h1)

/-- **`Fla` after the full fusion.** -/
theorem fla_fut {p : ConeProfile} (hp : Fit p) (h : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), Fla r) :
    ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Fla (r.rest (T p r)) := by
  have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sound' p hp).mono fun r h => h.life
  filter_upwards [fut_ae hp h, sound' p hp, ae_sol hp hlife] with r h1 h2 h3 hf
  exact fla_nor (N28_1Fin.allGen_shift h2.gen _)
    ⟨h3.contW.comp (continuous_const.add continuous_id), fun i => (h3.contV i).comp (continuous_const.add continuous_id)⟩ (h1 hf)

end IGBlueprint.Lib.N72_7Fin.Flk
