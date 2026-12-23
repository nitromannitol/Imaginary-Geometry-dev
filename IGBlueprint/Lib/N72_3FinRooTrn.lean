import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N56_4FinGap

/-!
# Node 72.3: the band from the root and turns of the disk

`Has` and `Nr` do not change if the disk is turned; so the property `Rp` ("at each collision the rest has a band") is invariant (`N56_4Fin.Inv`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N60_4Fin (turnBy turnBy_pt turnBy_cont)

variable {r s : Radial} {b : ℝ}

theorem tip_add (hA : AllGen r.W) (hW : s.W = fun t => b + r.W t) (t : ℝ≥0) : s.tip t = cis b * r.tip t := by
  show radialTip s.W t = _
  rw [hW]; exact N61_2Fin.tip_rot hA.cont (hA.gen0 t) b

/-- **The lifted path of the turned path.** -/
theorem cover_add (hA : AllGen r.W) (hA' : AllGen s.W) (hW : s.W = fun t => b + r.W t) (t : ℝ≥0) :
    radialCoverTip s.W t = b + radialCoverTip r.W t := by
  have h2 : ∀ t, ∃ n : ℤ, (radialCoverTip s.W t - (b + radialCoverTip r.W t)) / (2 * π) = n := fun t => by
    have h1 : Complex.exp (Complex.I * radialCoverTip s.W t) = Complex.exp (Complex.I * (b + radialCoverTip r.W t)) := by
      rw [mul_add, Complex.exp_add, radialCoverTip_exp hA'.cont (hA'.gen0 t), radialCoverTip_exp hA.cont (hA.gen0 t)]
      have := tip_add hA hW t
      rw [mul_comm Complex.I]; exact this
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have hp : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [div_eq_iff hp]
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hn
  choose n hn using h2
  have hc : Continuous fun t => (radialCoverTip s.W t - (b + radialCoverTip r.W t)) / (2 * π) :=
    ((continuous_coverTip hA').sub (continuous_const.add (continuous_coverTip hA))).div_const _
  have h3 : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun t => ((n t : ℤ) : ℝ)) = fun t => ((radialCoverTip s.W t - (b + radialCoverTip r.W t)) / (2 * π)).re := by
      funext t; rw [hn t]; simp
    show Continuous fun t => ((n t : ℤ) : ℝ)
    rw [this]; exact Complex.continuous_re.comp hc
  have h4 : n t = n 0 := PreconnectedSpace.constant inferInstance h3
  have h5 := hn 0
  have h6 := hn t
  rw [radialCoverTip_zero hA'.cont (hA'.gen0 0), radialCoverTip_zero hA.cont (hA.gen0 0), hW] at h5
  have h7 : ((n 0 : ℤ) : ℂ) = 0 := by rw [← h5]; push_cast; simp
  rw [h4, h7, div_eq_zero_iff] at h6
  rcases h6 with h6 | h6
  · linear_combination h6
  · exact absurd h6 (by simp [Real.pi_ne_zero])

theorem cv_add (hA : AllGen r.W) (hA' : AllGen s.W) (hW : s.W = fun t => b + r.W t) : cv s = cv r := by
  funext t
  unfold cv
  rw [cover_add hA hA' hW, hW]
  push_cast; ring

theorem Nr.turn (hA : AllGen r.W) (hA' : AllGen s.W) (hW : s.W = fun t => b + r.W t) (h : Nr r) : Nr s := by
  have hc := cv_add hA hA' hW
  have h0 : cis (s.W 0) = cis b * cis (r.W 0) := by rw [hW]; exact N38_6Fin.cis_mul _ _
  refine ⟨hA', ?_, fun t ht h1 => ?_, by rw [hc]; exact h.neg, by rw [hc]; exact h.pos⟩
  · have h1 := h.lim.const_mul (cis b)
    rw [mul_zero] at h1
    exact h1.congr fun t => (tip_add hA hW t).symm
  · rw [tip_add hA hW, h0] at h1
    exact h.ret t ht (mul_left_cancel₀ (N56_1Fin.cis_ne b) h1)

/-- The path does not see the life. -/
theorem whole_of (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) (hr : r.life = ⊤) : Whole r where
  life := hr
  valid := ⟨(hA.tip0).continuousOn, fun t _ => hA.gen0 t⟩
  lim := hl
  cont := hA.cont

/-- **The band of the turned path.** -/
theorem root_turn {K : ℝ} {e : Prop} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0))
    (hW : s.W = fun t => b + r.W t) (h : Root K e s Y Z q V) : Root K e r Y Z q V := by
  have hc := turnBy_cont (cis (-b)) (N56_1Fin.cis_ne _)
  have hcc : cis (-b) * cis b = 1 := by rw [← N38_6Fin.cis_mul, neg_add_cancel, N56_1Fin.cis_zero']
  have e2 : ∀ x, pathF r x = turnBy (cis (-b)) (pathF s x) := fun x => by
    unfold pathF
    by_cases h1 : x < 1
    · rw [ite_eq_left h1, ite_eq_left h1, turnBy_pt, tip_add hA hW, ← mul_assoc, hcc, one_mul]
    · rw [ite_eq_right h1, ite_eq_right h1, turnBy_pt, mul_zero]
  have hw' : Whole (N68_3Fin.rot b ⟨r.W, r.V, ⊤⟩) := N68_3Fin.rot_whole (whole_of (r := ⟨r.W, r.V, ⊤⟩) hA hl rfl) hA b
  have hcp : ContinuousOn (pathF s) unitInterval := hw'.cont_path.congr fun x _ => by
    unfold pathF Radial.tip; rw [hW]; rfl
  have e1 : r.path = s.path.map (turnBy (cis (-b))) := by
    rw [path_def s, N62_7Fin.map_ofFun hcp (hc.comp_continuousOn hcp), path_def]
    exact N1_2.ofFun_congr fun x _ => e2 x
  have hY : ContinuousOn ConeCollision.raw Y.trace := h.cont.mono h.cover
  have hF : ∀ a : ℝ, (fun z => pt (cis a * value (ConeCollision.raw z))) = turnBy (cis a) ∘ ConeCollision.raw := fun a => by
    funext z
    obtain ⟨x, hx⟩ : ∃ x : ℂ, ConeCollision.raw z = pt x := by
      unfold ConeCollision.raw; split_ifs <;> exact ⟨_, rfl⟩
    show _ = turnBy (cis a) (ConeCollision.raw z)
    rw [hx]; rfl
  refine { h with path := ?_ }
  rw [e1, ← h.path, hF, hF, N60_4Fin.map_comp ((turnBy_cont _ (N56_1Fin.cis_ne _)).comp_continuousOn hY) hc.continuousOn]
  refine N60_4Fin.map_congr fun x _ => ?_
  obtain ⟨y, hy⟩ : ∃ y : ℂ, ConeCollision.raw x = pt y := by
    unfold ConeCollision.raw; split_ifs <;> exact ⟨_, rfl⟩
  show turnBy _ (ConeCollision.raw x) = turnBy _ (turnBy _ (ConeCollision.raw x))
  rw [hy, turnBy_pt, turnBy_pt, turnBy_pt, hW, N38_6Fin.cis_mul, ← mul_assoc, ← mul_assoc, hcc, one_mul]

theorem Has.turn {K c : ℝ} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) (hW : s.W = fun t => b + r.W t) (h : Has K c s) : Has K c r := by
  obtain ⟨Y, Z, V, q, h⟩ := h
  exact ⟨Y, Z, V, q, root_turn hA hl hW h⟩

/-- **At each collision the rest has a band.** -/
def Rp (K c : ℝ) (r : Radial) : Prop := ∀ t, Cl r t → Nr (r.rest t) → Has K c (r.rest t)

theorem rp_inv (K c : ℝ) : N56_4Fin.Inv (Rp K c) := by
  intro r s b hA hA' hW hV h t ht hn
  have hB : AllGen (r.rest t).W := N28_1Fin.allGen_shift hA t
  have hB' : AllGen (s.rest t).W := N28_1Fin.allGen_shift hA' t
  have e : (s.rest t).W = fun u => b + (r.rest t).W u := by
    funext u; show s.W (t + u) = b + r.W (t + u); rw [hW]
  have hWt : ∀ u, cis (s.W u) = cis b * cis (r.W u) := fun u => by rw [hW]; exact N38_6Fin.cis_mul _ _
  have hsub : ∀ x y : ℝ, cis (x - y) = cis x * (cis y)⁻¹ := fun x y => by
    rw [eq_mul_inv_iff_mul_eq₀ (N56_1Fin.cis_ne y), ← N38_6Fin.cis_mul, sub_add_cancel]
  refine (h t ⟨by rw [hV, ht.1, hWt], ?_⟩ (hn.turn hB hB' e)).turn hB hn.lim e
  obtain ⟨u, hu, h3⟩ := ht.2
  refine ⟨u, hu, fun x hx => ?_⟩
  have h4 := h3 x hx
  rw [hsub] at h4 ⊢
  rw [hV, hWt, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (N56_1Fin.cis_ne b), one_mul]
  exact h4

end IGBlueprint.Lib.N72_3Fin.Roo
