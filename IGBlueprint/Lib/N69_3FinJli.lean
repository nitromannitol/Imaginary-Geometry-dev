import IGBlueprint.Lib.N69_3FinJty
import IGBlueprint.Lib.N7_4FinZSB

/-!
# Node 69.3, `JunctStep`: two walks along the boundary line

**`ray_tail`**: the end of the image of a ray, when the image is real and increasing, is a line piece. **`ray_head`**: the same for the beginning. **`lines_join`**:
two consecutive line pieces are one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clk)

variable {s : Side} {ξ : ℝ → ℝ} {x v z : ℝ} {Φ : SphereMap}

theorem sg_lt {a b : ℝ} (h : s.sign * a < s.sign * b) : a ≠ b := fun e => by rw [e] at h; exact lt_irrefl _ h

/-- The function of a monotone real curve on a smaller interval. -/
theorem line_sub (hξ : ContinuousOn ξ (Icc 0 1)) (hm : StrictMonoOn (fun u => s.sign * ξ u) (Icc 0 1)) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    Curve.ofFun (fun r => realPt (ξ (a + (c - a) * r))) = linePiece (ξ a) (ξ c) := by
  have hin : ∀ r ∈ Icc (0:ℝ) 1, a + (c - a) * r ∈ Icc (0:ℝ) 1 := fun r h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have h1 := mono_line (s := s) (ξ := fun r => ξ (a + (c - a) * r)) (hξ.comp (by fun_prop) hin) (fun r hr r' hr' h => by
    exact hm.monotoneOn (hin r hr) (hin r' hr') (by nlinarith)) (by
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
    exact sg_lt (hm ⟨ha, hac.le.trans hc⟩ ⟨ha.trans hac.le, hc⟩ hac))
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h1
  exact h1

/-- The end and the beginning of a monotone real curve. -/
theorem line_cut (hξ : ContinuousOn ξ (Icc 0 1)) (hm : StrictMonoOn (fun u => s.sign * ξ u) (Icc 0 1)) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) :
    ∃ a ∈ Ioo (0:ℝ) 1, (Curve.ofFun fun u => realPt (ξ u)).part τ 1 = linePiece (ξ a) (ξ 1) ∧
      (Curve.ofFun fun u => realPt (ξ u)).part 0 τ = linePiece (ξ 0) (ξ a) := by
  have hF : ContinuousOn (fun u => realPt (ξ u)) (Icc 0 1) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp_continuousOn hξ
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  obtain ⟨a, ha, rfl⟩ := hφ.surj ⟨hτ.1.le, hτ.2.le⟩
  have a0 : 0 < a := ha.1.lt_of_ne fun e => by rw [← e, hφ.toClk.zero] at hτ; exact lt_irrefl _ hτ.1
  have a1 : a < 1 := ha.2.lt_of_ne fun e => by rw [e, hφ.toClk.one] at hτ; exact lt_irrefl _ hτ.2
  have hs1 : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1 le_rfl
  have hs2 : Icc 0 a ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ha.2
  have h1 := N47_2Fin.part_of (d := Curve.ofFun fun u => realPt (ξ u)) (G := fun u => realPt (ξ u)) (σ := φ) a1.le (hφ.toClk.cont.mono hs1) (hφ.mono.mono hs1)
    fun t ht => hφ.run t (hs1 ht)
  have h2 := N47_2Fin.part_of (d := Curve.ofFun fun u => realPt (ξ u)) (G := fun u => realPt (ξ u)) (σ := φ) a0.le (hφ.toClk.cont.mono hs2) (hφ.mono.mono hs2)
    fun t ht => hφ.run t (hs2 ht)
  rw [hφ.toClk.one] at h1
  rw [hφ.toClk.zero] at h2
  exact ⟨a, ⟨a0, a1⟩, h1.trans (line_sub hξ hm ha.1 a1 le_rfl), h2.trans (line_sub hξ hm le_rfl a0 ha.2)⟩

/-- **Two consecutive line pieces are one.** -/
theorem lines_join (h1 : s.sign * v < s.sign * x) (h2 : s.sign * x < s.sign * z) : (linePiece v x).join (linePiece x z) = linePiece v z := by
  have key : ∀ p c y : ℝ, (linePiece c y).map (translate (p : ℂ)) = linePiece (p + c) (p + y) := fun p c y => by
    have h : Continuous fun t : ℝ => realPt (c + t * (y - c)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    refine (N47_2Fin.map_ofFun h.continuousOn (N5_2.continuous_translate _).continuousOn).trans ?_
    refine N1_2.ofFun_congr fun u _ => ?_
    show pt (((c + u * (y - c) : ℝ) : ℂ) + (p:ℂ)) = pt ((p + c + u * (p + y - (p + c)) : ℝ) : ℂ)
    congr 1; push_cast; ring
  have h3 := N7_4Fin.line_join (s := s) (y := x - v) (z := z - x) (by rw [mul_sub]; linarith) (by rw [mul_sub]; linarith)
  have h4 := congrArg (fun c : Curve => c.map (translate (v : ℂ))) h3
  rw [N44_2Fin.map_joinK (K := univ) isCompact_univ ?_ (subset_univ _) (subset_univ _) (N5_2.continuous_translate _).continuousOn, key, key, key,
    key, add_zero, add_zero, show v + (x - v) = x by ring, show v + (x - v + (z - x)) = z by ring] at h4
  · exact h4
  · rw [N8_2Fin.finish_line, key, add_zero, (N59_1Fin.line_simple (sg_lt (s := s) (by rw [show x - v + (z - x) = z - v by ring, mul_sub, mul_sub]; linarith))).2]
    show pt (0 + ((x - v : ℝ) : ℂ)) = pt ((x - v : ℝ) : ℂ)
    rw [zero_add]

/-- The function of the ray. -/
def rayF (s : Side) (u : ℝ) : Sph := if u < 1 then realPt (s.sign * u / (1 - u)) else pole

theorem rayF_cont (s : Side) : ContinuousOn (rayF s) (Icc 0 1) := N14_1.continuousOn_rayFun s

/-- **The end of the image of a ray.** -/
theorem ray_tail (hΦ : ContinuousOn Φ (closure half)) (hp : Φ pole = realPt x) {T₀ : ℝ} (h0 : 0 < T₀) {Ξ : ℝ → ℝ} (h1 : ∀ T, T₀ ≤ T → Φ (realPt (s.sign * T)) = realPt (Ξ T))
    (h2 : ∀ T T', T₀ ≤ T → T < T' → s.sign * Ξ T < s.sign * Ξ T') (h3 : ∀ T, T₀ ≤ T → s.sign * Ξ T < s.sign * x) :
    ∃ t ∈ Ico (0:ℝ) 1, ∀ τ ∈ Ioo (0:ℝ) 1, ∃ v, s.sign * v < s.sign * x ∧ (((alongRay s).part t 1).map Φ).part τ 1 = linePiece v x := by
  obtain ⟨φ, hφ⟩ := exists_clocked (rayF_cont s)
  set u₀ := T₀ / (1 + T₀) with hu₀
  have hu0 : 0 < u₀ := by positivity
  have hu1 : u₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hin : ∀ r ∈ Icc (0:ℝ) 1, u₀ + (1 - u₀) * r ∈ Icc u₀ 1 := fun r h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have hs : Icc u₀ 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu0.le le_rfl
  have hray : alongRay s = Curve.ofFun (rayF s) := rfl
  have hmem : ∀ u ∈ Icc (0:ℝ) 1, rayF s u ∈ closure half := fun u _ => by
    unfold rayF; split_ifs
    exacts [N7_3Fin.realPt_mem _, N1_1.pole_mem_closure_half]
  have e1 := N47_2Fin.part_of (d := alongRay s) (G := rayF s) (σ := φ) hu1.le (hφ.toClk.cont.mono hs) (hφ.mono.mono hs) fun t ht => by rw [hray]; exact hφ.run t (hs ht)
  rw [hφ.toClk.one] at e1
  -- the time of the ray
  let tm : ℝ → ℝ := fun u => u / (1 - u)
  have htm : ∀ u, u₀ ≤ u → u < 1 → T₀ ≤ tm u := fun u h4 h5 => by
    show T₀ ≤ u / (1 - u)
    rw [le_div_iff₀ (by linarith)]
    have : T₀ / (1 + T₀) ≤ u := h4
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith
  have hval : ∀ u, u₀ ≤ u → u < 1 → Φ (rayF s u) = realPt (Ξ (tm u)) := fun u h4 h5 => by
    unfold rayF
    rw [ite_eq_left h5, mul_div_assoc]; exact h1 _ (htm u h4 h5)
  let ξ : ℝ → ℝ := fun r => (value (Φ (rayF s (u₀ + (1 - u₀) * r)))).re
  have hξr : ∀ r ∈ Icc (0:ℝ) 1, Φ (rayF s (u₀ + (1 - u₀) * r)) = realPt (ξ r) := fun r hr => by
    rcases (hin r hr).2.eq_or_lt with h4 | h4
    · show _ = realPt (value (Φ (rayF s (u₀ + (1 - u₀) * r)))).re
      rw [h4]; unfold rayF; rw [ite_eq_right (lt_irrefl _), hp]; rfl
    · show _ = realPt (value (Φ (rayF s (u₀ + (1 - u₀) * r)))).re
      rw [hval _ (hin r hr).1 h4]; rfl
  have hξ1 : ξ 1 = x := by
    show (value (Φ (rayF s (u₀ + (1 - u₀) * 1)))).re = x
    rw [show u₀ + (1 - u₀) * 1 = 1 by ring]; unfold rayF; rw [ite_eq_right (lt_irrefl _), hp]; rfl
  have hξv : ∀ r ∈ Ico (0:ℝ) 1, ξ r = Ξ (tm (u₀ + (1 - u₀) * r)) ∧ u₀ ≤ u₀ + (1 - u₀) * r ∧ u₀ + (1 - u₀) * r < 1 := fun r hr => by
    have h4 : u₀ + (1 - u₀) * r < 1 := by nlinarith [hr.2]
    have h5 := (hin r ⟨hr.1, hr.2.le⟩).1
    refine ⟨?_, h5, h4⟩
    show (value (Φ (rayF s (u₀ + (1 - u₀) * r)))).re = _
    rw [hval _ h5 h4]; rfl
  have hm : StrictMonoOn (fun r => s.sign * ξ r) (Icc 0 1) := fun r hr r' hr' h => by
    obtain ⟨h4, h5, h6⟩ := hξv r ⟨hr.1, h.trans_le hr'.2⟩
    show s.sign * ξ r < s.sign * ξ r'
    rcases hr'.2.eq_or_lt with rfl | h7
    · rw [h4, hξ1]; exact h3 _ (htm _ h5 h6)
    · obtain ⟨h8, h9, h10⟩ := hξv r' ⟨hr'.1, h7⟩
      rw [h4, h8]
      refine h2 _ _ (htm _ h5 h6) ?_
      show _ / _ < _ / _
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hc0 : ContinuousOn (fun r => Φ (rayF s (u₀ + (1 - u₀) * r))) (Icc 0 1) :=
    hΦ.comp ((rayF_cont s).comp (by fun_prop) fun r hr => hs (hin r hr)) fun r hr => hmem _ (hs (hin r hr))
  have hξ : ContinuousOn ξ (Icc 0 1) := fun r hr => by
    have h4 : ContinuousAt value (Φ (rayF s (u₀ + (1 - u₀) * r))) := N59_2Fin.continuousAt_value' (by rw [hξr r hr]; exact N42_1Fin.realPt_ne_pole _)
    exact (Complex.continuous_re.continuousAt.comp h4).comp_continuousWithinAt (f := fun r => Φ (rayF s (u₀ + (1 - u₀) * r))) (hc0 r hr)
  refine ⟨φ u₀, ⟨(hφ.maps ⟨hu0.le, hu1.le⟩).1, lt_of_le_of_ne (hφ.maps ⟨hu0.le, hu1.le⟩).2 fun e => ?_⟩, fun τ hτ => ?_⟩
  · have h4 := hφ.run u₀ ⟨hu0.le, hu1.le⟩
    have h5 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [e] at h4; rw [hφ.toClk.one, h4] at h5
    unfold rayF at h5
    rw [ite_eq_left hu1, ite_eq_right (lt_irrefl (1:ℝ))] at h5
    exact N42_1Fin.realPt_ne_pole _ h5
  · have e2 : ((alongRay s).part (φ u₀) 1).map Φ = Curve.ofFun fun r => realPt (ξ r) := by
      rw [e1]
      refine (N47_2Fin.map_ofFun ((rayF_cont s).comp (by fun_prop) fun r hr => hs (hin r hr))
        (hΦ.mono (by rintro _ ⟨r, hr, rfl⟩; exact hmem _ (hs (hin r hr))))).trans ?_
      exact N1_2.ofFun_congr fun r hr => hξr r hr
    obtain ⟨a, ha, h4, -⟩ := line_cut hξ hm hτ
    refine ⟨ξ a, ?_, by rw [e2, h4, hξ1]⟩
    rw [← hξ1]; exact hm ⟨ha.1.le, ha.2.le⟩ ⟨zero_le_one, le_rfl⟩ ha.2

/-- **The beginning of the image of a ray.** -/
theorem ray_head (hΦ : ContinuousOn Φ (closure half)) {δ : ℝ} (h0 : 0 < δ) {Ξ : ℝ → ℝ} (h1 : ∀ T, 0 ≤ T → T ≤ δ → Φ (realPt (s.sign * T)) = realPt (Ξ T))
    (h2 : ∀ T T', 0 ≤ T → T < T' → T' ≤ δ → s.sign * Ξ T < s.sign * Ξ T') :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ τ ∈ Ioo (0:ℝ) 1, ∃ z, s.sign * Ξ 0 < s.sign * z ∧ (((alongRay s).part 0 t).map Φ).part 0 τ = linePiece (Ξ 0) z := by
  obtain ⟨φ, hφ⟩ := exists_clocked (rayF_cont s)
  set u₀ := δ / (1 + δ) with hu₀
  have hu0 : 0 < u₀ := by positivity
  have hu1 : u₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hin : ∀ r ∈ Icc (0:ℝ) 1, 0 + (u₀ - 0) * r ∈ Icc 0 u₀ := fun r h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have hs : Icc 0 u₀ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hu1.le
  have hray : alongRay s = Curve.ofFun (rayF s) := rfl
  have hmem : ∀ u ∈ Icc (0:ℝ) 1, rayF s u ∈ closure half := fun u _ => by
    unfold rayF; split_ifs
    exacts [N7_3Fin.realPt_mem _, N1_1.pole_mem_closure_half]
  have e1 := N47_2Fin.part_of (d := alongRay s) (G := rayF s) (σ := φ) hu0.le (hφ.toClk.cont.mono hs) (hφ.mono.mono hs) fun t ht => by rw [hray]; exact hφ.run t (hs ht)
  rw [hφ.toClk.zero] at e1
  let tm : ℝ → ℝ := fun u => u / (1 - u)
  have htm : ∀ u, 0 ≤ u → u ≤ u₀ → 0 ≤ tm u ∧ tm u ≤ δ := fun u h4 h5 => by
    refine ⟨div_nonneg h4 (by linarith), ?_⟩
    show u / (1 - u) ≤ δ
    rw [div_le_iff₀ (by linarith)]
    have : u ≤ δ / (1 + δ) := h5
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  let ξ : ℝ → ℝ := fun r => Ξ (tm (0 + (u₀ - 0) * r))
  have hξr : ∀ r ∈ Icc (0:ℝ) 1, Φ (rayF s (0 + (u₀ - 0) * r)) = realPt (ξ r) := fun r hr => by
    obtain ⟨h4, h5⟩ := hin r hr
    unfold rayF
    rw [ite_eq_left (h5.trans_lt hu1), mul_div_assoc]
    exact h1 _ (htm _ h4 h5).1 (htm _ h4 h5).2
  have hξ0 : ξ 0 = Ξ 0 := by
    show Ξ ((0 + (u₀ - 0) * 0) / _) = _
    rw [mul_zero, add_zero, zero_div]
  have hm : StrictMonoOn (fun r => s.sign * ξ r) (Icc 0 1) := fun r hr r' hr' h => by
    obtain ⟨h4, h5⟩ := hin r hr
    obtain ⟨h6, h7⟩ := hin r' hr'
    refine h2 _ _ (htm _ h4 h5).1 ?_ (htm _ h6 h7).2
    show _ / _ < _ / _
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hc0 : ContinuousOn (fun r => Φ (rayF s (0 + (u₀ - 0) * r))) (Icc 0 1) :=
    hΦ.comp ((rayF_cont s).comp (by fun_prop) fun r hr => hs (hin r hr)) fun r hr => hmem _ (hs (hin r hr))
  have hξ : ContinuousOn ξ (Icc 0 1) := by
    refine ContinuousOn.congr (f := fun r => (value (Φ (rayF s (0 + (u₀ - 0) * r)))).re) (fun r hr => ?_) fun r hr => by show _ = (value (Φ _)).re; rw [hξr r hr]; rfl
    have h4 : ContinuousAt value (Φ (rayF s (0 + (u₀ - 0) * r))) := N59_2Fin.continuousAt_value' (by rw [hξr r hr]; exact N42_1Fin.realPt_ne_pole _)
    exact (Complex.continuous_re.continuousAt.comp h4).comp_continuousWithinAt (f := fun r => Φ (rayF s (0 + (u₀ - 0) * r))) (hc0 r hr)
  refine ⟨φ u₀, ⟨lt_of_le_of_ne (hφ.maps ⟨hu0.le, hu1.le⟩).1 fun e => ?_, (hφ.maps ⟨hu0.le, hu1.le⟩).2⟩, fun τ hτ => ?_⟩
  · have h4 := hφ.run u₀ ⟨hu0.le, hu1.le⟩
    have h5 := hφ.run 0 ⟨le_rfl, zero_le_one⟩
    rw [← e] at h4; rw [hφ.toClk.zero, h4] at h5
    unfold rayF at h5
    rw [ite_eq_left hu1, ite_eq_left zero_lt_one] at h5
    have h6 := N7_3Fin.realPt_inj h5
    rw [mul_zero, zero_div, div_eq_zero_iff, mul_eq_zero] at h6
    rcases h6 with (h6 | h6) | h6
    · have := sg_sq s; rw [h6, mul_zero] at this; exact zero_ne_one this
    · exact hu0.ne' h6
    · linarith
  · have e2 : ((alongRay s).part 0 (φ u₀)).map Φ = Curve.ofFun fun r => realPt (ξ r) := by
      rw [e1]
      refine (N47_2Fin.map_ofFun ((rayF_cont s).comp (by fun_prop) fun r hr => hs (hin r hr))
        (hΦ.mono (by rintro _ ⟨r, hr, rfl⟩; exact hmem _ (hs (hin r hr))))).trans ?_
      exact N1_2.ofFun_congr fun r hr => hξr r hr
    obtain ⟨a, ha, -, h4⟩ := line_cut hξ hm hτ
    refine ⟨ξ a, ?_, by rw [e2, h4, hξ0]⟩
    rw [← hξ0]; exact hm ⟨le_rfl, zero_le_one⟩ ⟨ha.1.le, ha.2.le⟩ ha.1

end IGBlueprint.Lib.N69_3Fin
