import IGBlueprint.Lib.N69_2FinBnkAvo
import IGBlueprint.Lib.N69_2FinBnkFar
import IGBlueprint.Lib.N69_2FinBnkGrz
import IGBlueprint.Lib.N69_3FinPth

/-!
# Node 69.2, `BankStep`: the walks of the copies avoid the ports

`port_side` (deterministic): the real point of a copy which goes to a port, and the points just before it.
**`port_avoid`**: the walk of a copy does not visit this point, except the right walk of the first copy at the right port.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean ev)

variable {K : ℝ} {a : Arrival} {i : ℕ} {y : ℝ} {τ : Side} {w : Word} {u : ℂ}

/-- **The point of a copy which goes to a port.** -/
theorem port_side (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hi : i ≤ a.index.natAbs) (hf : fin a i y) (hv : imR a i y = a.port τ) (hy : y ≠ 0) :
    y ∈ τ.ray ∧ (0 < i → τ = if a.index < 0 then .left else .right) ∧ (i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + y)) ∧
      ∃ δ > 0, ∀ z, τ.sign * z ∈ Ioo (τ.sign * y - δ) (τ.sign * y) → FarAt a i z ∧ imR a i z ∈ uIoo a.seam (a.port τ) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hg := gap_ne (i := i) hz.mid
  have hlr := hm.1.trans hm.2
  have h0 : 0 < i → a.index ≠ 0 := fun h e => by rw [e] at hi; simp at hi; omega
  have hns : imR a i y ≠ srcV a i := fun e => hy (imR_inj hg hf (show fin a i 0 from Or.inr (by simpa using hg)) (e.trans imR_zero.symm))
  -- the old pole
  have hp : i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + y) := by
    by_cases hl : i = a.index.natAbs
    · exact Or.inl hl
    right
    have hex : gapV a i + y ≠ 0 := fun h' => hf.resolve_left hl (by linarith)
    have h4 : (clsV a - imR a i y) * (gapV a i + y) = gapV a i ^ 2 := by
      have h5 : (imR a i y - srcV a i) * (gapV a i + y) = gapV a i * y := by
        unfold imR; rw [ite_eq_right hl, add_sub_cancel_right]; exact div_mul_cancel₀ _ hex
      have h6 : clsV a = gapV a i + srcV a i := by unfold gapV; ring
      rw [h6]; linear_combination -h5
    have hsq : 0 < gapV a i ^ 2 := by positivity
    have h5 : clsV a - imR a i y ≠ 0 := fun h => by rw [h, zero_mul] at h4; exact hsq.ne h4
    have h6 : 0 < gapV a i * (clsV a - imR a i y) := by
      rw [hv] at h5 ⊢
      unfold gapV
      unfold clsV at h5 ⊢
      unfold srcV
      by_cases hs : a.index < 0
      · simp only [hs, ite_true] at h5 ⊢
        cases τ
        · exact absurd (sub_self _) h5
        · split_ifs
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · simp only [hs, ite_false] at h5 ⊢
        cases τ
        · split_ifs
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
        · exact absurd (sub_self _) h5
    have h7 : (gapV a i * (gapV a i + y)) * (gapV a i * (clsV a - imR a i y)) = gapV a i ^ 2 * gapV a i ^ 2 := by linear_combination gapV a i ^ 2 * h4
    have h8 : 0 < gapV a i ^ 2 * gapV a i ^ 2 := by positivity
    rw [← h7] at h8
    exact pos_of_mul_pos_left h8 h6.le
  have hpos : 0 < y * (imR a i y - srcV a i) := by
    by_cases hl : i = a.index.natAbs
    · have h2 : imR a i y - srcV a i = y := by unfold imR; rw [ite_eq_left hl]; ring
      rw [h2]; exact mul_self_pos.2 hy
    · have h1 := hp.resolve_left hl
      have hex : gapV a i + y ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
      have h5 : (imR a i y - srcV a i) * (gapV a i + y) = gapV a i * y := by
        unfold imR; rw [ite_eq_right hl, add_sub_cancel_right]; exact div_mul_cancel₀ _ hex
      have h2 : gapV a i ^ 2 * (y * (imR a i y - srcV a i)) = (imR a i y - srcV a i) ^ 2 * (gapV a i * (gapV a i + y)) := by linear_combination -(gapV a i * (imR a i y - srcV a i)) * h5
      have h3 : 0 < (imR a i y - srcV a i) ^ 2 * (gapV a i * (gapV a i + y)) := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hns)) h1
      rw [← h2] at h3
      exact pos_of_mul_pos_right h3 (sq_nonneg _)
  have hside : 0 < i → τ = if a.index < 0 then .left else .right := fun h => by
    rw [hv] at hns
    unfold srcV at hns
    rw [ite_eq_right h.ne'] at hns
    split_ifs at hns ⊢ <;> cases τ <;> first | rfl | exact absurd rfl hns
  have hray : y ∈ τ.ray := by
    show 0 < τ.sign * y
    have h1 : 0 < τ.sign * (a.port τ - srcV a i) := by
      rcases Nat.eq_zero_or_pos i with h | h
      · have e : srcV a i = a.seam := by unfold srcV; rw [ite_eq_left h]
        rw [e]; cases τ <;> simp only [Side.sign] <;> linarith
      · have h2 := hside h
        have e : srcV a i = a.port (if a.index < 0 then .right else .left) := by unfold srcV; rw [ite_eq_right h.ne']
        rw [e, h2]
        split_ifs <;> simp only [Side.sign] <;> linarith
    rw [hv] at hpos
    have h2 := mul_pos hpos h1
    have h3 : 0 < (a.port τ - srcV a i) ^ 2 * (τ.sign * y) := by rw [show (a.port τ - srcV a i) ^ 2 * (τ.sign * y) = y * (a.port τ - srcV a i) * (τ.sign * (a.port τ - srcV a i)) by ring]; exact h2
    exact pos_of_mul_pos_right h3 (sq_nonneg _)
  refine ⟨hray, hside, hp, ?_⟩
  have hN : ∀ᶠ x in 𝓝 y, i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + x) := by
    rcases hp with hl | hl
    · exact Eventually.of_forall fun _ => Or.inl hl
    · have hc : ContinuousAt (fun x : ℝ => gapV a i * (gapV a i + x)) y := by fun_prop
      exact (hc.eventually (lt_mem_nhds hl)).mono fun _ h => Or.inr h
  have hcy : ContinuousAt (imR a i) y := im_cont (hp.imp id fun h h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h)
  have hop : IsOpen {v : ℝ | 0 < τ.sign * (v - a.seam)} := isOpen_lt continuous_const (by fun_prop)
  have hv0 : 0 < τ.sign * (imR a i y - a.seam) := by rw [hv]; cases τ <;> simp only [Side.sign] <;> linarith
  have hO : ∀ᶠ x in 𝓝 y, imR a i x ∈ {v : ℝ | 0 < τ.sign * (v - a.seam)} := hcy.eventually (hop.mem_nhds hv0)
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (hN.and hO)
  rw [Real.ball_eq_Ioo] at h4
  refine ⟨δ, hδ, fun z hz' => ?_⟩
  have hzI : z ∈ Ioo (y - δ) (y + δ) := by cases τ <;> simp only [Side.sign] at hz' <;> constructor <;> linarith [hz'.1, hz'.2]
  obtain ⟨h5, h6⟩ := h4 z hzI
  have hmon : ∀ {x x' : ℝ}, x < x' → (i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + x)) → (i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + x')) → imR a i x < imR a i x' := fun hlt h h' => by
    refine im_mono hg hlt ?_
    by_cases hl : i = a.index.natAbs
    · exact Or.inl hl
    right
    have a1 := h.resolve_left hl
    have a2 := h'.resolve_left hl
    have h7 := mul_pos a1 a2
    refine pos_of_mul_pos_right (a := gapV a i ^ 2) ?_ (by positivity)
    calc (0:ℝ) < _ := h7
      _ = _ := by ring
  have h6' : 0 < τ.sign * (imR a i z - a.seam) := h6
  have hin : imR a i z ∈ uIoo a.seam (a.port τ) := by
    cases τ
    · simp only [Side.sign] at hz' h6'
      rw [uIoo_of_gt hm.1, ← hv]
      exact ⟨hmon (by linarith [hz'.2]) hp h5, by linarith⟩
    · simp only [Side.sign] at hz' h6'
      rw [uIoo_of_lt hm.2, ← hv]
      exact ⟨by linarith, hmon (by linarith [hz'.2]) h5 hp⟩
  refine ⟨⟨?_, ?_, fun h => ?_, ?_⟩, hin⟩
  · exact h5.imp id fun h h' => by rw [show gapV a i + z = 0 by linarith, mul_zero] at h; exact lt_irrefl _ h
  · cases τ
    · rw [uIoo_of_gt hm.1] at hin; exact ⟨hin.1, hin.2.trans hm.2⟩
    · rw [uIoo_of_lt hm.2] at hin; exact ⟨hm.1.trans hin.1, hin.2⟩
  · have h2 := hside h
    have e : srcV a i = a.port (if a.index < 0 then .right else .left) := by unfold srcV; rw [ite_eq_right h.ne']
    rw [e]
    rw [h2] at hin
    split_ifs at hin ⊢
    · rw [uIoo_of_gt hm.1] at hin; rw [uIcc_of_le hm.2.le]; exact fun h => absurd h.1 (not_le.2 hin.2)
    · rw [uIoo_of_lt hm.2] at hin; rw [uIcc_of_ge hm.1.le]; exact fun h => absurd h.2 (not_le.2 hin.1)
  · intro e
    rw [e, sub_self, mul_zero] at h6'; exact lt_irrefl _ h6'

/-- The reading of a copy just before a port. -/
theorem port_pre (hk : flowing a.k) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hi : i ≤ a.index.natAbs)
    (hf : fin a i y) (hv : imR a i y = a.port τ) (hy : y ≠ 0) {s : Side} (hex : ¬ (i = 0 ∧ s = .right ∧ τ = .right)) : Pre a.k s τ (clean (stp a i)) y := by
  obtain ⟨-, h1, -, δ, hδ, h2⟩ := port_side hz hi hf hv hy
  refine ⟨δ, hδ, fun z hz' => ?_⟩
  obtain ⟨h3, h4⟩ := h2 z hz'
  obtain ⟨-, -, -, -, h5, -⟩ := far_loc hz hi h3
  have h6 := far_read hk hθ hz hi h3 (s := s) h4 h5 h1 hex
  unfold Steps.reading at h6 ⊢
  rwa [(far_clean hz hb hi h3).2]

/-- The place of a port in a copy, as a function of the code. -/
def plc (i : ℕ) (τ : Side) (c : N69_3Fin.Cod) : ℝ :=
  let src : ℝ := if min i c.2.1.natAbs = 0 then c.2.2.2.2 else if c.2.1 < 0 then c.2.2.2.1 else c.2.2.1
  let cls : ℝ := if c.2.1 < 0 then c.2.2.1 else c.2.2.2.1
  let v : ℝ := τ.select c.2.2.1 c.2.2.2.1
  if min i c.2.1.natAbs = c.2.1.natAbs then v - src else (cls - src) * (v - src) / ((cls - src) - (v - src))

theorem plc_meas (i : ℕ) (τ : Side) : Measurable (plc i τ) := by
  have h : ∀ p : ℤ → Prop, MeasurableSet {c : N69_3Fin.Cod | p c.2.1} := fun p => (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {n : ℤ | p n}))
  have m1 : Measurable fun c : N69_3Fin.Cod => c.2.2.1 := by fun_prop
  have m2 : Measurable fun c : N69_3Fin.Cod => c.2.2.2.1 := by fun_prop
  have m3 : Measurable fun c : N69_3Fin.Cod => c.2.2.2.2 := by fun_prop
  have src : Measurable fun c : N69_3Fin.Cod => if min i c.2.1.natAbs = 0 then c.2.2.2.2 else if c.2.1 < 0 then c.2.2.2.1 else c.2.2.1 :=
    Measurable.ite (h fun n => min i n.natAbs = 0) m3 (Measurable.ite (h fun n => n < 0) m2 m1)
  have cls : Measurable fun c : N69_3Fin.Cod => if c.2.1 < 0 then c.2.2.1 else c.2.2.2.1 := Measurable.ite (h fun n => n < 0) m1 m2
  have v : Measurable fun c : N69_3Fin.Cod => τ.select c.2.2.1 c.2.2.2.1 := by cases τ; exacts [m1, m2]
  exact Measurable.ite (h fun n => min i n.natAbs = n.natAbs) (v.sub src) (((cls.sub src).mul (v.sub src)).div ((cls.sub src).sub (v.sub src)))

theorem plc_eq (i : ℕ) (τ : Side) (a : Arrival) : plc i τ (N69_3Fin.code a) = (miV a (cpyN a i) (a.port τ : ℂ)).re := by
  have e : ∀ v : ℝ, (miV a (cpyN a i) (v : ℂ)).re = if cpyN a i = a.index.natAbs then v - srcV a (cpyN a i) else
      gapV a (cpyN a i) * (v - srcV a (cpyN a i)) / (gapV a (cpyN a i) - (v - srcV a (cpyN a i))) := fun v => by
    unfold miV
    split_ifs
    · rw [← Complex.ofReal_sub, Complex.ofReal_re]
    · rw [← Complex.ofReal_re (gapV a (cpyN a i) * (v - srcV a (cpyN a i)) / (gapV a (cpyN a i) - (v - srcV a (cpyN a i))))]; push_cast; rfl
  rw [e]
  have h1 : srcV a (cpyN a i) = if min i a.index.natAbs = 0 then a.seam else if a.index < 0 then a.port .right else a.port .left := by
    unfold srcV cpyN; split_ifs <;> rfl
  have h2 : clsV a = if a.index < 0 then a.port .left else a.port .right := by unfold clsV; split_ifs <;> rfl
  have h3 : τ.select (a.port .left) (a.port .right) = a.port τ := by cases τ <;> rfl
  unfold gapV
  rw [h1, h2, ← h3]
  rfl

/-- **The walks of the copies avoid the ports.** -/
theorem port_avoid (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs,
    ∀ (s τ : Side) (y : ℝ), y ≠ 0 → fin (low K w u g) i y → imR (low K w u g) i y = (low K w u g).port τ → ¬ (i = 0 ∧ s = .right ∧ τ = .right) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (wlkV K (low K w u g) i s).run t ≠ realPt y := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hk := N47_2Fin.dual_flowing hK.1
  have key : ∀ (i : ℕ) (s τ : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u → N62_7Fin.Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam ∧
      ∀ σ : Side, 0 < σ.sign * plc i τ (N69_3Fin.code (low K w u g)) →
        Pre (dual K) s σ (clean (stp (low K w u g) (cpyN (low K w u g) i))) (plc i τ (N69_3Fin.code (low K w u g))) →
          ∀ t ∈ Ioo (0 : ℝ) 1, (wlkV K (low K w u g) (cpyN (low K w u g) i) s).run t ≠ realPt (plc i τ (N69_3Fin.code (low K w u g))) := fun i s τ => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
    have hcode : AEMeasurable (fun g => N69_3Fin.code (low K w u g)) ((w.field K).restrict (Reg K w u)) := N69_3Fin.code_meas hb h.given.1 (h2.mono fun g e => e.slit)
    have hY : AEMeasurable (fun g => plc i τ (N69_3Fin.code (low K w u g))) ((w.field K).restrict (Reg K w u)) := (plc_meas i τ).comp_aemeasurable hcode
    refine (ae_restrict_iff'₀ h1).1 ((h2.mono fun g e => e.slit).and (h.avoid hk s (h2.mono fun g h => N47_2Fin.permits_mono ?_ (N47_2Fin.side_sub s)) hY ?_))
    · exact stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)
    · filter_upwards [N62_5Fin.const_ae h.given] with g h3
      filter_upwards [h3] with g' h4
      have h5 : SameRecord.sameSetting (low K w u g') (low K w u g) := ⟨rfl, rfl, rfl, h4⟩
      rw [N69_3Fin.code_same h5]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun s => ae_all_iff.2 (key i s)] with g h hr i hi s τ y hy hf hv hex
  obtain ⟨hz, h1⟩ := h i s τ hr
  have e : cpyN (low K w u g) i = i := min_eq_left hi
  rw [plc_eq, e, ← hv, (mi_im (gap_ne hz.mid) hf).2] at h1
  exact h1 τ (port_side hz hi hf hv hy).1 (port_pre (a := low K w u g) hk (by show Side.right.θ + π - π = _; ring) hz hb hi hf hv hy hex)

end IGBlueprint.Lib.N69_2Fin
