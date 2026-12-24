import IGBlueprint.Lib.N11_4RrdBnk
import IGBlueprint.Lib.N11_4RusOrd
import IGBlueprint.Lib.N11_4RflPath

/-!
# Node 11.4, `ReadStep`: a bank along a wall

Of a flank `C` along a wall only this is known: within the level `-20L` it lies on the ray `t`.  The ray itself, `wal e t'`, is taken as
the flank `F` of `N11_4RrdBnk`, and the part of `C` which is far away is counted to the path (`rooted_far`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.R11w.Rrd

open IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4Rch (turn_turn ray_off)
open IGBlueprint.Lib.N11_4FrC (line_cl turn_cl)

local notation "I" => unitInterval

/-! ### The ray as a path -/

/-- A ray of the line from `0` to the pole. -/
def ry (t : Side) (u : ℝ) : Sph := if u = 1 then pole else realPt (t.sign * (u / (1 - u)))

/-- The same from the end `e`. -/
def wal (e : End) (t : Side) (u : ℝ) : Sph := e.turn (ry t u)

theorem ry_lt {t : Side} {u : ℝ} (h : u < 1) : ry t u = realPt (t.sign * (u / (1 - u))) := ite_eq_right h.ne

theorem sign_ne (t : Side) : t.sign ≠ 0 := by cases t <;> simp [Side.sign]

theorem sign_abs (t : Side) : |t.sign| = 1 := by cases t <;> simp [Side.sign]

theorem ry_cont (t : Side) : ContinuousOn (ry t) I := by
  intro u hu
  rcases hu.2.lt_or_eq with h | rfl
  · have h1 : ContinuousAt (fun u : ℝ => realPt (t.sign * (u / (1 - u)))) u := by
      refine (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp ?_
      exact continuousAt_const.mul (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Iio.mem_nhds h] with v hv
    exact (ry_lt hv).symm
  · have h1 : Tendsto (ry t) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 pole) := by
      have h2 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[Ico (0 : ℝ) 1] 1) atTop := by
        have h3 : Tendsto (fun u : ℝ => 1 - u) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with v hv
            exact sub_pos.2 hv.2
        simp only [div_eq_mul_inv]
        exact (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun u : ℝ => u) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 1)).pos_mul_atTop
          one_pos (tendsto_inv_nhdsGT_zero.comp h3)
      have h4 : Tendsto (fun u : ℝ => ((t.sign * (u / (1 - u)) : ℝ) : ℂ)) (𝓝[Ico (0 : ℝ) 1] 1) (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun u => ?_) h2
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sign_abs, one_mul]
        exact le_abs_self _
      refine (OnePoint.tendsto_coe_infty.comp h4).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (ry_lt hv.2).symm
    have e1 : I = insert (1 : ℝ) (Ico 0 1) := (Ico_insert_right zero_le_one).symm
    rw [e1]
    refine ContinuousWithinAt.insert ?_
    show Tendsto _ _ (𝓝 (ry t 1))
    rw [show ry t 1 = pole from ite_eq_left rfl]
    exact h1

theorem div_inj {u v : ℝ} (hu : u < 1) (hv : v < 1) (h : u / (1 - u) = v / (1 - v)) : u = v := by
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

theorem ry_inj (t : Side) : InjOn (ry t) I := by
  intro u hu v hv h
  rcases hu.2.lt_or_eq with h1 | rfl <;> rcases hv.2.lt_or_eq with h2 | rfl
  · rw [ry_lt h1, ry_lt h2] at h
    exact div_inj h1 h2 (mul_left_cancel₀ (sign_ne t) (Complex.ofReal_injective (OnePoint.coe_injective h)))
  · rw [ry_lt h1] at h
    exact absurd h (by rw [show ry t 1 = pole from ite_eq_left rfl]; exact OnePoint.coe_ne_infty _)
  · rw [ry_lt h2] at h
    exact absurd h.symm (by rw [show ry t 1 = pole from ite_eq_left rfl]; exact OnePoint.coe_ne_infty _)
  · rfl

theorem ry_real (t : Side) (u : ℝ) : ry t u ∈ closure half ∧ ry t u ∉ half := by
  unfold ry
  split_ifs
  · exact ⟨N4_5.pole_mem_closure_half, N17_2Comp.pole_not_mem_half⟩
  · exact ⟨line_cl _, N11_4FrC.line_off _⟩

section
variable {e : End} {t : Side}

theorem wal_cont : ContinuousOn (wal e t) I := (turnHomeo e).continuous.comp_continuousOn (ry_cont t)

theorem wal_inj : InjOn (wal e t) I := fun _ hu _ hv h => ry_inj t hu hv ((turnHomeo e).injective h)

theorem wal_half (u : ℝ) : wal e t u ∈ closure half := turn_cl e (ry_real t u).1

theorem wal_off (u : ℝ) : wal e t u ∉ half := fun h => (ry_real t u).2 ((turn_mem_half e _).1 h)

theorem wal_zero : wal e t 0 = e.turn (pt 0) := by
  unfold wal; rw [ry_lt one_pos, zero_div, mul_zero, N7_3Fin.realPt_zero]

theorem wal_one : wal e t 1 = e.turn pole := by unfold wal; rw [show ry t 1 = pole from ite_eq_left rfl]

/-- The levels along the ray. -/
theorem wal_near {u d : ℝ} (hu : u ∈ I) : wal e t u ∈ e.near d ↔ u < Real.exp (-d) / (1 + Real.exp (-d)) := by
  have hr := Real.exp_pos (-d)
  have hr1 : Real.exp (-d) / (1 + Real.exp (-d)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  rcases hu.2.lt_or_eq with h | rfl
  · have h1 : 0 < 1 - u := by linarith
    have h2 : 0 ≤ u / (1 - u) := div_nonneg hu.1 h1.le
    rw [near_eq_preimage, mem_preimage, show turnHomeo e (wal e t u) = ry t u from turn_turn _ _, ry_lt h, lt_div_iff₀ (by linarith)]
    constructor
    · rintro ⟨z, hz, h3⟩
      rw [OnePoint.coe_injective h3, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, sign_abs, one_mul,
        abs_of_nonneg h2, div_lt_iff₀ h1] at hz
      linarith
    · intro h3
      refine ⟨_, ?_, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, sign_abs, one_mul, abs_of_nonneg h2, div_lt_iff₀ h1]
      linarith
  · rw [wal_one]
    exact ⟨fun h => (N11_4Rfl.other_not_near e _ h).elim, fun h => absurd h (not_lt.2 hr1.le)⟩

/-- A point of the closed ray, but the other end, is on the path. -/
theorem wal_mem {t' : Side} (ht : ∀ q ∈ closure t.physicalRay, q ≠ e.turn pole → ∃ w : ℝ, 0 ≤ t'.sign * w ∧ e.turn q = realPt w)
    {q : Sph} (hq : q ∈ closure t.physicalRay) (hne : q ≠ e.turn pole) : q ∈ wal e t' '' I := by
  obtain ⟨w, hw, h⟩ := ht q hq hne
  set v := t'.sign * w with hv
  have h1 : 0 < 1 + v := by linarith
  have hvw : t'.sign * v = w := by
    rw [hv, ← mul_assoc, show t'.sign * t'.sign = 1 by cases t' <;> simp [Side.sign], one_mul]
  refine ⟨v / (1 + v), ⟨div_nonneg hw h1.le, (div_le_one h1).2 (by linarith)⟩, ?_⟩
  unfold wal
  rw [ry_lt ((div_lt_one h1).2 (by linarith)), show v / (1 + v) / (1 - v / (1 + v)) = v by field_simp; ring, hvw, ← h, turn_turn]

/-- The two times on a wall. -/
theorem wall_shore {L n : ℝ} (hL : 0 < L) {P : Set Sph} (hP : ∀ p ∈ P, p ∉ e.near ((n + 5 / 8) * L)) :
    ∃ c₁ c₂, Shore e L n P (wal e t) (N11_4Rfl.bey e ((n + 21 / 16) * L))ᶜ (e.near ((n + 11 / 16) * L))ᶜ c₁ c₂ := by
  set f : ℝ → ℝ := fun d => Real.exp (-d) / (1 + Real.exp (-d)) with hf
  have fpos : ∀ d, 0 < f d := fun d => by have := Real.exp_pos (-d); positivity
  have flt : ∀ d, f d < 1 := fun d => (div_lt_one (by linarith [Real.exp_pos (-d)])).2 (by linarith [Real.exp_pos (-d)])
  have fmono : ∀ a b, a < b → f b < f a := fun a b h => by
    have h1 := Real.exp_pos (-a)
    have h2 := Real.exp_pos (-b)
    have h3 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
    show _ / _ < _ / _
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hI : ∀ d, Icc 0 (f d) ⊆ I := fun d => Icc_subset_Icc_right (flt d).le
  have hI' : ∀ d, Ioc (f d) 1 ⊆ I := fun d => fun u hu => ⟨(fpos d).le.trans hu.1.le, hu.2⟩
  refine ⟨f ((n + 11 / 16) * L), f ((n + 11 / 8) * L), fpos _, (fmono _ _ (by nlinarith)).le, flt _, fun u hu => ?_, fun u hu h => ?_,
    fun u hu h => ?_, fun u hu h => ?_, fun p hp => ⟨fun h => hP p hp (N10_9Fin.near_mono (by nlinarith) h), hP p hp⟩⟩
  · exact (wal_near (hI _ hu)).2 (hu.2.trans_lt (fmono _ _ (by nlinarith)))
  · have h1 : wal e t u ∈ e.near ((n + 21 / 16) * L) := (wal_near (hI _ hu)).2 (hu.2.trans_lt (fmono _ _ (by nlinarith)))
    exact N11_4Rfl.near_bey h1 h
  · exact lt_asymm ((wal_near (hI' _ hu)).1 h) hu.1
  · exact lt_asymm ((wal_near (hI' _ hu)).1 h) hu.1

/-- The part of a wall flank which is far away is joined in itself to the ray. -/
theorem rooted_far {C : Curve} {D : ℝ} (hC : C.trace ∩ e.near D ⊆ closure t.physicalRay) (hE : e.turn (pt 0) ∈ C.trace) :
    Rooted (C.trace ∩ (e.near D)ᶜ) := by
  rintro q ⟨⟨a, ha, rfl⟩, hq⟩
  obtain ⟨b, hb, hbE⟩ := hE
  set γ : ℝ → Sph := fun w => C.run (a + (b - a) * w) with hγ
  have hm : MapsTo (fun w : ℝ => a + (b - a) * w) I I := fun w hw =>
    ⟨by nlinarith [ha.1, hb.1, hw.1, hw.2], by nlinarith [ha.2, hb.2, hw.1, hw.2]⟩
  have hc : ContinuousOn γ I := (N11_3Fin.run_cont C).comp (by fun_prop) hm
  have hγC : ∀ w ∈ I, γ w ∈ C.trace := fun w hw => ⟨_, hm hw, rfl⟩
  have g0 : γ 0 = C.run a := by show C.run _ = _; congr 1; ring
  have g1 : γ 1 = e.turn (pt 0) := by rw [← hbE]; show C.run _ = _; congr 1; ring
  set S : Set ℝ := {w | w ∈ I ∧ γ w ∈ e.near D} with hS
  have hbd : BddBelow S := ⟨0, fun w hw => hw.1.1⟩
  have hSne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, g1 ▸ N11_4Rfl.end_near e D⟩
  set w₀ := sInf S with hw₀
  have hw0I : w₀ ∈ I := ⟨le_csInf hSne fun w hw => hw.1.1, (csInf_le hbd ⟨⟨zero_le_one, le_rfl⟩, g1 ▸ N11_4Rfl.end_near e D⟩)⟩
  have hbefore : ∀ w ∈ Ico 0 w₀, γ w ∉ e.near D := fun w hw h =>
    notMem_of_lt_csInf hw.2 hbd ⟨⟨hw.1, hw.2.le.trans hw0I.2⟩, h⟩
  have hat : γ w₀ ∉ e.near D := fun h => by
    rcases hw0I.1.eq_or_lt with h0 | h0
    · rw [← h0, g0] at h; exact hq h
    have h1 := (hc w₀ hw0I).eventually ((N10_9Fin.isOpen_near e D).mem_nhds h)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h2 : max 0 (w₀ - ε / 2) < w₀ := max_lt h0 (by linarith)
    refine hbefore (max 0 (w₀ - ε / 2)) ⟨le_max_left _ _, h2⟩ (hb ⟨?_, le_max_left _ _, h2.le.trans hw0I.2⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (w₀ - ε / 2)]
  have hlim : γ w₀ ∈ closure t.physicalRay := by
    have h1 : γ w₀ ∈ closure (γ '' S) :=
      ((hc w₀ hw0I).mono fun w hw => hw.1).mem_closure_image (csInf_mem_closure hSne hbd)
    refine closure_minimal ?_ isClosed_closure h1
    rintro _ ⟨w, hw, rfl⟩
    exact hC ⟨hγC w hw.1, hw.2⟩
  refine ⟨γ '' Icc 0 w₀, ?_, isPreconnected_Icc.image _ (hc.mono (Icc_subset_Icc_right hw0I.2)),
    ⟨0, ⟨le_rfl, hw0I.1⟩, g0⟩, γ w₀, ⟨w₀, ⟨hw0I.1, le_rfl⟩, rfl⟩, ray_off t hlim⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨hγC w ⟨hw.1, hw.2.trans hw0I.2⟩, ?_⟩
  rcases hw.2.lt_or_eq with h | h
  · exact hbefore w ⟨hw.1, h⟩
  · rw [h]; exact hat

end

end IGBlueprint.R11w.Rrd
