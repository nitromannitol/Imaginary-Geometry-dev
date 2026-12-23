import IGBlueprint.Lib.N63_5FinDefs
import IGBlueprint.Lib.N50_2FinCov
import IGBlueprint.Lib.N56_9FinArmTop
import IGBlueprint.Lib.N63_1FinGeo

/-!
# Node 63.5: the line of the cover in the logarithmic coordinate, and the lift of the common disk

The cover of the marked point `q` is read in the logarithmic coordinate `τ`, `Re τ ≤ 0` (the point `up τ`). On the line `Re τ = 0` the point over
`y I` is `|q| sin (y / 2) / sin (arg q + y / 2)`. The stop set of a side is one of the two intervals next to `0` without a point over infinity
(`stop_of`, `of_stop`). `lift_cl`: the common disk lifts to the half-plane `Re τ ≤ 0`, and the lift is over `exchange (common p)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_half exchange_up)
open IGBlueprint.Lib.N5_3Fin (ofRound toRound)

variable {q : ℂ} {y : ℝ} {e s : Side}

/-- The interval of the line about `0` without points over infinity. -/
def Jax (q : ℂ) : Set ℝ := Ioo (-(2 * q.arg)) (2 * π - 2 * q.arg)

theorem argH (hq : q ∈ H) : 0 < q.arg ∧ q.arg < π := by
  have h : 0 < q.im := hq
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h1 => ?_, lt_of_le_of_ne (Complex.arg_le_pi q) fun h1 => ?_⟩
  · have := (Complex.arg_eq_zero_iff.1 h1.symm).2; exact h.ne' this
  · have := (Complex.arg_eq_pi_iff.1 h1).2; exact h.ne' this

theorem cov_im (q : ℂ) (y : ℝ) : coverIn q (up (y * Complex.I)) = diskToHalf q (pt (cis (2 * q.arg + y))) := by
  show diskToHalf q (coverDisk q _) = _
  rw [N60_2Fin.cover_up]
  congr 2
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_split (a b : ℝ) : cis (a + b) - cis (a - b) = cis a * (2 * Complex.I * (Real.sin b : ℂ)) := by
  unfold cis
  have h1 : Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) = Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((-(b : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, ← mul_sub, Complex.ofReal_sin, Complex.exp_mul_I (b : ℂ), Complex.exp_mul_I (-(b : ℂ)), Complex.cos_neg, Complex.sin_neg]
  ring

/-- **The point over `y I`.** -/
theorem cov_val (h : Real.sin (q.arg + y / 2) ≠ 0) :
    coverIn q (up (y * Complex.I)) = realPt (‖q‖ * Real.sin (y / 2) / Real.sin (q.arg + y / 2)) := by
  set a := q.arg with ha
  have e1 : cis (2 * a + y) - 1 = cis (a + y / 2) * (2 * Complex.I * (Real.sin (a + y / 2) : ℂ)) := by
    have := cis_split (a + y / 2) (a + y / 2)
    rw [sub_self, show a + y / 2 + (a + y / 2) = 2 * a + y by ring] at this
    rw [← this]; simp [cis]
  have hc : cis (a + y / 2) ≠ 0 := Complex.exp_ne_zero _
  have hs : (Real.sin (a + y / 2) : ℂ) ≠ 0 := by exact_mod_cast h
  have hne : cis (2 * a + y) ≠ 1 := fun h1 => by
    rw [h1, sub_self] at e1
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs) e1.symm
  have hq1 : q = (‖q‖ : ℂ) * cis a := (Complex.norm_mul_exp_arg_mul_I q).symm
  have hq2 : star q = (‖q‖ : ℂ) * cis (-a) := by
    conv_lhs => rw [hq1]
    unfold cis
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  have e2 : q - cis (2 * a + y) * star q = -((‖q‖ : ℂ) * (cis (a + y / 2) * (2 * Complex.I * (Real.sin (y / 2) : ℂ)))) := by
    have h2 := cis_split (a + y / 2) (y / 2)
    rw [show a + y / 2 + y / 2 = a + y by ring, show a + y / 2 - y / 2 = a by ring] at h2
    rw [← h2, hq2]
    have h3 : cis (2 * a + y) * cis (-a) = cis (a + y) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    conv_lhs => rw [hq1]
    rw [Complex.norm_mul, Complex.norm_real, norm_norm, N34_5FinDsk.norm_cis, mul_one]
    linear_combination (-(‖q‖ : ℂ)) * h3
  rw [cov_im]
  show (if cis (2 * a + y) = 1 then pole else pt ((q - cis (2 * a + y) * star q) / (1 - cis (2 * a + y)))) = _
  rw [ite_eq_right hne]
  refine congrArg pt ?_
  rw [e2, ← neg_sub, e1, neg_div_neg_eq]
  have hs' := hs
  rw [Complex.ofReal_div, Complex.ofReal_mul]
  generalize (Real.sin (a + y / 2) : ℂ) = S1 at hs' ⊢
  generalize cis (a + y / 2) = S2 at hc ⊢
  have hI := Complex.I_ne_zero
  field_simp

theorem mem_ray {x : ℝ} : x ∈ e.ray ↔ 0 < e.sign * x := Iff.rfl

theorem sin_pos_J (hy : y ∈ Jax q) : 0 < Real.sin (q.arg + y / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])

/-- **On the interval about `0` the point over `y I` has the sign of `y`.** -/
theorem cov_ray (hq : q ∈ H) (hy : y ∈ Jax q) (he : y ∈ e.ray) : ∃ x ∈ e.ray, coverIn q (up (y * Complex.I)) = realPt x := by
  have h1 := sin_pos_J hy
  obtain ⟨a1, a2⟩ := argH hq
  have hn : 0 < ‖q‖ := norm_pos_iff.2 fun h => by have h2 : 0 < q.im := hq; rw [h] at h2; simp at h2
  refine ⟨_, ?_, cov_val h1.ne'⟩
  rw [mem_ray] at he ⊢
  have h2 : 0 < e.sign * Real.sin (y / 2) := by
    cases e
    · have h3 : y < 0 := by have : 0 < (-1 : ℝ) * y := he; linarith
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := y / 2) (by linarith) (by linarith [hy.1])
      show 0 < (-1 : ℝ) * _; linarith
    · have h3 : 0 < y := by have : 0 < (1 : ℝ) * y := he; linarith
      have := Real.sin_pos_of_pos_of_lt_pi (x := y / 2) (by linarith) (by linarith [hy.2])
      show 0 < (1 : ℝ) * _; linarith
  rw [show e.sign * (‖q‖ * Real.sin (y / 2) / Real.sin (q.arg + y / 2)) = ‖q‖ * (e.sign * Real.sin (y / 2)) / Real.sin (q.arg + y / 2) by ring]
  exact div_pos (mul_pos hn h2) h1

theorem ray_cases (e : Side) (y : ℝ) : y ∈ e.ray ∨ y = 0 ∨ y ∈ e.opp.ray := by
  simp only [mem_ray]
  rcases lt_trichotomy y 0 with h | h | h <;> cases e <;> simp only [Side.sign, Side.opp]
  · left; linarith
  · right; right; linarith
  · exact .inr (.inl h)
  · exact .inr (.inl h)
  · right; right; linarith
  · left; linarith

theorem ray_not {x : ℝ} (h : x ∈ e.ray) (h' : x ∈ e.opp.ray) : False := by
  rw [mem_ray] at h h'
  cases e <;> simp only [Side.sign, Side.opp] at h h' <;> linarith

theorem cov_zero (hq : q ∈ H) : coverIn q (up 0) = pt 0 := by rw [N60_2Fin.up_zero]; exact N56_9Fin.coverIn_pole hq

/-- The converse of `cov_ray`. -/
theorem ray_of (hq : q ∈ H) (hy : y ∈ Jax q) {x : ℝ} (hx : x ∈ e.ray) (h : coverIn q (up (y * Complex.I)) = realPt x) : y ∈ e.ray := by
  rcases ray_cases e y with h1 | h1 | h1
  · exact h1
  · rw [h1, Complex.ofReal_zero, zero_mul, cov_zero hq] at h
    have h2 : (0 : ℂ) = x := OnePoint.coe_injective h
    exact absurd (by exact_mod_cast h2.symm) (N56_9Fin.ray_ne hx)
  · obtain ⟨x', hx', e'⟩ := cov_ray hq hy h1
    rw [h] at e'
    have h2 : (x : ℂ) = x' := OnePoint.coe_injective e'
    have h3 : x = x' := by exact_mod_cast h2
    exact (ray_not hx (h3 ▸ hx')).elim

/-- A point over infinity is not in the interval about `0`. -/
theorem pole_J (h : coverIn q (up (y * Complex.I)) = pole) : y ∉ Jax q := fun hy => by
  rw [cov_val (sin_pos_J hy).ne'] at h
  exact OnePoint.coe_ne_infty _ h

theorem ends_pole {y : ℝ} (hy : y = -(2 * q.arg) ∨ y = 2 * π - 2 * q.arg) : coverIn q (up (y * Complex.I)) = pole := by
  rw [cov_im]
  have : cis (2 * q.arg + y) = 1 := by
    rcases hy with rfl | rfl
    · rw [show 2 * q.arg + -(2 * q.arg) = 0 by ring]; simp [cis]
    · rw [show 2 * q.arg + (2 * π - 2 * q.arg) = 2 * π by ring]
      unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this]
  exact ite_eq_left rfl

/-- **A connected part of the line which contains `0` and no point over infinity** is in the interval about `0`. -/
theorem path_J (hq : q ∈ H) {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S) (hp : ∀ y ∈ S, coverIn q (up (y * Complex.I)) ≠ pole) : S ⊆ Jax q := by
  obtain ⟨a1, a2⟩ := argH hq
  have ho := hS.ordConnected
  intro y hy
  constructor
  · by_contra h
    push Not at h
    exact hp _ (ho.out hy h0 ⟨h, by linarith⟩) (ends_pole (.inl rfl))
  · by_contra h
    push Not at h
    exact hp _ (ho.out h0 hy ⟨by linarith, h⟩) (ends_pole (.inr rfl))

theorem lap_up (hy : y ≠ 0) : lapOf (up (y * Complex.I)) = y / (2 * π) := by
  have h1 : up (y * Complex.I) = pt ((-y⁻¹ : ℝ) : ℂ) := by
    show exchange (pt (-Complex.I * (y * Complex.I))) = _
    rw [show -Complex.I * ((y : ℂ) * Complex.I) = (y : ℂ) by linear_combination (-(y : ℂ)) * Complex.I_sq]
    exact N10_7Fin.exch_real hy
  rw [h1]
  show -1 / (fullTurn * ((-y⁻¹ : ℝ) : ℂ).re) = _
  rw [Complex.ofReal_re]
  have hπ := Real.pi_ne_zero
  unfold fullTurn; field_simp

/-- **The points of the interval on the side `e` are in the stop set.** -/
theorem stop_of (hq : q ∈ H) (hy : y ∈ Jax q) (he : y ∈ s.opp.ray) : up (y * Complex.I) ∈ N56_9Fin.stopSet .bare s.opp (s.select 0 (-1)) q := by
  obtain ⟨x, hx, h⟩ := cov_ray hq hy he
  obtain ⟨a1, a2⟩ := argH hq
  have hπ := Real.pi_pos
  refine ⟨⟨x, ⟨hx, ?_⟩, h.symm⟩, ?_⟩
  · intro hb
    have hb0 : x = 0 := by simpa [Word.breaks, Word.bare, Word.sites] using hb
    exact N56_9Fin.ray_ne hx hb0
  · rw [lap_up (N56_9Fin.ray_ne he)]
    rw [mem_ray] at he
    cases s
    · have h3 : 0 < y := by have : 0 < (1 : ℝ) * y := he; linarith
      show _ ∈ Ioo (((0 : ℤ)) : ℝ) (((0 : ℤ) : ℝ) + 1)
      refine ⟨by push_cast; positivity, ?_⟩
      push_cast; rw [zero_add, div_lt_one (by positivity)]; linarith [hy.2]
    · have h3 : y < 0 := by have : 0 < (-1 : ℝ) * y := he; linarith
      show _ ∈ Ioo (((-1 : ℤ)) : ℝ) (((-1 : ℤ) : ℝ) + 1)
      refine ⟨?_, ?_⟩
      · push_cast; rw [lt_div_iff₀ (by positivity)]; linarith [hy.1]
      · push_cast; rw [neg_add_cancel]; exact div_neg_of_neg_of_pos h3 (by positivity)

/-- **The points of the stop set in the closed half-plane.** -/
theorem of_stop (hq : q ∈ H) {τ : ℂ} (hτ : τ.re ≤ 0) (h : up τ ∈ N56_9Fin.stopSet .bare s.opp (s.select 0 (-1)) q) :
    τ = τ.im * Complex.I ∧ τ.im ∈ Jax q ∧ τ.im ∈ s.opp.ray := by
  obtain ⟨⟨x, hx, h1⟩, h2⟩ := h
  have h0 : τ.re = 0 := by
    refine le_antisymm hτ (not_lt.1 fun h3 => ?_)
    obtain ⟨v, hv, e⟩ := up_half h3
    have h4 := N50_2Fin.coverIn_mem hq hv
    rw [e, ← h1] at h4
    exact N7_3Fin.realPt_not_half _ h4
  have e1 : τ = τ.im * Complex.I := by
    apply Complex.ext <;> simp [h0]
  refine ⟨e1, ?_⟩
  set y := τ.im with hy
  rw [e1] at h1 h2
  obtain ⟨a1, a2⟩ := argH hq
  have hπ := Real.pi_pos
  have hy0 : y ≠ 0 := fun h3 => by
    rw [h3, Complex.ofReal_zero, zero_mul, cov_zero hq] at h1
    have h4 : (x : ℂ) = 0 := OnePoint.coe_injective h1
    exact N56_9Fin.ray_ne hx.1 (by exact_mod_cast h4)
  rw [lap_up hy0] at h2
  have hn : 0 < ‖q‖ := norm_pos_iff.2 fun h => by have h2 : 0 < q.im := hq; rw [h] at h2; simp at h2
  have hs : Real.sin (q.arg + y / 2) ≠ 0 := fun h3 => by
    have h4 : coverIn q (up (y * Complex.I)) = pole := by
      rw [cov_im]
      have e2 : cis (2 * q.arg + y) = 1 := by
        have := cis_split (q.arg + y / 2) (q.arg + y / 2)
        rw [h3, sub_self, show q.arg + y / 2 + (q.arg + y / 2) = 2 * q.arg + y by ring] at this
        have h5 : cis 0 = 1 := by simp [cis]
        rw [h5, Complex.ofReal_zero] at this
        linear_combination this
      rw [e2]; exact ite_eq_left rfl
    rw [h4] at h1; exact OnePoint.coe_ne_infty _ h1
  rw [cov_val hs] at h1
  have h3 : x = ‖q‖ * Real.sin (y / 2) / Real.sin (q.arg + y / 2) := by
    have : (x : ℂ) = _ := OnePoint.coe_injective h1
    exact_mod_cast this
  have hx1 := hx.1
  rw [mem_ray, h3] at hx1
  cases s
  · have h4 : (((0 : ℤ)) : ℝ) < y / (2 * π) ∧ y / (2 * π) < ((0 : ℤ) : ℝ) + 1 := h2
    push_cast at h4
    have h5 : 0 < y := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * π)).1 h4.1; linarith
    have h6 : y < 2 * π := by
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * π)).1 h4.2; linarith
    have h7 : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h8 : 0 < (1 : ℝ) * (‖q‖ * Real.sin (y / 2) / Real.sin (q.arg + y / 2)) := hx1
    rw [one_mul] at h8
    have h9 : 0 < Real.sin (q.arg + y / 2) := (div_pos_iff_of_pos_left (mul_pos hn h7)).1 h8
    refine ⟨⟨by linarith, ?_⟩, by rw [mem_ray]; show 0 < (1 : ℝ) * y; linarith⟩
    by_contra h10
    push Not at h10
    have h11 : 0 ≤ Real.sin (q.arg + y / 2 - π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h11; linarith
  · have h4 : (((-1 : ℤ)) : ℝ) < y / (2 * π) ∧ y / (2 * π) < ((-1 : ℤ) : ℝ) + 1 := h2
    push_cast at h4
    have h5 : y < 0 := by
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * π)).1 h4.2; linarith
    have h6 : -(2 * π) < y := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * π)).1 h4.1; linarith
    have h7 : Real.sin (y / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have h8 : 0 < (-1 : ℝ) * (‖q‖ * Real.sin (y / 2) / Real.sin (q.arg + y / 2)) := hx1
    rw [show (-1 : ℝ) * (‖q‖ * Real.sin (y / 2) / Real.sin (q.arg + y / 2)) = ‖q‖ * (-Real.sin (y / 2)) / Real.sin (q.arg + y / 2) by ring] at h8
    have h9 : 0 < Real.sin (q.arg + y / 2) := (div_pos_iff_of_pos_left (mul_pos hn (neg_pos.2 h7))).1 h8
    refine ⟨⟨?_, by linarith⟩, by rw [mem_ray]; show 0 < (-1 : ℝ) * y; linarith⟩
    by_contra h10
    push Not at h10
    have h11 : Real.sin (q.arg + y / 2) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith

/-- **The lift of the common disk to the logarithmic half-plane.** -/
theorem lift_cl {d : Host} (hc : d.clean) (S : N50_2Fin.Site d) (R : resolved d) (X : N63_1Fin.Sit d) : ∃ F : Sph → ℂ,
    ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧ F pole = 0 ∧
      (∀ p ∈ closure half, (F p).re ≤ 0 ∧ coverIn d.q (up (F p)) = exchange (common d p)) := by
  obtain ⟨T, hTc, hTi, -, hT0, hTM, -, -⟩ := N50_2Fin.lift_host hc S R
  have mr : MapsTo (fun x => toRound (exchange x)) (closure half) (closedBall (0:ℂ) 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound (N63_1Fin.exch_cl hx))
  refine ⟨fun x => T (toRound (exchange x)), ?_, fun x hx y hy h => ?_, ?_, fun p hp => ⟨(hTM _ (mr hp)).1, ?_⟩⟩
  · exact hTc.comp (N5_3Fin.continuousOn_toRound.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => N63_1Fin.exch_cl hx) mr
  · have h1 := congrArg exchange (N5_3Fin.injOn_toRound (N63_1Fin.exch_cl hx) (N63_1Fin.exch_cl hy) (hTi (mr hx) (mr hy) h))
    rwa [N63_1Fin.exch_exch, N63_1Fin.exch_exch] at h1
  · show T (toRound (exchange pole)) = 0
    rw [N17_2Ends.exchange_pole, hT0]
  · have hz := mr hp
    obtain ⟨h1, h2⟩ := N63_1Fin.com_spec X R hp
    have h3 : d.inC (coverIn d.q (up (T (toRound (exchange p))))) = outD d p := by
      rw [N50_2Fin.coverIn_up, N50_2Fin.Mh_eq hc S (N50_2Fin.exp_cball (hTM _ hz).1), (hTM _ hz).2, ← N50_2Fin.Gh_eq S R hz,
        N5_3Fin.ofRound_toRound (N63_1Fin.exch_cl hp)]
      rfl
    refine hc.2.2.2.1 ?_ (N63_1Fin.exch_cl h1) (h3.trans h2.symm)
    rw [N50_2Fin.coverIn_up]
    exact N50_2Fin.toHalf_cl S.q_mem (N50_2Fin.exp_cball (hTM _ hz).1)

end IGBlueprint.Lib.N63_5Fin
