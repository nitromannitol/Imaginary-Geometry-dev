import IGBlueprint.Lib.N79_1PdvStp
import IGBlueprint.Lib.N79_1FedSnfNea
import IGBlueprint.Lib.N79_1FedSnfKer
import IGBlueprint.Lib.N79_1FedPdlVal
import IGBlueprint.Lib.N35_3FinChdMrk
import IGBlueprint.Lib.N79_1FedSndRdy

/-!
# Second line of node 79.1: the constants on the arc of the past

For the word `cutW p w v₀ v₁ v₂` and a point `β` of the arc `(v₂ + 2πk, v₀ + 2πk)`, off `w + 2πk`:

* `off_all`: `β` is off all turns of all marks. `edge_valT`: the mean of the disk field at `β`, with the constant `refC p + p.d`, is in `Vals p.q p.ρ`.
* `arc_dataT`: the data of the word of an opening near the point of the cap over `β` are one of `vals p.q p.ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPtc
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedSnf IGBlueprint.Lib.N79_1Sty
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot injective_rot)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.Lib.N24_2Fin (pc pd pd_pc cod Rm Rm_eq Gp)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] N22_1Fin.fldStd

open IGBlueprint.Lib.N79_1Fed.Taf (vals)
open IGBlueprint.Lib.N79_1FedPdl (edgeV)

variable {p : PairParameters} {w v₀ v₁ v₂ β : ℝ} {k : ℤ}

/-- The arc of the past is off all marks. -/
theorem off_all (h : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₁ ∧ v₁ ≤ v₂ + 2 * π) (hb : β ∈ Ioo (v₂ + k * (2 * π)) (v₀ + k * (2 * π))) (hw : β ≠ w + k * (2 * π)) (j : ℤ) :
    β ≠ w + j * (2 * π) ∧ β ≠ v₀ + j * (2 * π) ∧ β ≠ v₁ + j * (2 * π) ∧ β ≠ v₂ + j * (2 * π) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2⟩ := hb
  have hT := Real.two_pi_pos
  rcases lt_trichotomy j k with hj | rfl | hj
  · have e : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have e' : (j : ℝ) * (2 * π) + 2 * π ≤ k * (2 * π) := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e0 <;> linarith
  · exact ⟨hw, fun e0 => by linarith, fun e0 => by linarith, fun e0 => by linarith⟩
  · have e : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
    have e' : (k : ℝ) * (2 * π) + 2 * π ≤ j * (2 * π) := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e0 <;> linarith

theorem cut_marks (P : ℝ → Prop) (h0 : P v₀) (h1 : P v₁) (h2 : P v₂) : ∀ i, P ((cutW p w v₀ v₁ v₂).v i) := by
  have h : ∀ i : Fin 3, P ((cutW p w v₀ v₁ v₂).v i) := fun i => by fin_cases i <;> assumption
  exact h

/-- **The mean at a point of the arc**, with the constant of the second word. -/
theorem edge_valT (hp : p.good) (h : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₁ ∧ v₁ ≤ v₂ + 2 * π) (hb : β ∈ Ioo (v₂ + k * (2 * π)) (v₀ + k * (2 * π))) (hw : β ≠ w + k * (2 * π)) :
    edgeV (cutW p w v₀ v₁ v₂) p.q (refC p + p.d) β ∈ Vals p.q p.ρ := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2⟩ := hb
  have hT := Real.two_pi_pos
  have hh : (cutW p w v₀ v₁ v₂).harmonic p.q (refC p + p.d) (cis β) = (refC p + p.d) - (w + (p.right * v₀ + 2 * v₁ + p.left * v₂) / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * N21_1.A (β - w) - (p.right / Real.sqrt p.q * N21_1.A (β - v₀) + 2 / Real.sqrt p.q * N21_1.A (β - v₁) + p.left / Real.sqrt p.q * N21_1.A (β - v₂)) := by
    refine (congrFun (N21_1.harmonic_cis (cutW p w v₀ v₁ v₂) p.q (refC p + p.d)) β).trans ?_
    have e1 : (∑ i, (cutW p w v₀ v₁ v₂).ρ i * (cutW p w v₀ v₁ v₂).v i) = p.right * v₀ + 2 * v₁ + p.left * v₂ :=
      (Fin.sum_univ_three fun i : Fin 3 => (cutW p w v₀ v₁ v₂).ρ i * (cutW p w v₀ v₁ v₂).v i).trans rfl
    have e2 : (∑ i, (cutW p w v₀ v₁ v₂).ρ i / Real.sqrt p.q * N21_1.A (β - (cutW p w v₀ v₁ v₂).v i)) =
        p.right / Real.sqrt p.q * N21_1.A (β - v₀) + 2 / Real.sqrt p.q * N21_1.A (β - v₁) + p.left / Real.sqrt p.q * N21_1.A (β - v₂) :=
      (Fin.sum_univ_three fun i : Fin 3 => (cutW p w v₀ v₁ v₂).ρ i / Real.sqrt p.q * N21_1.A (β - (cutW p w v₀ v₁ v₂).v i)).trans rfl
    rw [e1, e2]; rfl
  have hlam : lam p.q = π / Real.sqrt p.q := rfl
  have a0 := N21_1.A_eq_of (θ := β - v₀) (k := k - 1) (by push_cast; constructor <;> linarith)
  have a1 := N21_1.A_eq_of (θ := β - v₁) (k := k - 1) (by push_cast; constructor <;> linarith)
  have a2 := N21_1.A_eq_of (θ := β - v₂) (k := k) (by constructor <;> linarith)
  push_cast at a0 a1
  have hρ := right_left p
  unfold edgeV
  rw [hh, a0, a1, a2, cutW_strength, ← N79_1FedSnd.const_right p hp, stT, ← hρ]
  rcases lt_or_gt_of_ne hw with h5 | h5
  · have aw := N21_1.A_eq_of (θ := β - w) (k := k - 1) (by push_cast; constructor <;> linarith)
    push_cast at aw
    refine ⟨0, k, ?_⟩
    rw [aw, hlam]
    simp only [vals, Matrix.cons_val]
    rw [hlam]; field_simp; ring
  · have aw := N21_1.A_eq_of (θ := β - w) (k := k) (by constructor <;> linarith)
    refine ⟨2, k, ?_⟩
    rw [aw, hlam]
    simp only [vals, Matrix.cons_val]
    rw [hlam]; field_simp; ring

/-- The mean is continuous at a point of the arc. -/
theorem mean_contT (h : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₁ ∧ v₁ ≤ v₂ + 2 * π) (hb : β ∈ Ioo (v₂ + k * (2 * π)) (v₀ + k * (2 * π))) (hw : β ≠ w + k * (2 * π)) (q C : ℝ) :
    ContinuousAt ((cutW p w v₀ v₁ v₂).harmonic q C) (cis β) := by
  have ho := off_all h hb hw
  refine N29_1.harmonic_continuousAt_cis _ q C β (fun e => ?_) (cut_marks (fun v => cis β ≠ cis v) (fun e => ?_) (fun e => ?_) fun e => ?_)
  all_goals obtain ⟨j, hj⟩ := N79_2.cis_eq_cis e
  exacts [(ho j).1 hj, (ho j).2.1 hj, (ho j).2.2.1 hj, (ho j).2.2.2 hj]

/-! ### The cap -/

variable {o : Opening}

/-- A real point of the cap whose place on the circle is no mark, is no mark of the word. -/
theorem not_mark (hv : o.valid) {x : ℝ} (hx : |x| < 3 * o.R) (h0 : x ≠ 0) (h : ∀ i, cis (o.lift x).im ≠ cis (o.a.v i)) : x ∉ o.word.marks := by
  intro hm
  rcases IGBlueprint.Lib.N35_3.word_mark35 hm with h1 | ⟨i, h1⟩
  · exact h0 h1
  have g := N24_1Fin.geo_of_valid hv
  obtain ⟨-, hf, -⟩ := N24_1.opening_real_arguments o hv.2.1 hv.2.2.1 x (abs_lt.1 hx)
  have e1 : cis (o.a.w + o.a.gap i) = cis (o.a.v i) := by
    unfold CircleWord.gap CircleWord.offset
    rw [show o.a.w + (o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w) = o.a.v i + 2 * π * (o.a.turns i : ℝ) by ring, N21_2.cis_add, N21_2.cis_int, mul_one]
  have e2 := N24_1.inv_cis_eq_cot o g.z_pos (θ := o.a.gap i) (g.ordered.2 i) (g.gap_ne i)
  rw [← loc_eq hv i, h1, e1] at e2
  refine h i ?_
  rw [← hf, ← e2]
  exact N24_1Fin.f_inv g.z_pos (hv.2.2.2.1 i)

/-- **Near a point of the cap over the arc of the past the data are one of the four constants.** -/
theorem arc_dataT (ha : o.a = cutW p w v₀ v₁ v₂) (hv : o.valid) {x₁ : ℝ} (hx : |x₁| < o.R) (h0 : x₁ ≠ 0)
    (hb : (o.lift x₁).im ∈ Ioo (v₂ + k * (2 * π)) (v₀ + k * (2 * π))) (hw : (o.lift x₁).im ≠ w + k * (2 * π)) :
    ∃ i : Fin 4, ∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = vals p.q p.ρ i := by
  have hR := hv.2.1
  have hT := Real.two_pi_pos
  have hord := cutW_order (ha ▸ hv.1.1)
  have haw : o.a.w = w := by rw [ha]; rfl
  have hxR : ∀ᶠ x : ℝ in 𝓝 x₁, |x| < 3 * o.R := (continuous_abs.continuousAt).eventually_lt_const (by linarith)
  have hβ : ContinuousAt (fun x : ℝ => (o.lift x).im) x₁ := by
    have h1 := (N24_1.opening_log_specs o hR hv.2.2.1).1.1.continuousOn
    have h2 : ContinuousAt o.lift (x₁ : ℂ) := h1.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith))
    exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
  obtain ⟨-, hS⟩ := three_marks (ha.trans (show cutW p w v₀ v₁ v₂ = _ from rfl))
  obtain ⟨m1, m2, m3, m4⟩ := hord
  have hp1 := (N24_1.opening_pivot_spec o (by linarith [hv.2.2.1])).1
  have hF : fullTurn = 2 * π := rfl
  rw [hF] at hp1
  -- the value at each point
  have key : ∀ x : ℝ, |x| < 3 * o.R → x ≠ 0 → (o.lift x).im ∈ Ioo (v₂ + k * (2 * π)) (v₀ + k * (2 * π)) → (o.lift x).im ≠ w + k * (2 * π) → x ∉ o.word.marks ∧
      o.word.heights p.q x = if x < 0 then (if k < 0 then -(lam p.q * (1 + p.ρ)) else -lam p.q) else if k ≤ 0 then lam p.q else lam p.q * (1 + p.ρ) := by
    intro x hx hx0 hb hw
    have ho := off_all ⟨m1, m2, m3, m4⟩ hb hw
    have hm : x ∉ o.word.marks := by
      refine not_mark hv hx hx0 ?_
      rw [ha]
      refine cut_marks (fun v => cis (o.lift x).im ≠ cis v) (fun e => ?_) (fun e => ?_) fun e => ?_
      all_goals obtain ⟨j, hj⟩ := N79_2.cis_eq_cis e
      exacts [(ho j).2.1 hj, (ho j).2.2.1 hj, (ho j).2.2.2 hj]
    refine ⟨hm, ?_⟩
    obtain ⟨c1, c2⟩ := cap_sum (q := p.q) hv hx hm
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := N79_1Fed.cap_side hR hv.2.2.1 hx
    rw [hF] at b1
    simp only [haw] at c1 c2 b1 b2 b3 b4
    obtain ⟨d1, d2⟩ := hb
    rcases lt_or_gt_of_ne hx0 with hn | hpos
    · have c3 := (c1 hn).2
      rw [hS fun g ρ => if (o.lift x).im - w + 2 * π < g then ρ else 0] at c3
      have hk0 : k ≤ 0 := by
        by_contra h
        have e : (1 : ℝ) ≤ k := by exact_mod_cast not_le.1 h
        have := b3 hn; nlinarith
      rw [c3, ite_eq_left hn]
      rcases hk0.eq_or_lt with h | h
      · subst h
        rw [Int.cast_zero, zero_mul, add_zero] at d1 d2
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (lt_irrefl _)]; ring
      · have e : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h
        have e' : (k : ℝ) * (2 * π) ≤ -(2 * π) := by nlinarith
        rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left h, ← right_left p]
    · have c3 := (c2 hpos).2
      rw [hS fun g ρ => if g < (o.lift x).im - w then ρ else 0] at c3
      have hk0 : 0 ≤ k := by
        by_contra h
        have e : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast not_le.1 h
        have := b4 hpos; nlinarith
      rw [c3, ite_eq_right (not_lt.2 hpos.le)]
      rcases hk0.eq_or_lt with h | h
      · subst h
        rw [Int.cast_zero, zero_mul, add_zero] at d1 d2
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl]; ring
      · have e : (1 : ℝ) ≤ k := by exact_mod_cast h
        have e' : 2 * π ≤ (k : ℝ) * (2 * π) := by nlinarith
        rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right (not_le.2 h), ← right_left p]
  have ev : ∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x =
      if x < 0 then (if k < 0 then -(lam p.q * (1 + p.ρ)) else -lam p.q) else if k ≤ 0 then lam p.q else lam p.q * (1 + p.ρ) := by
    filter_upwards [hxR, isOpen_ne.mem_nhds h0, hβ.eventually_mem (isOpen_Ioo.mem_nhds hb), hβ.eventually_ne hw] with x a1 a2 a3 a4 using ⟨a2, key x a1 a2 a3 a4⟩
  rcases lt_or_gt_of_ne h0 with hn | hpos
  · by_cases hk : k < 0
    · refine ⟨1, ?_⟩
      filter_upwards [ev, isOpen_Iio.mem_nhds hn] with x a1 a2
      exact ⟨a1.1, a1.2.1, by rw [a1.2.2, ite_eq_left (show x < 0 from a2), ite_eq_left hk]; simp [vals]⟩
    · refine ⟨0, ?_⟩
      filter_upwards [ev, isOpen_Iio.mem_nhds hn] with x a1 a2
      exact ⟨a1.1, a1.2.1, by rw [a1.2.2, ite_eq_left (show x < 0 from a2), ite_eq_right hk]; simp [vals]⟩
  · by_cases hk : k ≤ 0
    · refine ⟨2, ?_⟩
      filter_upwards [ev, isOpen_Ioi.mem_nhds hpos] with x a1 a2
      exact ⟨a1.1, a1.2.1, by rw [a1.2.2, ite_eq_right (not_lt.2 (le_of_lt a2)), ite_eq_left hk]; simp [vals]⟩
    · refine ⟨3, ?_⟩
      filter_upwards [ev, isOpen_Ioi.mem_nhds hpos] with x a1 a2
      exact ⟨a1.1, a1.2.1, by rw [a1.2.2, ite_eq_right (not_lt.2 (le_of_lt a2)), ite_eq_right hk]; simp [vals]⟩

/-! ### The constant -/

/-- The reading of the field plus a constant. -/
theorem discRead_shift {q st c ε : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Into c ε f a) (φ : DiskField) (u : ℝ) :
    discRead q st c ε f a (shift φ u) = shift (discRead q st c ε f a φ) u := by
  have hs : ∀ ζ ∈ points (halfDisc c ε), ζ ∈ points (halfDisc c (2 * ε)) := fun ζ hζ => by
    obtain ⟨h1, h2⟩ := N79_1FedCon.mem_disc.1 hζ
    exact N79_1FedCon.mem_disc.2 ⟨h1, by linarith [norm_nonneg (ζ + (c : ℂ))]⟩
  have hb : ∀ ζ ∈ points (halfDisc c ε), ζ ∈ ball ((-c : ℝ) : ℂ) (2 * ε) := fun ζ hζ => by
    rw [mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact (N79_1FedCon.mem_disc.1 (hs ζ hζ)).2
  have hfc : ContinuousOn f (points (halfDisc c ε)) := h.good.cht.diff.continuousOn.mono hb
  have h1 := Complex.continuous_re.comp_continuousOn hfc
  have key := N21_2Fin.pullAdd_shift (V := halfDisc c ε) (U := dWin) (f := fun ζ => Complex.exp (Complex.I * f ζ)) ((h.good.cht.diff.mono hb).const_mul Complex.I).cexp
    (h.one.mono hs) (fun ζ hζ => by
      rw [N21_1Pair.points_diskWin, IGBlueprint.D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
      simpa using h.good.cht.up ζ (hb ζ hζ) (N79_1FedCon.mem_disc.1 hζ).1)
    (g := fun ζ => st * (f ζ).re - chi q * ((f ζ).re + π / 2 + a ζ))
    ((continuousOn_const.mul h1).sub (continuousOn_const.mul ((h1.add continuousOn_const).add (h.cont.mono hb))))
    (g' := fun ζ => st * (f ζ).re - chi q * ((f ζ).re + π / 2 + a ζ)) u 0 (fun v _ => by ring) φ
  unfold discRead
  rw [key]; congr 1; ring

theorem readT_eq (hp : p.good) {c ε : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Into c ε f a) (φ : DiskField) :
    readT p c ε f a φ = discRead p.q (stT p) c ε f a (shift φ p.d) := by
  have e : pathAngle p true * chi p.q = p.d := N79_1FedSnd.angle_true hp
  unfold readT
  rw [discRead_shift h, e]

end IGBlueprint.Lib.N79_1Pdv
