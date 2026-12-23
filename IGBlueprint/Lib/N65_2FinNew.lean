import IGBlueprint.Lib.N65_2FinShe

/-!
# Node 65.2: the contacts of the incident arms (second clause)

A contact of the arm with a real image in the outer domain has the coordinate `gg d w`, `w` its number. Its translate by the turns `m = 1 + ⌊w⌋` has the
number `w - m` in `(-1, 0)`, since the end point of the past is not real. So `SheetStep` applies to the translate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp ph Ph wp_cont wp_inj wp_ne wp_wc wc_wp wc_im wp_closure cover_wp pt_half)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N62_7Fin (exists_clocked map_ofFun ofFun_congr)

theorem sign_mul (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

section Good

variable {d : Fusion} (h : Good d)
include h

theorem Good.upp_lap (w : ℝ) : upp d (lapAt w) = wp (gg d w) := by
  show inclusion d ((Fusion.side d).toRight (lapAt w)) = _
  rw [right_lap, h.incl (wp_closure (by simp)), h.gg_Ph]

theorem Good.gg_turns (w : ℝ) (n : ℤ) : gg d (w + n) = gg d w + (((Fusion.side d).sign * n * (2 * π) : ℝ) : ℂ) := by
  have h1 : ∃ k : ℤ, ((Fusion.side d).sign : ℝ) = k := by
    cases Fusion.side d with
    | left => exact ⟨-1, by norm_num [Side.sign]⟩
    | right => exact ⟨1, by norm_num [Side.sign]⟩
  obtain ⟨k, hk⟩ := h1
  unfold gg
  rw [show ((((Fusion.side d).sign * (2 * π * (w + n)) : ℝ)) : ℂ) = (((Fusion.side d).sign * (2 * π * w) : ℝ) : ℂ) + 2 * π * (k * n : ℤ) by
    rw [hk]; push_cast; ring, h.ph_shift, hk]
  push_cast; ring

/-- A point with a real image has a real coordinate. -/
theorem Good.real_im {ζ : ℂ} (hr : coverOut d.u (wp ζ) ∈ range realPt) : ζ.im = 0 := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨η, hη, e⟩ := zz_surj h.pos z
  rw [← e, ← real_turn h.pos hη] at hz
  obtain ⟨n, hn⟩ := fibre h.pos (wp_ne _) (wp_ne _) hz.symm
  rw [wc_wp, wc_wp] at hn
  rw [hn, show (η : ℂ) + 2 * π * n = ((η + 2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]

/-- The end point of the past is not over a real coordinate. -/
theorem Good.gg_end : (gg d 0).im ≠ 0 := fun h0 => by
  have h1 : coverIn d.u (wp (gg d 0)) = (Fusion.past d).finish := by
    rw [← h.gg_Ph, h.over (wp_closure (by simp)), ← h.marked.2.2.1]
    congr 1
    rw [mul_zero, mul_zero, Complex.ofReal_zero]
    exact N59_2Fin.coverOut_of_eq I_mem (wp_ne _) (by rw [N57_2Fin.wp_up, N62_7Fin.ex_up, mul_zero, Complex.exp_zero])
  obtain ⟨y, hy, e⟩ := h.inner
  have h2 := N47_2Fin.norm_hd_lt h.pos hy
  have h3 : roundIn d.u (coverIn d.u (wp (gg d 0))) = pt (cis (2 * d.u.arg) * Complex.exp (Complex.I * gg d 0)) := by
    show roundIn d.u (diskToHalf d.u (coverDisk d.u _)) = _
    rw [cover_wp]
    refine N47_2Fin.roundIn_dth h.pos (N47_2Fin.mem_cdisc.2 ?_)
    rw [norm_mul, N60_2Fin.norm_cis, one_mul]; exact N64_1Fin.norm_exp_im h0.ge
  rw [h1, ← e, N47_2Fin.roundIn_pt h.pos (le_of_lt hy)] at h3
  rw [OnePoint.coe_injective h3, norm_mul, N60_2Fin.norm_cis, one_mul, Complex.norm_exp] at h2
  simp [h0] at h2

theorem Good.gg_int (n : ℤ) : (gg d n).im ≠ 0 := by
  have := h.gg_turns 0 n
  rw [zero_add] at this
  rw [this, Complex.add_im, Complex.ofReal_im, add_zero]; exact h.gg_end

theorem Good.upp_zero : upp d (pt 0) = pt 0 := by
  show inclusion d ((Fusion.side d).toRight (pt 0)) = _
  have h1 : (Fusion.side d).toRight (pt 0) = pt 0 := by
    cases Fusion.side d with
    | left => exact N43_3Fin.mirror_zero
    | right => rfl
  rw [h1, h.incl N6_6.pt_zero_mem_closure_half, N57_2Fin.Ph_zero]

/-- The place of a contact with a real image. -/
theorem Good.contact {A : Curve} {t : ℝ} (ht : t ∈ A.lapContacts) (hr : coverOut d.u (upp d (A.run t)) ∈ range realPt) :
    upp d (A.run t) = wp (gg d (A.number t)) ∧ (gg d (A.number t)).im = 0 := by
  have h0 : A.run t ≠ pt 0 := fun e => by
    rw [e, h.upp_zero] at hr
    obtain ⟨z, hz⟩ := hr
    have h1 : coverOut d.u (pt 0) = pt (-d.u⁻¹) := by
      have := N62_7Fin.cover_zero (N7_1F.J_mem h.pos)
      rwa [show -(N7_1F.J d.u)⁻¹ = d.u from (N62_7Fin.dual_seed h.pos).2] at this
    rw [h1] at hz
    have h2 : (0 : ℝ) < (-d.u⁻¹).im := N7_1F.J_mem h.pos
    rw [← OnePoint.coe_injective hz, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  have h1 := ht.2
  rw [N17_2Far.isOpen_half.frontier_eq] at h1
  have h2 := N57_2Fin.real_of h1.1 h1.2 h0
  have h3 : A.run t = lapAt (A.number t) := by
    have h4 : A.run t = wp (((wc (A.run t)).re : ℝ) : ℂ) := by
      conv_lhs => rw [← wp_wc h0]
      congr 1; exact Complex.ext (by simp) (by simpa using h2)
    have h5 : A.number t = (wc (A.run t)).re / (2 * π) := by
      show lapOf (A.run t) = _
      conv_lhs => rw [h4]
      exact lapOf_wp _
    have hpi := Real.pi_pos.ne'
    conv_lhs => rw [h4]
    show exchange (pt _) = exchange (pt ((fullTurn * A.number t : ℝ) : ℂ))
    rw [h5]; unfold fullTurn
    congr 3; field_simp
  have h6 : upp d (A.run t) = wp (gg d (A.number t)) := by
    conv_lhs => rw [h3]
    exact h.upp_lap _
  exact ⟨h6, h.real_im (h6 ▸ hr)⟩

theorem Good.lap_open {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 0) : wp (gg d v) ∈ (lap d).openTrace := by
  have hF : ContinuousOn (fun t : ℝ => lapAt (0 + (-1 - 0) * t)) (Icc 0 1) :=
    (N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop)))).continuousOn
  have hG : ContinuousOn (fun t : ℝ => wp (gg d (-t))) (Icc 0 1) := (wp_cont.comp (h.gg_cont.comp continuous_neg)).continuousOn
  have e : ∀ t : ℝ, upp d (lapAt (0 + (-1 - 0) * t)) = wp (gg d (-t)) := fun t => by rw [h.upp_lap]; congr 2; ring
  have hlap : lap d = Curve.ofFun fun t => wp (gg d (-t)) := by
    refine (map_ofFun (F := fun t : ℝ => lapAt (0 + (-1 - 0) * t)) hF (hG.congr fun t _ => e t)).trans ?_
    exact congrArg Curve.ofFun (funext e)
  obtain ⟨φ, hφ⟩ := exists_clocked hG
  have hm : -v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h1 := hφ.run (-v) hm
  have hne : ∀ w ∈ Icc (0 : ℝ) 1, φ (-v) = φ w → |v - -w| < 1 → v = -w := fun w hw e1 e2 => by
    have h2 := hφ.run w hw
    rw [← e1, h1] at h2
    have h3 := wp_inj h2
    rw [neg_neg] at h3
    exact h.gg_inj e2 (by rw [h3])
  have hmem := hφ.maps hm
  rw [hlap]
  refine ⟨φ (-v), ⟨hmem.1.lt_of_ne fun e0 => ?_, hmem.2.lt_of_ne fun e1 => ?_⟩, by rw [h1, neg_neg]⟩
  · have := hne 0 ⟨le_rfl, zero_le_one⟩ (by rw [← e0, hφ.zero]) (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
    linarith [hv.2]
  · have := hne 1 ⟨zero_le_one, le_rfl⟩ (by rw [e1, hφ.one]) (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
    linarith [hv.1]

/-- **The contacts with real images.** `hL`: the conclusion of `SheetStep`. -/
theorem Good.new_sheets
    (hL : (∀ w ∈ Ioo (-1 : ℝ) 0, (gg d w).im = 0 → (Fusion.side d).sign * (gg d w).re ∈ Ioo 0 (2 * π)) ∧
      ∀ w ∈ Ioo (-1 : ℝ) 0, ∀ w' ∈ Ioo (-1 : ℝ) 0, w' < w → (gg d w).im = 0 → (gg d w').im = 0 →
        (Fusion.side d).sign * (gg d w').re < (Fusion.side d).sign * (gg d w).re)
    (e : Side) (hanti : StrictAntiOn (rootedArm d e).number ((rootedArm d e).lapContacts ∩ Iio (beforeFoot d e)))
    (hpar : ∀ t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e), coverOut d.u (upp d ((rootedArm d e).run t)) ∈ range realPt → parentWitness d e t) :
    let A := rootedArm d e
    let T := {t ∈ A.lapContacts ∩ Iio (beforeFoot d e) | coverOut d.u (upp d (A.run t)) ∈ range realPt}
    StrictAntiOn (fun t => (Fusion.side d).sign * lapOf (upp d (A.run t))) T ∧
    ∀ t ∈ T,
      let x := upp d (A.run t)
      let m : ℝ := 1 + ⌊A.number t⌋
      let y := upp d (lapAt (A.number t - m))
      y ∈ (lap d).openTrace ∧ coverOut d.u y = coverOut d.u x ∧
        (Fusion.side d).sign * lapOf y ∈ Ioo 0 1 ∧
        lapOf x = lapOf y + (Fusion.side d).sign * m ∧ parentWitness d e t := by
  intro A T
  have hpi := Real.two_pi_pos
  set σ := (Fusion.side d).sign with hσ
  have hσσ : σ * σ = 1 := sign_mul _
  -- the number in the first turn
  have base : ∀ t ∈ T, let w := A.number t
      let v := w - (1 + ⌊w⌋)
      v ∈ Ioo (-1 : ℝ) 0 ∧ (gg d v).im = 0 ∧ gg d w = gg d v + ((σ * (1 + ⌊w⌋) * (2 * π) : ℝ) : ℂ) ∧
        lapOf (wp (gg d w)) = (gg d v).re / (2 * π) + σ * (1 + ⌊w⌋) ∧ lapOf (wp (gg d v)) = (gg d v).re / (2 * π) := by
    intro t ht w v
    obtain ⟨-, him⟩ := h.contact ht.1.1 ht.2
    have him : (gg d w).im = 0 := him
    have h1 : gg d w = gg d v + ((σ * (1 + ⌊w⌋) * (2 * π) : ℝ) : ℂ) := by
      have := h.gg_turns v (1 + ⌊w⌋)
      rw [show v + ((1 + ⌊w⌋ : ℤ) : ℝ) = w by simp only [v]; push_cast; ring] at this
      rw [this]; push_cast; ring
    have h2 : (gg d v).im = 0 := by rw [h1, Complex.add_im, Complex.ofReal_im, add_zero] at him; exact him
    have h3 : ∀ {z : ℂ}, z.im = 0 → lapOf (wp z) = z.re / (2 * π) := fun {z} hz => by
      rw [← lapOf_wp]; congr 2; exact Complex.ext (by simp) (by simpa using hz)
    have f1 := Int.floor_le w
    have f2 := Int.lt_floor_add_one w
    refine ⟨⟨?_, by simp only [v]; linarith⟩, h2, h1, ?_, h3 h2⟩
    · refine lt_of_le_of_ne (by simp only [v]; linarith) fun e0 => h.gg_int (-1) ?_
      push_cast; rw [e0]; exact h2
    · rw [h3 him, h1, Complex.add_re, Complex.ofReal_re]; field_simp
  constructor
  · intro t ht t' ht' hlt
    obtain ⟨a1, a2, -, a4, -⟩ := base t ht
    obtain ⟨b1, b2, -, b4, -⟩ := base t' ht'
    show σ * lapOf (upp d (A.run t')) < σ * lapOf (upp d (A.run t))
    rw [(h.contact ht.1.1 ht.2).1, (h.contact ht'.1.1 ht'.2).1, a4, b4]
    have hw : A.number t' < A.number t := hanti ht.1 ht'.1 hlt
    have c1 := hL.1 _ a1 a2
    have c2 := hL.1 _ b1 b2
    have key : ∀ x m : ℝ, σ * (x / (2 * π) + σ * m) = σ * x / (2 * π) + m := fun x m => by
      rw [mul_add, ← mul_assoc, hσσ, one_mul, mul_div_assoc]
    rw [key, key]
    have g1 : 0 < σ * (gg d (A.number t - (1 + ⌊A.number t⌋))).re / (2 * π) := div_pos c1.1 hpi
    have g2 : σ * (gg d (A.number t' - (1 + ⌊A.number t'⌋))).re / (2 * π) < 1 := (div_lt_one hpi).2 c2.2
    rcases (Int.floor_mono hw.le).lt_or_eq with hf | hf
    · have : ((⌊A.number t'⌋ : ℤ) : ℝ) + 1 ≤ ⌊A.number t⌋ := by exact_mod_cast hf
      linarith
    · rw [hf] at b1 b2 ⊢
      have := hL.2 _ a1 _ b1 (by linarith) a2 b2
      have := div_lt_div_of_pos_right this hpi
      linarith
  · intro t ht
    obtain ⟨a1, a2, a3, a4, a5⟩ := base t ht
    have hx := (h.contact ht.1.1 ht.2).1
    show upp d (lapAt (A.number t - (1 + ⌊A.number t⌋))) ∈ (lap d).openTrace ∧ coverOut d.u (upp d (lapAt (A.number t - (1 + ⌊A.number t⌋)))) =
      coverOut d.u (upp d (A.run t)) ∧ σ * lapOf (upp d (lapAt (A.number t - (1 + ⌊A.number t⌋)))) ∈ Ioo 0 1 ∧
        lapOf (upp d (A.run t)) = lapOf (upp d (lapAt (A.number t - (1 + ⌊A.number t⌋)))) + σ * (1 + ⌊A.number t⌋) ∧ parentWitness d e t
    rw [hx, h.upp_lap]
    have c1 := hL.1 _ a1 a2
    refine ⟨h.lap_open a1, ?_, ?_, by rw [a4, a5], hpar t ht.1 ht.2⟩
    · refine (N59_2Fin.coverOut_eq_iff h.pos (wp_ne _) (wp_ne _)).2 ?_
      have h1 : ∃ k : ℤ, σ = k := by
        rw [hσ]
        cases Fusion.side d with
        | left => exact ⟨-1, by norm_num [Side.sign]⟩
        | right => exact ⟨1, by norm_num [Side.sign]⟩
      obtain ⟨k, hk⟩ := h1
      rw [N57_2Fin.wp_up, N57_2Fin.wp_up, N62_7Fin.ex_up, N62_7Fin.ex_up, a3, mul_add, Complex.exp_add, hk,
        show Complex.I * (((k : ℝ) * (1 + (⌊A.number t⌋ : ℝ)) * (2 * π) : ℝ) : ℂ) = ((k * (1 + ⌊A.number t⌋) : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [a5, ← mul_div_assoc]
      exact ⟨div_pos c1.1 hpi, (div_lt_one hpi).2 c1.2⟩

end Good

end IGBlueprint.Lib.N65_2Fin
