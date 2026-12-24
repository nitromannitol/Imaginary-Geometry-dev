import IGBlueprint.Lib.N51_3FinPrg
import IGBlueprint.Lib.N68_4FinRev
import IGBlueprint.Lib.N68_4FinHgh

/-!
# Node 68.4: the order of the first visits on the shore

`ang`: the coordinate of a boundary point and its angle on the circle. `lab_order`: of two labels on one shore the filling is first at the one which is nearer to the start (this
is the order of the tour of the boundary tree). `ord_of`: a boundary point which is not visited any more and one which is not visited yet are in this order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N51_3Fin (Flt Rd Bf ps Lab Grown com sg bd BTree)
open IGBlueprint.Lib.N1_1 (Lc Lc_part)

/-- The coordinate of a boundary point is the tangent of half its angle. -/
theorem ang {θ : ℝ} (h : θ ∈ Ioo 0 (2 * π)) (h' : θ ≠ π) : toRound (bd (Real.tan (θ / 2))) = ea θ := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  have hc : Real.cos (θ / 2) ≠ 0 := fun e => by
    rcases lt_or_gt_of_ne h' with h1 | h1
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], by linarith⟩).ne' e
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (x := θ / 2) (by linarith) (by linarith [h.2, Real.pi_pos])).ne e
  have hy : ((Real.tan (θ / 2) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.tan_eq_sin_div_cos]; exact div_ne_zero hs.ne' hc
  show toRound (exchange (pt ((Real.tan (θ / 2) : ℝ) : ℂ))) = _
  rw [N33_1Fin.exchange_pt hy, N5_3Fin.toRound_pt]
  have e1 : ea θ = Complex.exp ((θ / 2 : ℝ) * Complex.I) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    unfold ea; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp ((θ / 2 : ℝ) * Complex.I) = (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hs' : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hc' : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have hu : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [e1, e2, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  generalize (Real.cos (θ / 2) : ℂ) = c at *
  generalize (Real.sin (θ / 2) : ℂ) = s at *
  have hp : (c - s * Complex.I) * (c + s * Complex.I) = 1 := by linear_combination hu - s ^ 2 * Complex.I_sq
  have hd : c - s * Complex.I ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have hx : -(s / c)⁻¹ + Complex.I = -(c - s * Complex.I) / s := by field_simp; ring
  have hx' : -(s / c)⁻¹ - Complex.I = -(c + s * Complex.I) / s := by field_simp; ring
  show (-(s / c)⁻¹ - Complex.I) / (-(s / c)⁻¹ + Complex.I) = _
  rw [hx, hx', div_div_div_cancel_right₀ hs', neg_div_neg_eq, div_eq_iff hd]
  linear_combination -(c + s * Complex.I) * hp

variable {A Z : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}

/-- The filling is at each point of the tour at the first time of this position. -/
theorem hit (h : Flt Z t C b A T) {x : ℝ} (hx : x ∈ unitInterval) : ∃ r ∈ unitInterval, T r = x ∧ A.run r = Z.run x := by
  have hTm := h.clock.2.1
  have hK : IsClosed (unitInterval ∩ T ⁻¹' {x}) := h.clock.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : (unitInterval ∩ T ⁻¹' {x}).Nonempty := by
    obtain ⟨r, hr, e'⟩ := h.clock.2.2.superset hx; exact ⟨r, hr, e'⟩
  have hb : BddBelow (unitInterval ∩ T ⁻¹' {x}) := ⟨0, fun _ hu => hu.1.1⟩
  obtain ⟨m1, m2⟩ := hK.csInf_mem hne hb
  have m2' : T (sInf (unitInterval ∩ T ⁻¹' {x})) = x := m2
  refine ⟨_, m1, m2', ?_⟩
  rw [h.run _ m1, m2']
  rintro ⟨s, hs, u, hu, h1, h2, h3⟩
  have h4 : T s = x := le_antisymm ((hTm hs m1 h1.le).trans_eq m2') (h3 ▸ m2'.symm.trans_le (hTm m1 hu h2.le))
  exact absurd (csInf_le hb ⟨hs, h4⟩) h1.not_ge

/-- A branch grows along the branches. -/
theorem lab_grown (h : BTree S B) (i : Lab S) : Grown S B (B i) := by
  refine ⟨h.len' i, fun s hs => ⟨i, s, ⟨hs.1, hs.2.le⟩, rfl⟩⟩

/-- **The order of two labels on one shore**: `i` is nearer to the start. -/
theorem lab_order (h : Flt Z t C b A T) (R : Rd S B e Z v) {i j : Lab S} (hs : sg i < sg j ∧ sg j < 0 ∨ sg j < sg i ∧ 0 < sg j) :
    ∃ r ∈ unitInterval, ∃ s ∈ unitInterval, r < s ∧ A.run r = i ∧ A.run s = j := by
  have hB := R.tree
  have hij : i ≠ j := by rintro rfl; rcases hs with hs | hs <;> exact lt_irrefl _ hs.1
  set W := hB.twig R.hp with hW
  have si : W.s i = sg i := rfl
  have sj : W.s j = sg j := rfl
  have hκj : com B i j < Lc (B j) := by
    refine lt_of_le_of_ne (W.le' i j) fun e' => ?_
    have h1 := W.miss j i hij.symm ((W.symm j i).trans e')
    rw [si, sj] at h1
    rcases hs with hs | hs
    · rcases h1.1 (hs.1.trans hs.2) with h2 | h2 <;> linarith
    · rcases h1.2 (hs.2.trans hs.1) with h2 | h2 <;> linarith
  have hF : com B i j < Lc (B i) → W.Fst i j := fun h1 => by
    obtain ⟨-, h2⟩ := W.fork i j h1 hκj
    refine ⟨⟨h1, hκj⟩, ?_⟩
    rw [si, sj] at h2 ⊢
    rcases hs with hs | hs <;> rcases h2 with h2 | h2
    · exact Or.inl ⟨h2.2.trans hs.2, h2⟩
    · linarith [h2.1, h2.2]
    · linarith [h2.1, h2.2]
    · exact Or.inr ⟨hs.2.trans h2.1, h2⟩
  have gi := lab_grown hB i
  have gj := lab_grown hB j
  have hLi := hB.len' i
  have hLj := hB.len' j
  have h0 : 0 < com B i j := hB.com_pos i j
  have hle : ps S B v (B i) ≤ ps S B v (B j) := R.ps_le gi fun P hP => by
    obtain ⟨u, hu, rfl⟩ := N51_3Fin.strict_piece hP.2
    have lu : Lc ((B i).part 0 u) = u * Lc (B i) := Lc_part _ ⟨hu.1, hu.2.le⟩
    by_cases h1 : com B i j < Lc (B i)
    · obtain ⟨u', hu', hP'⟩ := gj.bf hB (t := com B i j / Lc (B j)) ⟨div_nonneg h0.le hLj.le, (div_lt_one hLj).2 hκj⟩
      have lu' : Lc ((B j).part 0 u') = u' * Lc (B j) := Lc_part _ ⟨(div_nonneg h0.le hLj.le).trans hu'.1.le, hu'.2.le⟩
      have k1 : com B i j < u' * Lc (B j) := (div_lt_iff₀ hLj).1 hu'.1
      by_cases h2 : com B i j < u * Lc (B i)
      · refine ((R.iff hP.1 hP'.1 hP.2.1 hP'.2.1).2 ?_).le.trans (R.le_ps hP')
        rw [lu, lu']; exact Or.inr ⟨h2, k1, hF h1⟩
      · refine ((R.iff hP.1 hP'.1 hP.2.1 hP'.2.1).2 ?_).le.trans (R.le_ps hP')
        rw [lu, lu']; exact Or.inl ⟨Or.inl (not_lt.1 h2), (not_lt.1 h2).trans_lt k1⟩
    · have h2 : com B i j = Lc (B i) := le_antisymm (hB.com_le i j) (not_lt.1 h1)
      obtain ⟨u', hu', hP'⟩ := gj.bf hB (t := com B i j / Lc (B j)) ⟨div_nonneg h0.le hLj.le, (div_lt_one hLj).2 hκj⟩
      have lu' : Lc ((B j).part 0 u') = u' * Lc (B j) := Lc_part _ ⟨(div_nonneg h0.le hLj.le).trans hu'.1.le, hu'.2.le⟩
      have k1 : com B i j < u' * Lc (B j) := (div_lt_iff₀ hLj).1 hu'.1
      have k2 : u * Lc (B i) ≤ com B i j := by rw [h2]; exact mul_le_of_le_one_left hLi.le hu.2.le
      refine ((R.iff hP.1 hP'.1 hP.2.1 hP'.2.1).2 ?_).le.trans (R.le_ps hP')
      rw [lu, lu']; exact Or.inl ⟨Or.inl k2, k2.trans_lt k1⟩
  obtain ⟨p1, p2⟩ := R.place gi
  obtain ⟨p3, p4⟩ := R.place gj
  have ei : (B i).finish = i := (hB.runs i i.2.1 i.2.2).1.1
  have ej : (B j).finish = j := (hB.runs j j.2.1 j.2.2).1.1
  obtain ⟨r, r1, r2, r3⟩ := hit h p1
  obtain ⟨s, s1, s2, s3⟩ := hit h p3
  refine ⟨r, r1, s, s1, ?_, r3.trans (p2.trans ei), s3.trans (p4.trans ej)⟩
  by_contra hn
  have h1 := h.clock.2.1 s1 r1 (not_lt.1 hn)
  rw [r2, s2] at h1
  have h2 := le_antisymm hle h1
  rw [h2, p4, ei, ej] at p2
  exact hij (Subtype.ext p2.symm)

/-- **The order of the shore.** -/
theorem ord_of (h : Flt Z t C b A T) (R : Rd S B e Z v) (hA : A.start = pt 0) {r θ₁ θ₂ : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h1 : θ₁ ∈ Ioo 0 (2 * π)) (h2 : θ₂ ∈ Ioo 0 (2 * π))
    (hon : ∀ θ, ∃ u ∈ Icc (0 : ℝ) 1, crv A u = ea θ)
    (o1 : ∀ t ∈ Icc r 1, crv A t ≠ ea θ₁) (o2 : ∀ t ∈ Icc 0 r, crv A t ≠ ea θ₂) : Unl θ₁ θ₂ := by
  have hAc : Continuous A.run := N17_2Window.continuous_run A
  have q0 : crv A 0 = ea π := by
    show toRound A.start = _
    rw [hA, ea_pi]; exact N5_3Fin.toRound_zero
  have n2 : θ₂ ≠ π := fun e' => o2 0 ⟨le_rfl, hr.1⟩ (by rw [q0, e'])
  have n12 : θ₁ ≠ θ₂ := fun e' => by
    obtain ⟨u, hu, e1⟩ := hon θ₁
    rcases le_total r u with h3 | h3
    · exact o1 u ⟨h3, hu.2⟩ e1
    · exact o2 u ⟨hu.1, h3⟩ (e1.trans (by rw [e']))
  by_contra hn
  have hc : (θ₁ < θ₂ ∧ θ₂ < π) ∨ (θ₂ < θ₁ ∧ π < θ₂) := by
    unfold Unl at hn; push Not at hn
    rcases lt_or_gt_of_ne n12 with h3 | h3
    · exact Or.inl ⟨h3, lt_of_le_of_ne (hn.1 h3) n2⟩
    · exact Or.inr ⟨h3, lt_of_le_of_ne (hn.2 h3) n2.symm⟩
  have n1 : θ₁ ≠ π := by rcases hc with h3 | h3 <;> [exact (h3.1.trans h3.2).ne; exact (h3.2.trans h3.1).ne']
  set y₁ := Real.tan (θ₁ / 2) with hy₁
  set y₂ := Real.tan (θ₂ / 2) with hy₂
  have hy : y₂ < y₁ ∧ y₁ < 0 ∨ y₁ < y₂ ∧ 0 < y₁ := by
    rcases hc with h3 | h3
    · exact Or.inr ⟨Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [h1.1, Real.pi_pos]) (by linarith) (by linarith),
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [h1.1]) (by linarith)⟩
    · have k : ∀ θ : ℝ, Real.tan (θ / 2) = Real.tan (θ / 2 - π) := fun θ => (Real.tan_sub_pi _).symm
      refine Or.inl ⟨?_, ?_⟩
      · rw [hy₁, hy₂, k θ₁, k θ₂]
        exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [h1.2, Real.pi_pos]) (by linarith)
      · rw [hy₁, k θ₁]
        exact Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith [h1.2]) (by linarith)
  -- neighbourhoods
  have key : ∀ {θ a' b' : ℝ}, θ ∈ Ioo 0 (2 * π) → θ ≠ π → (∀ t ∈ Icc a' b', crv A t ≠ ea θ) → ∃ δ > 0, ∀ y, |y - Real.tan (θ / 2)| < δ → ∀ t ∈ Icc a' b', A.run t ≠ bd y := fun {θ a' b'} h3 h4 h5 => by
    have hK : IsClosed (A.run '' Icc a' b') := (isCompact_Icc.image hAc).isClosed
    obtain ⟨δ, hδ, h6⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage N51_3Fin.cont_bd) (Real.tan (θ / 2)) (by
      rintro ⟨t, ht, e'⟩; exact h5 t ht (by rw [← ang h3 h4, ← e']; rfl))
    exact ⟨δ, hδ, fun y hy t ht e' => h6 (show y ∈ ball _ δ by rwa [mem_ball, Real.dist_eq]) ⟨t, ht, e'⟩⟩
  obtain ⟨δ₁, d1, k1⟩ := key h1 n1 o1
  obtain ⟨δ₂, d2, k2⟩ := key h2 n2 o2
  have hg : 0 < |y₁ - y₂| / 2 := by
    have : y₁ - y₂ ≠ 0 := by rcases hy with h3 | h3 <;> [exact (sub_pos.2 h3.1).ne'; exact (sub_neg.2 h3.1).ne]
    exact half_pos (abs_pos.2 this)
  have hg' : 0 < |y₁| := abs_pos.2 (by rcases hy with h3 | h3 <;> [exact h3.2.ne; exact h3.2.ne'])
  set δ := min (min δ₁ δ₂) (min (|y₁ - y₂| / 2) |y₁|) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min d1 d2) (lt_min hg hg')
  have m1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : δ ≤ |y₁ - y₂| / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : δ ≤ |y₁| := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨j, hj⟩ := R.tree.dns R.dns (a := y₁ - δ) (b := y₁ + δ) (by linarith)
  obtain ⟨i, hi⟩ := R.tree.dns R.dns (a := y₂ - δ) (b := y₂ + δ) (by linarith)
  obtain ⟨u, hu, s, hs, hus, eu, es⟩ := lab_order h R (i := i) (j := j) (by
    rcases hy with h3 | h3
    · rw [abs_of_pos (sub_pos.2 h3.1)] at m3; rw [abs_of_neg h3.2] at m4
      exact Or.inl ⟨by linarith [hi.2, hj.1], by linarith [hj.2]⟩
    · rw [abs_of_neg (sub_neg.2 h3.1)] at m3; rw [abs_of_pos h3.2] at m4
      exact Or.inr ⟨by linarith [hi.1, hj.2], by linarith [hj.1]⟩)
  rw [← R.tree.bd_sg i] at eu
  rw [← R.tree.bd_sg j] at es
  have c1 : s < r := not_le.1 fun h3 => k1 (sg j) (by rw [abs_lt]; constructor <;> linarith [hj.1, hj.2]) s ⟨h3, hs.2⟩ es
  have c2 : r < u := not_le.1 fun h3 => k2 (sg i) (by rw [abs_lt]; constructor <;> linarith [hi.1, hi.2]) u ⟨hu.1, h3⟩ eu
  linarith

end IGBlueprint.Lib.N68_4Fin
