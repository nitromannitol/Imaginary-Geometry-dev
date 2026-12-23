import IGBlueprint.Lib.N35_3FinChdMrk

/-!
# Node 35.3: the mean of the opening with the pole at `e`

`mean35`: the mean of the word of the opening is the mean of the word in the chart `y ↦ e y / (e + y)`, with the
argument of the derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

variable {K : ℝ} {w : Word} {v : ℂ} {e R x : ℝ}

theorem out_div35 (y : ℂ) (h : (e:ℂ)+y ≠ 0) : (e:ℂ)*y/(e+y) = outChart e y := (outChart_eq h).symm

theorem chart_out35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) {y : ℂ} (hy : y ∈ H) :
    (opn35 K w v e R x).f y = halfChart v (outChart e y) := by
  rw [chart35 hv he hz (le_of_lt hy) (add_ne hy), out_div35 y (add_ne hy)]

/-- The combination of the three arguments is constant. -/
theorem angle_const35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) {y y' : ℂ} (hy : y ∈ H) (hy' : y' ∈ H) :
    let o := opn35 K w v e R x
    2*(1 - o.f y).arg - 2*ang (th0 o) (o.f y) - 2*(y + e).arg =
      2*(1 - o.f y').arg - 2*ang (th0 o) (o.f y') - 2*(y' + e).arg := by
  intro o
  have hzo : 0 < o.z.im := hz
  have h1 := ofReal_sub_ne35 hv e
  have h2 := ofReal_sub_star_ne35 hv e
  have hvv := sub_conj_ne hv
  have hzz : o.z - star o.z ≠ 0 := N35_3Zer.sub_conj_ne' hzo hzo.le
  set k : ℂ := (v - star v)/((e - star v)*(o.z - star o.z)) with hk
  have hk0 : k ≠ 0 := div_ne_zero hvv (mul_ne_zero h2 hzz)
  have hfac : ∀ y ∈ H, 1 - o.f y = k*(1 - o.f y*cis (-(th0 o)))*(y+e) := fun y hy => by
    have h3 : y - star o.z ≠ 0 := N35_3Zer.sub_conj_ne' hzo (le_of_lt hy)
    have h4 : y + e ≠ 0 := by rw [add_comm]; exact add_ne hy
    have h5 : 1 - o.f y*cis (-(th0 o)) = (o.z - star o.z)/(y - star o.z) :=
      N35_3Zer.one_sub_pole hzo (le_of_lt hy)
    have h6 : 1 - o.f y = (v - star v)/(outChart e y - star v) := by
      rw [show o.f y = _ from chart_out35 hv he hz hy]
      have h7 : outChart e y - star v ≠ 0 := sub_star_ne hv (outChart_mem he.ne' hy)
      unfold halfChart
      field_simp
      ring
    have h8 : outChart e y - star v = (e - star v)*(y - star o.z)/(y + e) := by
      have h9 : star o.z = (e:ℂ)*star v/(e - star v) := star_pt35 e v
      rw [outChart_eq (add_ne hy), h9, add_comm (e:ℂ) y]
      field_simp
      ring
    rw [h5, h6, h8, hk]
    field_simp
  have hne1 : ∀ y ∈ H, 1 - o.f y ≠ 0 := fun y hy => one_sub_ne (f_mem_D hzo hy)
  have hne2 : ∀ y ∈ H, 1 - o.f y*cis (-(th0 o)) ≠ 0 := fun y hy h => hne1 y hy (by rw [hfac y hy, h]; ring)
  have hne3 : ∀ y ∈ H, y + (e:ℂ) ≠ 0 := fun y hy => by rw [add_comm]; exact add_ne hy
  refine N35_3Zer.const_of_cis (S := H) (d := fun y => 2*(1 - o.f y).arg - 2*ang (th0 o) (o.f y) - 2*(y + e).arg)
    (b := k/star k) (convex_halfSpace_im_gt 0).isPreconnected ?_ ?_ hy hy'
  · refine (ContinuousOn.sub ?_ ?_).sub ?_
    · refine continuousOn_const.mul fun y hy => ?_
      have hf : ContinuousWithinAt o.f H y := ((continuousOn_f hzo) y (show 0 ≤ y.im from le_of_lt hy)).mono fun t hx =>
        show 0 ≤ t.im from le_of_lt hx
      refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt (continuousWithinAt_const.sub hf)
      exact Or.inl (by
        have := Complex.re_le_norm (o.f y)
        have h2 := mem_ball_zero_iff.1 (f_mem_D hzo hy)
        rw [Complex.sub_re, Complex.one_re]; linarith)
    · refine continuousOn_const.mul fun y hy => ?_
      have hf : ContinuousWithinAt o.f H y := ((continuousOn_f hzo) y (show 0 ≤ y.im from le_of_lt hy)).mono fun t hx =>
        show 0 ≤ t.im from le_of_lt hx
      refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt (continuousWithinAt_const.sub (hf.mul_const _))
      have := abs_ang_lt (φ := th0 o) (mem_ball_zero_iff.1 (f_mem_D hzo hy))
      rw [ang, Complex.abs_arg_lt_pi_div_two_iff] at this
      rcases this with h | h
      · exact Or.inl h
      · exact absurd h (hne2 y hy)
    · refine continuousOn_const.mul fun y hy => ?_
      refine (Complex.continuousAt_arg (Or.inr ?_)).comp_continuousWithinAt
        (continuousWithinAt_id.add continuousWithinAt_const)
      show (y + (e:ℂ)).im ≠ 0
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact (show 0 < y.im from hy).ne'
  · intro y hy
    have e1 : cis (2*(1 - o.f y).arg - 2*ang (th0 o) (o.f y) - 2*(y + e).arg) =
        cis (2*(1 - o.f y).arg) / cis (2*(1 - o.f y*cis (-(th0 o))).arg) / cis (2*(y + e).arg) := by
      rw [show ang (th0 o) (o.f y) = (1 - o.f y*cis (-(th0 o))).arg from rfl]
      generalize (1 - o.f y*cis (-(th0 o))).arg = t
      unfold cis
      rw [← Complex.exp_sub, ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [e1, cis_two_arg35 (hne1 y hy), cis_two_arg35 (hne2 y hy), cis_two_arg35 (hne3 y hy)]
    have s1 : star (1 - o.f y) = star k*star (1 - o.f y*cis (-(th0 o)))*star (y+(e:ℂ)) := by
      conv_lhs => rw [hfac y hy]
      rw [star_mul', star_mul']
    have t1 := star_ne_zero.2 (hne2 y hy)
    have t2 := star_ne_zero.2 (hne3 y hy)
    have t3 := star_ne_zero.2 hk0
    have t4 := hne2 y hy
    have t5 := hne3 y hy
    rw [s1]
    conv_lhs => rw [hfac y hy]
    generalize 1 - o.f y*cis (-(th0 o)) = A at *
    generalize y + (e:ℂ) = B at *
    field_simp

/-- The two means differ by a constant. -/
theorem mean_const35 (hw : w.ordered) (hK : 0 < K) (hs : (w.circular K v).strength K = 0) (hv : v ∈ H) (he : 0 < e)
    (hg : Geo (opn35 K w v e R x)) :
    ∃ b : ℝ, ∀ y ∈ H, (opn35 K w v e R x).word.mean K y = w.mean K (outChart e y) + 2*chi K*(y+e).arg + b := by
  set o := opn35 K w v e R x with ho
  have hz : 0 < (pt35 e v).im := hg.z_pos
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  refine ⟨chi K*(2*(1 - o.f Complex.I).arg - 2*ang (th0 o) (o.f Complex.I) - 2*(Complex.I + e).arg)
    - chi K*(π/2) - chi K*th0 o - N35_3Zer.cst o K (w.diskConstant K v), fun y hy => ?_⟩
  have h1 := N35_3Zer.harmonic_global hg K (w.diskConstant K v) (w := y) hy
  have hfD : o.f y ∈ D := f_mem_D hz hy
  have h2 := mean_disk hw hK hv hfD
  rw [show o.f y = _ from chart_out35 hv he hz hy, disk_half hv (outChart_mem he.ne' hy),
    ← show o.f y = _ from chart_out35 hv he hz hy] at h2
  have h3 := angle_const35 (K := K) (w := w) (R := R) (x := x) hv he hz hy hI
  have h4 : (2 + ∑ i, o.a.ρ i)/(2*Real.sqrt K) = -chi K := by
    have : chi K + (2 + ∑ i, o.a.ρ i)/(2*Real.sqrt K) = 0 := hs
    linarith
  change (w.circular K v).harmonic K (w.diskConstant K v) (o.f y) = _ at h1
  rw [h4] at h1
  rw [h1] at h2
  change 2*(1 - o.f y).arg - 2*ang (th0 o) (o.f y) - 2*(y + e).arg = _ at h3
  change _ = 2*(1 - o.f Complex.I).arg - 2*ang (th0 o) (o.f Complex.I) - 2*(Complex.I + e).arg at h3
  rw [← h3]
  linear_combination -h2

/-- The weight of the circle word at the right side of the tip. -/
theorem atGap_zero35 (hv : v ∈ H) (hw : w.ordered) :
    (w.circular K v).atGap 0 = wt w.right fun t => t ≤ 0 := by
  have h0 := loc_mem hv 0
  have e1 : (w.circular K v).atGap 0 = wt w.right (fun t => loc v t - loc v 0 = 0) +
      (if fullTurn - loc v 0 = 0 then w.balance K else 0) +
      wt w.left (fun t => loc v t + fullTurn - loc v 0 = 0) := circ_sum w K v fun t => t = 0
  have e2 : wt w.left (fun t => loc v t + fullTurn - loc v 0 = 0) = 0 := by
    refine (wt_congr (q := fun _ => False) fun m _ => ?_).trans ?_
    · have := loc_mem hv m.1
      exact iff_of_false (by linarith) id
    · unfold wt; simp
  rw [e1, e2, ite_no (by linarith), add_zero, add_zero]
  refine wt_congr fun m hm => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : cis (loc v m.1) = cis (loc v 0) := by rw [sub_eq_zero.1 h]
    rw [cis_loc35 hv, cis_loc35 hv] at h1
    exact (halfChart_inj35 hv h1).le
  · have : m.1 = 0 := le_antisymm h (N14_1.right_nonneg hw hm)
    rw [this, sub_self]

theorem tendsto_out35 (he : 0 < e) {t : ℝ} (ht : -e < t) :
    Tendsto (outChart e) (𝓝[H] (t:ℂ)) (𝓝[H] ((e*t/(e+t) : ℝ):ℂ)) := by
  have hte : (e:ℂ) + (t:ℂ) ≠ 0 := by exact_mod_cast (show 0 < e + t by linarith).ne'
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : ContinuousAt (outChart e) (t:ℂ) := by
      unfold outChart
      exact continuousAt_const.sub (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).inv₀ hte))
    have h2 : outChart e (t:ℂ) = ((e*t/(e+t) : ℝ):ℂ) := by rw [outChart_eq hte]; push_cast; rfl
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact outChart_mem he.ne' hz

theorem nhds_neBot35 (t : ℝ) : (𝓝[H] (t : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show H = QuantumZipper.H from rfl, QuantumZipper.CA.Car.closure_H_eq_Hbar]
  simp [QuantumZipper.Hbar]

/-- **The mean of the opening.** -/
theorem mean35 (hw : w.ordered) (hK : 0 < K) (hs : (w.circular K v).strength K = 0) (hv : v ∈ H) (he : 0 < e)
    (hg : Geo (opn35 K w v e R x)) {y : ℂ} (hy : y ∈ H) :
    (opn35 K w v e R x).word.mean K y = w.mean K (outChart e y) - chi K*targetArgument e y := by
  obtain ⟨b, hb⟩ := mean_const35 hw hK hs hv he hg
  set o := opn35 K w v e R x with ho
  have key : b = 0 := by
    have m1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ o.word.marks ∪ w.marks := by
      have h2 := ((N35_3Zer.finite_marks o.word).union (N35_3Zer.finite_marks w)).subset
        (sdiff_subset (t := {(0 : ℝ)}))
      filter_upwards [nhdsWithin_le_nhds (h2.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with t ht h0 hc
      exact ht ⟨hc, fun h => (ne_of_gt h0) h⟩
    have hT : Tendsto (fun t : ℝ => e*t/(e+t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ => e*t/(e+t)) 0 :=
          (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
            (by simpa using he.ne')
        have h := this.tendsto
        rw [mul_zero, zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_pos (mul_pos he ht) (add_pos he ht)
    have m2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ w.marks := m1.mono fun t ht h => ht (Or.inr h)
    have m3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m ∈ w.right, m.1 ≤ t ↔ m.1 ≤ 0 := by
      refine (List.finite_toSet w.right).eventually_all.2 fun m _ => ?_
      by_cases h : m.1 ≤ 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact iff_of_true (h.trans (le_of_lt ht)) h
      · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with t ht
        exact iff_of_false (not_le.2 ht.2) h
    obtain ⟨t, ht1, ht2, ht3, ht4, ht0⟩ := (m1.and ((hT.eventually m2).and ((hT.eventually m3).and
      ((N35_3Zer.heights_near hg K).and self_mem_nhdsWithin)))).exists
    have ht0' : (0:ℝ) < t := ht0
    have hne := nhds_neBot35 t
    have l1 := (N37_3.mean_spec K o.word).2.2 t fun h => ht1 (Or.inl h)
    have l2 := (N37_3.mean_spec K w).2.2 _ ht2
    have l3 := tendsto_out35 he (t := t) (by linarith)
    have l4 := tendsto_argument (e := e) (y := t) (by linarith)
    rw [if_neg (by linarith)] at l4
    have l5 := ((l2.comp l3).add (l4.const_mul (2*chi K))).add_const b
    have l6 := tendsto_nhds_unique l1 (l5.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hb z hz).symm))
    rw [ht4, mul_zero, add_zero, N7_1H.heights_eq, if_neg (not_lt.2 (div_pos (mul_pos he ht0')
      (add_pos he ht0')).le), show o.a.atGap 0 = _ from atGap_zero35 hv hw] at l6
    have l7 : (w.right.map fun m => if m.1 ≤ e*t/(e+t) then m.2 else 0).sum = wt w.right fun t => t ≤ 0 :=
      wt_congr (p := fun s => s ≤ e*t/(e+t)) (q := fun s => s ≤ 0) fun m hm => ht3 m hm
    rw [l7] at l6
    linarith
  rw [hb y hy, key, add_zero]
  unfold targetArgument
  rw [if_neg (not_lt.2 he.le)]
  ring

/-- **The heights agree** in the two charts, away from the marks. -/
theorem heights35 (hw : w.ordered) (hK : 0 < K) (hs : (w.circular K v).strength K = 0) (hv : v ∈ H) (he : 0 < e)
    (hg : Geo (opn35 K w v e R x)) {t : ℝ} (ht : -e < t) (h1 : t ∉ (opn35 K w v e R x).word.marks)
    (h2 : e*t/(e+t) ∉ w.marks) :
    (opn35 K w v e R x).word.heights K t = w.heights K (e*t/(e+t)) := by
  have hne := nhds_neBot35 t
  have l1 := (N37_3.mean_spec K (opn35 K w v e R x).word).2.2 t h1
  have l2 := ((N37_3.mean_spec K w).2.2 _ h2).comp (tendsto_out35 he ht)
  have l4 := tendsto_argument (e := e) (y := t) (by linarith)
  rw [if_neg (by linarith)] at l4
  have l5 := l2.add (l4.const_mul (2*chi K))
  rw [mul_zero, add_zero] at l5
  refine tendsto_nhds_unique l1 (l5.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mean35 hw hK hs hv he hg hz]
  unfold targetArgument
  rw [if_neg (not_lt.2 he.le)]
  show w.mean K (outChart e z) + 2*chi K*(z+e).arg = _
  ring

end IGBlueprint.Lib.N35_3
