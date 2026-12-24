import IGBlueprint.Lib.N11_4TfhRom

/-! # Node 11.4, the third gate: `RoomStep`

`roomStep`: the discs of `N11_4Rga.uniform` with rational centres and scales. The centre lies in the interval over the core, so nothing has to be moved. The
energy bound of the core gives the relative distance to `Wc`; `N11_4Awg.thin` gives the derivative, from the places of the two central arcs, and
Koebe's theorem the level. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Tfh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N11_4FrG (radius_params)
open IGBlueprint.Lib.N11_4Avg (Dsc rgate inr aff)
open IGBlueprint.Lib.N11_4Rga (Dsk Serves lsph relC relC_pos relC_le uniform fin_lower fin_upper mem_ball_I)
open IGBlueprint.Lib.N11_4Awg (turn_turn Tri Cmp Over thin scale koebe_low turn_coord)

variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {f : SphereMap} {p q : Side → ℝ}

/-- An interval of the line. -/
def seg (a b : ℝ) : Set Sph := (fun y : ℝ => pt (y : ℂ)) '' Icc a b

theorem seg_conn (a b : ℝ) : IsPreconnected (seg a b) :=
  isPreconnected_Icc.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn

theorem seg_half (a b : ℝ) : seg a b ⊆ closure half := by rintro _ ⟨y, -, rfl⟩; exact N7_3Fin.realPt_mem y

theorem seg_pt {a b : ℝ} {z : ℂ} (h : pt z ∈ seg a b) : ∃ y ∈ Icc a b, z = (y : ℂ) := by
  obtain ⟨y, hy, e⟩ := h; exact ⟨y, hy, (OnePoint.coe_injective e).symm⟩

theorem norm_real_sub (a b : ℝ) : ‖(a : ℂ) - b‖ = |a - b| := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs]

/-- **The relative distance** of the interval over the core from the component of the far levels. -/
theorem rel {E : ℝ} {u : ℂ → ℝ} (hu : Tfn u E) (h1 : ∀ r ∈ core J N g, N9_3Fin.ext u (J.e.turn r) = 1)
    (h0 : ∀ r ∈ off J N ε g, N9_3Fin.ext u (J.e.turn r) = 0) (C : Cht J N ε g f p q) {v w : ℂ} (hv : pt v ∈ seg (q .left) (q .right))
    (hw : pt w ∈ Wc J N ε g f) : relC E * (q .right - q .left) ≤ ‖v - w‖ := by
  have o := C.order.2.2.1
  have h := N11_4Avg.rel_dist₂ (R11w.Rom.zp_turn J.e (cht_zp C)) hu (c₀ := 1) (c₁ := 0) (by norm_num) (seg_conn (q .left) (q .right)) (seg_half _ _)
    (by rintro _ ⟨y, hy, rfl⟩; exact h1 _ (C.inner y hy)) (T := Wc J N ε g f) isPreconnected_connectedComponentIn wc_half (wc_pole C)
    (fun r hr => h0 _ (wc_off hr)) (β := (q .left : ℂ)) (m := (q .right : ℂ)) ⟨_, ⟨le_rfl, o.le⟩, rfl⟩ ⟨_, ⟨o.le, le_rfl⟩, rfl⟩
    (by rw [norm_real_sub]; exact abs_pos.2 (sub_ne_zero.2 o.ne')) hv hw
  rwa [norm_real_sub, abs_of_pos (sub_pos.2 o)] at h

theorem cmp_seg (Ψ : SphereMap) {β l : ℝ} (hl : 0 < l) : Cmp Ψ ∅ β l (seg β (β + l)) := by
  refine ⟨seg_conn _ _, seg_half _ _, ⟨β, ⟨le_rfl, by linarith⟩, rfl⟩, ⟨((β + l : ℝ) : ℂ), ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩, fun w hw => ?_, ?_⟩
  · rw [norm_real_sub, add_sub_cancel_left, abs_of_pos hl]
  · obtain ⟨y, hy, rfl⟩ := seg_pt hw
    rw [norm_real_sub, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
  · rintro D - - ⟨r, hr, -⟩ h
    exact absurd (h ⟨r, hr, rfl⟩) (notMem_empty _)

theorem dep_disj (hF : Fat J N Q) : Disjoint (Q (departSide J.e .left)) (Q (departSide J.e .right)) := by
  cases J.e
  · exact hF.disj
  · exact hF.disj.symm

/-- **P4, room for a gate.** -/
theorem roomStep : RoomStep := by
  intro J hL N Q ε hF hε
  obtain ⟨E₀, hE₀⟩ := core_fn hL hε hF
  set E := max E₀ 0 with hE
  have E0 : 0 ≤ E := le_max_right _ _
  have hκ0 := relC_pos E
  have hκ1 := relC_le E0
  have hκ : 0 < relC E / 2 := by linarith
  obtain ⟨ι, hι, L₀, R₀, hL₀, hserve⟩ := uniform hκ
  -- one more disc, so that the family is not empty
  let L : Option ι → ℂ → ℂ := fun o => o.elim id L₀
  let R : Option ι → ℝ := fun o => o.elim (1 / 2) R₀
  have hLR : ∀ o, Dsk (L o) ∧ 0 < R o ∧ R o < 1 := fun o => by
    cases o with
    | none => exact ⟨⟨differentiableOn_id, injOn_id _, rfl, fun _ _ => Iff.rfl, fun _ _ h => h⟩, by show (0 : ℝ) < 1 / 2; norm_num, by show (1 / 2 : ℝ) < 1; norm_num⟩
    | some i => exact ⟨(hL₀ i).1, (hL₀ i).2.1, (hL₀ i).2.2.1⟩
  choose ρ α hρ hρ1 ha ha1 hout hin hrρ using fun i => radius_params (hLR i).2.1 (hLR i).2.2
  set c : Option ι → ℂ := fun i => L i (ρ i * I) with hc
  have hqb : ∀ i, (ρ i : ℂ) * I ∈ ball (0 : ℂ) 1 := fun i => mem_ball_I (hρ i) (hρ1 i)
  have hqi : ∀ i, 0 < (c i).im := fun i => ((hLR i).1.up _ (hqb i)).2 (by simpa using hρ i)
  have hdL : ∀ i, 0 < ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi) := fun i => mul_pos (norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hLR i).1.diff (hLR i).1.inj (hqb i))) (mul_pos (hρ i) Real.pi_pos)
  obtain ⟨m1, hm1, hm1'⟩ := fin_lower (fun i => (c i).im) hqi
  obtain ⟨m2, hm2, hm2'⟩ := fin_lower _ hdL
  obtain ⟨m3, hm3, hm3'⟩ := fin_lower α ha
  obtain ⟨M, hM1, hM⟩ := fin_upper fun i => ‖c i‖
  obtain ⟨η, hη, htri⟩ := tri_of hF (Real.exp (11 * J.L)) (dep_disj hF)
  obtain ⟨e, he, hthin⟩ := thin (κ := relC E / 2) (R := M) hη hκ (by linarith) hm1
  have hlam : 0 < 1 / 48 * m1 * e := by positivity
  obtain ⟨en, hen⟩ := exists_surjective_nat (Option ι × ℚ × {l : ℚ // 0 < l})
  have hlp : ∀ n, (0 : ℝ) < ((en n).2.2 : ℚ) := fun n => by exact_mod_cast (en n).2.2.2
  refine ⟨min (min m3 (e * m2 / Real.exp (11 * J.L))) 1, 11 * J.L + |Real.log (1 / 48 * m1 * e)| + 1,
    fun n => rgate (aff ((en n).2.1 : ℝ) (((en n).2.2 : ℚ) : ℝ) (L (en n).1)) (ρ (en n).1) (α (en n).1),
    fun n => lf (aff ((en n).2.1 : ℝ) (((en n).2.2 : ℚ) : ℝ) (L (en n).1)) (ρ (en n).1) (α (en n).1),
    fun n => rt (aff ((en n).2.1 : ℝ) (((en n).2.2 : ℚ) : ℝ) (L (en n).1)) (ρ (en n).1) (α (en n).1),
    lt_min (lt_min hm3 (by positivity)) one_pos, min_le_right _ _,
    fun n => arch_of (Dsc.of_dsk (hLR _).1 (hlp n) _) (hρ _) (ha _) (hout _), fun g f p q hg _ C => ?_⟩
  obtain ⟨u, hu₀, h1, h0⟩ := hE₀ g hg
  have hu : Tfn u E := ⟨hu₀.smooth, hu₀.supp, hu₀.cost.trans (le_max_left _ _)⟩
  have o := C.order
  obtain ⟨β, hβ0, hβ1⟩ := exists_rat_btwn o.2.2.1
  obtain ⟨l, hl0, hl1⟩ := exists_rat_btwn (show q .right - q .left < 2 * (q .right - q .left) by linarith [o.2.2.1])
  have hl : (0 : ℝ) < l := by linarith [o.2.2.1]
  have hdist : ∀ v w : ℂ, pt v ∈ seg (q .left) (q .right) → pt w ∈ Wc J N ε g f → relC E / 2 * l ≤ ‖v - w‖ := fun v w hv hw =>
    le_trans (by nlinarith) (rel hu h1 h0 C hv hw)
  obtain ⟨T', W', hAp, hser⟩ := scale (T := Wc J N ε g f) isPreconnected_connectedComponentIn (wc_pole C) (wc_zero C) wc_half
    (seg_conn (q .left) (q .right)) (seg_half _ _) (by rintro ⟨y, -, h⟩; exact OnePoint.coe_ne_infty _ h) hl ⟨(β : ℝ), ⟨hβ0.le, hβ1.le⟩, rfl⟩
    (fun w hw => by
      obtain ⟨y, hy, rfl⟩ := seg_pt hw
      rw [norm_real_sub]; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hdist
  obtain ⟨i₀, hi₀⟩ := hserve _ _ hAp
  obtain ⟨hoff, hhold⟩ := hser _ _ hi₀
  set i : Option ι := some i₀ with hi
  obtain ⟨n, hn⟩ := hen (i, β, ⟨l, by exact_mod_cast hl⟩)
  refine ⟨n, ?_⟩
  show N11_4Tfa.Test J N ε _ _ g f (rgate (aff ((en n).2.1 : ℝ) (((en n).2.2 : ℚ) : ℝ) (L (en n).1)) (ρ (en n).1) (α (en n).1))
    (lf (aff ((en n).2.1 : ℝ) (((en n).2.2 : ℚ) : ℝ) (L (en n).1)) (ρ (en n).1) (α (en n).1))
    (rt (aff ((en n).2.1 : ℝ) (((en n).2.2 : ℚ) : ℝ) (L (en n).1)) (ρ (en n).1) (α (en n).1))
  rw [hn]
  show N11_4Tfa.Test J N ε _ _ g f (rgate (aff (β : ℝ) (l : ℝ) (L i)) (ρ i) (α i)) (lf (aff (β : ℝ) (l : ℝ) (L i)) (ρ i) (α i)) (rt (aff (β : ℝ) (l : ℝ) (L i)) (ρ i) (α i))
  have D : Dsc (aff (β : ℝ) (l : ℝ) (L i)) := Dsc.of_dsk (hLR i).1 hl _
  -- the centre
  set b : ℂ := ((β : ℝ) : ℂ) + ((l : ℝ) : ℂ) * c i with hb
  have hbi : b.im = l * (c i).im := by rw [hb, add_im, ofReal_im, zero_add, im_ofReal_mul]
  have hb0 : 0 < b.im := by rw [hbi]; exact mul_pos hl (hqi i)
  have hz : Zp (J.e.turn ∘ f) := R11w.Rom.zp_turn J.e (cht_zp C)
  set Ψ := J.e.turn ∘ f with hΨ
  have hup : ‖localCoord Ψ b‖ ≤ Real.exp (11 * J.L) := by
    obtain ⟨z, ez, hz'⟩ := cl_lev (low_cl C (N11_4Rga.mem_cl hb0.le) fun h => disjoint_left.1 hoff h ⟨ρ i * I, hqb i, rfl⟩)
    have h3 : Ψ (pt b) = pt z := ez
    rw [hz.pt_eq hb0] at h3
    rw [show localCoord Ψ b = z from OnePoint.coe_injective h3]; exact hz'
  -- the two places beside the interval
  have hPl : relC E / 2 * l ≤ q .left - p .left := by
    have h := hdist (q .left) (p .left) ⟨_, ⟨le_rfl, o.2.2.1.le⟩, rfl⟩ (outer_wc C (Or.inl le_rfl))
    rwa [norm_real_sub, abs_of_pos (sub_pos.2 o.2.1)] at h
  have hPr : relC E / 2 * l ≤ p .right - q .right := by
    have h := hdist (q .right) (p .right) ⟨_, ⟨o.2.2.1.le, le_rfl⟩, rfl⟩ (outer_wc C (Or.inr le_rfl))
    rwa [norm_real_sub, abs_sub_comm, abs_of_pos (sub_pos.2 o.2.2.2.1)] at h
  have hOA : Over Ψ (J.e.turn ⁻¹' Q (departSide J.e .left)) β l (relC E / 2) := by
    refine ⟨(q .left - β) / l, -1, ?_, by simp, fun t ht => ?_⟩
    · rw [abs_div, abs_of_pos hl, div_le_one hl]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · have e1 : (β : ℝ) + l * ((q .left - β) / l + -1 * t) = q .left - l * t := by field_simp; ring
      rw [e1]
      show J.e.turn (J.e.turn (f _)) ∈ Q (departSide J.e .left)
      rw [turn_turn]
      exact (front_facts hL hF hg (C.frontL _ ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩)).1
  have hOB : Over Ψ (J.e.turn ⁻¹' Q (departSide J.e .right)) β l (relC E / 2) := by
    refine ⟨(q .right - β) / l, 1, ?_, by simp, fun t ht => ?_⟩
    · rw [abs_div, abs_of_pos hl, div_le_one hl]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · have e1 : (β : ℝ) + l * ((q .right - β) / l + 1 * t) = q .right + l * t := by field_simp; ring
      rw [e1]
      show J.e.turn (J.e.turn (f _)) ∈ Q (departSide J.e .right)
      rw [turn_turn]
      exact (front_facts hL hF hg (C.frontR _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)).1
  have hthin' : e ≤ ‖deriv (localCoord Ψ) b‖ * l :=
    hthin Ψ hz _ _ _ _ β l (c i) hl (hm1' i) (hM i) (htri _ hup) hOA hOB (cmp_seg Ψ hl)
  have hlow : 1 / 48 * m1 * e ≤ ‖localCoord Ψ b‖ := by
    refine le_trans ?_ (koebe_low hz.diff hz.injH (fun w hw e => ?_) hb0)
    · rw [hbi]
      have h3 : 1 / 48 * m1 * e ≤ 1 / 48 * (c i).im * (‖deriv (localCoord Ψ) b‖ * l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hm1' i) (by norm_num)) hthin' he.le (mul_nonneg (by norm_num) (hqi i).le)
      exact h3.trans_eq (by ring)
    · have h2 : 0 < (localCoord Ψ w).im := R11w.Rom.coord_maps hz hw
      rw [e, zero_im] at h2
      exact lt_irrefl _ h2
  have hpos : 0 < ‖localCoord Ψ b‖ := hlam.trans_le hlow
  obtain ⟨hr1, hr2⟩ := turn_coord J.e (cht_good C) hb0
  refine gate_test hL hF hε hg C D (hρ i) (ha i) (ha1 i) (hout i) (lt_min (lt_min hm3 (by positivity)) one_pos) (min_le_right _ _) hoff
    (fun y hy => ?_) (((min_le_left _ _).trans (min_le_left _ _)).trans (hm3' i)) ?_ ?_
  · obtain ⟨w, hw, e⟩ := hhold (pt (y : ℂ)) ⟨y, hy, rfl⟩
    exact ⟨w, hw.1, hw.2.trans_lt (hin i), e⟩
  · refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
    have e1 : deriv (aff (β : ℝ) (l : ℝ) (L i)) (ρ i * I) = (l : ℝ) * deriv (L i) (ρ i * I) :=
      ((((hLR i).1.diff.differentiableAt (isOpen_ball.mem_nhds (hqb i))).hasDerivAt.const_mul _).const_add _).deriv
    rw [e1, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    show _ ≤ ‖deriv (localCoord f) b‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord f b‖
    have e2 : ‖deriv (localCoord f) b‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord f b‖ =
        ‖deriv (localCoord Ψ) b‖ * l * (‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord Ψ b‖ := by
      rw [mul_div_right_comm, ← hr1]; ring
    rw [e2]
    exact div_le_div₀ (mul_nonneg (by positivity) (hdL i).le) (mul_le_mul hthin' (hm2' i) hm2.le (by positivity)) hpos hup
  · show |Real.log ‖localCoord f b‖| ≤ _
    rw [← hr2]
    have l1 := Real.log_le_log hpos hup
    have l2 := Real.log_le_log hlam hlow
    rw [Real.log_exp] at l1
    have l3 := neg_abs_le (Real.log (1 / 48 * m1 * e))
    have l4 := abs_nonneg (Real.log (1 / 48 * m1 * e))
    have l5 : 0 < 11 * J.L := by linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N11_4Tfh
