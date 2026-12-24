import IGBlueprint.Lib.N1_1Aut
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 11.4: the orientation at the launch

A conformal map `g` of the half plane into itself keeps the order of two boundary points and of a point of the boundary of its
image which is joined to the negative ray off the image.  Along the image `κ` of a vertical ray which starts at `0`, the index
of a point of the half plane off `κ` is `0` near the positive ray, `1` near the negative ray, and goes up by one from the right
of `κ` to its left.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4.Choice

open Set Filter Topology Metric Complex QuantumZipper.CA.Topo
open IGBlueprint IGBlueprint.Lib
open scoped Real ComplexConjugate

/-- An arc separates no two points. -/
theorem arc_joined {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {a b : ℂ}
    (ha : a ∉ γ '' Icc 0 1) (hb : b ∉ γ '' Icc 0 1) : b ∈ connectedComponentIn (γ '' Icc 0 1)ᶜ a := by
  have hA : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  refine not_separates_of_hasLogOn hA ha hb ?_
  have hne : ∀ t : unitInterval, (γ t - a) / (γ t - b) ≠ 0 := fun t =>
    div_ne_zero (sub_ne_zero.2 fun h => ha ⟨t, t.2, h⟩) (sub_ne_zero.2 fun h => hb ⟨t, t.2, h⟩)
  have cγ : Continuous fun t : unitInterval => γ t := continuousOn_iff_continuous_restrict.1 hc
  have cF : Continuous fun t : unitInterval => (γ t - a) / (γ t - b) :=
    (cγ.sub continuous_const).div (cγ.sub continuous_const) fun t => sub_ne_zero.2 fun h => hb ⟨t, t.2, h⟩
  set F : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨_, hne t⟩, cF.subtype_mk _⟩ with hF
  have h0 : F 0 = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (log (F 0).1) :=
    Subtype.ext (exp_log (F 0).2).symm
  set L := isCoveringMap_exp.liftPath F (log (F 0).1) h0 with hLdef
  have hL : ∀ t : unitInterval, exp (L t) = (γ t - a) / (γ t - b) := fun t =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftPath_lifts F _ h0) t)
  have bij : Function.Bijective fun t : unitInterval => (⟨γ t, mem_image_of_mem γ t.2⟩ : γ '' Icc 0 1) := by
    refine ⟨fun s t h => Subtype.ext (hi s.2 t.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨z, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  set e := Equiv.ofBijective _ bij with he
  have ec : Continuous e := cγ.subtype_mk _
  set h := Continuous.homeoOfEquivCompactToT2 (f := e) ec with hh
  classical
  refine ⟨fun z => if hz : z ∈ γ '' Icc 0 1 then L (h.symm ⟨z, hz⟩) else 0, ?_, fun z hz => ?_⟩
  · refine continuousOn_iff_continuous_restrict.2 ?_
    refine (L.continuous.comp h.symm.continuous).congr fun ⟨z, hz⟩ => ?_
    show L (h.symm ⟨z, hz⟩) = if hz : z ∈ γ '' Icc 0 1 then L (h.symm ⟨z, hz⟩) else 0
    rw [dif_pos hz]
  · simp only [dif_pos hz]
    rw [hL]
    have : γ (h.symm ⟨z, hz⟩) = z := congrArg Subtype.val (h.apply_symm_apply ⟨z, hz⟩)
    rw [this]

/-- A path from `0` to infinity in the half plane. -/
structure Ray (κ : ℝ → ℂ) : Prop where
  cont : ContinuousOn κ (Ico 0 1)
  zero : κ 0 = 0
  up : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (κ s).im
  inj : InjOn κ (Ico 0 1)
  far : Tendsto (fun s => ‖κ s‖) (𝓝[<] 1) atTop

variable {κ : ℝ → ℂ}

theorem Ray.im_nonneg (h : Ray κ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : 0 ≤ (κ s).im := by
  rcases hs.1.lt_or_eq with p | p
  · exact (h.up s ⟨p, hs.2⟩).le
  · rw [← p, h.zero]; simp

theorem Ray.isClosed (h : Ray κ) {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) : IsClosed (κ '' Ico a 1) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨s', hs', hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 by norm_num)).1
    (h.far.eventually_gt_atTop (‖z‖ + 1))
  set b := max a s' with hb
  have b1 : b < 1 := max_lt a1 hs'
  have hcpt : IsCompact (κ '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (h.cont.mono fun t ht => ⟨a0.trans ht.1, ht.2.trans_lt b1⟩)
  have : z ∈ closure (κ '' Icc a b) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨w, hwU, s, hs, rfl⟩ := mem_closure_iff_nhds.1 hz (U ∩ ball z 1) (inter_mem hU (ball_mem_nhds z one_pos))
    refine ⟨κ s, hwU.1, s, ⟨hs.1, ?_⟩, rfl⟩
    by_contra hsb
    have h1 : ‖z‖ + 1 < ‖κ s‖ := hsub ⟨(le_max_right a s').trans_lt (not_le.1 hsb), hs.2⟩
    have h2 : ‖κ s - z‖ < 1 := by rw [← dist_eq_norm]; exact hwU.2
    have h3 := norm_le_norm_add_norm_sub' (κ s) z
    linarith
  rw [hcpt.isClosed.closure_eq] at this
  obtain ⟨s, hs, rfl⟩ := this
  exact ⟨s, ⟨hs.1, hs.2.trans_lt b1⟩, rfl⟩

theorem away {A : Set ℂ} (hA : IsClosed A) {w : ℂ} (hw : w ∉ A) : ∃ δ > 0, ∀ z ∈ A, δ ≤ ‖z - w‖ := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 hA.isOpen_compl w hw
  refine ⟨δ, δ0, fun z hz => ?_⟩
  by_contra hlt
  exact hδ (by rw [mem_ball, dist_eq_norm]; exact not_le.1 hlt) hz

/-- The quotient of the two ratios stays near `1` when the two points are close. -/
theorem quot_slit {z w w' : ℂ} {δ : ℝ} (δ0 : 0 < δ) (h1 : δ ≤ ‖z - w‖) (zim : 0 ≤ z.im) (h2 : δ ≤ w'.im)
    (h3 : ‖w' - w‖ ≤ δ / 8) :
    (z - w') / (z - w) * ((z - conj w) / (z - conj w')) ∈ slitPlane := by
  have n1 : z - w ≠ 0 := norm_pos_iff.1 (δ0.trans_le h1)
  have h4 : δ ≤ ‖z - conj w'‖ := by
    have : (z - conj w').im = z.im + w'.im := by simp
    calc δ ≤ (z - conj w').im := by rw [this]; linarith
      _ ≤ ‖z - conj w'‖ := Complex.im_le_norm _
  have n2 : z - conj w' ≠ 0 := norm_pos_iff.1 (δ0.trans_le h4)
  set a : ℂ := (z - w') / (z - w) - 1 with ha
  set b : ℂ := (z - conj w) / (z - conj w') - 1 with hb
  have na : ‖a‖ ≤ 1 / 8 := by
    have e : a = (w - w') / (z - w) := by rw [ha]; field_simp; ring
    rw [e, norm_div, norm_sub_rev, div_le_iff₀ (δ0.trans_le h1)]
    linarith
  have nb : ‖b‖ ≤ 1 / 8 := by
    have e : b = (conj w' - conj w) / (z - conj w') := by rw [hb]; field_simp; ring
    have e2 : ‖conj w' - conj w‖ = ‖w' - w‖ := by rw [← map_sub, RCLike.norm_conj]
    rw [e, norm_div, e2, div_le_iff₀ (δ0.trans_le h4)]
    linarith
  have key : (z - w') / (z - w) * ((z - conj w) / (z - conj w')) = 1 + (a + b + a * b) := by
    rw [ha, hb]; ring
  have nab : ‖a + b + a * b‖ < 1 := by
    have t1 := norm_add_le (a + b) (a * b)
    have t2 := norm_add_le a b
    have t3 : ‖a * b‖ ≤ 1 / 8 * (1 / 8) := by
      rw [norm_mul]; exact mul_le_mul na nb (norm_nonneg _) (by norm_num)
    linarith
  rw [key]
  exact Or.inl (by
    have := (abs_le.1 (Complex.abs_re_le_norm (a + b + a * b))).1
    rw [add_re, one_re]; linarith)

/-- The ratio whose logarithm along the path gives the index. -/
def ratio (κ : ℝ → ℂ) (w : ℂ) (s : ℝ) : ℂ := if s < 1 then (κ s - w) / (κ s - conj w) else 1

theorem Ray.below (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : κ s - conj w ≠ 0 := fun k => by
  have := congrArg Complex.im k
  have := h.im_nonneg hs
  simp at *
  linarith

theorem Ray.ratio_ne (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ratio κ w s ≠ 0 := by
  unfold ratio
  split_ifs with p
  · exact div_ne_zero (sub_ne_zero.2 fun k => wK ⟨s, ⟨hs.1, p⟩, k⟩) (h.below w0 ⟨hs.1, p⟩)
  · exact one_ne_zero

theorem Ray.ratio_cont (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) : ContinuousOn (ratio κ w) (Icc 0 1) := by
  intro s hs
  rcases hs.2.lt_or_eq with p | p
  · have m : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, p⟩
    have c : ContinuousWithinAt (fun t => (κ t - w) / (κ t - conj w)) (Ico 0 1) s :=
      ((h.cont s m).sub continuousWithinAt_const).div ((h.cont s m).sub continuousWithinAt_const) (h.below w0 m)
    have c' : ContinuousWithinAt (ratio κ w) (Ico 0 1) s :=
      c.congr (fun t ht => by simp [ratio, ht.2]) (by simp [ratio, p])
    refine c'.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Icc 0 1) (Iio_mem_nhds p)) fun t ht => ⟨ht.1.1, ht.2⟩
  · subst p
    have far : Tendsto (fun t => κ t - conj w) (𝓝[<] 1) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun t => norm_sub_norm_le (κ t) (conj w)) ?_
      exact tendsto_atTop_add_const_right _ (-‖conj w‖) h.far
    have l : Tendsto (fun t => 1 + (conj w - w) * (κ t - conj w)⁻¹) (𝓝[<] 1) (𝓝 (1 + (conj w - w) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp far))
    rw [mul_zero, add_zero] at l
    have l' : Tendsto (ratio κ w) (𝓝[<] 1) (𝓝 1) := by
      refine l.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have := h.below w0 ⟨ht.1.le, ht.2⟩
      rw [ratio, if_pos ht.2]
      field_simp
      ring
    have e1 : ratio κ w 1 = 1 := if_neg (lt_irrefl _)
    have key : Tendsto (ratio κ w) (𝓝[Iio 1 ∪ {1}] 1) (𝓝 (ratio κ w 1)) := by
      rw [nhdsWithin_union, nhdsWithin_singleton]
      exact Tendsto.sup (e1 ▸ l') (tendsto_pure_nhds _ _)
    exact key.mono_left (nhdsWithin_mono _ fun t ht => (ht.2.lt_or_eq).imp id id)

/-- A logarithm of the ratio which vanishes at the end. -/
def Lifts (κ : ℝ → ℂ) (w : ℂ) (L : ℝ → ℂ) : Prop :=
  ContinuousOn L (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, exp (L s) = ratio κ w s) ∧ L 1 = 0

theorem Ray.exists_lift (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) : ∃ L, Lifts κ w L := by
  have c : Continuous fun t : unitInterval => ratio κ w t := continuousOn_iff_continuous_restrict.1 (h.ratio_cont w0)
  set F : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨_, h.ratio_ne w0 wK t.2⟩, c.subtype_mk _⟩ with hF
  have h0 : F 0 = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (log (F 0).1) :=
    Subtype.ext (exp_log (F 0).2).symm
  set L := isCoveringMap_exp.liftPath F (log (F 0).1) h0 with hLdef
  have hL : ∀ t : unitInterval, exp (L t) = ratio κ w t := fun t =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftPath_lifts F _ h0) t)
  set M : ℝ → ℂ := IccExtend (zero_le_one' ℝ) fun t => L t with hM
  have cM : Continuous M := L.continuous.Icc_extend'
  have eM : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), M s = L ⟨s, hs⟩ := fun s hs => IccExtend_of_mem _ _ hs
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun s => M s - M 1, (cM.sub continuous_const).continuousOn, fun s hs => ?_, sub_self _⟩
  have e1 : exp (M 1) = 1 := by
    rw [eM 1 o1, hL]
    exact if_neg (lt_irrefl _)
  rw [Complex.exp_sub, e1, div_one, eM s hs, hL]

/-- Two logarithms of one function on an interval differ by a constant. -/
theorem lift_const {s : Set ℝ} (hs : IsPreconnected s) {A B : ℝ → ℂ} (hA : ContinuousOn A s) (hB : ContinuousOn B s)
    (he : ∀ t ∈ s, exp (A t) = exp (B t)) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : A x - B x = A y - B y := by
  have h2 := two_pi_I_ne_zero
  have hmaps : MapsTo (fun t => (A t - B t) / (2 * π * I)) s (range ((↑) : ℤ → ℂ)) := fun t ht => by
    have : exp (A t - B t) = 1 := by rw [Complex.exp_sub, he t ht, div_self (exp_ne_zero _)]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 this
    exact ⟨n, by simp only [hn, mul_div_cancel_right₀ _ h2]⟩
  have := hs.constant_of_mapsTo Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range
    ((hA.sub hB).div_const _) hmaps hx hy
  exact (div_left_inj' h2).1 this

theorem lift_unique {w : ℂ} {L M : ℝ → ℂ} (hL : Lifts κ w L) (hM : Lifts κ w M) : L 0 = M 0 := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := lift_const isPreconnected_Icc hL.1 hM.1 (fun t ht => by rw [hL.2.1 t ht, hM.2.1 t ht]) z0 o1
  rw [hL.2.2, hM.2.2, sub_self] at this
  exact sub_eq_zero.1 this

open Classical in
def phi (κ : ℝ → ℂ) (w : ℂ) : ℂ := if h : ∃ L, Lifts κ w L then h.choose 0 else 0

theorem phi_eq {w : ℂ} {L : ℝ → ℂ} (h : Lifts κ w L) : phi κ w = L 0 := by
  have ex : ∃ M, Lifts κ w M := ⟨L, h⟩
  rw [phi, dif_pos ex]
  exact lift_unique ex.choose_spec h

/-- The index of a point off the path. -/
def idx (κ : ℝ → ℂ) (w : ℂ) : ℝ := (2 * arg w - (phi κ w).im) / (2 * π)

theorem exp_two_arg {w : ℂ} (w0 : 0 < w.im) : exp (2 * arg w * I) = w / conj w := by
  have wn : w ≠ 0 := fun k => by rw [k] at w0; simp at w0
  have n : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 wn).ne'
  have e1 : (‖w‖ : ℂ) * exp (arg w * I) = w := Complex.norm_mul_exp_arg_mul_I w
  have e2 : (‖w‖ : ℂ) * exp (-(arg w * I)) = conj w := by
    conv_rhs => rw [← e1]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have e3 : exp (2 * arg w * I) = exp (arg w * I) / exp (-(arg w * I)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [e3, ← mul_div_mul_left _ _ n, e1, e2]

theorem Ray.exp_phi (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) : exp (phi κ w) = w / conj w := by
  obtain ⟨L, hL⟩ := h.exists_lift w0 wK
  rw [phi_eq hL, hL.2.1 0 ⟨le_rfl, zero_le_one⟩, ratio, if_pos zero_lt_one, h.zero, zero_sub, zero_sub, neg_div_neg_eq]

theorem Ray.idx_int (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) : idx κ w ∈ range ((↑) : ℤ → ℝ) := by
  have : exp (phi κ w - 2 * arg w * I) = 1 := by
    rw [Complex.exp_sub, h.exp_phi w0 wK, exp_two_arg w0]
    exact div_self (by
      have wn : w ≠ 0 := fun k => by rw [k] at w0; simp at w0
      exact div_ne_zero wn ((map_ne_zero _).2 wn))
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 this
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  rw [idx]
  field_simp
  push_cast
  linarith

/-- The logarithm moves by the principal logarithm of the quotient. -/
theorem Ray.phi_near (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) :
    ∀ᶠ w' in 𝓝 w, 0 < w'.im ∧ w' ∉ κ '' Ico 0 1 ∧ phi κ w' = phi κ w + log ((w' / conj w') / (w / conj w)) := by
  have hK : IsClosed (κ '' Ico 0 1) := h.isClosed le_rfl zero_lt_one
  obtain ⟨d, d0, hd⟩ := away hK wK
  set δ := min d (w.im / 2) with hδ
  have δ0 : 0 < δ := lt_min d0 (by linarith)
  filter_upwards [ball_mem_nhds w (show 0 < δ / 8 by linarith), hK.isOpen_compl.mem_nhds wK] with w' hw' wK'
  have n' : ‖w' - w‖ < δ / 8 := by rwa [← dist_eq_norm]
  have im' : δ ≤ w'.im := by
    have := (abs_le.1 (Complex.abs_im_le_norm (w' - w))).1
    rw [sub_im] at this
    have := min_le_right d (w.im / 2)
    linarith [min_le_right d (w.im / 2)]
  have w0' : 0 < w'.im := δ0.trans_le im'
  refine ⟨w0', wK', ?_⟩
  obtain ⟨L, hL⟩ := h.exists_lift w0 wK
  set q : ℝ → ℂ := fun s => ratio κ w' s / ratio κ w s with hq
  have qc : ContinuousOn q (Icc 0 1) :=
    (h.ratio_cont w0').div (h.ratio_cont w0) fun s hs => h.ratio_ne w0 wK hs
  have qs : ∀ s ∈ Icc (0 : ℝ) 1, q s ∈ slitPlane := fun s hs => by
    rcases hs.2.lt_or_eq with p | p
    · have m : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, p⟩
      have e : q s = (κ s - w') / (κ s - w) * ((κ s - conj w) / (κ s - conj w')) := by
        simp only [hq, ratio, if_pos p, div_eq_mul_inv, mul_inv, inv_inv]
        ring
      rw [e]
      exact quot_slit δ0 ((min_le_left _ _).trans (hd _ (mem_image_of_mem κ m))) (h.im_nonneg m) im' n'.le
    · simp only [hq, ratio, p, lt_irrefl, if_false, div_one]
      exact one_mem_slitPlane
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have q1 : q 1 = 1 := by simp [hq, ratio]
  have lift : Lifts κ w' fun s => L s + log (q s) := by
    refine ⟨hL.1.add (qc.clog qs), fun s hs => ?_, ?_⟩
    · have n0 := h.ratio_ne w0 wK hs
      rw [Complex.exp_add, hL.2.1 s hs, exp_log (slitPlane_ne_zero (qs s hs)), hq]
      field_simp
    · show L 1 + log (q 1) = 0
      rw [hL.2.2, q1, log_one, add_zero]
  have q0 : q 0 = (w' / conj w') / (w / conj w) := by
    simp only [hq, ratio, if_pos zero_lt_one, h.zero, zero_sub, neg_div_neg_eq]
  rw [phi_eq lift, phi_eq hL, q0]

theorem Ray.idx_cont (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) : ContinuousAt (idx κ) w := by
  have wn : w ≠ 0 := fun k => by rw [k] at w0; simp at w0
  have wc : w / conj w ≠ 0 := div_ne_zero wn ((map_ne_zero _).2 wn)
  have c1 : ContinuousAt (fun z : ℂ => (z / conj z) / (w / conj w)) w :=
    (continuousAt_id.div (Complex.continuous_conj.continuousAt) ((map_ne_zero _).2 wn)).div_const _
  have c2 : ContinuousAt (fun z : ℂ => log ((z / conj z) / (w / conj w))) w :=
    ContinuousAt.clog c1 (by rw [div_self wc]; exact one_mem_slitPlane)
  have c3 : ContinuousAt (fun z => (2 * arg z - (phi κ w + log ((z / conj z) / (w / conj w))).im) / (2 * π)) w :=
    ((continuousAt_const.mul (continuousAt_arg (Or.inr w0.ne'))).sub
      (Complex.continuous_im.continuousAt.comp (continuousAt_const.add c2))).div_const _
  exact c3.congr ((h.phi_near w0 wK).mono fun z hz => by rw [idx, hz.2.2])

theorem Ray.idx_const (h : Ray κ) {T : Set ℂ} (hT : IsPreconnected T) (hsub : ∀ z ∈ T, 0 < z.im ∧ z ∉ κ '' Ico 0 1)
    {x y : ℂ} (hx : x ∈ T) (hy : y ∈ T) : idx κ x = idx κ y :=
  hT.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (fun z hz => (h.idx_cont (hsub z hz).1 (hsub z hz).2).continuousWithinAt)
    (fun z hz => h.idx_int (hsub z hz).1 (hsub z hz).2) hx hy

/-- The index is `1` near the negative ray and `0` near the positive one. -/
theorem Ray.idx_real (h : Ray κ) {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), w ∉ κ '' Ico 0 1 ∧ idx κ w = if a < 0 then 1 else 0 := by
  have hK : IsClosed (κ '' Ico 0 1) := h.isClosed le_rfl zero_lt_one
  have aK : (a : ℂ) ∉ κ '' Ico 0 1 := by
    rintro ⟨s, hs, e⟩
    rcases hs.1.lt_or_eq with p | p
    · have := h.up s ⟨p, hs.2⟩
      rw [e] at this
      simp at this
    · rw [← p, h.zero] at e
      exact ha (by exact_mod_cast e.symm)
  obtain ⟨d, d0, hd⟩ := away hK aK
  have m1 : 0 < min (d / 8) |a| := lt_min (by linarith) (abs_pos.2 ha)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (a : ℂ) m1), self_mem_nhdsWithin] with w hw w0
  have w0' : 0 < w.im := w0
  have n : ‖w - a‖ < d / 8 := by
    rw [← dist_eq_norm]; exact (mem_ball.1 hw).trans_le (min_le_left _ _)
  have na : ‖w - a‖ < |a| := by
    rw [← dist_eq_norm]; exact (mem_ball.1 hw).trans_le (min_le_right _ _)
  have far : ∀ z ∈ κ '' Ico 0 1, 7 * d / 8 ≤ ‖z - w‖ ∧ 7 * d / 8 ≤ ‖z - conj w‖ := fun z hz => by
    have h1 := hd z hz
    have h2 : ‖conj w - a‖ = ‖w - a‖ := by
      rw [← Complex.conj_ofReal a, ← map_sub, RCLike.norm_conj, Complex.conj_ofReal]
    have t1 := norm_sub_le_norm_sub_add_norm_sub z w (a : ℂ)
    have t2 := norm_sub_le_norm_sub_add_norm_sub z (conj w) (a : ℂ)
    constructor <;> linarith
  have wK : w ∉ κ '' Ico 0 1 := fun k => by
    have := (far w k).1
    rw [sub_self, norm_zero] at this
    linarith
  refine ⟨wK, ?_⟩
  have imd : w.im ≤ ‖w - a‖ := by
    have := Complex.abs_im_le_norm (w - a)
    rw [sub_im, ofReal_im, sub_zero, abs_of_pos w0'] at this
    exact this
  have rs : ∀ s ∈ Icc (0 : ℝ) 1, ratio κ w s ∈ slitPlane := fun s hs => by
    rcases hs.2.lt_or_eq with p | p
    · have m : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, p⟩
      have bn := h.below w0' m
      have f := (far _ (mem_image_of_mem κ m)).2
      have e : ratio κ w s = 1 + (conj w - w) / (κ s - conj w) := by
        rw [ratio, if_pos p]
        field_simp
        ring
      have small : ‖(conj w - w) / (κ s - conj w)‖ < 1 := by
        have e2 : ‖conj w - w‖ ≤ 2 * w.im := by
          have : conj w - w = -(2 * w.im : ℝ) * I := by
            apply Complex.ext <;> simp [two_mul, sub_eq_add_neg]
          rw [this, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [norm_div, div_lt_one (norm_pos_iff.2 bn)]
        linarith
      rw [e]
      exact Or.inl (by
        have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt small)).1
        rw [add_re, one_re]; linarith)
    · rw [ratio, p, if_neg (lt_irrefl _)]
      exact one_mem_slitPlane
  have lift : Lifts κ w fun s => log (ratio κ w s) :=
    ⟨(h.ratio_cont w0').clog rs, fun s hs => exp_log (slitPlane_ne_zero (rs s hs)), by simp [ratio]⟩
  have r0 : ratio κ w 0 = exp (2 * arg w * I) := by
    rw [exp_two_arg w0', ratio, if_pos zero_lt_one, h.zero, zero_sub, zero_sub, neg_div_neg_eq]
  have argpos : 0 < arg w :=
    lt_of_le_of_ne (arg_nonneg_iff.2 w0'.le) fun k => by
      have := (arg_eq_zero_iff.1 k.symm).2
      linarith
  have arglt : arg w < π := arg_lt_pi_iff.2 (Or.inr w0'.ne')
  have re_w : |w.re - a| < |a| := by
    have := (Complex.abs_re_le_norm (w - a)).trans_lt na
    rwa [sub_re, ofReal_re] at this
  rw [idx, phi_eq lift, log_im, r0]
  split_ifs with a0
  · have wre : w.re < 0 := by
      rw [abs_of_neg a0] at re_w
      have := (abs_lt.1 re_w).2
      linarith
    have big : π / 2 < arg w := by
      by_contra k
      have : |arg w| ≤ π / 2 := by rw [abs_of_pos argpos]; exact not_lt.1 k
      exact absurd (abs_arg_le_pi_div_two_iff.1 this) (not_le.2 wre)
    have e : exp (2 * arg w * I) = exp ((2 * arg w - 2 * π : ℝ) * I) := by
      have : ((2 * arg w - 2 * π : ℝ) : ℂ) * I = 2 * arg w * I - 2 * π * I := by push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [e, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
    field_simp
    ring
  · have ap : 0 < a := lt_of_le_of_ne (not_lt.1 a0) ha.symm
    have wre : 0 < w.re := by
      rw [abs_of_pos ap] at re_w
      have := (abs_lt.1 re_w).1
      linarith
    have small : arg w < π / 2 := by
      have := abs_arg_lt_pi_div_two_iff.2 (Or.inl wre)
      exact (abs_lt.1 this).2
    have e : exp (2 * arg w * I) = exp ((2 * arg w : ℝ) * I) := by push_cast; rfl
    rw [e, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩, sub_self, zero_div]

/-- Off the path every index is `0` or `1`. -/
theorem Ray.idx_two (h : Ray κ) {w : ℂ} (w0 : 0 < w.im) (wK : w ∉ κ '' Ico 0 1) : idx κ w = 0 ∨ idx κ w = 1 := by
  have hK : IsClosed (κ '' Ico 0 1) := h.isClosed le_rfl zero_lt_one
  have plusI : ∀ z : ℂ, 0 ≤ z.im → z + I ≠ 0 := fun z hz k => by
    have := congrArg Complex.im k
    simp at this
    linarith
  set γ : ℝ → ℂ := fun s => if s < 1 then (κ s + I)⁻¹ else 0 with hγ
  have γc : ContinuousOn γ (Icc 0 1) := by
    intro s hs
    rcases hs.2.lt_or_eq with p | p
    · have m : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, p⟩
      have c : ContinuousWithinAt (fun t => (κ t + I)⁻¹) (Ico 0 1) s :=
        ((h.cont s m).add continuousWithinAt_const).inv₀ (plusI _ (h.im_nonneg m))
      have c' : ContinuousWithinAt γ (Ico 0 1) s := c.congr (fun t ht => by simp [hγ, ht.2]) (by simp [hγ, p])
      refine c'.mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (inter_mem_nhdsWithin (Icc 0 1) (Iio_mem_nhds p)) fun t ht => ⟨ht.1.1, ht.2⟩
    · subst p
      have far : Tendsto (fun t => κ t + I) (𝓝[<] 1) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖I‖) h.far)
        have := norm_sub_norm_le (κ t) (-I)
        rwa [norm_neg, sub_neg_eq_add] at this
      have l' : Tendsto γ (𝓝[<] 1) (𝓝 0) := by
        refine (tendsto_inv₀_cobounded.comp far).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [hγ, show t < 1 from ht]
      have e1 : γ 1 = 0 := by simp [hγ]
      have key : Tendsto γ (𝓝[Iio 1 ∪ {1}] 1) (𝓝 (γ 1)) := by
        rw [nhdsWithin_union, nhdsWithin_singleton]
        exact Tendsto.sup (e1 ▸ l') (tendsto_pure_nhds _ _)
      exact key.mono_left (nhdsWithin_mono _ fun t ht => (ht.2.lt_or_eq).imp id id)
  have γne : ∀ s ∈ Ico (0 : ℝ) 1, γ s ≠ 0 := fun s hs => by
    simp only [hγ, if_pos hs.2]
    exact inv_ne_zero (plusI _ (h.im_nonneg hs))
  have γi : InjOn γ (Icc 0 1) := by
    intro s hs t ht e
    rcases hs.2.lt_or_eq with p | p <;> rcases ht.2.lt_or_eq with q | q
    · simp only [hγ, if_pos p, if_pos q, inv_inj, add_left_inj] at e
      exact h.inj ⟨hs.1, p⟩ ⟨ht.1, q⟩ e
    · exact absurd (e.trans (by simp [hγ, q])) (γne s ⟨hs.1, p⟩)
    · exact absurd (e.symm.trans (by simp [hγ, p])) (γne t ⟨ht.1, q⟩)
    · rw [p, q]
  set A := γ '' Icc 0 1 with hA
  have A0 : (0 : ℂ) ∈ A := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hγ]⟩
  have back : ∀ u : ℂ, u ≠ 0 → u ∈ A → u⁻¹ - I ∈ κ '' Ico 0 1 := by
    rintro u u0 ⟨s, hs, e⟩
    rcases hs.2.lt_or_eq with p | p
    · refine ⟨s, ⟨hs.1, p⟩, ?_⟩
      rw [← e]
      simp [hγ, p]
    · exact absurd (e.symm.trans (by simp [hγ, p])) u0
  have wI := plusI w w0.le
  have φw : (w + I)⁻¹ ∉ A := fun k => wK (by
    have := back _ (inv_ne_zero wI) k
    rwa [inv_inv, add_sub_cancel_right] at this)
  have IA : I ∉ A := fun k => by
    obtain ⟨s, hs, e⟩ := back I I_ne_zero k
    have := h.im_nonneg hs
    rw [e, inv_I] at this
    simp at this
    linarith
  have J := arc_joined γc γi φw IA
  set C := connectedComponentIn Aᶜ (w + I)⁻¹ with hC
  have Cne : ∀ u ∈ C, u ≠ 0 := fun u hu k => connectedComponentIn_subset _ _ hu (k ▸ A0)
  set T := (fun u => u⁻¹ - I) '' C with hTdef
  have Tc : IsPreconnected T := isPreconnected_connectedComponentIn.image _
    (fun u hu => ((continuousAt_inv₀ (Cne u hu)).sub continuousAt_const).continuousWithinAt)
  have wT : w ∈ T := ⟨_, mem_connectedComponentIn φw, by
    show (w + I)⁻¹⁻¹ - I = w
    rw [inv_inv, add_sub_cancel_right]⟩
  set z0 : ℂ := I⁻¹ - I with hz0
  have z0T : z0 ∈ T := ⟨I, J, rfl⟩
  have TK : ∀ z ∈ T, z ∉ κ '' Ico 0 1 := by
    rintro z ⟨u, hu, rfl⟩ ⟨s, hs, e⟩
    change κ s = u⁻¹ - I at e
    apply connectedComponentIn_subset _ _ hu
    refine ⟨s, ⟨hs.1, hs.2.le⟩, ?_⟩
    simp only [hγ, if_pos hs.2, e, sub_add_cancel, inv_inv]
  set O : Set ℂ := {z : ℂ | 0 < z.im} \ κ '' Ico 0 1 with hO
  have Oo : IsOpen O := (isOpen_lt continuous_const Complex.continuous_im).sdiff hK
  have wO : w ∈ O := ⟨w0, wK⟩
  set V := connectedComponentIn O w with hV
  have VO : V ⊆ O := connectedComponentIn_subset _ _
  have z0V : z0 ∉ V := fun k => by
    have : 0 < z0.im := (VO k).1
    rw [hz0, inv_I] at this
    simp at this
    linarith
  obtain ⟨p, pT, pV, pc⟩ : ∃ p ∈ T, p ∉ V ∧ p ∈ closure V := by
    by_contra none
    push Not at none
    have sub := Tc.subset_left_of_subset_union Oo.connectedComponentIn isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => by
        by_cases k : z ∈ V
        exacts [Or.inl k, Or.inr (none z hz k)]) ⟨w, wT, mem_connectedComponentIn wO⟩
    exact z0V (sub z0T)
  have pim : 0 ≤ p.im := by
    have : closure V ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z hz => (show 0 < z.im from (VO hz).1).le) (isClosed_le continuous_const Complex.continuous_im)
    exact this pc
  have pK := TK p pT
  have p0 : p.im = 0 := by
    rcases pim.lt_or_eq with q | q
    swap
    · exact q.symm
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Oo p ⟨q, pK⟩
    obtain ⟨v, vb, vV⟩ := mem_closure_iff_nhds.1 pc _ (ball_mem_nhds p r0)
    have : ball p r ⊆ V := by
      have sub := (convex_ball p r).isPreconnected.subset_connectedComponentIn vb hr
      rwa [← connectedComponentIn_eq vV] at sub
    exact absurd (this (mem_ball_self r0)) pV
  have pe : p = (p.re : ℂ) := Complex.ext rfl (by simp [p0])
  have pn : p.re ≠ 0 := fun k => pK ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [h.zero, pe, k, ofReal_zero]⟩
  have ev := h.idx_real pn
  rw [← pe] at ev
  obtain ⟨U, Uo, pU, hU⟩ := mem_nhdsWithin.1 ev
  obtain ⟨v, vU, vV⟩ := mem_closure_iff_nhds.1 pc U (Uo.mem_nhds pU)
  have hv := (hU ⟨vU, (VO vV).1⟩).2
  have e : idx κ w = idx κ v :=
    h.idx_const isPreconnected_connectedComponentIn (fun z hz => ⟨(VO hz).1, (VO hz).2⟩) (mem_connectedComponentIn wO) vV
  rw [e, hv]
  split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

/-- The quotient of the ratios at two points which run to one point off `κ s` goes to `1`. -/
theorem Ray.quot_tendsto (h : Ray κ) {ι : Type*} {l : Filter ι} {u v : ι → ℂ} {w : ℂ} (w0 : 0 < w.im)
    (hu : Tendsto u l (𝓝 w)) (hv : Tendsto v l (𝓝 w)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hne : κ s ≠ w) :
    Tendsto (fun i => ratio κ (u i) s / ratio κ (v i) s) l (𝓝 1) := by
  have key : ∀ f : ι → ℂ, Tendsto f l (𝓝 w) → Tendsto (fun i => ratio κ (f i) s) l (𝓝 (ratio κ w s)) := by
    intro f hf
    simp only [ratio, if_pos hs.2]
    exact (tendsto_const_nhds.sub hf).div
      (tendsto_const_nhds.sub ((Complex.continuous_conj.tendsto w).comp hf)) (h.below w0 hs)
  have n0 : ratio κ w s ≠ 0 := by
    rw [ratio, if_pos hs.2]
    exact div_ne_zero (sub_ne_zero.2 hne) (h.below w0 hs)
  have := (key u hu).div (key v hv) n0
  rwa [div_self n0] at this

/-- A conformal map of the half plane into itself puts the launch of the image of a vertical ray after every point whose
image is joined to the negative ray off the image of the half plane. -/
theorem launch_after {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) (hi : InjOn g {z : ℂ | 0 < z.im})
    (hm : MapsTo g {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im}) {x1 x2 : ℝ}
    (h2 : Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (x2 : ℂ)) (𝓝 0))
    (hinf : Tendsto (fun t : ℝ => ‖g (x2 + t * I)‖) atTop atTop) {w1 : ℂ}
    (h1 : Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (x1 : ℂ)) (𝓝 w1)) {S : Set ℂ} (hS : IsPreconnected S)
    (hSH : S ⊆ {z : ℂ | 0 < z.im}) (hSd : Disjoint S (g '' {z : ℂ | 0 < z.im})) (hw : w1 ∈ S) {a : ℝ} (ha : a < 0)
    (haS : (a : ℂ) ∈ closure S) : x1 ≤ x2 := by
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  have Uo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have gc : ∀ z ∈ U, ContinuousAt g z := fun z hz => (hg.differentiableAt (Uo.mem_nhds hz)).continuousAt
  have vert : ∀ t : ℝ, 0 < t → (x2 : ℂ) + t * I ∈ U := fun t ht => by
    show 0 < ((x2 : ℂ) + t * I).im
    simpa using ht
  set κ : ℝ → ℂ := fun s => if s ≤ 0 then 0 else g (x2 + (s / (1 - s) : ℝ) * I) with hκ
  have κpos : ∀ s : ℝ, 0 < s → κ s = g (x2 + (s / (1 - s) : ℝ) * I) := fun s hs => if_neg (not_le.2 hs)
  have tpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < s / (1 - s) := fun s hs => div_pos hs.1 (sub_pos.2 hs.2)
  have κ0 : κ 0 = 0 := if_pos le_rfl
  have ray : Ray κ := by
    refine ⟨fun s hs => ?_, κ0, fun s hs => ?_, fun s hs t ht e => ?_, ?_⟩
    · rcases hs.1.lt_or_eq with p | p
      · have c1 : ContinuousAt (fun r : ℝ => (x2 : ℂ) + (r / (1 - r) : ℝ) * I) s :=
          continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 hs.2).ne')).mul continuousAt_const)
        have c2 : ContinuousAt (fun r : ℝ => g (x2 + (r / (1 - r) : ℝ) * I)) s :=
          (gc _ (vert _ (tpos s ⟨p, hs.2⟩))).tendsto.comp c1.tendsto
        exact (c2.congr ((eventually_gt_nhds p).mono fun r hr => (κpos r hr).symm)).continuousWithinAt
      · subst p
        have c1 : Tendsto (fun r : ℝ => (x2 : ℂ) + (r / (1 - r) : ℝ) * I) (𝓝[Ioo 0 1] 0) (𝓝[U] (x2 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have c : ContinuousAt (fun r : ℝ => (x2 : ℂ) + (r / (1 - r) : ℝ) * I) 0 :=
              continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
                (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num))).mul continuousAt_const)
            have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
            simpa using this
          · exact eventually_nhdsWithin_of_forall fun r hr => vert _ (tpos r hr)
        have c2 : Tendsto κ (𝓝[Ioo 0 1] 0) (𝓝 0) :=
          (h2.comp c1).congr' (eventually_nhdsWithin_of_forall fun r hr => (κpos r hr.1).symm)
        have key : Tendsto κ (𝓝[{0} ∪ Ioo 0 1] 0) (𝓝 (κ 0)) := by
          rw [nhdsWithin_union, nhdsWithin_singleton]
          exact Tendsto.sup (tendsto_pure_nhds _ _) (κ0 ▸ c2)
        exact key.mono_left (nhdsWithin_mono _ fun t ht => (ht.1.lt_or_eq).elim (fun q => Or.inr ⟨q, ht.2⟩)
          fun q => Or.inl q.symm)
    · rw [κpos s hs.1]
      exact hm (vert _ (tpos s hs))
    · have up : ∀ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → κ r ≠ 0 := fun r hr k => by
        have : 0 < (κ r).im := by rw [κpos r hr.1]; exact hm (vert _ (tpos r hr))
        rw [k] at this
        simp at this
      rcases hs.1.lt_or_eq with p | p <;> rcases ht.1.lt_or_eq with q | q
      · rw [κpos s p, κpos t q] at e
        have := hi (vert _ (tpos s ⟨p, hs.2⟩)) (vert _ (tpos t ⟨q, ht.2⟩)) e
        have := congrArg Complex.im this
        simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at this
        have this : s / (1 - s) = t / (1 - t) := by linarith
        rw [div_eq_div_iff (sub_pos.2 hs.2).ne' (sub_pos.2 ht.2).ne'] at this
        linarith
      · rw [← q, κ0] at e
        exact absurd e (up s ⟨p, hs.2⟩)
      · rw [← p, κ0] at e
        exact absurd e.symm (up t ⟨q, ht.2⟩)
      · rw [← p, ← q]
    · have l1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => sub_pos.2 (show s < 1 from hs)⟩
        have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have l2 : Tendsto (fun s : ℝ => s / (1 - s)) (𝓝[<] 1) atTop := by
        refine (tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp l1)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : (1 : ℝ) - s ≠ 0 := (sub_pos.2 (show s < 1 from hs)).ne'
        show (1 - s)⁻¹ + -1 = s / (1 - s)
        field_simp
        ring
      refine (hinf.comp l2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      show ‖g (x2 + (s / (1 - s) : ℝ) * I)‖ = ‖κ s‖
      rw [κpos s hs.1]
  have onK : ∀ z ∈ U, g z ∈ κ '' Ico 0 1 → z.re = x2 := by
    rintro z hz ⟨s, hs, e⟩
    rcases hs.1.lt_or_eq with p | p
    · rw [κpos s p] at e
      rw [← hi (vert _ (tpos s ⟨p, hs.2⟩)) hz e]
      have key : ∀ r : ℝ, ((x2 : ℂ) + (r : ℂ) * I).re = x2 := fun r => by simp
      exact key _
    · rw [← p, κ0] at e
      have : 0 < (g z).im := hm hz
      rw [← e] at this
      simp at this
  have hK : IsClosed (κ '' Ico 0 1) := ray.isClosed le_rfl zero_lt_one
  have SK : ∀ z ∈ S, 0 < z.im ∧ z ∉ κ '' Ico 0 1 := by
    refine fun z hz => ⟨hSH hz, ?_⟩
    rintro ⟨s, hs, e⟩
    rcases hs.1.lt_or_eq with p | p
    · exact disjoint_left.1 hSd hz (e ▸ κpos s p ▸ mem_image_of_mem g (vert _ (tpos s ⟨p, hs.2⟩)))
    · rw [← p, κ0] at e
      have : 0 < z.im := hSH hz
      rw [← e] at this
      simp at this
  have idx1 : idx κ w1 = 1 := by
    have ev := ray.idx_real ha.ne
    rw [← hU] at ev
    obtain ⟨O, Oo, aO, hO⟩ := mem_nhdsWithin.1 ev
    obtain ⟨v, vO, vS⟩ := mem_closure_iff_nhds.1 haS O (Oo.mem_nhds aO)
    rw [ray.idx_const hS SK hw vS, (hO ⟨vO, hSH vS⟩).2, if_pos ha]
  by_contra hcon
  have lt : x2 < x1 := not_le.1 hcon
  -- every point to the right of the ray has index `1`
  set Q : Set ℂ := U ∩ {z : ℂ | x2 < z.re} with hQ
  have Qc : IsPreconnected (g '' Q) := by
    have cv : Convex ℝ Q := (convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_gt x2)
    exact cv.isPreconnected.image g fun z hz => (gc z hz.1).continuousWithinAt
  have QK : ∀ w ∈ g '' Q, 0 < w.im ∧ w ∉ κ '' Ico 0 1 := by
    rintro w ⟨z, hz, rfl⟩
    exact ⟨hm hz.1, fun k => (ne_of_gt hz.2) (onK z hz.1 k)⟩
  have idxQ : ∀ z ∈ Q, idx κ (g z) = 1 := by
    have w1K := SK w1 hw
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (Uo.sdiff hK) w1 ⟨w1K.1, w1K.2⟩
    have e1 : ∀ᶠ z in 𝓝[U] (x1 : ℂ), g z ∈ ball w1 r ∧ z ∈ Q :=
      (h1.eventually (ball_mem_nhds w1 r0)).and ((eventually_mem_nhdsWithin).and
        (nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show x2 < (x1 : ℂ).re by simpa))))
    have : (𝓝[U] (x1 : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [hU, Complex.closure_setOf_lt_im]
      simp
    obtain ⟨z, zb, zQ⟩ := e1.exists
    intro z' hz'
    have c1 : idx κ w1 = idx κ (g z) := ray.idx_const (convex_ball w1 r).isPreconnected
      (fun y hy => ⟨(hr hy).1, (hr hy).2⟩) (mem_ball_self r0) zb
    rw [ray.idx_const Qc QK (mem_image_of_mem g hz') (mem_image_of_mem g zQ), ← c1, idx1]
  -- the jump across the ray
  obtain ⟨T, T1, cne⟩ : ∃ T ∈ Ioo (1 : ℝ) 2, deriv g (x2 + T * I) ≠ 0 := by
    by_contra none
    push Not at none
    have dv : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => g (x2 + t * I)) (deriv g (x2 + t * I) * I) t := fun t ht => by
      have d1 : HasDerivAt g (deriv g (x2 + t * I)) (x2 + (t : ℂ) * I) :=
        (hg.differentiableAt (Uo.mem_nhds (vert t ht))).hasDerivAt
      have d2 : HasDerivAt (fun z : ℂ => (x2 : ℂ) + z * I) I (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x2 : ℂ)
      exact (d1.comp (t : ℂ) d2).comp_ofReal
    have := constant_of_has_deriv_right_zero (a := (5 / 4 : ℝ)) (b := 7 / 4)
      (f := fun t : ℝ => g (x2 + t * I))
      (fun t ht => (dv t (lt_of_lt_of_le (by norm_num) ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => by
        have t0 : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1
        have := (dv t t0).hasDerivWithinAt (s := Ici t)
        rwa [none t ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_trans ht.2 (by norm_num)⟩, zero_mul] at this)
      (7 / 4) ⟨by norm_num, le_rfl⟩
    have := congrArg Complex.im (hi (vert (7 / 4) (by norm_num)) (vert (5 / 4) (by norm_num)) this)
    norm_num at this
  have T0 : 0 < T := zero_lt_one.trans T1.1
  set q : ℂ := x2 + T * I with hq
  set c : ℂ := deriv g q with hc
  have qU : q ∈ U := vert T T0
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ z ∈ ball q r, ∀ z' ∈ ball q r, ‖g z - g z' - (z - z') * c‖ ≤ ‖c‖ / 2 * ‖z - z'‖ := by
    have st : HasStrictDerivAt g c q := (hg.analyticAt (Uo.mem_nhds qU)).hasStrictDerivAt
    have := st.hasStrictFDerivAt.isLittleO.def (half_pos (norm_pos_iff.2 cne))
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 this
    refine ⟨r, r0, fun z hz z' hz' => ?_⟩
    have := hr (z, z') (by rw [← ball_prod_same]; exact ⟨hz, hz'⟩)
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using this
  set d : ℝ := min (r / 4) (min (1 / 2) (T / 2)) with hd
  have d0 : 0 < d := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have dr : d ≤ r / 4 := min_le_left _ _
  have dT : d < T := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  set t : ℝ → ℝ := fun s => s / (1 - s) with ht
  set s0 : ℝ := (T - d) / (1 + (T - d)) with hs0
  set s1 : ℝ := (T + d) / (1 + (T + d)) with hs1
  have n0 : 0 < 1 + (T - d) := by linarith
  have n1 : 0 < 1 + (T + d) := by linarith
  have s00 : 0 < s0 := div_pos (by linarith) n0
  have s01 : s0 < s1 := by
    rw [hs0, hs1, div_lt_div_iff₀ n0 n1]; nlinarith
  have s11 : s1 < 1 := by rw [hs1, div_lt_one n1]; linarith
  have ts0 : t s0 = T - d := by
    have : (1 : ℝ) - s0 = 1 / (1 + (T - d)) := by rw [hs0]; field_simp; ring
    simp only [ht, this]; rw [hs0]; field_simp
  have ts1 : t s1 = T + d := by
    have : (1 : ℝ) - s1 = 1 / (1 + (T + d)) := by rw [hs1]; field_simp; ring
    simp only [ht, this]; rw [hs1]; field_simp
  have tmono : ∀ a b : ℝ, a ≤ b → b < 1 → t a ≤ t b := fun a b ab b1 => by
    simp only [ht]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  set gq : ℂ := g q with hgq
  have gq0 : 0 < gq.im := hm qU
  have onq : ∀ s ∈ Ico (0 : ℝ) 1, κ s = gq → t s = T := fun s hs e => by
    rcases hs.1.lt_or_eq with p | p
    · rw [κpos s p] at e
      have := congrArg Complex.im (hi (vert _ (tpos s ⟨p, hs.2⟩)) qU e)
      have key : ∀ r : ℝ, ((x2 : ℂ) + (r : ℂ) * I).im = r := fun r => by simp
      rw [key, hq, key] at this
      exact this
    · rw [← p, κ0] at e
      rw [← e] at gq0
      simp at gq0
  -- the path away from the point of the jump
  obtain ⟨d', d'0, hd'⟩ : ∃ d' > 0, ∀ z ∈ κ '' Icc 0 s0 ∪ κ '' Ico s1 1, d' ≤ ‖z - gq‖ := by
    refine away (IsClosed.union ?_ (ray.isClosed (s00.trans s01).le s11)) ?_
    · exact (isCompact_Icc.image_of_continuousOn (ray.cont.mono fun s hs =>
        ⟨hs.1, hs.2.trans_lt (s01.trans s11)⟩)).isClosed
    · rintro (⟨s, hs, e⟩ | ⟨s, hs, e⟩)
      · have := onq s ⟨hs.1, hs.2.trans_lt (s01.trans s11)⟩ e
        have := tmono s s0 hs.2 (s01.trans s11)
        linarith
      · have := onq s ⟨(s00.trans s01).le.trans hs.1, hs.2⟩ e
        have := tmono s1 s hs.1 hs.2
        linarith
  set δ : ℝ := min (d' / 2) (gq.im / 2) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by linarith)
  set zR : ℝ → ℂ := fun η => q + η with hzR
  set zL : ℝ → ℂ := fun η => q - η with hzL
  set wR : ℝ → ℂ := fun η => g (zR η) with hwR
  set wL : ℝ → ℂ := fun η => g (zL η) with hwL
  set l : Filter ℝ := 𝓝[>] 0 with hl
  have l0 : Tendsto (fun η : ℝ => (η : ℂ)) l (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have zRt : Tendsto zR l (𝓝 q) := by simpa using tendsto_const_nhds.add l0
  have zLt : Tendsto zL l (𝓝 q) := by simpa using tendsto_const_nhds.sub l0
  have wRt : Tendsto wR l (𝓝 gq) := (gc q qU).tendsto.comp zRt
  have wLt : Tendsto wL l (𝓝 gq) := (gc q qU).tendsto.comp zLt
  have dif : Tendsto (fun η => ‖wR η - wL η‖) l (𝓝 0) := by
    have := (wRt.sub wLt).norm
    rwa [sub_self, norm_zero] at this
  have small : ∀ᶠ η in l, 0 < η ∧ η < d ∧ ‖wL η - gq‖ < d' / 2 ∧ δ ≤ (wR η).im ∧ ‖wR η - wL η‖ ≤ δ / 8 := by
    have e1 : ∀ᶠ η in l, ‖wL η - gq‖ < d' / 2 := by
      have := (wLt.sub_const gq).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually_lt_const (by linarith)
    have e2 : ∀ᶠ η in l, gq.im / 2 < (wR η).im :=
      ((Complex.continuous_im.tendsto gq).comp wRt).eventually_const_lt (by linarith)
    have e3 : ∀ᶠ η in l, η < d := nhdsWithin_le_nhds (eventually_lt_nhds d0)
    filter_upwards [self_mem_nhdsWithin, e3, e1, e2, dif.eventually_le_const (show (0 : ℝ) < δ / 8 by linarith)]
      with η a b c e f
    exact ⟨a, b, c, (min_le_right _ _).trans e.le, f⟩
  set Qf : ℝ → ℝ → ℂ := fun η s => ratio κ (wR η) s / ratio κ (wL η) s with hQf
  set z0 : ℂ := q - d * I with hz0
  set z1 : ℂ := q + d * I with hz1
  set hh : ℂ → ℂ → ℂ := fun z z' => (g z - g z') / ((z - z') * c) with hhh
  set C : ℝ → ℂ → ℂ := fun η y => (y - conj (wL η)) / (y - conj (wR η)) with hC
  set N1 : ℝ → ℂ := fun η => log (η - d * I) + π * I - log (η + d * I) + log (hh z1 (zR η)) - log (hh z1 (zL η)) +
    log (C η (g z1)) with hN1
  set N0 : ℝ → ℂ := fun η => log (η + d * I) + π * I - log (η - d * I) + log (hh z0 (zR η)) - log (hh z0 (zL η)) +
    log (C η (g z0)) with hN0
  set E : ℝ → ℂ := fun η => log (Qf η s1) - (N1 η - N0 η) - log (Qf η s0) + log (Qf η 0) with hE
  -- the difference of the logarithms
  have main : ∀ᶠ η in l, phi κ (wR η) - phi κ (wL η) = E η ∧ idx κ (wL η) ∈ ({0, 1} : Set ℝ) ∧ idx κ (wR η) = 1 := by
    filter_upwards [small] with η ⟨η0, ηd, eL, eR, edif⟩
    have zRU : zR η ∈ U := by
      show 0 < (q + (η : ℂ)).im
      rw [add_im, ofReal_im, add_zero]; exact qU
    have zLU : zL η ∈ U := by
      show 0 < (q - (η : ℂ)).im
      rw [sub_im, ofReal_im, sub_zero]; exact qU
    have zRre : (zR η).re = x2 + η := by simp [hzR, hq]
    have zLre : (zL η).re = x2 - η := by simp [hzL, hq]
    have wR0 : 0 < (wR η).im := hm zRU
    have wL0 : 0 < (wL η).im := hm zLU
    have wRK : wR η ∉ κ '' Ico 0 1 := fun k => by
      have := onK _ zRU k
      linarith
    have wLK : wL η ∉ κ '' Ico 0 1 := fun k => by
      have := onK _ zLU k
      linarith
    refine ⟨?_, ray.idx_two wL0 wLK, idxQ _ ⟨zRU, show x2 < (zR η).re by linarith⟩⟩
    obtain ⟨LR, hLR⟩ := ray.exists_lift wR0 wRK
    obtain ⟨LL, hLL⟩ := ray.exists_lift wL0 wLK
    set M : ℝ → ℂ := fun s => LR s - LL s with hM
    have Mc : ContinuousOn M (Icc 0 1) := hLR.1.sub hLL.1
    have Me : ∀ s ∈ Icc (0 : ℝ) 1, exp (M s) = Qf η s := fun s hs => by
      simp only [hM, hQf]
      rw [Complex.exp_sub, hLR.2.1 s hs, hLL.2.1 s hs]
    have Qc : ContinuousOn (Qf η) (Icc 0 1) :=
      (ray.ratio_cont wR0).div (ray.ratio_cont wL0) fun s hs => ray.ratio_ne wL0 wLK hs
    have Qs : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ s0 ∨ s1 ≤ s → Qf η s ∈ slitPlane := fun s hs far => by
      rcases hs.2.lt_or_eq with p | p
      · have m : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, p⟩
        have mem : κ s ∈ κ '' Icc 0 s0 ∪ κ '' Ico s1 1 :=
          far.imp (fun k => mem_image_of_mem κ ⟨hs.1, k⟩) fun k => mem_image_of_mem κ ⟨k, p⟩
        have far' : δ ≤ ‖κ s - wL η‖ := by
          have a := hd' _ mem
          have b := norm_sub_le_norm_sub_add_norm_sub (κ s) (wL η) gq
          have := min_le_left (d' / 2) (gq.im / 2)
          linarith
        have e : Qf η s = (κ s - wR η) / (κ s - wL η) * ((κ s - conj (wL η)) / (κ s - conj (wR η))) := by
          simp only [hQf, ratio, if_pos p, div_eq_mul_inv, mul_inv, inv_inv]
          ring
        rw [e]
        exact quot_slit δ0 far' (ray.im_nonneg m) eR edif
      · simp only [hQf, ratio, p, lt_irrefl, if_false, div_one]
        exact one_mem_slitPlane
    have o0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have os0 : s0 ∈ Icc (0 : ℝ) 1 := ⟨s00.le, (s01.trans s11).le⟩
    have os1 : s1 ∈ Icc (0 : ℝ) 1 := ⟨(s00.trans s01).le, s11.le⟩
    have end1 : M s1 = log (Qf η s1) := by
      have sub : Icc s1 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left os1.1
      have := lift_const isPreconnected_Icc (Mc.mono sub) ((Qc.mono sub).clog fun s hs => Qs s (sub hs) (Or.inr hs.1))
        (fun s hs => by rw [Me s (sub hs), exp_log (slitPlane_ne_zero (Qs s (sub hs) (Or.inr hs.1)))])
        (left_mem_Icc.2 s11.le) (right_mem_Icc.2 s11.le)
      have M1 : M 1 = 0 := by simp only [hM, hLR.2.2, hLL.2.2, sub_self]
      have Q1 : Qf η 1 = 1 := by simp [hQf, ratio]
      rw [M1, Q1, log_one, sub_self] at this
      exact sub_eq_zero.1 this
    have end0 : M 0 - log (Qf η 0) = M s0 - log (Qf η s0) := by
      have sub : Icc 0 s0 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right os0.2
      exact lift_const isPreconnected_Icc (Mc.mono sub) ((Qc.mono sub).clog fun s hs => Qs s (sub hs) (Or.inl hs.2))
        (fun s hs => by rw [Me s (sub hs), exp_log (slitPlane_ne_zero (Qs s (sub hs) (Or.inl hs.2)))])
        (left_mem_Icc.2 s00.le) (right_mem_Icc.2 s00.le)
    have mid : M s1 - M s0 = N1 η - N0 η := by
      have sub : Icc s0 s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc os0.1 os1.2
      set u : ℝ → ℝ := fun s => t s - T with hu
      set z : ℝ → ℂ := fun s => q + (u s : ℝ) * I with hz
      set N : ℝ → ℂ := fun s => log (η - (u s : ℝ) * I) + π * I - log (η + (u s : ℝ) * I) + log (hh (z s) (zR η)) -
        log (hh (z s) (zL η)) + log (C η (g (z s))) with hN
      have ub : ∀ s ∈ Icc s0 s1, |u s| ≤ d := fun s hs => by
        have a := tmono s0 s hs.1 (hs.2.trans_lt s11)
        have b := tmono s s1 hs.2 s11
        rw [ts0] at a; rw [ts1] at b
        rw [abs_le]; simp only [hu]; constructor <;> linarith
      have zq : ∀ s ∈ Icc s0 s1, z s ∈ ball q r := fun s hs => by
        rw [mem_ball, dist_eq_norm]
        simp only [hz, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        linarith [ub s hs]
      have zRq : zR η ∈ ball q r := by
        rw [mem_ball, dist_eq_norm]
        simp only [hzR, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg η0.le]
        linarith
      have zLq : zL η ∈ ball q r := by
        rw [mem_ball, dist_eq_norm]
        simp only [hzL, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg η0.le]
        linarith
      have κz : ∀ s ∈ Icc s0 s1, κ s = g (z s) ∧ z s ∈ U := fun s hs => by
        have p : 0 < s := s00.trans_le hs.1
        have e : z s = x2 + (s / (1 - s) : ℝ) * I := by
          simp only [hz, hu, ht, hq]; push_cast; ring
        rw [κpos s p, e]
        exact ⟨rfl, vert _ (tpos s ⟨p, hs.2.trans_lt s11⟩)⟩
      have zne : ∀ s, z s - zR η ≠ 0 ∧ z s - zL η ≠ 0 := fun s => by
        have a : (z s - zR η).re = -η := by simp [hz, hzR]
        have b : (z s - zL η).re = η := by simp [hz, hzL]
        constructor <;> intro k
        · rw [k] at a; simp at a; linarith
        · rw [k] at b; simp at b; linarith
      have hs' : ∀ s ∈ Icc s0 s1, ∀ z' ∈ ball q r, z s - z' ≠ 0 → hh (z s) z' ∈ slitPlane := fun s hs z' hz' ne => by
        have b := hr _ (zq s hs) z' hz'
        have den : (z s - z') * c ≠ 0 := mul_ne_zero ne cne
        have e : hh (z s) z' - 1 = (g (z s) - g z' - (z s - z') * c) / ((z s - z') * c) := by
          simp only [hhh]; rw [div_sub_one den]
        have : ‖hh (z s) z' - 1‖ ≤ 1 / 2 := by
          rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 den), norm_mul]
          linarith
        have := (abs_le.1 ((Complex.abs_re_le_norm _).trans this)).1
        rw [sub_re, one_re] at this
        exact Or.inl (by linarith)
      have below : ∀ s ∈ Icc s0 s1, g (z s) - conj (wR η) ≠ 0 ∧ g (z s) - conj (wL η) ≠ 0 := fun s hs => by
        have m : s ∈ Ico (0 : ℝ) 1 := ⟨s00.le.trans hs.1, hs.2.trans_lt s11⟩
        rw [← (κz s hs).1]
        exact ⟨ray.below wR0 m, ray.below wL0 m⟩
      have Cs : ∀ s ∈ Icc s0 s1, C η (g (z s)) ∈ slitPlane := fun s hs => by
        have n := (below s hs).1
        have gz : 0 < (g (z s)).im := hm (κz s hs).2
        have big : (wR η).im < ‖g (z s) - conj (wR η)‖ := by
          have : (g (z s) - conj (wR η)).im = (g (z s)).im + (wR η).im := by simp
          exact lt_of_lt_of_le (by rw [this]; linarith) (Complex.im_le_norm _)
        have e : C η (g (z s)) = 1 + (conj (wR η) - conj (wL η)) / (g (z s) - conj (wR η)) := by
          simp only [hC]; field_simp; ring
        have : ‖(conj (wR η) - conj (wL η)) / (g (z s) - conj (wR η))‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.2 n), ← map_sub, RCLike.norm_conj]
          linarith
        rw [e]
        have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt this)).1
        exact Or.inl (by rw [add_re, one_re]; linarith)
      have slitm : ∀ v : ℝ, (η : ℂ) - v * I ∈ slitPlane ∧ (η : ℂ) + v * I ∈ slitPlane := fun v =>
        ⟨Or.inl (by simpa using η0), Or.inl (by simpa using η0)⟩
      have uc : ContinuousOn (fun s => (u s : ℂ)) (Icc s0 s1) := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ContinuousOn.sub (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun s hs => ?_)
          continuousOn_const
        exact (sub_pos.2 (hs.2.trans_lt s11)).ne'
      have zc : ContinuousOn z (Icc s0 s1) := continuousOn_const.add (uc.mul continuousOn_const)
      have gzc : ContinuousOn (fun s => g (z s)) (Icc s0 s1) := fun s hs =>
        (gc _ (κz s hs).2).comp_continuousWithinAt (zc s hs)
      have hhc : ∀ z' ∈ ball q r, (∀ s, z s - z' ≠ 0) → ContinuousOn (fun s => log (hh (z s) z')) (Icc s0 s1) :=
        fun z' hz' ne => ((gzc.sub continuousOn_const).div ((zc.sub continuousOn_const).mul continuousOn_const)
          fun s _ => mul_ne_zero (ne s) cne).clog fun s hs => hs' s hs z' hz' (ne s)
      have Nc : ContinuousOn N (Icc s0 s1) := by
        refine ((((((continuousOn_const.sub (uc.mul continuousOn_const)).clog fun s _ => (slitm _).1).add
          continuousOn_const).sub ((continuousOn_const.add (uc.mul continuousOn_const)).clog
          fun s _ => (slitm _).2)).add (hhc _ zRq fun s => (zne s).1)).sub (hhc _ zLq fun s => (zne s).2)).add ?_
        exact ((gzc.sub continuousOn_const).div (gzc.sub continuousOn_const) fun s hs => (below s hs).1).clog Cs
      have Ne : ∀ s ∈ Icc s0 s1, exp (M s) = exp (N s) := fun s hs => by
        have m : s ∈ Ico (0 : ℝ) 1 := ⟨s00.le.trans hs.1, hs.2.trans_lt s11⟩
        have hR := slitPlane_ne_zero (hs' s hs _ zRq (zne s).1)
        have hL := slitPlane_ne_zero (hs' s hs _ zLq (zne s).2)
        have Cn := slitPlane_ne_zero (Cs s hs)
        have p1 := slitPlane_ne_zero (slitm (u s)).1
        have p2 := slitPlane_ne_zero (slitm (u s)).2
        have eR' : g (z s) - wR η = -(η - (u s : ℝ) * I) * c * hh (z s) (zR η) := by
          have : z s - zR η = -(η - (u s : ℝ) * I) := by simp only [hz, hzR]; ring
          simp only [hhh, hwR]; rw [this]; field_simp
        have eL' : g (z s) - wL η = (η + (u s : ℝ) * I) * c * hh (z s) (zL η) := by
          have : z s - zL η = η + (u s : ℝ) * I := by simp only [hz, hzL]; ring
          simp only [hhh, hwL]; rw [this]; field_simp
        rw [Me s (sub hs)]
        simp only [hN, Complex.exp_add, Complex.exp_sub, exp_log p1, exp_log p2, exp_log hR, exp_log hL, exp_log Cn,
          Complex.exp_pi_mul_I]
        simp only [hQf, ratio, if_pos m.2, (κz s hs).1, eR', eL', hC]
        have b1 := (below s hs).1
        have b2 := (below s hs).2
        field_simp
      have := lift_const isPreconnected_Icc (Mc.mono sub) Nc Ne (right_mem_Icc.2 s01.le) (left_mem_Icc.2 s01.le)
      have u1 : u s1 = d := by simp only [hu, ts1]; ring
      have u0 : u s0 = -d := by simp only [hu, ts0]; ring
      have z1e : z s1 = z1 := by simp only [hz, u1, hz1]
      have z0e : z s0 = z0 := by simp only [hz, u0, hz0]; push_cast; ring
      have e1 : N s1 = N1 η := by simp only [hN, hN1, u1, z1e]
      have e0 : N s0 = N0 η := by
        simp only [hN, hN0, u0, z0e, ofReal_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [← e1, ← e0]
      linear_combination this
    have : phi κ (wR η) - phi κ (wL η) = M 0 := by rw [phi_eq hLR, phi_eq hLL]
    rw [this]
    simp only [hE]
    linear_combination end0 + end1 - mid
  -- the limit
  have Qlim : ∀ s ∈ Ico (0 : ℝ) 1, κ s ≠ gq → Tendsto (fun η => log (Qf η s)) l (𝓝 0) := fun s hs ne => by
    have := (ray.quot_tendsto gq0 wRt wLt hs ne).clog one_mem_slitPlane
    rwa [log_one] at this
  have far : ∀ v : ℂ, v = z0 ∨ v = z1 → v ∈ ball q r ∧ v ∈ U ∧ v - q ≠ 0 := by
    have dn : ‖(d : ℂ) * I‖ = d := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg d0.le]
    have dI : (d : ℂ) * I ≠ 0 := by rw [← norm_pos_iff, dn]; exact d0
    rintro v (rfl | rfl)
    · refine ⟨?_, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, hz0, sub_sub_cancel_left, norm_neg, dn]; linarith
      · have e : z0 = x2 + ((T - d : ℝ) : ℂ) * I := by simp only [hz0, hq]; push_cast; ring
        rw [e]; exact vert _ (by linarith)
      · rw [hz0, sub_sub_cancel_left]; exact neg_ne_zero.2 dI
    · refine ⟨?_, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, hz1, add_sub_cancel_left, dn]; linarith
      · have e : z1 = x2 + ((T + d : ℝ) : ℂ) * I := by simp only [hz1, hq]; push_cast; ring
        rw [e]; exact vert _ (by linarith)
      · rw [hz1, add_sub_cancel_left]; exact dI
  have part : ∀ v : ℂ, v = z0 ∨ v = z1 →
      Tendsto (fun η => log (hh v (zR η)) - log (hh v (zL η)) + log (C η (g v))) l (𝓝 0) := by
    intro v hv
    obtain ⟨vb, vU, vq⟩ := far v hv
    have den : (v - q) * c ≠ 0 := mul_ne_zero vq cne
    have hlim : ∀ f : ℝ → ℂ, Tendsto f l (𝓝 q) → Tendsto (fun η => hh v (f η)) l (𝓝 (hh v q)) := fun f hf =>
      (tendsto_const_nhds.sub ((gc q qU).tendsto.comp hf)).div ((tendsto_const_nhds.sub hf).mul tendsto_const_nhds) den
    have slit : hh v q ∈ slitPlane := by
      have b := hr _ vb q (mem_ball_self r0)
      have e : hh v q - 1 = (g v - g q - (v - q) * c) / ((v - q) * c) := by
        simp only [hhh]; rw [div_sub_one den]
      have : ‖hh v q - 1‖ ≤ 1 / 2 := by
        rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 den), norm_mul]
        linarith
      have := (abs_le.1 ((Complex.abs_re_le_norm _).trans this)).1
      rw [sub_re, one_re] at this
      exact Or.inl (by linarith)
    have n : g v - conj gq ≠ 0 := fun k => by
      have a : 0 < (g v).im := hm vU
      have := congrArg Complex.im k
      simp at this
      linarith
    have Clim : Tendsto (fun η => C η (g v)) l (𝓝 1) := by
      have := (tendsto_const_nhds (x := g v)).sub ((Complex.continuous_conj.tendsto gq).comp wLt) |>.div
        ((tendsto_const_nhds (x := g v)).sub ((Complex.continuous_conj.tendsto gq).comp wRt)) n
      rwa [div_self n] at this
    have := (((hlim _ zRt).clog slit).sub ((hlim _ zLt).clog slit)).add (Clim.clog one_mem_slitPlane)
    rwa [sub_self, log_one, add_zero] at this
  have dI1 : (-(d : ℂ) * I) ∈ slitPlane ∧ (d : ℂ) * I ∈ slitPlane := by
    constructor <;> refine Or.inr ?_ <;> simp [d0.ne']
  have lm : Tendsto (fun η : ℝ => log (η - d * I)) l (𝓝 (log (-(d : ℂ) * I))) := by
    refine Tendsto.clog ?_ dI1.1
    simpa using l0.sub_const ((d : ℂ) * I)
  have lp : Tendsto (fun η : ℝ => log (η + d * I)) l (𝓝 (log ((d : ℂ) * I))) := by
    refine Tendsto.clog ?_ dI1.2
    simpa using l0.add_const ((d : ℂ) * I)
  have logd : log ((d : ℂ) * I) - log (-(d : ℂ) * I) = π * I := by
    have a : log ((d : ℂ) * I) = Real.log d + π / 2 * I := by
      rw [log_ofReal_mul d0 I_ne_zero, log_I]
    have b : log (-(d : ℂ) * I) = Real.log d + -(π / 2) * I := by
      rw [neg_mul, ← mul_neg, log_ofReal_mul d0 (neg_ne_zero.2 I_ne_zero), log_neg_I]
    rw [a, b]; ring
  have Elim : Tendsto E l (𝓝 (2 * π * I)) := by
    have s0ne : κ s0 ≠ gq := fun e => by
      have := onq s0 ⟨s00.le, s01.trans s11⟩ e
      linarith
    have s1ne : κ s1 ≠ gq := fun e => by
      have := onq s1 ⟨(s00.trans s01).le, s11⟩ e
      linarith
    have zne : κ 0 ≠ gq := fun e => by
      have := onq 0 ⟨le_rfl, zero_lt_one⟩ e
      simp [ht] at this
      linarith
    have A1 := Qlim s1 ⟨(s00.trans s01).le, s11⟩ s1ne
    have A0 := Qlim s0 ⟨s00.le, s01.trans s11⟩ s0ne
    have Az := Qlim 0 ⟨le_rfl, zero_lt_one⟩ zne
    have N1t : Tendsto N1 l (𝓝 (log (-(d : ℂ) * I) + π * I - log ((d : ℂ) * I) + 0)) :=
      (((lm.add_const (π * I)).sub lp).add (part z1 (Or.inr rfl))).congr fun η => by simp only [hN1]; ring
    have N0t : Tendsto N0 l (𝓝 (log ((d : ℂ) * I) + π * I - log (-(d : ℂ) * I) + 0)) :=
      (((lp.add_const (π * I)).sub lm).add (part z0 (Or.inl rfl))).congr fun η => by simp only [hN0]; ring
    have := ((A1.sub (N1t.sub N0t)).sub A0).add Az
    refine this.trans (le_of_eq (congrArg 𝓝 ?_))
    linear_combination 2 * logd
  have ilim : Tendsto (fun η => (2 * arg (wR η) - 2 * arg (wL η) - (E η).im) / (2 * π)) l (𝓝 (-1)) := by
    have ac : ContinuousAt arg gq := continuousAt_arg (Or.inr gq0.ne')
    have a := (((ac.tendsto.comp wRt).const_mul 2).sub ((ac.tendsto.comp wLt).const_mul 2)).sub
      ((Complex.continuous_im.tendsto _).comp Elim)
    have b := a.div_const (2 * π)
    have e : (2 * arg gq - 2 * arg gq - (2 * π * I).im) / (2 * π) = -1 := by
      have : (2 * π * I).im = 2 * π := by simp
      rw [this, sub_self, zero_sub, neg_div, div_self (by positivity)]
    rwa [e] at b
  have : l.NeBot := by rw [hl]; infer_instance
  obtain ⟨η, ⟨me, mL, mR⟩, lt2⟩ := (main.and (ilim.eventually_lt_const (show (-1 : ℝ) < -1 / 2 by norm_num))).exists
  have diff : idx κ (wR η) - idx κ (wL η) = (2 * arg (wR η) - 2 * arg (wL η) - (E η).im) / (2 * π) := by
    rw [← me, sub_im, idx, idx]; ring
  rcases mL with k | k <;> rw [mR, k] at diff <;> linarith

end IGBlueprint.Lib.N11_4.Choice
