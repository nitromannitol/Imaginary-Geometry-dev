import IGBlueprint.Lib.N11_4TrimRoomFirst
import IGBlueprint.Lib.N11_4TrimOrient
import IGBlueprint.Lib.N11_4TrimEnds
import IGBlueprint.Lib.N11_4TrimCut
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N30_1Subparts

/-!
# Node 11.4: the negative ray of the first end is off the region of the base point

The closed-up flank of the side whose ray is the negative half line leaves the end point along a segment into the half plane and
reaches the boundary again elsewhere.  Index along that path (first boundary point sent to infinity): it is `1` near the negative
ray and `0` on the other side of the segment, where the region of the base point reaches the end point (`atFirst_of`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4BorelChart QuantumZipper.CA.Topo

namespace Choice

/-! ### The index along a path from `0` to infinity, not necessarily simple -/

namespace FlankNeg

/-- A path from `0` to infinity in the half plane. -/
structure Ray (κ : ℝ → ℂ) : Prop where
  cont : ContinuousOn κ (Ico 0 1)
  zero : κ 0 = 0
  up : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (κ s).im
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

/-! ### The two sides of the first segment -/

/-- The points of the polar sector between the angles `a` and `b`. -/
private def sector (δ a b : ℝ) : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * I)) '' (Ioo 0 δ ×ˢ Ioo a b)

private theorem sector_pre (δ a b : ℝ) : IsPreconnected (sector δ a b) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

private theorem sector_facts {δ a b : ℝ} (a0 : 0 ≤ a) (bπ : b ≤ π) {z : ℂ} (hz : z ∈ sector δ a b) :
    ‖z‖ < δ ∧ 0 < z.im ∧ arg z ∈ Ioo a b := by
  obtain ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩ := hz
  have φ0 : 0 < φ := a0.trans_lt hφ.1
  have φπ : φ < π := hφ.2.trans_le bπ
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ.2
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hρ.1 (Real.sin_pos_of_pos_of_lt_pi φ0 φπ)
  · have : arg ((ρ : ℂ) * Complex.exp ((φ : ℂ) * I)) = φ := by
      rw [Complex.arg_real_mul _ hρ.1, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [this]; exact hφ

private theorem mem_sector {δ a b : ℝ} {z : ℂ} (h0 : z ≠ 0) (hδ : ‖z‖ < δ) (ha : arg z ∈ Ioo a b) : z ∈ sector δ a b :=
  ⟨(‖z‖, arg z), ⟨⟨norm_pos_iff.2 h0, hδ⟩, ha⟩, Complex.norm_mul_exp_arg_mul_I z⟩

private theorem coe_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨_, hw, e⟩ => (OnePoint.coe_injective e) ▸ hw, fun h => ⟨z, h, rfl⟩⟩

private theorem half_closure {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have e : (pt ⁻¹' half : Set ℂ) = {z : ℂ | 0 < z.im} := by
    ext w
    exact coe_half
  have h1 : z ∈ (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' closure half := h
  rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage
    (OnePoint.continuous_coe (X := ℂ))] at h1
  change z ∈ closure (pt ⁻¹' half : Set ℂ) at h1
  rw [e, Complex.closure_setOf_lt_im] at h1
  exact h1

/-- **The far side of a path.**  A path starts at `0` with the segment to `v` and goes on to a point outside the half plane
without coming back to `0`.  A connected part of the half plane which misses it and reaches `0` at an angle less than `arg v`
does not come near the negative half line at `0`. -/
theorem far_side {v : ℂ} (v0 : 0 < v.im) {A : Set Sph} {p : Sph} (hp : p ∉ half) (hj : JoinedIn A (pt v) p)
    (h0 : pt 0 ∉ A) {C : Set Sph} (hC : IsPreconnected C) (Ch : C ⊆ half) (CA : Disjoint C A)
    (Cs : ∀ r ∈ Ioc (0 : ℝ) 1, pt ((r : ℂ) * v) ∉ C) {θ : ℝ} (θ0 : 0 < θ) (θv : θ < arg v) {ρ₀ : ℝ} (ρ0 : 0 < ρ₀)
    (deep : ∀ ρ ∈ Ioo (0 : ℝ) ρ₀, pt ((ρ : ℂ) * Complex.exp ((θ : ℂ) * I)) ∈ C) :
    ∀ᶠ r in 𝓝[<] (0 : ℝ), realPt r ∉ closure C := by
  set γ := hj.somePath with hγ
  have γA : ∀ t, γ t ∈ A := hj.somePath_mem
  have vne : v ≠ 0 := fun h => by rw [h] at v0; simp at v0
  have vπ : arg v < π := Complex.arg_lt_pi_iff.2 (Or.inr v0.ne')
  have v0' : 0 ≤ arg v := Complex.arg_nonneg_iff.2 v0.le
  -- the whole path, on `[0, 2]`
  set f : ℝ → Sph := fun s => if s ≤ 1 then pt ((s : ℂ) * v) else γ.extend (s - 1) with hf
  have fc : Continuous f := by
    refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
    · exact (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    · exact (γ.continuous_extend.comp (continuous_id.sub continuous_const)).continuousOn
    · intro s hs
      change s = 1 at hs
      subst hs
      show pt (((1 : ℝ) : ℂ) * v) = γ.extend (1 - 1)
      rw [sub_self, γ.extend_zero, Complex.ofReal_one, one_mul]
  have fseg : ∀ s ≤ (1 : ℝ), f s = pt ((s : ℂ) * v) := fun s hs => if_pos hs
  have fγ : ∀ s, 1 < s → f s ∈ A := fun s hs => by
    have : f s = γ.extend (s - 1) := if_neg (not_le.2 hs)
    have h2 : γ.extend (s - 1) ∈ range γ := by
      rw [← γ.extend_range]; exact mem_range_self _
    obtain ⟨t, ht⟩ := h2
    rw [this, ← ht]
    exact γA _
  have f2 : f 2 = p := by
    have : f 2 = γ.extend (2 - 1) := if_neg (by norm_num)
    rw [this, show (2 : ℝ) - 1 = 1 by norm_num, γ.extend_one]
  -- the first time outside the half plane after the segment
  have hopen : IsOpen (half : Set Sph) := N17_2Far.isOpen_half
  have hS : IsCompact (Icc (1 : ℝ) 2 ∩ f ⁻¹' halfᶜ) :=
    isCompact_Icc.inter_right (hopen.isClosed_compl.preimage fc)
  obtain ⟨τ, ⟨hτ, hτh⟩, hτm⟩ := hS.exists_isLeast ⟨2, ⟨one_le_two, le_rfl⟩, by
    show f 2 ∉ half
    rw [f2]; exact hp⟩
  have hτh : f τ ∉ half := hτh
  have τ1 : 1 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => hτh ?_
    rw [← h, fseg 1 le_rfl, Complex.ofReal_one, one_mul]
    exact coe_half.2 v0
  have before : ∀ u ∈ Ioo (0 : ℝ) τ, f u ∈ half := by
    intro u hu
    by_cases h : u ≤ 1
    · rw [fseg u h]
      refine coe_half.2 ?_
      rw [Complex.im_ofReal_mul]
      exact mul_pos hu.1 v0
    · by_contra hn
      exact absurd (hτm ⟨⟨(not_le.1 h).le, hu.2.le.trans hτ.2⟩, hn⟩) (not_le.2 hu.2)
  have τ0 : 0 < τ := one_pos.trans τ1
  have hτcl : f τ ∈ closure half := by
    have : τ ∈ closure (Ioo (0 : ℝ) τ) := by
      rw [closure_Ioo τ0.ne]
      exact ⟨τ0.le, le_rfl⟩
    exact map_mem_closure fc this before
  have hτ0 : f τ ≠ pt 0 := fun h => h0 (h ▸ fγ τ τ1)
  -- a real Möbius map which sends it to infinity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, (k = 0 ∧ f τ = pole) ∨ (k ≠ 0 ∧ f τ = pt ((k⁻¹ : ℝ) : ℂ)) := by
    induction hcc : f τ using OnePoint.rec with
    | infty => exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    | coe a =>
      have h1 : 0 ≤ a.im := by
        refine half_closure ?_
        rw [hcc] at hτcl
        exact hτcl
      have h2 : a.im ≤ 0 := by
        by_contra h
        rw [hcc] at hτh
        exact hτh (coe_half.2 (not_le.1 h))
      have ha : ((a.re : ℝ) : ℂ) = a := Complex.ext (by simp) (by simpa using le_antisymm h1 h2)
      have hre : a.re ≠ 0 := fun h => by
        rw [hcc] at hτ0
        exact hτ0 (by rw [← ha, h, Complex.ofReal_zero]; rfl)
      refine ⟨a.re⁻¹, Or.inr ⟨inv_ne_zero hre, ?_⟩⟩
      rw [inv_inv, ha]
      rfl
  set M : ℂ → ℂ := fun z => z / (1 - (k : ℂ) * z) with hM
  have den : ∀ z : ℂ, 0 < z.im ∨ z = 0 → 1 - (k : ℂ) * z ≠ 0 := by
    rintro z (hz | rfl) h
    · rcases hk with ⟨k0, -⟩ | ⟨k0, -⟩
      · rw [k0] at h; simp at h
      · have := congrArg Complex.im h
        rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.one_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
        exact (mul_ne_zero k0 hz.ne') this
    · simp at h
  have Mup : ∀ z : ℂ, 0 < z.im → 0 < (M z).im := by
    intro z hz
    have d := den z (Or.inl hz)
    have e : (M z).im = z.im / normSq (1 - (k : ℂ) * z) := by
      simp only [hM, Complex.div_im, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    rw [e]
    exact div_pos hz (normSq_pos.2 d)
  have Minj : ∀ z w : ℂ, 0 < z.im → (0 < w.im ∨ w = 0) → M w = M z → w = z := by
    intro z w hz hw h
    have d1 := den z (Or.inl hz)
    have d2 := den w hw
    simp only [hM] at h
    rw [div_eq_div_iff d2 d1] at h
    linear_combination h
  have M0 : M 0 = 0 := by simp [hM]
  -- the ray
  set η : ℝ → ℂ := fun s => value (f (s * τ)) with hη
  have fin : ∀ s ∈ Ico (0 : ℝ) 1, f (s * τ) = pt (η s) ∧ (0 < (η s).im ∨ η s = 0) ∧ (0 < s → 0 < (η s).im) := by
    intro s hs
    rcases hs.1.lt_or_eq with s0 | s0
    · have h := before (s * τ) ⟨mul_pos s0 τ0, mul_lt_of_lt_one_left τ0 hs.2⟩
      obtain ⟨w, hw, e⟩ := h
      have eη : η s = w := by
        show value (f (s * τ)) = w
        rw [← e]
        rfl
      rw [eη]
      exact ⟨e.symm, Or.inl hw, fun _ => hw⟩
    · have e : f (s * τ) = pt 0 := by
        rw [← s0, zero_mul, fseg 0 zero_le_one, Complex.ofReal_zero, zero_mul]
      have eη : η s = 0 := by
        show value (f (s * τ)) = 0
        rw [e]
        rfl
      rw [eη]
      exact ⟨e, Or.inr rfl, fun h => absurd s0 h.ne⟩
  have ηc : ContinuousOn η (Ico 0 1) := by
    refine ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuousOn_iff).2 ?_
    exact (fc.comp (continuous_id.mul continuous_const)).continuousOn.congr fun s hs => (fin s hs).1.symm
  set κ : ℝ → ℂ := fun s => M (η s) with hκ
  have hray : Ray κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ηc.div (continuousOn_const.sub (continuousOn_const.mul ηc)) fun s hs => den _ (fin s hs).2.1
    · have : η 0 = 0 := by
        show value (f (0 * τ)) = 0
        rw [zero_mul, fseg 0 zero_le_one, Complex.ofReal_zero, zero_mul]
        rfl
      show M (η 0) = 0
      rw [this, M0]
    · intro s hs
      exact Mup _ ((fin s ⟨hs.1.le, hs.2⟩).2.2 hs.1)
    · have key : Tendsto (fun s => pt (η s)) (𝓝[<] 1) (𝓝 (f τ)) := by
        have h1 : Tendsto (fun s => f (s * τ)) (𝓝[<] 1) (𝓝 (f τ)) := by
          have h2 := ((fc.comp (continuous_id.mul (continuous_const (y := τ)))).tendsto 1).mono_left
            (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
          simpa [Function.comp_def] using h2
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
        exact (fin s ⟨hs.1.le, hs.2⟩).1
      rcases hk with ⟨k0, hτp⟩ | ⟨k0, hτa⟩
      · rw [hτp] at key
        have h1 : Tendsto η (𝓝[<] 1) (coclosedCompact ℂ) := by
          rw [← OnePoint.comap_coe_nhds_infty]
          exact tendsto_comap_iff.2 key
        rw [coclosedCompact_eq_cocompact] at h1
        refine (tendsto_norm_cocompact_atTop.comp h1).congr fun s => ?_
        show ‖η s‖ = ‖M (η s)‖
        simp [hM, k0]
      · rw [hτa] at key
        have h1 : Tendsto η (𝓝[<] 1) (𝓝 ((k⁻¹ : ℝ) : ℂ)) :=
          ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff).2 key
        have kc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k0
        have hden : Tendsto (fun s => ‖1 - (k : ℂ) * η s‖) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := ((tendsto_const_nhds (x := (1 : ℂ))).sub (h1.const_mul (k : ℂ))).norm
            rw [show ‖(1 : ℂ) - (k : ℂ) * ((k⁻¹ : ℝ) : ℂ)‖ = 0 by
              rw [Complex.ofReal_inv, mul_inv_cancel₀ kc, sub_self, norm_zero]] at this
            exact this
          · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
            exact norm_pos_iff.2 (den _ (fin s ⟨hs.1.le, hs.2⟩).2.1)
        have hpos : (0 : ℝ) < ‖((k⁻¹ : ℝ) : ℂ)‖ :=
          norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (inv_ne_zero k0))
        refine (h1.norm.pos_mul_atTop hpos hden.inv_tendsto_nhdsGT_zero).congr fun s => ?_
        show ‖η s‖ * ‖1 - (k : ℂ) * η s‖⁻¹ = ‖M (η s)‖
        rw [← div_eq_mul_inv, ← norm_div]
  -- the path stays out of a small disc beyond the segment
  have hK : IsClosed (pt ⁻¹' range γ) :=
    ((isCompact_range γ.continuous).isClosed).preimage OnePoint.continuous_coe
  have h0K : (0 : ℂ) ∉ pt ⁻¹' range γ := by
    rintro ⟨t, ht⟩
    exact h0 (ht ▸ γA t)
  obtain ⟨d, d0, hd⟩ := away hK h0K
  -- a radius at which the Möbius map keeps the signs
  set δ : ℝ := min d (1 + |k|)⁻¹ with hδ
  have δ0 : 0 < δ := lt_min d0 (inv_pos.2 (by positivity))
  have off : ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → arg z ≠ arg v → ∀ s ∈ Ico (0 : ℝ) 1, η s ≠ z := by
    intro z z0 zδ za s hs e
    have h1 := (fin s hs).1
    rw [e] at h1
    have s1 : s * τ < τ := mul_lt_of_lt_one_left τ0 hs.2
    by_cases h : s * τ ≤ 1
    · rw [fseg _ h] at h1
      have h2 : ((s * τ : ℝ) : ℂ) * v = z := OnePoint.coe_injective h1
      rcases (mul_nonneg hs.1 τ0.le).lt_or_eq with p | p
      · exact za (by rw [← h2, Complex.arg_real_mul _ p])
      · exact z0 (by rw [← h2, ← p, Complex.ofReal_zero, zero_mul])
    · have h2 : f (s * τ) = γ.extend (s * τ - 1) := if_neg h
      have h3 : s * τ - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [not_le.1 h], by linarith [hτ.2]⟩
      rw [h2, Path.extend_apply γ h3] at h1
      have h4 : z ∈ pt ⁻¹' range γ := ⟨_, h1⟩
      have := hd z h4
      rw [sub_zero] at this
      exact absurd (zδ.trans_le (min_le_left _ _)) (not_lt.2 this)
  have inS : ∀ a b : ℝ, 0 ≤ a → b ≤ π → (arg v ≤ a ∨ b ≤ arg v) → ∀ z ∈ M '' sector δ a b, 0 < z.im ∧ z ∉ κ '' Ico 0 1 := by
    rintro a b a0 bπ hab _ ⟨z, hz, rfl⟩
    obtain ⟨zδ, zim, za⟩ := sector_facts a0 bπ hz
    have z0 : z ≠ 0 := fun h => by rw [h] at zim; simp at zim
    refine ⟨Mup z zim, ?_⟩
    rintro ⟨s, hs, e⟩
    have e' : η s = z := Minj z (η s) zim (fin s hs).2.1 e
    refine off z z0 zδ (fun h => ?_) s hs e'
    rcases hab with hab | hab
    · exact absurd (h ▸ za.1) (not_lt.2 hab)
    · exact absurd (h ▸ za.2) (not_lt.2 hab)
  have Mcont : ∀ T : Set ℂ, (∀ z ∈ T, 0 < z.im) → ContinuousOn M T := fun T hT =>
    continuousOn_id.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun z hz => den z (Or.inl (hT z hz))
  -- the index on a sector which reaches the real line at `x`
  have val : ∀ (a b φ₀ x : ℝ), 0 ≤ a → b ≤ π → a < b → (arg v ≤ a ∨ b ≤ arg v) → x ≠ 0 → |x| < δ →
      (∀ᶠ φ in 𝓝[Ioo a b] φ₀, φ ∈ Ioo a b) → (𝓝[Ioo a b] φ₀).NeBot →
      |x| • Complex.exp ((φ₀ : ℂ) * I) = (x : ℂ) →
      ∀ z ∈ sector δ a b, idx κ (M z) = if x / (1 - k * x) < 0 then 1 else 0 := by
    intro a b φ₀ x a0 bπ hab hside x0 xδ _ hne hx z hz
    have kx : 0 < 1 - k * x := by
      have h1 : |x| < (1 + |k|)⁻¹ := xδ.trans_le (min_le_right _ _)
      have h2 : |k * x| < 1 := by
        have hk0 : (0 : ℝ) < 1 + |k| := by positivity
        have h3 : (1 + |k|) * |x| < 1 := by
          have := mul_lt_mul_of_pos_left h1 hk0
          rwa [mul_inv_cancel₀ hk0.ne'] at this
        rw [abs_mul]
        nlinarith [abs_nonneg x]
      linarith [(abs_lt.1 h2).2]
    set y : ℝ := x / (1 - k * x) with hy
    have y0 : y ≠ 0 := div_ne_zero x0 kx.ne'
    have Mx : M (x : ℂ) = (y : ℂ) := by simp [hM, hy]
    have ev := hray.idx_real y0
    have lim : Tendsto (fun φ : ℝ => M (|x| • Complex.exp ((φ : ℂ) * I))) (𝓝[Ioo a b] φ₀) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) := by
      have inside : ∀ φ ∈ Ioo a b, |x| • Complex.exp ((φ : ℂ) * I) ∈ sector δ a b := fun φ hφ =>
        ⟨(|x|, φ), ⟨⟨abs_pos.2 x0, xδ⟩, hφ⟩, (Complex.real_smul).symm⟩
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c1 : ContinuousAt (fun φ : ℝ => |x| • Complex.exp ((φ : ℂ) * I)) φ₀ := by fun_prop
        have c2 : ContinuousAt M (x : ℂ) := by
          refine continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
          show (1 : ℂ) - (k : ℂ) * (x : ℂ) ≠ 0
          rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.2 kx.ne'
        have c3 := c2.tendsto.comp (hx ▸ c1.tendsto)
        rw [Mx] at c3
        exact c3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with φ hφ
        exact Mup _ (sector_facts a0 bπ (inside φ hφ)).2.1
    have mem : ∀ᶠ (φ : ℝ) in 𝓝[Ioo a b] φ₀, |x| • Complex.exp ((φ : ℂ) * I) ∈ sector δ a b := by
      filter_upwards [self_mem_nhdsWithin] with φ hφ
      exact ⟨(|x|, φ), ⟨⟨abs_pos.2 x0, xδ⟩, hφ⟩, (Complex.real_smul).symm⟩
    obtain ⟨φ, h1, h2⟩ := ((lim.eventually ev).and mem).exists
    have const := hray.idx_const (T := M '' sector δ a b)
      ((sector_pre _ _ _).image _ (Mcont _ fun w hw => (sector_facts a0 bπ hw).2.1))
      (inS a b a0 bπ hside) (mem_image_of_mem M hz) (mem_image_of_mem M h2)
    rw [const, h1.2]
  -- the two sides
  have small : (δ / 2) ∈ Ioo 0 δ := ⟨half_pos δ0, half_lt_self δ0⟩
  have right : ∀ z ∈ sector δ 0 (arg v), idx κ (M z) = 0 := by
    intro z hz
    have av : 0 < arg v := θ0.trans θv
    have h := val 0 (arg v) 0 (δ / 2) le_rfl vπ.le av (Or.inr le_rfl) small.1.ne'
      (by rw [abs_of_pos small.1]; exact small.2) self_mem_nhdsWithin (left_nhdsWithin_Ioo_neBot av)
      (by rw [abs_of_pos small.1]; simp) z hz
    rw [h, if_neg]
    refine not_lt.2 (div_nonneg small.1.le ?_)
    have h1 : (δ / 2) < (1 + |k|)⁻¹ := small.2.trans_le (min_le_right _ _)
    have hk0 : (0 : ℝ) < 1 + |k| := by positivity
    have h3 := mul_lt_mul_of_pos_left h1 hk0
    rw [mul_inv_cancel₀ hk0.ne'] at h3
    nlinarith [le_abs_self k, small.1]
  have left : ∀ z ∈ sector δ (arg v) π, idx κ (M z) = 1 := by
    intro z hz
    have habs : |(-(δ / 2))| = δ / 2 := by rw [abs_neg, abs_of_pos small.1]
    have h := val (arg v) π π (-(δ / 2)) v0' le_rfl vπ (Or.inl le_rfl) (neg_ne_zero.2 small.1.ne')
      (by rw [habs]; exact small.2) self_mem_nhdsWithin (right_nhdsWithin_Ioo_neBot vπ)
      (by rw [habs, Complex.exp_pi_mul_I, Complex.real_smul]; push_cast; ring) z hz
    rw [h, if_pos]
    refine div_neg_of_neg_of_pos (neg_lt_zero.2 small.1) ?_
    have h1 : (δ / 2) < (1 + |k|)⁻¹ := small.2.trans_le (min_le_right _ _)
    have hk0 : (0 : ℝ) < 1 + |k| := by positivity
    have h3 := mul_lt_mul_of_pos_left h1 hk0
    rw [mul_inv_cancel₀ hk0.ne'] at h3
    nlinarith [neg_abs_le k, small.1]
  -- the connected set
  set Cc : Set ℂ := pt ⁻¹' C with hCc
  have Cc_im : ∀ z ∈ Cc, 0 < z.im := fun z hz => coe_half.1 (Ch hz)
  have Ccim : pt '' Cc = C := by
    refine image_preimage_eq_of_subset fun q hq => ?_
    obtain ⟨z, -, rfl⟩ := Ch hq
    exact ⟨z, rfl⟩
  have Ccpre : IsPreconnected Cc := by
    refine ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image).1 ?_
    change IsPreconnected (pt '' Cc)
    rw [Ccim]
    exact hC
  have offC : ∀ z ∈ M '' Cc, 0 < z.im ∧ z ∉ κ '' Ico 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have zim := Cc_im z hz
    refine ⟨Mup z zim, ?_⟩
    rintro ⟨s, hs, e⟩
    have e' : η s = z := Minj z (η s) zim (fin s hs).2.1 e
    have h1 := (fin s hs).1
    rw [e'] at h1
    have s0 : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h => ?_
      have : η s = 0 := by
        show value (f (s * τ)) = 0
        rw [← h, zero_mul, fseg 0 zero_le_one, Complex.ofReal_zero, zero_mul]
        rfl
      rw [← e', this] at zim
      simp at zim
    by_cases h : s * τ ≤ 1
    · rw [fseg _ h] at h1
      have h2 : pt (((s * τ : ℝ) : ℂ) * v) ∈ C := by rw [h1]; exact hz
      exact Cs _ ⟨mul_pos s0 τ0, h⟩ h2
    · exact Set.disjoint_left.1 CA (show pt z ∈ C from hz) (h1 ▸ fγ _ (not_le.1 h))
  set ρ : ℝ := min δ ρ₀ / 2 with hρ
  have ρpos : 0 < ρ := half_pos (lt_min δ0 ρ0)
  have ρδ : ρ < δ := (half_lt_self (lt_min δ0 ρ0)).trans_le (min_le_left _ _)
  have ρρ : ρ < ρ₀ := (half_lt_self (lt_min δ0 ρ0)).trans_le (min_le_right _ _)
  set q : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) with hq
  have qC : q ∈ Cc := deep ρ ⟨ρpos, ρρ⟩
  have qS : q ∈ sector δ 0 (arg v) := ⟨(ρ, θ), ⟨⟨ρpos, ρδ⟩, θ0, θv⟩, rfl⟩
  -- the conclusion
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 δ0)] with r hr
  intro hcl
  set W : Set ℂ := {z | ‖z‖ < δ ∧ 0 < (z * conj v).im} with hW
  have Wo : IsOpen W :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul continuous_const)))
  have rW : (r : ℂ) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr.2]
      linarith [hr.1]
    · rw [Complex.im_ofReal_mul, Complex.conj_im]
      exact mul_pos_of_neg_of_neg hr.2 (neg_lt_zero.2 v0)
  obtain ⟨y, hyW, hyC⟩ := mem_closure_iff.1 hcl (pt '' W)
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ Wo) ⟨_, rW, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hyW
  have zC : z ∈ Cc := hyC
  have zim := Cc_im z zC
  have z0 : z ≠ 0 := fun h => by rw [h] at zim; simp at zim
  have zarg : arg z ∈ Ioo (arg v) π := by
    refine ⟨?_, Complex.arg_lt_pi_iff.2 (Or.inr zim.ne')⟩
    by_contra h
    have h1 : arg z - arg v ≤ 0 := sub_nonpos.2 (not_lt.1 h)
    have h2 : -π ≤ arg z - arg v := by
      linarith [Complex.arg_nonneg_iff.2 zim.le, vπ]
    have h3 : (z * conj v).im = ‖z‖ * ‖v‖ * Real.sin (arg z - arg v) := by
      rw [Real.sin_sub]
      have a1 := Complex.norm_mul_cos_arg z
      have a2 := Complex.norm_mul_sin_arg z
      have a3 := Complex.norm_mul_cos_arg v
      have a4 := Complex.norm_mul_sin_arg v
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination (-(‖v‖ * Real.cos (arg v))) * a2 - z.im * a3 + (‖v‖ * Real.sin (arg v)) * a1 + z.re * a4
    have h4 : Real.sin (arg z - arg v) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le h1 h2
    have h5 := hz.2
    rw [h3] at h5
    exact absurd h5 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h4))
  have zS : z ∈ sector δ (arg v) π := mem_sector z0 hz.1 zarg
  have const := hray.idx_const (T := M '' Cc) (Ccpre.image _ (Mcont _ Cc_im)) offC
    (mem_image_of_mem M qC) (mem_image_of_mem M zC)
  rw [right q qS, left z zS] at const
  exact zero_ne_one const

end FlankNeg

/-! ### The points between the two closing rays -/

private theorem turn_turn_apply (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  cases e
  · rfl
  · exact N3_2.exchange_exchange p

private theorem continuous_turn_end (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

private theorem dil_comp (a b : ℝ) (z : Sph) :
    dilation (a * b) z = dilation a (dilation b z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show (((((a * b : ℝ) : ℂ) * w : ℂ)) : Sph) = ((((a : ℂ) * ((b : ℂ) * w) : ℂ)) : Sph)
    rw [Complex.ofReal_mul, mul_assoc]

private theorem dil_turn_zero (r : ℝ) (e : End) : dilation r (e.turn (pt 0)) = e.turn (pt 0) := by
  have h0 : dilation r (pt 0) = pt 0 := by
    show ((((r : ℂ) * 0 : ℂ)) : Sph) = ((0 : ℂ) : Sph)
    rw [mul_zero]
  cases e
  · exact h0
  · have h1 : End.turn .top (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    rw [h1]
    rfl

/-- On one side the turned physical ray is the negative half line. -/
private theorem exists_negative_side (e : End) :
    ∃ t : Side, e.turn '' t.physicalRay = realPt '' Iio 0 := by
  have hl : Side.left.ray = Iio (0 : ℝ) := by
    ext x
    show 0 < (-1 : ℝ) * x ↔ x < 0
    rw [neg_one_mul, neg_pos]
  have hr : Side.right.ray = Ioi (0 : ℝ) := by
    ext x
    show 0 < (1 : ℝ) * x ↔ 0 < x
    rw [one_mul]
  cases e
  · refine ⟨.left, ?_⟩
    show id '' (realPt '' Side.left.ray) = _
    rw [image_id, hl]
  · refine ⟨.right, ?_⟩
    have key : ∀ x : ℝ, x ≠ 0 → End.turn .top (realPt x) = realPt (-x⁻¹) := by
      intro x hx
      have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
      show dilation (-1) (invert (pt (x : ℂ))) = pt (((-x⁻¹ : ℝ)) : ℂ)
      rw [show invert (pt (x : ℂ)) = pt ((x : ℂ)⁻¹) from if_neg hx']
      show ((((((-1 : ℝ)) : ℂ) * (x : ℂ)⁻¹ : ℂ)) : Sph) = _
      congr 1
      push_cast
      ring
    show End.turn .top '' (realPt '' Side.right.ray) = _
    rw [hr, image_image]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      show End.turn .top (realPt x) ∈ realPt '' Iio 0
      rw [key x (ne_of_gt hx)]
      exact ⟨-x⁻¹, (neg_lt_zero.2 (inv_pos.2 hx) : -x⁻¹ < 0), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y < 0 := hy
      refine ⟨-y⁻¹, neg_pos.2 (inv_lt_zero.2 hy0), ?_⟩
      show End.turn .top (realPt (-y⁻¹)) = realPt y
      rw [key _ (neg_ne_zero.2 (inv_ne_zero hy0.ne))]
      rw [inv_neg, neg_neg, inv_inv]

/-- The two closing rays at the first end differ. -/
private theorem dirOf_ne {J₀ : Junction} {κ : Shape} {x₀ : MidChord} {D : ℝ}
    (o : ∀ (D : ℝ) (t : Side), J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      dirOf J₀ κ x₀ D t.opp < dirOf J₀ κ x₀ D t) :
    dirOf J₀ κ x₀ D .left ≠ dirOf J₀ κ x₀ D .right := by
  obtain ⟨t, ht⟩ := exists_negative_side J₀.e
  have h := o D t ht
  cases t
  · exact ne_of_gt h
  · exact ne_of_lt h

private theorem toV_finish (B : EndBox) (hB : B.valid) (z : Curve) :
    (B.toV z).run 1 = (B.crossing z).start := by
  obtain ⟨T, s, c, -, -⟩ := N11_3Fin.exists_cut hB z
  have hz := N11_3Fin.run_cont z
  have hs : s ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  rw [c.cross, (N11_3Fin.seg_ends hz hs c.T_mem).1, c.toV]
  exact (N11_3Fin.seg_ends hz N11_3Fin.I0 hs).2

/-- The points deep at the first end, between the two closing rays, are in the region of the base point. -/
theorem deep_bare (o : SideOrder .redraw) (w : TailsOffWall .redraw)
    (f : OffB .redraw) (ph : PastHalf .redraw) :
    Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        (∀ t, Disjoint (seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)
          (seenBox J₀ J₁ (trim J₀ J₁ .redraw x))) →
        (seenBox J₀ J₁ (trim J₀ J₁ .redraw x) ∩ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)).Nonempty →
        ∃ θ ∈ Ioo (min (dirOf J₀ .redraw x₀ x.D₀ .left) (dirOf J₀ .redraw x₀ x.D₀ .right))
            (max (dirOf J₀ .redraw x₀ x.D₀ .left) (dirOf J₀ .redraw x₀ x.D₀ .right)),
          θ = (dirOf J₀ .redraw x₀ x.D₀ .left + dirOf J₀ .redraw x₀ x.D₀ .right) / 2 ∧
          ∃ ρ₀ > 0, ∀ r ∈ Ioo (0 : ℝ) ρ₀,
            dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x)))
              (J₀.e.turn (pt ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) ∈
              bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs boxOff meets
  set κ : Shape := .redraw with hκ
  obtain ⟨b⟩ := bridgeExists .redraw J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs
  have hθ := dirOf_ne (D := x.D₀) (o J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ)
  have hoff := f J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs
    (ph J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok)
    (midMet .redraw J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ)
    (w J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ) b
  set z := trim J₀ J₁ κ x with hz
  set s := midS J₁ κ z with hsdef
  set g : Sph → Sph := dilation (Real.exp s) with hg
  set B := (J₀.box κ).F.box with hBd
  have hB : B.valid := (box_valid st.ends.ok₀ st.allows₀).1
  have h₀ : FlankBoxes J₀ κ := flankBoxes st.ends.ok₀ κ
  have h₁ : FlankBoxes J₁ κ := flankBoxes st.ends.ok₁ κ
  have gpos : 0 < Real.exp s := Real.exp_pos _
  have gcont : Continuous g := N17_2Rev.continuous_dilation gpos
  have ginj : Function.Injective g := (N14_2.dilationHomeo gpos).injective
  have ghalf : ∀ q, g q ∈ half ↔ q ∈ half := fun q => dilation_exp_mem_half s q
  -- the obstacle in the coordinates of the chord
  set F : Set Sph := ⋃ t, flankSet J₀ J₁ κ x₀ z t with hF
  set O : Set Sph := (halfᶜ ∪ F)ᶜ with hO
  have Fclosed : IsClosed F := by
    have : Finite Side := inferInstance
    exact isClosed_iUnion_of_finite fun t =>
      (((isCompact_trace _).union (isCompact_closing h₀ _ _ _ _ _)).union
        (isCompact_closing h₁ _ _ _ _ _)).isClosed
  have Oopen : IsOpen O :=
    ((N17_2Far.isOpen_half : IsOpen (half : Set Sph)).isClosed_compl.union Fclosed).isOpen_compl
  set V : Set Sph := (halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t)ᶜ with hV
  have gO : MapsTo g O V := by
    intro q hq
    rintro (h | h)
    · exact hq (Or.inl fun hh => h ((ghalf q).2 hh))
    · obtain ⟨t, p, hp, e⟩ := mem_iUnion.1 h
      exact hq (Or.inr (mem_iUnion.2 ⟨t, ginj e ▸ hp⟩))
  have ebare : bare J₀ J₁ x₀ z = connectedComponentIn V (pt (midBasePoint J₁ κ)) := rfl
  -- the box in the coordinates of the chord
  set u : Sph → Sph := up J₀ κ x with hu
  have ucont : Continuous u := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have uhalf : ∀ q, u q ∈ half ↔ q ∈ half := fun q => dilation_exp_mem_half _ q
  have eT : midT J₀ J₁ κ z = J₀.e.sign * x.height₀ J₀ κ + s := rfl
  have egu : ∀ q, dilation (Real.exp (midT J₀ J₁ κ z)) q = g (u q) := by
    intro q
    rw [eT, add_comm, Real.exp_add, dil_comp]
    rfl
  have ebox : seenBox J₀ J₁ z = g '' (u '' B.area) := by
    rw [image_image]
    exact image_congr fun q _ => egu q
  have hBhalf : B.area ⊆ half := hB.2.2
  have frameConv : Convex ℝ EndBox.frame := by
    have e : EndBox.frame = Complex.reLm ⁻¹' Icc (-4) 5 ∩ Complex.imLm ⁻¹' Icc (-4) 4 := by
      ext w
      simp only [EndBox.frame, mem_setOf_eq, abs_le, mem_inter_iff, mem_preimage, mem_Icc,
        Complex.reLm_coe, Complex.imLm_coe]
    rw [e]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have Aconn : IsPreconnected (u '' B.area) :=
    (frameConv.isPreconnected.image _ hB.1).image _ ucont.continuousOn
  have AO : u '' B.area ⊆ O := by
    rintro q hq
    have hqh : q ∈ half := by
      obtain ⟨p, hp, rfl⟩ := hq
      exact (uhalf p).2 (hBhalf hp)
    rintro (h | h)
    · exact h hqh
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      refine Set.disjoint_left.1 (boxOff t) (show g q ∈ _ from mem_image_of_mem g ht) ?_
      rw [ebox]
      exact mem_image_of_mem g hq
  -- a point of the box in the region of the base point
  obtain ⟨y, hybox, hybare⟩ := meets
  rw [ebox] at hybox
  obtain ⟨w, hwA, rfl⟩ := hybox
  rw [ebare] at hybare
  -- the start of the crossing
  set c₀ : Sph := (x.cross J₀ κ).start with hc₀
  have hcv : c₀ ∈ B.v := by
    have v := (box_data st.ends.ok₀ st.allows₀).1.valid
    exact (v.2.2.2.2.2.2.2.1 _ ok.front.2.2.1).2.1
  have hcA : c₀ ∈ B.area := by
    obtain ⟨a, ha, e⟩ := hcv
    exact ⟨a, ha.1, e⟩
  have hcO : u c₀ ∈ connectedComponentIn O w :=
    Aconn.subset_connectedComponentIn hwA AO (mem_image_of_mem u hcA)
  -- it is not deep
  have hL : 0 < J₀.L := st.ends.ok₀.pos
  have hoffL : (J₀.box κ).off ≤ J₀.L := by
    refine (off_box_le st.ends.ok₀ κ).trans ?_
    have h1 : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast max_le st.ends.ok₀.small.1 st.ends.ok₀.small.2.1
    calc ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L ≤ 1 * J₀.L := mul_le_mul_of_nonneg_right h1 hL.le
      _ = J₀.L := one_mul _
  have hoff0 : 0 ≤ (J₀.box κ).off := by
    show (0 : ℝ) ≤ (J₀.a : ℝ) * J₀.L
    exact mul_nonneg (Nat.cast_nonneg _) hL.le
  have hband : c₀ ∈ band 0 (J₀.L / 2) := by
    have v := st.ends.ok₀.valid.1 J₀.i
    have lb := st.ends.ok₀.models.midBox J₀.i
    have e : B = J₀.midPiece.X.B := lb.box
    exact v.2.1 (e ▸ hcA)
  have hc0 : c₀ ≠ pt 0 := fun h => by
    have := hBhalf hcA
    rw [h] at this
    exact N15_6P.realPt_not_half 0 this
  have hcp : c₀ ≠ pole := fun h => by
    have := hBhalf hcA
    rw [h] at this
    exact N15_3Acc.pole_mem_compl_half this
  have hlev : |level c₀| ≤ J₀.L / 2 := by
    have a : ¬ 0 + J₀.L / 2 < level c₀ := fun h => hband.1 (Or.inr ⟨hc0, h⟩)
    have b : ¬ level c₀ < 0 - J₀.L / 2 := fun h => hband.2 (Or.inr ⟨hcp, h⟩)
    rw [abs_le]
    constructor <;> linarith [not_lt.1 a, not_lt.1 b]
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℂ, c₀ = pt a := by
    induction hcc : c₀ using OnePoint.rec with
    | infty => exact absurd hcc hcp
    | coe a => exact ⟨a, rfl⟩
  have ha0 : a₀ ≠ 0 := fun h => hc0 (by rw [ha₀, h])
  have hcdeep : u c₀ ∉ closure (J₀.e.near (x.D₀ + 7 * J₀.L)) := by
    have huc : u c₀ = pt ((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀) := by
      rw [ha₀]
      rfl
    have hlu : level (u c₀) = J₀.e.sign * x.height₀ J₀ κ + level c₀ := by
      rw [huc, ha₀]
      show Real.log ‖(Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀‖ = _ + Real.log ‖a₀‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 ha0), Real.log_exp]
    have hu0 : u c₀ ≠ pt 0 := fun h => by
      have := (uhalf c₀).2 (hBhalf hcA)
      rw [h] at this
      exact N15_6P.realPt_not_half 0 this
    have hup : u c₀ ≠ pole := by
      rw [huc]
      exact OnePoint.coe_ne_infty _
    have hhigh : high (-(x.D₀ + 7 * J₀.L)) (J₀.e.turn (u c₀)) := by
      have hh : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
      have hlv := abs_le.1 hlev
      cases he : J₀.e with
      | bottom =>
        refine Or.inr ⟨hu0, ?_⟩
        show -(x.D₀ + 7 * J₀.L) < level (u c₀)
        rw [hlu, he, hh]
        simp only [End.sign]
        linarith [hlv.1, hlv.2]
      | top =>
        have hz0 : (Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀ ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') ha0
        have hex : End.turn .top (u c₀) =
            pt (-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹) := by
          show exchange (u c₀) = _
          rw [huc]
          exact N6_3.exchange_pt hz0
        have hlex : level (pt (-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹))
            = -level (u c₀) := by
          rw [huc]
          show Real.log ‖-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹‖
              = -Real.log ‖(Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀‖
          rw [norm_neg, norm_inv, Real.log_inv]
        have hne : (pt (-((Real.exp (J₀.e.sign * x.height₀ J₀ κ) : ℂ) * a₀)⁻¹) : Sph) ≠ pt 0 :=
          fun h => neg_ne_zero.2 (inv_ne_zero hz0) (OnePoint.coe_injective h)
        rw [hex]
        refine Or.inr ⟨hne, ?_⟩
        rw [hlex, hlu, he, hh]
        simp only [End.sign]
        linarith [hlv.1, hlv.2]
    intro hcl
    have hW : IsOpen (J₀.e.turn ⁻¹' {p | high (-(x.D₀ + 7 * J₀.L)) p}) :=
      (N14_1.isOpen_high _).preimage (continuous_turn_end _)
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 hcl _ hW hhigh
    have h1 : high (-(x.D₀ + 7 * J₀.L)) (J₀.e.turn p) := hp1
    have h2 : low (-(x.D₀ + 7 * J₀.L)) (J₀.e.turn p) := hp2
    rcases h1 with h1 | ⟨h10, h1⟩ <;> rcases h2 with h2 | ⟨h2p, h2⟩
    · rw [h1] at h2
      exact OnePoint.infty_ne_coe 0 h2
    · exact h2p h1
    · exact h10 h2
    · exact lt_irrefl _ (h1.trans h2)
  -- the point of the past
  set run : ℝ → Sph := fun v => u ((B.toV (x.past J₀ κ)).run v) with hrun
  have runc : Continuous run := ucont.comp (N17_2Window.continuous_run _)
  have run1 : run 1 = u c₀ := by
    show u ((B.toV (x.past J₀ κ)).run 1) = u c₀
    rw [toV_finish B hB]
    rfl
  set N : Set Sph := connectedComponentIn O w ∩ half ∩ (closure (J₀.e.near (x.D₀ + 7 * J₀.L)))ᶜ
    with hN
  have Nopen : IsOpen N :=
    (Oopen.connectedComponentIn.inter (N17_2Far.isOpen_half : IsOpen (half : Set Sph))).inter
      isClosed_closure.isOpen_compl
  have h1N : (1 : ℝ) ∈ run ⁻¹' N := by
    show run 1 ∈ N
    rw [run1]
    exact ⟨⟨hcO, (uhalf c₀).2 (hBhalf hcA)⟩, hcdeep⟩
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (Nopen.preimage runc) 1 h1N
  set v₀ : ℝ := max 0 (1 - ε / 2) with hv₀
  have hv0 : v₀ ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  have near1 : ∀ v ∈ Icc v₀ 1, run v ∈ N := by
    intro v hv
    refine hε ?_
    have h1 : 1 - ε / 2 ≤ v := (le_max_right _ _).trans hv.1
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.2]
  set p := run v₀ with hp
  have hpN := near1 v₀ ⟨le_rfl, hv0.2.le⟩
  have atPast : AtPast J₀ κ x p :=
    ⟨v₀, hv0, rfl, hpN.1.2, fun v hv => ⟨(near1 v hv).1.2, (near1 v hv).2⟩⟩
  have epw : connectedComponentIn O p = connectedComponentIn O w :=
    (connectedComponentIn_eq hpN.1.1).symm
  -- what misses the obstacles of the closings misses the obstacle
  have sub : (setB J₀ J₁ κ x₀ x b)ᶜ ⊆ O := by
    refine compl_subset_compl.2 ?_
    rintro q (h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    rcases ht with (ht | ht) | ht
    · -- the trimmed flank lies beyond the first cut
      refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, ?_⟩))))
      exact trim_flank_beyond st.ends ok.apart hs ok.flanks₀ ok.flanks₁ t ht
    · exact Or.inr (mem_iUnion.2 ⟨t, Or.inl ht⟩)
    · exact Or.inr (mem_iUnion.2 ⟨t, Or.inr ht⟩)
  -- the deep points
  set θ : ℝ := (dirOf J₀ κ x₀ x.D₀ .left + dirOf J₀ κ x₀ x.D₀ .right) / 2 with hθdef
  have θmem : θ ∈ Ioo (min (dirOf J₀ κ x₀ x.D₀ .left) (dirOf J₀ κ x₀ x.D₀ .right))
      (max (dirOf J₀ κ x₀ x.D₀ .left) (dirOf J₀ κ x₀ x.D₀ .right)) := by
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      constructor <;> · rw [hθdef]; linarith
    · rw [min_eq_right h.le, max_eq_left h.le]
      constructor <;> · rw [hθdef]; linarith
  set ray : ℝ → Sph := fun r => J₀.e.turn (pt ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    with hray
  have rayc : Continuous ray :=
    (continuous_turn_end _).comp (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have ray0 : ray 0 = J₀.e.turn (pt 0) := by
    show J₀.e.turn (pt (((0 : ℝ) : ℂ) * _)) = _
    rw [Complex.ofReal_zero, zero_mul]
  have deep : ∀ r ∈ Ioo (0 : ℝ) (Real.exp (-(x.D₀ + 12 * J₀.L))), g (ray r) ∈ bare J₀ J₁ x₀ z := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have atDeep : AtDeep J₀ κ x₀ x (ray r) := by
      refine ⟨r, θ, hr0, θmem, rfl, ?_⟩
      show low (-(x.D₀ + 12 * J₀.L)) (J₀.e.turn (ray r))
      have e1 : J₀.e.turn (ray r) = pt ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        turn_turn_apply _ _
      rw [e1]
      refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      show Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.log_lt_iff_lt_exp hr0]
      exact hr.2
    have h1 : ray r ∈ connectedComponentIn O w := by
      rw [← epw]
      have h2 := hoff p (ray r) atPast atDeep
      have hpB : p ∈ (setB J₀ J₁ κ x₀ x b)ᶜ := by
        by_contra hc
        rw [connectedComponentIn_eq_empty hc] at h2
        exact h2
      exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpB) ((connectedComponentIn_subset _ _).trans sub)) h2
    have h3 : g '' connectedComponentIn O w ⊆ connectedComponentIn V (g w) :=
      (isPreconnected_connectedComponentIn.image _ gcont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem g (mem_connectedComponentIn (AO hwA)))
        (image_subset_iff.2 ((connectedComponentIn_subset _ _).trans gO))
    have h4 : connectedComponentIn V (pt (midBasePoint J₁ κ)) = connectedComponentIn V (g w) :=
      connectedComponentIn_eq hybare
    rw [ebare, h4]
    exact h3 (mem_image_of_mem g h1)
  exact ⟨θ, θmem, hθdef, _, Real.exp_pos _, deep⟩

/-! ### The path through the closed-up flank -/

private theorem joined_curve (c : Curve) {p q : Sph} (hp : p ∈ c.trace) (hq : q ∈ c.trace) : JoinedIn c.trace p q :=
  (((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩).image' (N1_2.continuousOn_run c)).joinedIn _ hp _ hq

/-- From the end of the far tail to the trimmed flank, without the ray. -/
private theorem joined_closing {J : Junction} {κ : Shape} (h : FlankBoxes J κ) {c₀ : Curve} (hc : halfChord c₀)
    (hs : c₀.Simple) {D₀ D : ℝ} {t : Side} {c : Curve} {P : Piece} (e : J.flank κ t = some P)
    (hg : OnGates J κ c₀ D₀ D t c) :
    JoinedIn (dilation (Real.exp (J.e.sign * (D - D₀))) '' (farTail J κ c₀ D₀ t P).trace ∪
        link P.X.B J.e (D + P.off) (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J κ t D₀)).finish)
          (cutPoint J.e c))
      (dilation (Real.exp (J.e.sign * (D - D₀))) (farTail J κ c₀ D₀ t P).finish) (cutPoint J.e c) := by
  have hB := h t P e
  obtain ⟨h0, h1⟩ := hg P e
  have hfin : (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ half := gate_subset_half hB _ _ h0
  obtain ⟨-, -, haf, hbf⟩ := farTail_punctured J κ hc hs D₀ t P hfin
  set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
  set m := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
  have hma : m a.finish ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
    obtain ⟨w, hw, ew⟩ := h0
    refine ⟨w, hw, ?_⟩
    rw [← ew, hm, ← dil_comp, ← Real.exp_add]
    congr 2
    ring_nf
  have hmc : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h2 : JoinedIn (m '' (farTail J κ c₀ D₀ t P).trace) (m (farTail J κ c₀ D₀ t P).finish) (m a.finish) :=
    (joined_curve _ hbf haf).map hmc.continuousOn
  have h3 : JoinedIn (link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c)) (m a.finish) (cutPoint J.e c) :=
    (((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩).image'
      (continuous_linkPoint hB J.e (D + P.off) (m a.finish) (cutPoint J.e c)).continuousOn).joinedIn _
      ⟨0, ⟨le_rfl, zero_le_one⟩, linkPoint_zero hB _ _ _ hma⟩ _ ⟨1, ⟨zero_le_one, le_rfl⟩, linkPoint_one hB _ _ _ h1⟩
  exact (h2.mono subset_union_left).trans (h3.mono subset_union_right)

private theorem joined_ray (e : End) {q : Sph} (h : e.turn q ≠ pole) : JoinedIn (endRay e q) q (e.turn (pt 0)) := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  refine (isPathConnected_range (continuous_endRay e q)).joinedIn _ ⟨1, ?_⟩ _ ⟨0, ?_⟩
  · show e.turn (dilation (1 : ℝ) (e.turn q)) = q
    rw [dil_one, turn_turn_apply]
  · show e.turn (dilation (0 : ℝ) (e.turn q)) = e.turn (pt 0)
    congr 1
    revert h
    generalize e.turn q = w
    intro h
    induction w using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe z => rw [show ((z : ℂ) : Sph) = pt z from rfl, dil_pt, Complex.ofReal_zero, zero_mul]

private theorem farTail_sub (J : Junction) (κ : Shape) {c₀ : Curve} (hs : c₀.Simple) (D₀ : ℝ) (t : Side) (P : Piece) :
    (farTail J κ c₀ D₀ t P).trace ⊆ c₀.trace := by
  set Z := cutOf J κ t D₀ with hZ
  set a0 : Curve := (J.e.outward c₀).rev with ha0
  have hcut : c₀.cutTo J.e Z = (a0.part (a0.firstTime Z) 1).rev := by
    rw [← N14_1.cutToRead_eq J.e Z hs]
    rfl
  show ((c₀.cutTo J.e Z).rev.through _).trace ⊆ _
  refine (N15_3G1Cut.trace_through_subset _ _).trans ?_
  rw [hcut, N14_1.rev_rev_curve]
  refine (image_mono (Icc_subset_Icc_right (N2_9.firstTime_le_one _ _))).trans ?_
  refine (N30_1Subparts.trace_part_subset (N2_9.firstTime_nonneg _ _) (N2_9.firstTime_le_one _ _) le_rfl).trans ?_
  rw [ha0, N14_1.trace_rev_eq]
  unfold End.outward
  split
  · exact Subset.rfl
  · rw [N14_1.trace_rev_eq]

private theorem turn_half_iff (e : End) (p : Sph) : e.turn p ∈ half ↔ p ∈ half := by
  have key : ∀ q, q ∈ half → e.turn q ∈ half := by
    intro q hq
    cases e
    · exact hq
    · exact N17_2Raw.mapsTo_exchange_half hq
  exact ⟨fun h => turn_turn_apply e p ▸ key _ h, key p⟩

/-- Turning commutes with a dilation up to the factor. -/
private theorem turn_dil (e : End) {a : ℝ} (a0 : 0 < a) :
    ∃ b > 0, ∀ q, e.turn (dilation a q) = dilation b (e.turn q) := by
  cases e
  · exact ⟨a, a0, fun _ => rfl⟩
  · refine ⟨a⁻¹, inv_pos.2 a0, fun q => ?_⟩
    show exchange (dilation a q) = dilation a⁻¹ (exchange q)
    have ac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a0.ne'
    have e0 : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    have e1 : exchange pole = pt 0 := by
      show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
      rw [mul_zero]
    induction q using OnePoint.rec with
    | infty =>
      show exchange pole = dilation a⁻¹ (exchange pole)
      rw [e1, dil_zero_pt]
    | coe z =>
      show exchange (dilation a (pt z)) = dilation a⁻¹ (exchange (pt z))
      by_cases hz : z = 0
      · rw [hz, dil_zero_pt, e0, dil_pole]
      · rw [dil_pt, N6_3.exchange_pt (mul_ne_zero ac hz), N6_3.exchange_pt hz, dil_pt]
        congr 1
        rw [mul_inv, Complex.ofReal_inv, mul_neg]

private theorem dirOf_nonneg {J₀ : Junction} {κ : Shape} {x₀ : MidChord} {D : ℝ} (t : Side)
    (h : ∀ P, J₀.flank κ t = some P → (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish ∈ closure half) :
    0 ≤ dirOf J₀ κ x₀ D t := by
  unfold dirOf
  split
  · rename_i P hP
    refine Complex.arg_nonneg_iff.2 ?_
    have h1 : J₀.e.turn (dilation (Real.exp (J₀.e.sign * (D - x₀.D₀)))
        (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) ∈ closure half := by
      have c : Continuous fun q => J₀.e.turn (dilation (Real.exp (J₀.e.sign * (D - x₀.D₀))) q) :=
        (continuous_turn_end _).comp (N17_2Rev.continuous_dilation (Real.exp_pos _))
      have := map_mem_closure c (h P hP) (t := half) fun q hq => (turn_half_iff _ _).2 ((dil_mem_half (Real.exp_pos _) _).2 hq)
      exact this
    revert h1
    generalize J₀.e.turn (dilation (Real.exp (J₀.e.sign * (D - x₀.D₀)))
        (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) = q
    intro h1
    induction q using OnePoint.rec with
    | infty => exact le_of_eq rfl
    | coe z => exact FlankNeg.half_closure h1
  · split
    · exact Real.pi_pos.le
    · exact le_rfl

/-- **The negative ray of the first end** is off the region of the base point near the end point. -/
theorem flankNeg_of (o : SideOrder .redraw) (w : TailsOffWall .redraw)
    (f : OffB .redraw) (ph : PastHalf .redraw) :
    Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        (∀ t, pt 0 ∉ ((trim J₀ J₁ .redraw x).2.1 t).trace ∧ pole ∉ ((trim J₀ J₁ .redraw x).2.1 t).trace) →
        (∀ t, J₀.flank .redraw t = none ∨ J₁.flank .redraw t = none →
          (((trim J₀ J₁ .redraw x).2.1 t).trace ∩ halfᶜ).Nonempty) →
        (∀ t, Disjoint (seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)
          (seenBox J₀ J₁ (trim J₀ J₁ .redraw x))) →
        (seenBox J₀ J₁ (trim J₀ J₁ .redraw x) ∩ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)).Nonempty →
        ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
          (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
          ∀ᶠ r in nhdsWithin (0 : ℝ) (Iio 0),
            J₀.e.turn (realPt r) ∉ closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs flankOff flankWall boxOff meets t ht P hP hfin
  have hP' : J₀.flank .redraw t = some P := hP
  obtain ⟨θ, θmem, hθ, ρ₀, ρ₀0, deep⟩ := deep_bare o w f ph J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x ok hs
    boxOff meets
  have order := o J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ x.D₀ t ht
  set z := trim J₀ J₁ .redraw x with hz
  have g₀ := flankBoxes st.ends.ok₀ .redraw
  have g₁ := flankBoxes st.ends.ok₁ .redraw
  have fit := trim_fit_parts st.ends (κ := .redraw) (x := x) (x₀ := x₀) (fun t => (hs t).1) (fun t => (st.simple t).1)
    ok.flanks₀ ok.flanks₁ st.base.flanks₀ st.base.flanks₁
  have hc₀ : ∀ t, halfChord (x₀.c t) := fun t => (st.simple t).1
  have hs₀ : ∀ t, (x₀.c t).Simple := fun t => (st.simple t).2
  set T : Sph → Sph := J₀.e.turn with hTdef
  have TT : ∀ q, T (T q) = q := fun q => turn_turn_apply J₀.e q
  have Tc : Continuous T := continuous_turn_end _
  set g : Sph → Sph := dilation (Real.exp (midS J₁ .redraw z)) with hg
  have gc : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have ginj : Function.Injective g := dil_injective (Real.exp_pos _).ne'
  set m : Sph → Sph := dilation (Real.exp (J₀.e.sign * (x.D₀ - x₀.D₀))) with hm
  obtain ⟨b, b0, Tm⟩ := turn_dil J₀.e (Real.exp_pos (J₀.e.sign * (x.D₀ - x₀.D₀)))
  obtain ⟨c, c0, Tg⟩ := turn_dil J₀.e (Real.exp_pos (midS J₁ .redraw z))
  have Tm : ∀ q, T (m q) = dilation b (T q) := Tm
  have Tg : ∀ q, T (g q) = dilation c (T q) := Tg
  set f₀ : Sph := (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish with hf₀
  -- the launch of the closing ray
  have hv : T (m f₀) ∈ half := (turn_half_iff _ _).2 ((dil_mem_half (Real.exp_pos _) _).2 hfin)
  obtain ⟨v, v0, ev⟩ := hv
  have ev : T (m f₀) = pt v := ev.symm
  have v0 : 0 < v.im := v0
  have dt : dirOf J₀ .redraw x₀ x.D₀ t = arg v := by
    unfold dirOf
    rw [hP']
    show arg (value (T (m f₀))) = arg v
    rw [ev]
    rfl
  have nonneg : ∀ s, 0 ≤ dirOf J₀ .redraw x₀ x.D₀ s := by
    intro s
    refine dirOf_nonneg s fun Q hQ => ?_
    have hfinQ := gate_subset_half (g₀ s Q hQ) _ _ (fit.1 s Q hQ).1
    obtain ⟨-, -, -, hbf⟩ := farTail_punctured J₀ .redraw (hc₀ s) (hs₀ s) x₀.D₀ s Q hfinQ
    exact (hc₀ s).2.2 (farTail_sub J₀ .redraw (hs₀ s) x₀.D₀ s Q hbf)
  have θpos : 0 < θ ∧ θ < arg v := by
    have n1 := nonneg t.opp
    rw [dt] at order
    have key : θ = (dirOf J₀ .redraw x₀ x.D₀ t.opp + arg v) / 2 := by
      rw [hθ, ← dt]
      cases t
      · show _ = (dirOf J₀ .redraw x₀ x.D₀ .right + dirOf J₀ .redraw x₀ x.D₀ .left) / 2
        rw [add_comm]
      · rfl
    constructor <;> rw [key] <;> linarith
  -- the path from the launch to the boundary
  set end₀ : Sph := T (pt 0) with hend
  have end0h : end₀ ∉ half := turn_zero_notMem _
  have cP : cutPoint J₀.e (z.2.1 t) ∈ (z.2.1 t).trace := by
    unfold cutPoint
    split
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have cP₁ : cutPoint J₁.e (z.2.1 t) ∈ (z.2.1 t).trace := by
    unfold cutPoint
    split
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have coff : end₀ ∉ (z.2.1 t).trace := by
    intro h
    rcases turn_zero J₀.e with e | e
    · rw [hend, hTdef, e] at h
      exact (flankOff t).1 h
    · rw [hend, hTdef, e] at h
      exact (flankOff t).2 h
  set F : Set Sph := flankSet J₀ J₁ .redraw x₀ z t \ {end₀} with hF
  have sub_c : (z.2.1 t).trace ⊆ F := fun q hq =>
    ⟨Or.inl (Or.inl hq), fun h => coff (by rwa [mem_singleton_iff.1 h] at hq)⟩
  have tail₀ : end₀ ∉ (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).trace := by
    have hfinP := gate_subset_half (g₀ t P hP') _ _ (fit.1 t P hP').1
    obtain ⟨d, σ, hσ, hds, -, hdf, -, e⟩ := farTail_facts J₀ .redraw (hc₀ t) (hs₀ t) x₀.D₀ t P hfinP
    intro h
    rw [e, trace_part_zero d hσ] at h
    obtain ⟨s, hsI, es⟩ := h
    have s1 : s = 1 := hds ⟨hsI.1, hsI.2.trans hσ.2⟩ ⟨zero_le_one, le_rfl⟩ (es.trans hdf.symm)
    have σ1 : σ = 1 := le_antisymm hσ.2 (s1 ▸ hsI.2)
    refine end0h ?_
    have : f₀ = end₀ := by
      rw [hf₀, e, σ1]
      exact (N1_1J.part_finish d 0 1).trans hdf
    exact this ▸ hfin
  have closing₀ : closing J₀ .redraw (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) =
      m '' tailSet J₀ .redraw (x₀.c t) x₀.D₀ t P ∪ link P.X.B J₀.e (x.D₀ + P.off)
        (m ((x₀.c t).cutTo J₀.e (cutOf J₀ .redraw t x₀.D₀)).finish) (cutPoint J₀.e (z.2.1 t)) := by
    unfold closing
    rw [hP']
    rfl
  have first : JoinedIn F (m f₀) (cutPoint J₀.e (z.2.1 t)) := by
    refine (joined_closing g₀ (hc₀ t) (hs₀ t) hP' (fit.1 t)).mono fun q hq => ⟨?_, ?_⟩
    · refine Or.inl (Or.inr ?_)
      rw [closing₀]
      rcases hq with hq | hq
      · exact Or.inl (image_mono subset_union_left hq)
      · exact Or.inr hq
    · intro h
      rw [mem_singleton_iff] at h
      subst h
      rcases hq with ⟨y, hy, ey⟩ | hq
      · have : y = end₀ := dil_injective (Real.exp_pos _).ne' (ey.trans (dil_fix_end _ _).symm)
        exact tail₀ (this ▸ hy)
      · exact end0h (link_subset_half (g₀ t P hP') _ _ _ _ hq)
  have path : ∃ p₀ ∉ half, JoinedIn F (m f₀) p₀ := by
    cases hQ : J₁.flank .redraw t with
    | none =>
      obtain ⟨p₀, hp₀, hh⟩ := flankWall t (Or.inr hQ)
      exact ⟨p₀, hh, first.trans ((joined_curve _ cP hp₀).mono sub_c)⟩
    | some Q =>
      have h1 := fit.2.1 t Q hQ
      have hfinQ := gate_subset_half (g₁ t Q hQ) _ _ h1.1
      obtain ⟨-, hfar, -, hbf⟩ := farTail_punctured J₁ .redraw (hc₀ t) (hs₀ t) x₀.D₁ t Q hfinQ
      set f₁ : Sph := (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).finish with hf₁
      set m₁ : Sph → Sph := dilation (Real.exp (J₁.e.sign * (x.D₁ - x₀.D₁))) with hm₁
      have m₁c : Continuous m₁ := N17_2Rev.continuous_dilation (Real.exp_pos _)
      have closing₁ : closing J₁ .redraw (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) =
          m₁ '' tailSet J₁ .redraw (x₀.c t) x₀.D₁ t Q ∪ link Q.X.B J₁.e (x.D₁ + Q.off)
            (m₁ ((x₀.c t).cutTo J₁.e (cutOf J₁ .redraw t x₀.D₁)).finish) (cutPoint J₁.e (z.2.1 t)) := by
        unfold closing
        rw [hQ]
        rfl
      have sub₁ : closing J₁ .redraw (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) ⊆ F := by
        intro q hq
        refine ⟨Or.inr hq, fun h => ?_⟩
        rw [mem_singleton_iff] at h
        subst h
        refine far_notMem_closing g₁ (hc₀ t) (hs₀ t) (fit.2.1 t) ?_
        rw [turn_pole_eq st.ends.other.symm]
        exact hq
      have second : JoinedIn (closing J₁ .redraw (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)) (cutPoint J₁.e (z.2.1 t)) (m₁ f₁) := by
        refine (joined_closing g₁ (hc₀ t) (hs₀ t) hQ (fit.2.1 t)).symm.mono fun q hq => ?_
        rw [closing₁]
        rcases hq with hq | hq
        · exact Or.inl (image_mono subset_union_left hq)
        · exact Or.inr hq
      have np : J₁.e.turn f₁ ≠ pole := fun h => by
        refine hfar ?_
        have h' := congrArg J₁.e.turn h
        rw [turn_turn_apply] at h'
        exact h' ▸ hbf
      have third : JoinedIn (closing J₁ .redraw (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)) (m₁ f₁) (J₁.e.turn (pt 0)) := by
        have h := (joined_ray J₁.e np).map m₁c.continuousOn
        rw [show m₁ (J₁.e.turn (pt 0)) = J₁.e.turn (pt 0) from dil_fix_end _ _] at h
        refine h.mono fun q hq => ?_
        rw [closing₁]
        exact Or.inl (image_mono subset_union_right hq)
      refine ⟨_, turn_zero_notMem J₁.e, first.trans (((joined_curve _ cP cP₁).mono sub_c).trans ?_)⟩
      exact (second.trans third).mono sub₁
  obtain ⟨p₀, hp₀, path⟩ := path
  -- in turned coordinates
  set h : Sph → Sph := fun q => T (g q) with hh
  have hc : Continuous h := Tc.comp gc
  have v' : h (m f₀) = pt ((c : ℂ) * v) := by
    show T (g (m f₀)) = _
    rw [Tg, ev, dil_pt]
  have v'0 : 0 < ((c : ℂ) * v).im := by
    rw [Complex.im_ofReal_mul]
    exact mul_pos c0 v0
  have v'a : arg ((c : ℂ) * v) = arg v := Complex.arg_real_mul _ c0
  set C : Set Sph := T '' bare J₀ J₁ x₀ z with hC
  set V : Set Sph := (halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t)ᶜ with hV
  have bareV : bare J₀ J₁ x₀ z ⊆ V := connectedComponentIn_subset _ _
  have Cpre : IsPreconnected C := by
    have : IsPreconnected (bare J₀ J₁ x₀ z) := isPreconnected_connectedComponentIn
    exact this.image _ Tc.continuousOn
  have Ch : C ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    refine (turn_half_iff _ _).2 ?_
    by_contra hn
    exact bareV hq (Or.inl hn)
  have Coff : ∀ p ∈ flankSet J₀ J₁ .redraw x₀ z t, h p ∉ C := by
    rintro p hp ⟨q, hq, e⟩
    have : q = g p := by
      have := congrArg T e
      rwa [TT, TT] at this
    exact bareV hq (Or.inr (mem_iUnion.2 ⟨t, p, hp, this.symm⟩))
  have CA : Disjoint C (h '' F) := by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Coff p hp.1
  have h0A : pt 0 ∉ h '' F := by
    rintro ⟨p, hp, e⟩
    have h1 : g p = g end₀ := by
      have h2 := congrArg T e
      change T (T (g p)) = T (pt 0) at h2
      rw [TT] at h2
      rw [h2]
      exact (dil_fix_end _ _).symm
    exact hp.2 (ginj h1)
  have Cs : ∀ r ∈ Ioc (0 : ℝ) 1, pt ((r : ℂ) * ((c : ℂ) * v)) ∉ C := by
    intro r hr
    set q : Sph := m (T (dilation r (T f₀))) with hq
    have qF : q ∈ flankSet J₀ J₁ .redraw x₀ z t := by
      refine Or.inl (Or.inr ?_)
      rw [closing₀]
      exact Or.inl (mem_image_of_mem m (Or.inr ⟨⟨r, hr.1.le, hr.2⟩, rfl⟩))
    have e : h q = pt ((r : ℂ) * ((c : ℂ) * v)) := by
      have e1 : T q = pt ((r : ℂ) * v) := by
        rw [hq, Tm, TT, ← dil_pt, ← ev, Tm, ← dil_comp, ← dil_comp, mul_comm]
      show T (g q) = _
      rw [Tg, e1, dil_pt]
      congr 1
      ring
    exact e ▸ Coff q qF
  have deep' : ∀ ρ' ∈ Ioo (0 : ℝ) (c * ρ₀), pt ((ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ C := by
    intro ρ' hρ'
    have hr : ρ' / c ∈ Ioo (0 : ℝ) ρ₀ :=
      ⟨div_pos hρ'.1 c0, (div_lt_iff₀ c0).2 (by rw [mul_comm]; exact hρ'.2)⟩
    refine ⟨_, deep _ hr, ?_⟩
    show T (g (T (pt _))) = _
    rw [Tg, TT, dil_pt]
    congr 1
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
    push_cast
    field_simp
  have joined : JoinedIn (h '' F) (pt ((c : ℂ) * v)) (h p₀) := v' ▸ path.map hc.continuousOn
  have hp₀' : h p₀ ∉ half := fun hn => hp₀ ((dil_mem_half (Real.exp_pos _) _).1 ((turn_half_iff _ _).1 hn))
  have main := FlankNeg.far_side v'0 hp₀' joined h0A Cpre Ch CA Cs θpos.1 (v'a ▸ θpos.2) (mul_pos c0 ρ₀0) deep'
  filter_upwards [main] with r hr hcl
  refine hr ?_
  have := image_closure_subset_closure_image Tc (mem_image_of_mem T hcl)
  rwa [TT] at this

end Choice

end IGBlueprint.Lib.N11_4
