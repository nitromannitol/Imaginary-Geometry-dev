import IGBlueprint.Lib.N65_2FinEmb
import IGBlueprint.Lib.N65_2FinNat
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N60_4FinLap

/-!
# Node 65.2: real points of the lap (`SheetStep`)

`chain`: `ArcStep` for two arcs, one after the other. `lap_sub`: the lap of the old path contains the points `Ph (lapAt w)`, `-1 ≤ w ≤ 0`. `tail_off`: they
are not over points of the tail, except the end. From a real point of the lap go to the opening along the lap in one of the two directions, and then
along the tail; both arcs turn less than once, and the two turns differ by one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp ph Ph wp_cont wp_inj wp_ne wp_wc wc_wp wc_im wp_closure cover_wp ph_im ph_cont Ph_cont Ph_ne)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N60_4Fin (join_split part_tr part_start part_finish)

/-- **Two arcs, one after the other.** -/
theorem chain {f g : ℝ → ℂ} {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c e))
    (hfi : ∀ t ∈ Icc a b, 0 ≤ (f t).im) (hgi : ∀ t ∈ Icc c e, 0 ≤ (g t).im) (hm : f b = g c)
    (hf1 : InjOn (fun t => Complex.exp (Complex.I * f t)) (Icc a b)) (hg1 : InjOn (fun t => Complex.exp (Complex.I * g t)) (Icc c e))
    (hd : ∀ s ∈ Icc a b, ∀ t ∈ Icc c e, Complex.exp (Complex.I * f s) = Complex.exp (Complex.I * g t) → s = b)
    (h0 : (f a).im = 0) (h1 : (g e).im = 0) : |(g e).re - (f a).re| < 2 * π := by
  set P : ℝ → ℂ := fun s => if s ≤ b then f s else g (s - b + c) with hP
  have hm2 : ∀ s, b ≤ s → s ≤ b + (e - c) → s - b + c ∈ Icc c e := fun s h h' => ⟨by linarith, by linarith⟩
  have p1 : ∀ s, s ≤ b → P s = f s := fun s h => ite_eq_left h
  have p2 : ∀ s, b ≤ s → P s = g (s - b + c) := fun s h => by
    rcases h.eq_or_lt with h' | h'
    · rw [p1 s h'.symm.le, ← h', sub_self, zero_add, hm]
    · exact ite_eq_right (not_le.2 h')
  have hI : Icc a (b + (e - c)) = Icc a b ∪ Icc b (b + (e - c)) := (Icc_union_Icc_eq_Icc hab (by linarith)).symm
  have key := arcStep P a (b + (e - c)) (by linarith) (by
    rw [hI]
    refine ContinuousOn.union_of_isClosed (hf.congr fun s hs => p1 s hs.2) ?_ isClosed_Icc isClosed_Icc
    exact (hg.comp (f := fun s => s - b + c) (by fun_prop) fun s hs => hm2 s hs.1 hs.2).congr fun s hs => p2 s hs.1) (fun s hs => by
      rcases le_total s b with h | h
      · rw [p1 s h]; exact hfi s ⟨hs.1, h⟩
      · rw [p2 s h]; exact hgi _ (hm2 s h hs.2)) (by
      have cross : ∀ s ∈ Icc a (b + (e - c)), ∀ s' ∈ Icc a (b + (e - c)), s ≤ b → b < s' →
          Complex.exp (Complex.I * P s) = Complex.exp (Complex.I * P s') → s = s' := fun s hs s' hs' h h' e1 => by
        rw [p1 s h, p2 s' h'.le] at e1
        have h2 := hd s ⟨hs.1, h⟩ _ (hm2 s' h'.le hs'.2) e1
        subst h2
        rw [hm] at e1
        have h3 := hg1 ⟨le_rfl, hce⟩ (hm2 s' h'.le hs'.2) e1
        linarith
      intro s hs s' hs' e1
      rcases le_or_gt s b with h | h <;> rcases le_or_gt s' b with h' | h'
      · simp only [p1 s h, p1 s' h'] at e1
        exact hf1 ⟨hs.1, h⟩ ⟨hs'.1, h'⟩ e1
      · exact cross s hs s' hs' h h' e1
      · exact (cross s' hs' s hs h' h e1.symm).symm
      · simp only [p2 s h.le, p2 s' h'.le] at e1
        have := hg1 (hm2 s h.le hs.2) (hm2 s' h'.le hs'.2) e1
        linarith) (by rw [p1 a hab]; exact h0) (by rw [p2 _ (by linarith)]; simpa using h1)
  rw [p1 a hab, p2 _ (by linarith), show b + (e - c) - b + c = e by ring] at key
  exact key

section Good

variable {d : Fusion} (h : Good d)
include h

/-- The logarithmic coordinate of the inclusion of `lapAt w`. -/
def gg (d : Fusion) (w : ℝ) : ℂ := ph (Fusion.r d).W (Fusion.time d) ((Fusion.side d).sign * (2 * π * w) : ℝ)

theorem Good.gg_cont : Continuous (gg d) := by
  rw [← continuousOn_univ]
  refine ContinuousOn.comp (ph_cont h.run.gen) (by fun_prop) fun w _ => ?_
  show 0 ≤ (((_ : ℝ) : ℂ)).im
  simp

theorem Good.gg_im (w : ℝ) : 0 ≤ (gg d w).im := ph_im h.run.gen (by simp)

theorem Good.gg_shift (w : ℝ) : gg d (w + 1) = gg d w + (Fusion.side d).sign * (2 * π) := by
  have h1 : ∃ n : ℤ, ((Fusion.side d).sign : ℝ) = n := by
    cases Fusion.side d with
    | left => exact ⟨-1, by norm_num [Side.sign]⟩
    | right => exact ⟨1, by norm_num [Side.sign]⟩
  obtain ⟨n, hn⟩ := h1
  unfold gg
  rw [show ((((Fusion.side d).sign * (2 * π * (w + 1)) : ℝ)) : ℂ) = (((Fusion.side d).sign * (2 * π * w) : ℝ) : ℂ) + 2 * π * n by rw [hn]; push_cast; ring,
    h.ph_shift, hn]
  push_cast; ring

/-- Points of less than one turn have different images. -/
theorem Good.gg_inj {w w' : ℝ} (hw : |w - w'| < 1) (e : Complex.exp (Complex.I * gg d w) = Complex.exp (Complex.I * gg d w')) : w = w' := by
  have h1 : coverIn d.u (wp (gg d w)) = coverIn d.u (wp (gg d w')) := by
    show diskToHalf d.u (coverDisk d.u _) = diskToHalf d.u (coverDisk d.u _)
    rw [cover_wp, cover_wp, e]
  have hi : ∀ x : ℝ, 0 ≤ (((Fusion.side d).sign * (2 * π * x) : ℝ) : ℂ).im := fun x => by simp
  unfold gg at h1
  rw [h.square (hi w), h.square (hi w')] at h1
  obtain ⟨n, hn⟩ := fibre I_mem (wp_ne _) (wp_ne _) (h.inj (out_half (wp_closure (hi w))) (out_half (wp_closure (hi w'))) h1)
  rw [wc_wp, wc_wp] at hn
  have h2 : (Fusion.side d).sign * (2 * π * w) = (Fusion.side d).sign * (2 * π * w') + 2 * π * n := by exact_mod_cast hn
  have h3 : (Fusion.side d).sign * (w - w') = n := by
    have := Real.two_pi_pos
    have h4 : (2 * π) * ((Fusion.side d).sign * (w - w')) = 2 * π * n := by linear_combination h2
    exact mul_left_cancel₀ this.ne' h4
  have h5 : |((n : ℤ) : ℝ)| < 1 := by
    rw [← h3, abs_mul]
    cases Fusion.side d with
    | left => simpa [Side.sign] using hw
    | right => simpa [Side.sign] using hw
  have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  rw [h6] at h3
  have h7 : ((Fusion.side d).sign : ℝ) ≠ 0 := by cases Fusion.side d <;> norm_num [Side.sign]
  have := (mul_eq_zero.1 (h3.trans (by norm_num))).resolve_left h7
  linarith

theorem Good.gg_zero : wp (gg d 0) = rPlus d := by
  obtain ⟨p, -, -, -, e, -⟩ := h.turn
  rw [e, spot_wp, ← h.ph_zero]; unfold gg; simp

theorem Good.gg_neg_one : wp (gg d (-1)) = rMinus d := by
  obtain ⟨p, -, -, e, -, e3⟩ := h.turn
  have h1 := h.gg_shift (-1)
  have h2 : gg d 0 = radialCoverTip (Fusion.r d).W (Fusion.time d) - radialCoverTip (Fusion.r d).W 0 := by rw [← h.ph_zero]; unfold gg; simp
  rw [show (-1 : ℝ) + 1 = 0 by norm_num, h2, e3] at h1
  rw [e, spot_wp]
  congr 1; linear_combination -h1

theorem Good.gg_Ph (w : ℝ) : Ph (Fusion.r d).W (Fusion.time d) (wp (((Fusion.side d).sign * (2 * π * w) : ℝ) : ℂ)) = wp (gg d w) := by
  unfold Ph; rw [ite_eq_right (wp_ne _), wc_wp]; rfl

/-- **The lap contains the images of `lapAt w`.** -/
theorem Good.lap_sub {I : Curve} (h0 : I.start = rPlus d) (h1 : I.finish = rMinus d) (hΓ : I.trace ⊆ Γ d) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 0) :
    wp (gg d w) ∈ I.trace := by
  set Φ := Ph (Fusion.r d).W (Fusion.time d) with hΦ
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hc := Ph_cont h.run.gen (T := Fusion.time d)
  have hi := h.Ph_injOn
  have hfr : ∀ y ∈ I.trace, ∃ x ∈ closure half, x ≠ pt 0 ∧ (wc x).im = 0 ∧ Φ x = y := fun y hy => by
    have h2 := hΓ hy
    rw [← h.Ph_front] at h2
    obtain ⟨x, ⟨hx, hx0⟩, e⟩ := h2
    rw [N17_2Far.isOpen_half.frontier_eq] at hx
    exact ⟨x, hx.1, hx0, N57_2Fin.real_of hx.1 hx.2 hx0, e⟩
  have hinv : ∀ x ∈ closure half, InverseOn Φ (closure half) (Φ x) = x := fun x hx => by
    obtain ⟨a1, a2⟩ := N14_1.inverseOn_spec (mem_image_of_mem Φ hx)
    exact hi a1 hx a2
  have hgc : ContinuousOn (fun y => (wc (InverseOn Φ (closure half) y)).re) I.trace := fun y hy => by
    obtain ⟨x, hx, hx0, -, e⟩ := hfr y hy
    have h2 := N14_1.continuousOn_inverseOn hK hc hi y (e ▸ mem_image_of_mem Φ hx)
    have h3 : ContinuousAt wc (InverseOn Φ (closure half) y) := by rw [← e, hinv x hx]; exact continuousAt_wc hx0
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (h3.comp_continuousWithinAt (h2.mono fun z hz => by
      obtain ⟨x', hx', -, -, e'⟩ := hfr z hz; exact ⟨x', hx', e'⟩))
  have hval : ∀ v : ℝ, (wc (InverseOn Φ (closure half) (wp (gg d v)))).re = (Fusion.side d).sign * (2 * π * v) := fun v => by
    rw [← h.gg_Ph, hinv _ (wp_closure (by simp)), wc_wp, Complex.ofReal_re]
  have hconn := ((isPreconnected_Icc.image I.run (N17_2Window.continuous_run I).continuousOn).image _ hgc).ordConnected
  have m0 : (Fusion.side d).sign * (2 * π * 0) ∈ (fun y => (wc (InverseOn Φ (closure half) y)).re) '' I.trace :=
    ⟨rPlus d, by rw [← h0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [← h.gg_zero]; exact hval 0⟩
  have m1 : (Fusion.side d).sign * (2 * π * (-1)) ∈ (fun y => (wc (InverseOn Φ (closure half) y)).re) '' I.trace :=
    ⟨rMinus d, by rw [← h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by rw [← h.gg_neg_one]; exact hval (-1)⟩
  have hmem : (Fusion.side d).sign * (2 * π * w) ∈ (fun y => (wc (InverseOn Φ (closure half) y)).re) '' I.trace := by
    have hpi := Real.pi_pos
    refine hconn.uIcc_subset m1 m0 ?_
    rw [mem_uIcc]
    cases Fusion.side d <;> simp only [Side.sign]
    · right; constructor <;> nlinarith [hw.1, hw.2]
    · left; constructor <;> nlinarith [hw.1, hw.2]
  obtain ⟨y, hy, e⟩ := hmem
  obtain ⟨x, hx, hx0, him, e'⟩ := hfr y hy
  have e2 : (wc x).re = (Fusion.side d).sign * (2 * π * w) := by rw [← e, ← e']; simp only [hinv x hx]
  have e3 : wc x = (((Fusion.side d).sign * (2 * π * w) : ℝ) : ℂ) := Complex.ext (by rw [e2, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
  rw [← h.gg_Ph, ← e3, wp_wc hx0]
  show Φ x ∈ I.trace
  rw [e']; exact hy

end Good

theorem sheetStep : SheetStep := by
  intro d I Tl h hF hlap hinj
  obtain ⟨⟨hone, henc, hends, -⟩, -, i0, i1, t0, t1, -, hJ, hIs, htr⟩ := hlap
  set J := oldBanks d (Fusion.side d) with hJd
  have hp := N47_2Fin.pre_of_ordered henc.1
  have hJs : J.Simple := (hp.walk _).1
  have hsub : J.trace ⊆ (old d).trace :=
    (show J.trace ⊆ (oldBanks d).rim by rw [hJd]; cases Fusion.side d; exacts [subset_union_left, subset_union_right]).trans (N47_2Fin.rim_trace hp)
  -- the points of the path
  have hpts : ∀ v ∈ Icc (0 : ℝ) 1, J.run v ≠ pt 0 ∧ 0 ≤ (wc (J.run v)).im := fun v hv => by
    obtain ⟨τ, -, e⟩ := arc_spots h hF le_rfl (hsub ⟨v, hv, rfl⟩)
    rw [e, spot_wp]
    refine ⟨wp_ne _, ?_⟩
    rw [wc_wp, h.start', Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact N23_1.radialCoverTip_im_nonneg h.run.gen.cont (h.run.gen.gen0 _)
  obtain ⟨θ, hθ, j1, j2⟩ := join_split (i1.trans t0.symm)
  rw [← hJ] at j1 j2
  have hIt : I.trace = J.run '' Icc 0 θ := by rw [← j1]; exact part_tr J le_rfl hθ.1 hθ.2
  have r0 : J.run 0 = wp (gg d 0) := by rw [h.gg_zero, ← i0, ← j1, part_start]
  have rθ : J.run θ = wp (gg d (-1)) := by rw [h.gg_neg_one, ← i1, ← j1, part_finish]
  have r1 : J.run 1 = pole := by rw [← t1, ← j2, part_finish]
  have hexp : ∀ v ∈ Icc (0 : ℝ) 1, ∀ ζ : ℂ, Complex.exp (Complex.I * ζ) = Complex.exp (Complex.I * wc (J.run v)) →
      coverDisk d.u (wp ζ) = coverDisk d.u (J.run v) := fun v hv ζ e => by
    conv_rhs => rw [← wp_wc (hpts v hv).1]
    rw [cover_wp, cover_wp, e]
  have hin : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ v' ∈ Ioc (0 : ℝ) 1, coverDisk d.u (J.run v) = coverDisk d.u (J.run v') → v = v' := fun v hv v' hv' e => by
    have hm : min v v' / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by have := lt_min hv.1 hv'.1; linarith, by have := min_le_left v v'; linarith [hv.1, hv.2]⟩
    have h2 := lt_min hv.1 hv'.1
    have h3 := part_tr J hm.1.le hm.2.le le_rfl
    refine hJs ⟨hv.1.le, hv.2⟩ ⟨hv'.1.le, hv'.2⟩ (hinj _ hm ?_ ?_ e) <;> rw [h3]
    · exact ⟨v, ⟨by have := min_le_left v v'; linarith, hv.2⟩, rfl⟩
    · exact ⟨v', ⟨by have := min_le_right v v'; linarith, hv'.2⟩, rfl⟩
  have hθ0 : 0 < θ := hθ.1.lt_of_ne fun e => by
    have h2 : gg d 0 = gg d (-1) := wp_inj (by rw [← r0, ← rθ, ← e])
    have h3 := h.gg_shift (-1)
    rw [show (-1 : ℝ) + 1 = 0 by norm_num, h2] at h3
    have h4 : ((Fusion.side d).sign : ℂ) * (2 * π) = 0 := by linear_combination -h3
    have := Real.pi_pos
    cases hs : Fusion.side d <;> simp [hs, Side.sign, Real.pi_ne_zero] at h4
  -- the lap is not over the tail
  have off : ∀ w ∈ Ico (-1 : ℝ) 0, ∀ v ∈ Icc θ 1, Complex.exp (Complex.I * gg d w) = Complex.exp (Complex.I * wc (J.run v)) → w = -1 := by
    intro w hw v hv e
    have h2 := h.lap_sub i0 i1 (htr ▸ inter_subset_right) ⟨hw.1, hw.2.le⟩
    rw [hIt] at h2
    obtain ⟨v', hv', e'⟩ := h2
    have hv0 : 0 < v' := hv'.1.lt_of_ne fun e2 => by
      rw [← e2, r0] at e'
      have h3 := h.gg_inj (w := 0) (w' := w)
      rcases hw.1.eq_or_lt with h4 | h4
      · rw [← h4] at e'
        rw [← r0, ← rθ] at e'
        exact hθ0.ne (hJs ⟨le_rfl, zero_le_one⟩ hθ e')
      · exact hw.2.ne' (h3 (by rw [zero_sub, abs_neg, abs_lt]; constructor <;> linarith [hw.2]) (by rw [wp_inj e']))
    have h3 := hin v' ⟨hv0, hv'.2.trans hθ.2⟩ v ⟨hθ0.trans_le hv.1, hv.2⟩ (by rw [e']; exact hexp v ⟨hθ.1.trans hv.1, hv.2⟩ _ e)
    have h4 : v' = θ := le_antisymm hv'.2 (h3 ▸ hv.1)
    rw [h4, rθ] at e'
    exact (h.gg_inj (by rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]) (by rw [wp_inj e'])).symm
  -- the tail
  have hθI : Icc θ 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hθ.1
  have hgc : ContinuousOn (fun v => wc (J.run v)) (Icc θ 1) := fun v hv =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (hpts v (hθI hv)).1) (N17_2Window.continuous_run J).continuousWithinAt
  have hgi : InjOn (fun v => Complex.exp (Complex.I * wc (J.run v))) (Icc θ 1) := fun v hv v' hv' e =>
    hin v ⟨hθ0.trans_le hv.1, hv.2⟩ v' ⟨hθ0.trans_le hv'.1, hv'.2⟩ (by
      have := hexp v' (hθI hv') _ e
      rwa [wp_wc (hpts v (hθI hv)).1] at this)
  have hg1 : wc (J.run 1) = 0 := by rw [r1, N59_2Fin.wc_pole]
  have hgθ : wc (J.run θ) = gg d (-1) := by rw [rθ, wc_wp]
  have hg01 : gg d 0 = gg d (-1) + (Fusion.side d).sign * (2 * π) := by rw [← h.gg_shift]; norm_num
  have hsign : (Fusion.side d).sign = 1 ∨ (Fusion.side d).sign = -1 := by cases Fusion.side d <;> simp [Side.sign]
  constructor
  · intro w hw him
    have him : (gg d w).im = 0 := him
    show (Fusion.side d).sign * (gg d w).re ∈ Ioo 0 (2 * π)
    -- along the lap forwards
    have a1 := chain (f := fun s => gg d (-s)) (g := fun v => wc (J.run v)) (a := -w) (b := 1) (by linarith [hw.1]) hθ.2
      (h.gg_cont.comp continuous_neg).continuousOn hgc (fun s _ => h.gg_im _) (fun v hv => (hpts v (hθI hv)).2) hgθ.symm
      (fun s hs s' hs' e => neg_injective (h.gg_inj (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hw.2]) e)) hgi
      (fun s hs v hv e => by
        have := off (-s) ⟨by linarith [hs.2], by linarith [hs.1, hw.2]⟩ v hv e
        linarith) (by simpa using him) (by simp only [hg1]; exact Complex.zero_im)
    -- backwards, and one turn
    have hper : ∀ s, Complex.exp (Complex.I * (gg d s - (Fusion.side d).sign * (2 * π))) = Complex.exp (Complex.I * gg d s) := fun s => by
      rcases hsign with e | e <;> rw [e]
      · rw [show Complex.I * (gg d s - ((1 : ℝ) : ℂ) * (2 * π)) = Complex.I * gg d s - 2 * π * Complex.I by push_cast; ring, Complex.exp_periodic.sub_eq]
      · rw [show Complex.I * (gg d s - ((-1 : ℝ) : ℂ) * (2 * π)) = Complex.I * gg d s + 2 * π * Complex.I by push_cast; ring, Complex.exp_periodic]
    have a2 := chain (f := fun s => gg d s - (Fusion.side d).sign * (2 * π)) (g := fun v => wc (J.run v)) (a := w) (b := 0) hw.2.le hθ.2
      (h.gg_cont.sub continuous_const).continuousOn hgc (fun s _ => by
        have := h.gg_im s
        rw [Complex.sub_im, show ((Fusion.side d).sign : ℂ) * (2 * π) = (((Fusion.side d).sign * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im, sub_zero]
        exact this) (fun v hv => (hpts v (hθI hv)).2) (by simp only [hgθ, hg01]; ring)
      (fun s hs s' hs' e => by
        simp only [hper] at e
        exact h.gg_inj (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hw.1]) e) hgi
      (fun s hs v hv e => by
        rw [hper] at e
        by_contra hne
        have := off s ⟨by linarith [hs.1, hw.1], lt_of_le_of_ne hs.2 hne⟩ v hv e
        linarith [hs.1, hw.1]) (by
          rw [Complex.sub_im, show ((Fusion.side d).sign : ℂ) * (2 * π) = (((Fusion.side d).sign * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im,
            sub_zero]; exact him) (by simp only [hg1]; exact Complex.zero_im)
    simp only [hg1, Complex.zero_re, neg_neg] at a1 a2
    rw [Complex.sub_re, show ((Fusion.side d).sign : ℂ) * (2 * π) = (((Fusion.side d).sign * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at a2
    rw [abs_lt] at a1 a2
    rcases hsign with e | e <;> rw [e] at a2 ⊢ <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro w hw w' hw' hlt him him'
    have him : (gg d w).im = 0 := him
    have him' : (gg d w').im = 0 := him'
    show (Fusion.side d).sign * (gg d w').re < (Fusion.side d).sign * (gg d w).re
    have e1 : (gg d (w' + 1)).re = (gg d w').re + (Fusion.side d).sign * (2 * π) ∧ (gg d (w' + 1)).im = 0 := by
      rw [h.gg_shift, show ((Fusion.side d).sign : ℂ) * (2 * π) = (((Fusion.side d).sign * (2 * π) : ℝ) : ℂ) by push_cast; ring]
      exact ⟨by rw [Complex.add_re, Complex.ofReal_re], by rw [Complex.add_im, Complex.ofReal_im, him', add_zero]⟩
    have a1 := arcStep (gg d) w (w' + 1) (by linarith [hw.2, hw'.1]) h.gg_cont.continuousOn (fun s _ => h.gg_im s)
      (fun s hs s' hs' e => h.gg_inj (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]) e) him e1.2
    rw [e1.1, abs_lt] at a1
    rcases hsign with e | e <;> rw [e] at a1 ⊢ <;> linarith [a1.1, a1.2]

end IGBlueprint.Lib.N65_2Fin
