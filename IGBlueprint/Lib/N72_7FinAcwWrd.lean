import IGBlueprint.Lib.N72_7FinAcfAng
import IGBlueprint.Lib.N72_2FinFoW

/-!
# Node 72.7, `WordStep`: the words

`word_far`: all marks of the far chord are on the right, at the points `px v`. `ws_eq`: the word after the change of the target, if all marks are on the right and before the target.
`ws_legal`: it is legal. `wf_eq`: the word of the chord to `y` in sines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (ze ze_im)

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord}

/-! ### The far chord -/

theorem f_px {v : ℝ} (h2 : Real.sin ((b.w + e - v) / 2) ≠ 0) (h3 : Real.sin (e / 2) ≠ 0) : (opb b e).f (px v e b.w) = cis v := by
  have ps := px_sub (y := v) (e := e) (w := b.w) h2
  have pt' := px_star (y := v) (e := e) (w := b.w) h2
  have hr : (((Real.sin (e / 2) / Real.sin ((b.w + e - v) / 2) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero h3 h2)
  have n2 : ((px v e b.w : ℝ) : ℂ) - star (ze e) ≠ 0 := by rw [pt']; exact mul_ne_zero (cis_ne _) hr
  have k1 : cis (b.w + e) * (((px v e b.w : ℝ) : ℂ) - ze e) = cis v * (((px v e b.w : ℝ) : ℂ) - star (ze e)) := by
    rw [ps, pt', ← mul_assoc, ← mul_assoc, cis_mul, cis_mul]
    congr 2; ring
  show (opb b e).poleImage * _ / _ = _
  rw [pole_opb]
  exact (div_eq_iff n2).2 k1

theorem piv_far (h0 : 0 < ρ) (h : Far p y ρ e b) : (opb b e).pivot = e := by
  obtain ⟨⟨k1, k2⟩, k3⟩ := N24_1Fin.pivot_spec (opb b e) (far_im h0 h)
  have he : 0 < e := by linarith [h.lo, h.wd.gap]
  rw [pole_opb] at k3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp ((N24_1Fin.th0 (opb b e) : ℝ) * Complex.I) = Complex.exp (((b.w + e : ℝ) : ℂ) * Complex.I) from k3)
  have h1 : (b.w + (opb b e).pivot) = b.w + e + n * (2 * π) := by
    have h2 := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    rw [show (n : ℂ) * (2 * π * Complex.I) = ((n * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    exact h2
  have h3 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have a2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, h.hi]
    have b1 : n < 1 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  rw [h3] at h1; push_cast at h1; linarith

/-- The sines at a mark. -/
theorem mark_sin (h0 : 0 < ρ) (h : Far p y ρ e b) (i : b.Idx) :
    0 < Real.sin ((b.v i - b.w) / 2) ∧ 0 < Real.sin ((b.w + e - b.v i) / 2) ∧ 0 < Real.sin ((y - b.v i) / 2) := by
  have a1 := h.wd.lo i
  have a2 := h.wd.hi i
  have a3 := h.lo
  have a4 := h.hi
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

theorem gap_far (h : Far p y ρ e b) (i : b.Idx) : b.gap i = b.v i - b.w := by
  unfold CircleWord.gap CircleWord.offset; rw [h.wd.trn i]; simp

theorem word_far (h0 : 0 < ρ) (h : Far p y ρ e b) : (opb b e).word = ⟨[], List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i)⟩ := by
  have hz := far_im h0 h
  have hg : ∀ i : b.Idx, b.gap i < (opb b e).pivot := fun i => by
    rw [piv_far h0 h, gap_far h]; linarith [h.wd.hi i, h.lo]
  have hl : ∀ i : b.Idx, (opb b e).location i = px (b.v i) e b.w := fun i => by
    show ((opb b e).inv (cis (b.v i))).re = _
    rw [← f_px (mark_sin h0 h i).2.1.ne' (h.sins h0).2.2.ne', N24_1Fin.inv_f hz (by simp), Complex.ofReal_re]
  unfold Opening.word
  show Word.mk (((List.ofFn fun i : b.Idx => i).reverse.filter fun i => decide ((opb b e).pivot < b.gap i)).map fun i => ((opb b e).location i, b.ρ i))
    (((List.ofFn fun i : b.Idx => i).filter fun i => decide (b.gap i < (opb b e).pivot)).map fun i => ((opb b e).location i, b.ρ i)) = _
  rw [List.filter_eq_nil_iff.2 fun i _ => by simpa using (hg i).le, List.filter_eq_self.2 fun i _ => by simpa using hg i]
  refine congrArg (Word.mk []) (List.map_ofFn.trans (congrArg List.ofFn (funext fun i => ?_)))
  exact Prod.ext (hl i) rfl

/-- A mark lies before the target. -/
theorem px_diff (h0 : 0 < ρ) (h : Far p y ρ e b) (i : b.Idx) : px y e b.w - px (b.v i) e b.w =
    Real.sin (e / 2) * Real.sin ((y - b.v i) / 2) / (Real.sin ((b.w + e - y) / 2) * Real.sin ((b.w + e - b.v i) / 2)) := by
  have s1 := (h.sins h0).2.1.ne'
  have s2 := (mark_sin h0 h i).2.1.ne'
  unfold px
  rw [div_sub_div _ _ s1 s2]
  congr 1
  rw [show (b.w + e - b.v i) / 2 = e / 2 - (b.v i - b.w) / 2 by ring, show (b.w + e - y) / 2 = e / 2 - (y - b.w) / 2 by ring,
    show (y - b.v i) / 2 = (y - b.w) / 2 - (b.v i - b.w) / 2 by ring]
  simp only [Real.sin_sub]; ring

theorem px_mark (h0 : 0 < ρ) (h : Far p y ρ e b) (i : b.Idx) : 0 < px (b.v i) e b.w ∧ px (b.v i) e b.w < px y e b.w := by
  obtain ⟨m1, m2, m3⟩ := mark_sin h0 h i
  obtain ⟨-, s2, s3⟩ := h.sins h0
  refine ⟨div_pos m1 m2, sub_pos.1 ?_⟩
  rw [px_diff h0 h i]; positivity

/-! ### The change of the target -/

theorem ws_eq {K x c : ℝ} {w : Word} (hx : 0 < x) (hl : w.left = []) (hr : ∀ m ∈ w.right, m.1 < x) :
    ws K x c w = ⟨[(c⁻¹ * -x, K - 6 - w.total .right)], w.right.map fun m => (c⁻¹ * (x * m.1 / (x - m.1)), m.2)⟩ := by
  have h1 : w.total .left = 0 := by rw [N7_1H.total_eq]; show (w.left.map Prod.snd).sum = 0; rw [hl]; rfl
  unfold ws Word.retarget
  rw [ite_eq_left hx]
  unfold Word.positiveTarget N61_1.wdil Word.balance
  simp only [hl, h1, sub_zero, List.map_nil, List.nil_append]
  rw [List.filter_eq_nil_iff.2 fun m hm => by simpa using (hr m hm).le, List.filter_eq_self.2 fun m hm => by simpa using hr m hm]
  simp only [List.reverse_nil, List.map_nil, List.append_nil, List.map_cons, List.map_map]
  rfl

/-- **The change keeps the word legal.** -/
theorem ws_legal {K x c : ℝ} {w : Word} (hx : 0 < x) (hc : 0 < c) (hw : w.legal) (hl : w.left = []) (hr : ∀ m ∈ w.right, 0 ≤ m.1 ∧ m.1 < x)
    (ht : -2 < K - 6 - w.total .right) : (ws K x c w).legal := by
  refine ⟨N61_1.ordered_wdil (inv_pos.2 hc) (N56_9Fin.retarget_ordered hw.1 K hx.ne'), fun s r h0 => ?_⟩
  rw [N61_1.cum_eq, ws_eq hx hl fun m hm => (hr m hm).2]
  cases s
  · show -2 < (([(c⁻¹ * -x, K - 6 - w.total .right)] : Marks).map fun m => if |m.1| ≤ r then m.2 else 0).sum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs
    exacts [ht, by norm_num]
  · show -2 < ((w.right.map fun m => (c⁻¹ * (x * m.1 / (x - m.1)), m.2)).map fun m => if |m.1| ≤ r then m.2 else 0).sum
    have h2 : 0 < x + c * r := by positivity
    have h1 := hw.2 .right (x * (c * r) / (x + c * r)) (by positivity)
    rw [N61_1.cum_eq] at h1
    refine lt_of_lt_of_eq h1 ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    obtain ⟨m0, m1⟩ := hr m hm
    have m2 : 0 < x - m.1 := by linarith
    refine if_congr ?_ rfl rfl
    show |m.1| ≤ _ ↔ |c⁻¹ * (x * m.1 / (x - m.1))| ≤ r
    rw [abs_of_nonneg m0, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hc, div_le_iff₀ m2, le_div_iff₀ h2]
    constructor <;> intro h <;> nlinarith

/-- The place of a mark in the chord to `y`. -/
def qv (y w v : ℝ) : ℝ := Real.sin ((v - w) / 2) / (Real.sin ((y - w) / 2) * Real.sin ((y - v) / 2))

theorem tot_far (h0 : 0 < ρ) (h : Far p y ρ e b) : (opb b e).word.total .right = p.c := by
  rw [N7_1H.total_eq, word_far h0 h, ← h.wd.tot]
  show ((List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i)).map Prod.snd).sum = _
  rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem wf_eq (h0 : 0 < ρ) (h : Far p y ρ e b) : wf p.K y e b =
    ⟨[(-(Real.sin (e / 2) / (Real.sin ((y - b.w) / 2) * Real.sin ((b.w + e - y) / 2))), p.K - 6 - p.c)], List.ofFn fun i : b.Idx => (qv y b.w (b.v i), b.ρ i)⟩ := by
  obtain ⟨s1, s2, s3⟩ := h.sins h0
  have hr : ∀ m ∈ (opb b e).word.right, m.1 < px y e b.w := by
    rw [word_far h0 h]; intro m hm
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
    exact (px_mark h0 h i).2
  unfold wf
  rw [ws_eq (h.px_pos h0) (by rw [word_far h0 h]) hr, tot_far h0 h, word_far h0 h, List.map_ofFn]
  congr 1
  · congr 2
    unfold px pc; field_simp
  · congr 1
    funext i
    obtain ⟨m1, m2, m3⟩ := mark_sin h0 h i
    refine Prod.ext ?_ rfl
    show (pc y e b.w)⁻¹ * (px y e b.w * px (b.v i) e b.w / (px y e b.w - px (b.v i) e b.w)) = _
    rw [px_diff h0 h i]
    unfold px pc qv; field_simp

/-- **Both words are legal.** -/
theorem legal_far (hK : 4 < p.K) (hc : p.c < avoid p.K) (h0 : 0 < ρ) (h : Far p y ρ e b) : (opb b e).word.legal ∧ (wf p.K y e b).legal := by
  have hz := far_im h0 h
  have hm : ∀ i, cis (b.v i) ≠ (opb b e).poleImage := fun i => by
    rw [← f_px (mark_sin h0 h i).2.1.ne' (h.sins h0).2.2.ne']; exact N24_1Fin.f_ne_pole hz (by simp)
  have h1 : (opb b e).word.legal := N72_2Fin.Fo.word_legal hz hm h.wd.legal
  refine ⟨h1, ws_legal (h.px_pos h0) (h.pc_pos h0) h1 (by rw [word_far h0 h]) ?_ (by rw [tot_far h0 h]; unfold avoid at hc; linarith)⟩
  rw [word_far h0 h]; intro m hm
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
  exact ⟨(px_mark h0 h i).1.le, (px_mark h0 h i).2⟩

end IGBlueprint.Lib.N72_7Fin.Acn
