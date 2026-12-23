import IGBlueprint.Lib.N72_7FinCccFld
import IGBlueprint.Lib.N72_7FinAcw

/-!
# Node 72.7, `CcpCut`: the word of the chord to the last mark

The target `A` can carry marks. They are dropped by the change of the target, so the value on the left side of `A` is not `beta` but `beta` with the weights at `A`.
`word_cor`: the word of the chord by way of the far point. `legal_cor`: it is legal. `clean_cor`: it has the data of the corner. (ADAPTED from `N72_7FinAcwWrd`, `N72_7FinAcwCln`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_7Fin.Acn hiding mu_sign
open IGBlueprint.Lib.N72_7Fin.Ccf (mo mo_real)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real)

variable {p : ConeProfile} {A ρ e h : ℝ} {b : CircleWord}

/-- The weight at the target. -/
def cS (A : ℝ) (b : CircleWord) : ℝ := ∑ i, if b.v i = A then b.ρ i else 0

theorem sins (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : 0 < Real.sin ((A - b.w) / 2) ∧ 0 < Real.sin ((b.w + e - A) / 2) ∧ 0 < Real.sin (e / 2) := by
  have h1 := (dum_far hp h0 h).sins h0
  exact h1

theorem px_pos (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : 0 < px A e b.w := by have h1 := (dum_far hp h0 h).px_pos h0; exact h1

theorem pc_pos (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : 0 < pc A e b.w := by have h1 := (dum_far hp h0 h).pc_pos h0; exact h1

theorem cfar_im (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : 0 < (opb b e).z.im := by have h1 := far_im h0 (dum_far hp h0 h); exact h1

theorem CFar.le (h0 : 0 < ρ) (h : CFar p A ρ e b) (i : b.Idx) : b.v i ≤ A := by rcases h.wd.mark i with h | h <;> linarith

theorem CFar.ne_iff (h0 : 0 < ρ) (h : CFar p A ρ e b) (i : b.Idx) : b.v i < A ↔ b.v i ≠ A := ⟨fun h => h.ne, fun hn => by
  rcases h.wd.mark i with h | h
  · exact absurd h hn
  · linarith⟩

theorem msin (h0 : 0 < ρ) (h : CFar p A ρ e b) (i : b.Idx) : 0 ≤ Real.sin ((b.v i - b.w) / 2) ∧ 0 < Real.sin ((b.w + e - b.v i) / 2) := by
  have a1 := h.wd.lo i
  have a2 := h.le h0 i
  have a3 := h.lo
  have a4 := h.hi
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

/-- **The word of the far chord.** -/
theorem cword_far (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : (opb b e).word = ⟨[], List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i)⟩ := by
  have hz := cfar_im hp h0 h
  have hpv : (opb b e).pivot = e := (piv_eq b (dum p A ρ b) e).trans (piv_far h0 (dum_far hp h0 h))
  have hg : ∀ i : b.Idx, b.gap i < (opb b e).pivot := fun i => by
    have e1 : b.gap i = b.v i - b.w := by unfold CircleWord.gap CircleWord.offset; rw [h.wd.trn i]; simp
    rw [hpv, e1]; linarith [h.le h0 i, h.lo]
  have hl : ∀ i : b.Idx, (opb b e).location i = px (b.v i) e b.w := fun i => by
    show ((opb b e).inv (cis (b.v i))).re = _
    rw [← f_px (msin h0 h i).2.ne' (sins hp h0 h).2.2.ne', N24_1Fin.inv_f hz (by simp), Complex.ofReal_re]
  unfold Opening.word
  show Word.mk (((List.ofFn fun i : b.Idx => i).reverse.filter fun i => decide ((opb b e).pivot < b.gap i)).map fun i => ((opb b e).location i, b.ρ i))
    (((List.ofFn fun i : b.Idx => i).filter fun i => decide (b.gap i < (opb b e).pivot)).map fun i => ((opb b e).location i, b.ρ i)) = _
  rw [List.filter_eq_nil_iff.2 fun i _ => by simpa using (hg i).le, List.filter_eq_self.2 fun i _ => by simpa using hg i]
  have e1 : (List.ofFn fun i : b.Idx => i).map (fun i : b.Idx => ((opb b e).location i, b.ρ i)) = List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i) := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp, hl]
  exact congrArg (Word.mk []) e1

/-- The difference of two places. -/
theorem cpx_diff (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) (i : b.Idx) : px A e b.w - px (b.v i) e b.w =
    Real.sin (e / 2) * Real.sin ((A - b.v i) / 2) / (Real.sin ((b.w + e - A) / 2) * Real.sin ((b.w + e - b.v i) / 2)) := by
  have s1 := (sins hp h0 h).2.1.ne'
  have s2 := (msin h0 h i).2.ne'
  unfold px
  rw [div_sub_div _ _ s1 s2]
  congr 1
  rw [show (b.w + e - b.v i) / 2 = e / 2 - (b.v i - b.w) / 2 by ring, show (b.w + e - A) / 2 = e / 2 - (A - b.w) / 2 by ring,
    show (A - b.v i) / 2 = (A - b.w) / 2 - (b.v i - b.w) / 2 by ring]
  simp only [Real.sin_sub]; ring

/-- The order of the places. -/
theorem cpx_lt (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) (i : b.Idx) : 0 ≤ px (b.v i) e b.w ∧ px (b.v i) e b.w ≤ px A e b.w ∧ (px (b.v i) e b.w < px A e b.w ↔ b.v i < A) := by
  obtain ⟨m1, m2⟩ := msin h0 h i
  obtain ⟨-, s2, s3⟩ := sins hp h0 h
  have hd := cpx_diff hp h0 h i
  have key : b.v i < A → px (b.v i) e b.w < px A e b.w := fun hv => by
    have m3 : 0 < Real.sin ((A - b.v i) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h.wd.lo i, h.wd.tip])
    refine sub_pos.1 ?_
    rw [hd]; positivity
  refine ⟨div_nonneg m1 m2.le, ?_, fun hlt => ?_, key⟩
  · rcases (h.le h0 i).eq_or_lt with hv | hv
    · rw [hv]
    · exact (key hv).le
  · refine lt_of_le_of_ne (h.le h0 i) fun hv => ?_
    rw [hv] at hlt; exact lt_irrefl _ hlt

/-! ### The change of the target -/

theorem cws_eq {K x c : ℝ} {w : Word} (hx : 0 < x) (hl : w.left = []) (hr : ∀ m ∈ w.right, m.1 ≤ x) :
    ws K x c w = ⟨[(c⁻¹ * -x, K - 6 - w.total .right)], (w.right.filter fun m => decide (m.1 < x)).map fun m => (c⁻¹ * (x * m.1 / (x - m.1)), m.2)⟩ := by
  have h1 : w.total .left = 0 := by rw [N7_1H.total_eq]; show (w.left.map Prod.snd).sum = 0; rw [hl]; rfl
  unfold ws Word.retarget
  rw [ite_eq_left hx]
  unfold Word.positiveTarget N61_1.wdil Word.balance
  simp only [hl, h1, sub_zero, List.map_nil, List.nil_append]
  rw [List.filter_eq_nil_iff.2 fun m hm => by simpa using hr m hm]
  simp only [List.reverse_nil, List.map_nil, List.append_nil, List.map_cons, List.map_map]
  rfl

theorem filter_sum {α : Type} (l : List α) (q : α → Prop) [DecidablePred q] (f : α → ℝ) : ((l.filter fun a => decide (q a)).map f).sum = (l.map fun a => if q a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp only [List.map_cons, List.sum_cons, ih, ite_eq_left h]
    · rw [List.filter_cons_of_neg (by simpa using h)]; simp only [List.map_cons, List.sum_cons, ih, ite_eq_right h, zero_add]

/-- **The change keeps the word legal.** -/
theorem cws_legal {K x c : ℝ} {w : Word} (hx : 0 < x) (hc : 0 < c) (hw : w.legal) (hl : w.left = []) (hr : ∀ m ∈ w.right, 0 ≤ m.1 ∧ m.1 ≤ x)
    (ht : -2 < K - 6 - w.total .right) : (ws K x c w).legal := by
  refine ⟨N61_1.ordered_wdil (inv_pos.2 hc) (N56_9Fin.retarget_ordered hw.1 K hx.ne'), fun s r h0 => ?_⟩
  rw [N61_1.cum_eq, cws_eq hx hl fun m hm => (hr m hm).2]
  cases s
  · show -2 < (([(c⁻¹ * -x, K - 6 - w.total .right)] : Marks).map fun m => if |m.1| ≤ r then m.2 else 0).sum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs
    exacts [ht, by norm_num]
  · show -2 < (((w.right.filter fun m => decide (m.1 < x)).map fun m => (c⁻¹ * (x * m.1 / (x - m.1)), m.2)).map fun m => if |m.1| ≤ r then m.2 else 0).sum
    have h2 : 0 < x + c * r := by positivity
    have h1 := hw.2 .right (x * (c * r) / (x + c * r)) (by positivity)
    rw [N61_1.cum_eq] at h1
    refine lt_of_lt_of_eq h1 ?_
    rw [List.map_map, filter_sum]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    obtain ⟨m0, m1⟩ := hr m hm
    show (if |m.1| ≤ _ then m.2 else 0) = if m.1 < x then (if |c⁻¹ * (x * m.1 / (x - m.1))| ≤ r then m.2 else 0) else 0
    by_cases hmx : m.1 < x
    · have m2 : 0 < x - m.1 := by linarith
      rw [ite_eq_left hmx]
      refine if_congr ?_ rfl rfl
      rw [abs_of_nonneg m0, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hc, div_le_iff₀ m2, le_div_iff₀ h2]
      constructor <;> intro h <;> nlinarith
    · rw [ite_eq_right hmx]
      refine ite_eq_right ?_
      have e1 : m.1 = x := le_antisymm m1 (not_lt.1 hmx)
      rw [e1, abs_of_pos hx, not_le, div_lt_iff₀ h2]
      nlinarith

theorem ctot_far (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : (opb b e).word.total .right = p.c := by
  rw [N7_1H.total_eq, cword_far hp h0 h, ← h.wd.tot]
  show ((List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i)).map Prod.snd).sum = _
  rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- **Both words are legal.** -/
theorem legal_cor (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : (opb b e).word.legal ∧ (wf p.K A e b).legal := by
  have hz := cfar_im hp h0 h
  have hm : ∀ i, cis (b.v i) ≠ (opb b e).poleImage := fun i => by
    rw [← f_px (msin h0 h i).2.ne' (sins hp h0 h).2.2.ne']; exact N24_1Fin.f_ne_pole hz (by simp)
  have h1 : (opb b e).word.legal := N72_2Fin.Fo.word_legal hz hm h.wd.legal
  have hc := hp.2.2
  refine ⟨h1, cws_legal (px_pos hp h0 h) (pc_pos hp h0 h) h1 (by rw [cword_far hp h0 h]) ?_ (by rw [ctot_far hp h0 h]; unfold avoid at hc; linarith [hp.1.1])⟩
  rw [cword_far hp h0 h]; intro m hm
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
  exact ⟨(cpx_lt hp h0 h i).1, (cpx_lt hp h0 h i).2.1⟩

/-- The marks on the right side. -/
def rR (A : ℝ) (b : CircleWord) : Marks := ((List.ofFn fun i : b.Idx => i).filter fun i => decide (b.v i < A)).map fun i => (qv A b.w (b.v i), b.ρ i)

theorem cwf_eq (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : wf p.K A e b =
    ⟨[(-(Real.sin (e / 2) / (Real.sin ((A - b.w) / 2) * Real.sin ((b.w + e - A) / 2))), p.K - 6 - p.c)], rR A b⟩ := by
  obtain ⟨s1, s2, s3⟩ := sins hp h0 h
  have hr : ∀ m ∈ (opb b e).word.right, m.1 ≤ px A e b.w := by
    rw [cword_far hp h0 h]; intro m hm
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
    exact (cpx_lt hp h0 h i).2.1
  unfold wf
  rw [cws_eq (px_pos hp h0 h) (by rw [cword_far hp h0 h]) hr, ctot_far hp h0 h, cword_far hp h0 h]
  congr 1
  · congr 2
    unfold px pc; field_simp
  · show ((List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i)).filter fun m => decide (m.1 < px A e b.w)).map _ = _
    rw [show (List.ofFn fun i : b.Idx => (px (b.v i) e b.w, b.ρ i)) = (List.ofFn fun i : b.Idx => i).map fun i => (px (b.v i) e b.w, b.ρ i) by rw [List.map_ofFn]; rfl,
      List.filter_map, List.map_map]
    unfold rR
    rw [List.filter_congr (q := fun i => decide (b.v i < A)) fun i _ => by simp only [Function.comp]; exact decide_eq_decide.2 (cpx_lt hp h0 h i).2.2]
    refine List.map_congr_left fun i hi => ?_
    have hv : b.v i < A := by simpa using (List.mem_filter.1 hi).2
    have m2 := (msin h0 h i).2
    have m3 : 0 < Real.sin ((A - b.v i) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h.wd.lo i, h.wd.tip])
    refine Prod.ext ?_ rfl
    show (pc A e b.w)⁻¹ * (px A e b.w * px (b.v i) e b.w / (px A e b.w - px (b.v i) e b.w)) = _
    rw [cpx_diff hp h0 h i]
    unfold px pc qv; field_simp

/-! ### The values -/

/-- (ADAPTED COPY of `Acn.out_word`: a mark can be at `0`.) -/
theorem cout_word {K a q u : ℝ} {R : Marks} (ha : a < 0) (hR : ∀ m ∈ R, 0 ≤ m.1) (hu : (0 < u ∧ -u⁻¹ < a) ∨ (u < 0 ∧ ∀ m ∈ R, m.1 < -u⁻¹)) :
    u ∉ ((Word.mk [(a, q)] R).outerSteps K).changes ∧ ((Word.mk [(a, q)] R).outerSteps K).value u =
      if u < 0 then -(lam K * (1 + (R.map Prod.snd).sum)) + π * chi (dual K) else lam K * (1 + q) - π * chi (dual K) := by
  have hu0 : u ≠ 0 := by rcases hu with h | h; exacts [h.1.ne', h.1.ne]
  constructor
  · intro h
    simp only [Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_map,
      List.mem_append, List.mem_singleton] at h
    rcases h with h | ⟨x, h, hx⟩
    · exact hu0 h
    have hx' : -u⁻¹ = x := by rw [← hx, inv_neg, inv_inv, neg_neg]
    rcases h with h | ⟨m, h | h, rfl⟩
    · rw [h, inv_zero, neg_zero] at hx; exact hu0 hx.symm
    · rw [h] at hx'
      rcases hu with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2.ne hx'
      · have := inv_lt_zero.2 h1
        have h3 : -u⁻¹ = a := hx'
        linarith
    · rcases hu with ⟨h1, h2⟩ | ⟨-, h2⟩
      · have := hR m h
        linarith
      · exact (h2 m h).ne hx'.symm
  · show -(Word.mk [(a, q)] R).heights K (-u⁻¹) + (if u < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
    rw [N7_1H.heights_eq]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : -u⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 h1)
      rw [ite_eq_left h3, ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 h1.le)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ite_eq_left h2]
      show -(-lam K * (1 + q)) + _ = _
      ring
    · have h3 : ¬ -u⁻¹ < 0 := not_lt.2 (neg_nonneg.2 (inv_lt_zero.2 h1).le)
      rw [ite_eq_right h3, ite_eq_left h1, ite_eq_left h1]
      have h4 : (R.map fun m => if m.1 ≤ -u⁻¹ then m.2 else 0) = R.map Prod.snd := List.map_congr_left fun m hm => ite_eq_left (h2 m hm).le
      show -(lam K * (1 + (R.map fun m => if m.1 ≤ -u⁻¹ then m.2 else 0).sum)) + _ = _
      rw [h4]; ring

theorem rR_sum (h0 : 0 < ρ) (h : CFar p A ρ e b) : ((rR A b).map Prod.snd).sum = p.c - cS A b := by
  unfold rR
  rw [List.map_map, filter_sum, List.map_ofFn, List.sum_ofFn, ← h.wd.tot]
  unfold cS CircleWord.total
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if b.v i < A then b.ρ i else 0) = _
  by_cases hv : b.v i = A
  · rw [ite_eq_left hv, ite_eq_right (by rw [hv]; exact lt_irrefl _), sub_self]
  · rw [ite_eq_right hv, ite_eq_left ((h.ne_iff h0 i).2 hv), sub_zero]

theorem wall_beta (hp : Fit p) (hc : p.c = crit p.K) : wallHeight (dual p.K) = beta p := by
  have hK := N72_3Fin.hK0 hp
  have h1 := N72_4Fin.lam_dual' hK
  have h3 : π * chi (dual p.K) = (crit p.K + 2) * lam p.K := N17_1Fin.chi_crit hK
  unfold beta wallHeight
  rw [hc]; linarith

/-- **The word has the data of the corner.** -/
theorem clean_cor (hp : Fit p) (hc : p.c = crit p.K) (h0 : 0 < ρ) (h1 : ρ < 1) (hF : CFar p A ρ e b) (hh : h = beta p + lam p.K * cS A b) :
    CorClean p h (wf p.K A e b) ρ (tp A b.w) := by
  have hD := dum_far hp h0 hF
  have hg0 := far_gt h0 h1 hD
  refine ⟨hg0, fun s hs s0 u hu => ?_⟩
  have hs2 : |s| < 2 := abs_lt.2 hs
  have hq : 0 < 16 - 2 * s := by linarith [hs.2]
  set t := s / (16 - 2 * s) with ht
  have hs' : |t| < 1/2 := by
    have h3 : ‖mo (s : ℂ)‖ < 1/4 := mo_ball (by rwa [Complex.norm_real])
    rw [mo_real, Complex.norm_real] at h3
    exact lt_trans h3 (by norm_num)
  have hkc : kh ρ (tp A (dum p A ρ b).w) (realPt t) = realPt u := by
    rw [← hu, Ccn.kc_kh]
    have h3 : (16 : ℂ) - 2 * (s : ℂ) ≠ 0 := by
      rw [show (16 : ℂ) - 2 * (s : ℂ) = ((16 - 2 * s : ℝ) : ℂ) by push_cast; ring]; exact Complex.ofReal_ne_zero.2 hq.ne'
    show _ = kh ρ (tp A b.w) (Ccg.jb (pt (s : ℂ)))
    rw [Ccg.jb_pt h3]
    show kh ρ (tp A b.w) (pt ((t : ℝ) : ℂ)) = _
    rw [ht]; push_cast; rfl
  obtain ⟨k1, k2⟩ := kh_pt h0 h1 hD hs' hkc
  obtain ⟨m3, m4⟩ := abs_lt.1 (mu_real hs').2
  obtain ⟨g1, g2⟩ := Acn.mu_sign hs'
  obtain ⟨s1, s2, s3⟩ := sins hp h0 hF
  have hbw : (dum p A ρ b).w = b.w := rfl
  rw [hbw] at k1 k2
  set m := (mu t).re
  have hpi := Real.pi_gt_three
  have a1 : ρ * m < ρ := by nlinarith
  have a2 : -ρ < ρ * m := by nlinarith
  obtain ⟨b1, b2⟩ := beta_eq (p := p) (N72_3Fin.hK0 hp)
  have hRm : ∀ x ∈ rR A b, ∃ i, b.v i < A - ρ ∧ x = (qv A b.w (b.v i), b.ρ i) := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hv : b.v i < A := by simpa using (List.mem_filter.1 hi).2
    exact ⟨i, (hF.wd.mark i).resolve_left hv.ne, rfl⟩
  have hm3 : ∀ i, b.v i < A - ρ → 0 < Real.sin ((A - b.v i) / 2) := fun i hi =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hF.wd.lo i, hF.wd.tip])
  have hR : ∀ m ∈ rR A b, 0 ≤ m.1 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := hRm x hx
    exact div_nonneg (msin h0 hF i).1 (mul_pos s1 (hm3 i hi)).le
  have tpos : 0 < s → 0 < t := fun hn => div_pos hn hq
  have tneg : s < 0 → t < 0 := fun hn => div_neg_of_neg_of_pos hn hq
  have hsu : (s < 0 → u < 0) ∧ (0 < s → 0 < u) := by
    constructor
    · intro hn
      have f1 : 0 < Real.sin (-(ρ * m / 2)) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [g2 (tneg hn)]) (by linarith)
      have f2 : Real.sin (ρ * m / 2) = -Real.sin (-(ρ * m / 2)) := by rw [Real.sin_neg, neg_neg]
      rw [k2, f2]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos f1) s1) k1
    · intro hn
      have f1 : 0 < Real.sin (ρ * m / 2) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [g1 (tpos hn)]) (by linarith)
      rw [k2]; positivity
  have hu' : (0 < u ∧ -u⁻¹ < -(Real.sin (e / 2) / (Real.sin ((A - b.w) / 2) * Real.sin ((b.w + e - A) / 2)))) ∨ (u < 0 ∧ ∀ m ∈ rR A b, m.1 < -u⁻¹) := by
    rcases lt_or_gt_of_ne s0 with hn | hn
    · right
      have f1 : 0 < Real.sin (-(ρ * m / 2)) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [g2 (tneg hn)]) (by linarith)
      have f2 : Real.sin (ρ * m / 2) = -Real.sin (-(ρ * m / 2)) := by rw [Real.sin_neg, neg_neg]
      refine ⟨hsu.1 hn, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := hRm x hx
      have q3 := hm3 i hi
      have f4 : -u⁻¹ = Real.sin ((A - b.w) / 2 + ρ * m / 2) / (Real.sin (-(ρ * m / 2)) * Real.sin ((A - b.w) / 2)) := by
        rw [k2, f2]; field_simp
      show qv A b.w (b.v i) < _
      rw [f4]
      unfold qv
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have t1 := sin_mark ((A - b.w) / 2) ((b.v i - b.w) / 2) (-(ρ * m / 2))
      have t2 : 0 < Real.sin ((A - b.w) / 2 - (b.v i - b.w) / 2 - -(ρ * m / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hF.wd.lo i, hF.wd.tip])
      rw [show (A - b.w) / 2 - (b.v i - b.w) / 2 = (A - b.v i) / 2 by ring, show (A - b.w) / 2 - -(ρ * m / 2) = (A - b.w) / 2 + ρ * m / 2 by ring] at t1
      rw [show (A - b.w) / 2 - (b.v i - b.w) / 2 = (A - b.v i) / 2 by ring] at t2
      have t3 := mul_pos s1 t2
      rw [← t1] at t3
      nlinarith [mul_pos s1 t3]
    · left
      have f1 : 0 < Real.sin (ρ * m / 2) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [g1 (tpos hn)]) (by linarith)
      refine ⟨hsu.2 hn, neg_lt_neg ?_⟩
      have f4 : u⁻¹ = Real.sin ((A - b.w) / 2 + ρ * m / 2) / (Real.sin (ρ * m / 2) * Real.sin ((A - b.w) / 2)) := by rw [k2, inv_div]
      rw [f4, div_lt_div_iff₀ (by positivity) (by positivity)]
      have t1 := sin_far ((A - b.w) / 2) (e / 2) (ρ * m / 2)
      have t2 : 0 < Real.sin (e / 2 - (A - b.w) / 2 - ρ * m / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hF.lo]) (by linarith [hF.hi, hF.wd.gap])
      have t3 := mul_pos s1 t2
      rw [← t1, show e / 2 - (A - b.w) / 2 = (b.w + e - A) / 2 by ring] at t3
      nlinarith [mul_pos s1 t3]
  rw [cwf_eq hp h0 hF]
  obtain ⟨r1, r2⟩ := cout_word (K := p.K) (q := p.K - 6 - p.c) (neg_neg_of_pos (by positivity)) hR hu'
  refine ⟨r1, r2.trans ?_⟩
  show _ = if s < 0 then h else wallHeight (dual p.K)
  rw [rR_sum h0 hF, wall_beta hp hc, hh, b1, b2]
  rcases lt_or_gt_of_ne s0 with hn | hn
  · rw [ite_eq_left hn, ite_eq_left (hsu.1 hn)]; ring
  · rw [ite_eq_right (not_lt.2 hn.le), ite_eq_right (not_lt.2 (hsu.2 hn).le)]; ring

end IGBlueprint.Lib.N72_7Fin.Ccc
