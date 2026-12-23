import IGBlueprint.Lib.N79_1MkfFinEvt

/-!
# The second line of node 79.1 and the tip mark

The path of `forceWord w v α β` (`α, β > -2`, `w - v ∈ (0, 2π)`), at the times `t > 0` at which it is on the circle:
* `contact_or`: its lifted angle is in `(w - 2π, w)`, or the lifted tip is an earlier one moved by one full turn;
* `fresh_window`: at a point where the path was not before, the angle is in `(w - 2π, w)`;
* `window_of_total`: if `avoid q ≤ α + 2 + β`, it is always in `(w - 2π, w)`;
* `tip_ne_mark`: the path never reaches the mark `w`.
`MarkFree` of `N79_1FedSndWin` asks for the window without condition; by an argument on paper this is false for `2 α + β + 4 < avoid q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Mkf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair RadSew
open IGBlueprint.Lib.N79_1F (forceWord forceWord_ends forceWord_gap ae_forceWord)

variable {q α β w v K : ℝ} {r : Radial}

theorem three_forceWord (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) : Three α β (forceWord w v α β) := by
  refine ⟨forceWord_ends hα hβ hx, rfl, ?_, ?_, ?_, ?_⟩
  · change (∑ i : Fin 3, if i.val < 2 then (forceWord w v α β).ρ i else 0) = _
    rw [Fin.sum_univ_three]
    change (if 0 < 2 then α else 0) + (if 1 < 2 then 2 else 0) + (if 2 < 2 then β else 0) = _
    norm_num
  · change (∑ i : Fin 3, if i.val < 3 then (forceWord w v α β).ρ i else 0) = _
    rw [Fin.sum_univ_three]
    change (if 0 < 3 then α else 0) + (if 1 < 3 then 2 else 0) + (if 2 < 3 then β else 0) = _
    norm_num
  · change (∑ i : Fin 3, if 1 ≤ i.val then (forceWord w v α β).ρ i else 0) = _
    rw [Fin.sum_univ_three]
    change (if 1 ≤ 0 then α else 0) + (if 1 ≤ 1 then 2 else 0) + (if 1 ≤ 2 then β else 0) = _
    norm_num
  · change (∑ i : Fin 3, if 0 ≤ i.val then (forceWord w v α β).ρ i else 0) = _
    rw [Fin.sum_univ_three]
    change (if 0 ≤ 0 then α else 0) + (if 0 ≤ 1 then 2 else 0) + (if 0 ≤ 2 then β else 0) = _
    norm_num

theorem Three.cut {a : CircleWord} (h : Three α β a) {t : ℝ≥0} (ho : (r.atCut a t).ordered) : Three α β (r.atCut a t) where
  ends := h.ends.cut ho
  len := by rw [cutWord_length]; exact h.len
  p2 := by rw [pre_cut]; exact h.p2
  p3 := by rw [pre_cut]; exact h.p3
  s1 := by rw [suf_cut]; exact h.s1
  s0 := by rw [suf_cut]; exact h.s0

/-- The words cut from `forceWord`. -/
def Cuts (α β : ℝ) (b : CircleWord) : Prop :=
  Three α β b ∧ ∀ h : b.data.length = 3, b.offset (m0 h) = 0 ∧ b.offset (m1 h) = 0 ∧ b.offset (m2 h) = 2 * π

theorem offsets_forceWord (w v α β : ℝ) (h : (forceWord w v α β).data.length = 3) :
    (forceWord w v α β).offset (m0 h) = 0 ∧ (forceWord w v α β).offset (m1 h) = 0 ∧ (forceWord w v α β).offset (m2 h) = 2 * π := by
  refine ⟨?_, ?_, ?_⟩
  · change 2 * π * ((0 : ℤ) : ℝ) = 0; simp
  · change 2 * π * ((0 : ℤ) : ℝ) = 0; simp
  · change 2 * π * ((1 : ℤ) : ℝ) = 2 * π; simp

theorem Cuts.cut {a : CircleWord} (h : Cuts α β a) {t : ℝ≥0} (ho : (r.atCut a t).ordered) : Cuts α β (r.atCut a t) := by
  refine ⟨h.1.cut ho, fun hl => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h.2 h.1.len
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, ← cutLabel_offset r a t]; rfl
  · rw [← h1, ← cutLabel_offset r a t]; rfl
  · rw [← h2, ← cutLabel_offset r a t]; rfl

/-- The rule of contacts, seen from all rational times. -/
theorem ae_event (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hc : Case q α β K) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈ MidEvent K 0 0 (2 * π) := by
  have h3 := three_forceWord hα hβ hx
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h3.ends.legal
  have hC : ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t, Cuts α β (r.atCut (forceWord w v α β) t) :=
    (ae_rg (μ := 0) hq.1 hε hcl).mono fun r hr t => Cuts.cut ⟨h3, offsets_forceWord w v α β⟩ (hr.good.cut t).ord
  refine ae_all_iff.2 fun s => ae_rest (C := Cuts α β) hq.1 h3.ends.legal (measurableSet_midEvent _ _ _ _) hC ?_ _
  rintro b ⟨hb, hoff⟩
  obtain ⟨h0, h1, h2⟩ := hoff hb.len
  filter_upwards [N79_1S.ae_forces ⟨hq.1, hq.2.le⟩ hb.ends 0, ae_mid hq hα hβ hc hb] with r k1 k2
  refine mem_midEvent k1.1 fun δ hδ hosc u hu0 hu c hcu => ?_
  have h := k2 δ hδ hosc u hu0 hu c hcu
  unfold Radial.gap at h
  rw [h0, h1, h2] at h
  exact h

/-- **The contacts of the path**, in all cases at once. -/
theorem contact_core (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hc : Case q α β K) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 →
      (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w ∨ (K < π ∧ ∃ s < t, radialCoverTip r.W t = radialCoverTip r.W s + 2 * π ∨
        radialCoverTip r.W t = radialCoverTip r.W s - 2 * π) := by
  have h3 := three_forceWord hα hβ hx
  obtain ⟨o0, o1, o2⟩ := offsets_forceWord w v α β h3.len
  obtain ⟨g0, g1, g2⟩ := forceWord_gap w v α β
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h3.ends.legal
  have hK : 0 ≤ K := by rcases hc with rfl | ⟨rfl, -⟩ <;> norm_num
  filter_upwards [N79_1S.ae_forces ⟨hq.1, hq.2.le⟩ h3.ends 0, ae_event hq hα hβ hc hx, ae_forceWord hq hα hβ hx, ae_rg (μ := 0) hq.1 hε hcl]
    with r k1 hev k2 hrg t ht him
  obtain ⟨hA, hF, -⟩ := k1
  obtain ⟨-, -, hinj, -, -, hW0⟩ := k2
  have key (j : (forceWord w v α β).Idx) : r.gap (forceWord w v α β) j 0 = (forceWord w v α β).gap j := by
    have aux : ∀ b, r.atCut (forceWord w v α β) 0 = b → ∀ hl : j.val < b.data.length, r.gap (forceWord w v α β) j 0 = b.gap ⟨j.val, hl⟩ := by
      rintro _ rfl hl
      exact (N21_1Pair.cutLabel_gap r (forceWord w v α β) 0 j).symm
    exact aux _ hrg.start j.isLt
  obtain ⟨s, d, hst, htd, hd, hosc⟩ := exists_calm hA.cont ht
  set σ := (s : ℝ).toNNReal with hσ
  have hreal := im_of_contact hA hst.le him
  set y := (radialCoverTip (shiftW r.W σ) (t - σ)).re with hy
  have hyc : radialCoverTip (shiftW r.W σ) (t - σ) = (y : ℂ) := Complex.ext (by simp [hy]) (by simpa using hreal)
  have hmid := mid_of_mem (r := r.rest σ) (N28_1Fin.allGen_shift hA σ) (hev s) hd hosc (tsub_pos_of_lt hst) htd hyc
  have hm : Mid K (r.gap (forceWord w v α β) (m0 h3.len) σ) (r.gap (forceWord w v α β) (m1 h3.len) σ)
      (r.gap (forceWord w v α β) (m2 h3.len) σ) (y - r.W σ) := by
    unfold Radial.gap
    rw [o0, o1, o2]
    simp only [Radial.rest, add_zero] at hmid ⊢
    exact hmid
  have e1 : r.gap (forceWord w v α β) (m1 h3.len) 0 = w - v := (key _).trans g1
  rcases window_or hA (hF (m0 h3.len)) (hF (m1 h3.len)) (hF (m2 h3.len)) ((key _).trans g0) ((key _).trans g2)
    (by rw [e1]; exact hx) hK hst.le hyc hm with ⟨c, c1, c2⟩ | ⟨s', c1, c2⟩ | ⟨c0, s', c1, c2⟩
  · rw [e1, hW0] at c2
    refine Or.inl ?_
    rw [c1, Complex.ofReal_re]
    constructor <;> linarith [c2.1, c2.2]
  · exact absurd (hinj c2) (c1.trans_lt hst).ne'
  · exact Or.inr ⟨c0, s', c1.trans_lt hst, c2⟩

/-- **The contacts of the path**: in the open turn below the mark, or over an earlier point after one full turn. -/
theorem contact_or (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 →
      (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w ∨ ∃ s < t, radialCoverTip r.W t = radialCoverTip r.W s + 2 * π ∨
        radialCoverTip r.W t = radialCoverTip r.W s - 2 * π :=
  (contact_core hq hα hβ (Or.inl rfl) hx).mono fun _ hr t ht him => (hr t ht him).imp_right And.right

/-- **`MarkFree` for total weights at least `avoid q`.** -/
theorem window_of_total (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hc : avoid q ≤ α + 2 + β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w :=
  (contact_core hq hα hβ (Or.inr ⟨rfl, hc⟩) hx).mono fun _ hr t ht him => (hr t ht him).resolve_right fun h => by linarith [h.1, Real.pi_lt_four]

theorem exp_turn (z : ℂ) : Complex.exp (Complex.I * (z + 2 * π)) = Complex.exp (Complex.I * z) := by
  rw [mul_add, show Complex.I * (2 * π) = 2 * π * Complex.I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **`MarkFree` at the points where the path was not before**, for all weights. -/
theorem fresh_window (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 →
      (∀ s < t, radialTip r.W s ≠ radialTip r.W t) → (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w := by
  filter_upwards [contact_or hq hα hβ hx, ae_forceWord hq hα hβ hx] with r h1 h2 t ht him hf
  refine (h1 t ht him).resolve_right ?_
  rintro ⟨s, hs, e | e⟩
  · refine hf s hs ?_
    rw [← h2.2.2.2.1, ← h2.2.2.2.1, e, exp_turn]
  · refine hf s hs ?_
    rw [← h2.2.2.2.1, ← h2.2.2.2.1, ← exp_turn (radialCoverTip r.W t), e, sub_add_cancel]

/-- **The path never reaches the mark.** -/
theorem tip_ne_mark (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Ioo 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, radialTip r.W t ≠ cis w := by
  filter_upwards [fresh_window hq hα hβ (Ioo_subset_Icc_self hx), ae_forceWord hq hα hβ (Ioo_subset_Icc_self hx)] with r h1 h2 t₀ ht₀
  obtain ⟨hA, hcont, -, hexp, -, hW0⟩ := h2
  have hT : IsClosed {t : ℝ≥0 | radialTip r.W t = cis w} := isClosed_eq hA.tip0 continuous_const
  have hbdd : BddBelow {t : ℝ≥0 | radialTip r.W t = cis w} := OrderBot.bddBelow _
  set t := sInf {t : ℝ≥0 | radialTip r.W t = cis w} with htd
  have ht : radialTip r.W t = cis w := hT.csInf_mem ⟨t₀, ht₀⟩ hbdd
  -- the lifted tip is over the mark
  have hz : ∃ n : ℤ, radialCoverTip r.W t = w + 2 * π * n := by
    refine N23_1.deck_eq_of_cover_exp_eq ?_
    rw [hexp, ht]; unfold cis; rw [mul_comm]
  obtain ⟨n, hn⟩ := hz
  have hn' : radialCoverTip r.W t = ((w + 2 * π * n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
  have hpi := Real.pi_pos
  have hno : ∀ m : ℤ, ¬ (w - 2 * π < w + 2 * π * m ∧ w + 2 * π * m < w) := by
    rintro m ⟨a, b⟩
    have a' : (-1 : ℝ) < m := by by_contra! h; nlinarith
    have b' : (m : ℝ) < 0 := by by_contra! h; nlinarith
    have a'' : -1 < m := by exact_mod_cast a'
    have b'' : m < 0 := by exact_mod_cast b'
    omega
  rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h0 | h0
  · rw [← h0, radialCoverTip_zero hA.cont (hA.gen0 0), hW0] at hn'
    have h3 : v = w + 2 * π * n := by exact_mod_cast hn'
    exact hno n ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · have h3 := h1 t h0 (by rw [hn', Complex.ofReal_im]) fun s hs e => absurd (csInf_le hbdd (show s ∈ {t : ℝ≥0 | radialTip r.W t = cis w} from e.trans ht)) (not_le.2 hs)
    rw [hn', Complex.ofReal_re] at h3
    exact hno n h3

end IGBlueprint.Lib.N79_1Mkf
