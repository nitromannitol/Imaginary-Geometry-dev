import IGBlueprint.Lib.N7_4FinY2
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 7.4: the next mark, seen from the pocket of the first line

`inner_cum`: the partial sums of the word in the pocket are those of the ambient word, read through the
chart. `inner_next`: the next marks correspond.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Fit Side1 Stop Trav Cls realPt_mem realPt_inj sign_ne sign_opp realPt_zero shut)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk bk_congr ch arcOf actS conS sit nxt mvW)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- The marks of a genuine word are the jumps of its partial sums. -/
theorem site_iff {a : Word} (ha : a.ordered) (ga : Gen s a) {x : ℝ} (hx : 0 < s.sign * x) : x ∈ a.sites s ↔
    ¬ ∀ᶠ r in 𝓝[<] (s.sign * x), a.cum s r = a.cum s (s.sign * x) := by
  show (∃ b, (x, b) ∈ a.atSide s) ↔ _
  have h1 := cum_jump (s := s) ha x
  constructor
  · rintro ⟨b, hb⟩ h2
    obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
    rw [sum_one hx ga.2 hb, h4] at h3
    exact ga.1 _ hb hx (by linarith)
  · intro h2
    by_contra h3
    refine h2 ?_
    have h4 : ((a.atSide s).map fun p => if p.1 = x then p.2 else 0) = (a.atSide s).map fun _ => 0 :=
      List.map_congr_left fun p hp => ite_eq_right fun h5 => h3 ⟨p.2, by rw [← h5]; exact hp⟩
    filter_upwards [h1] with r hr
    rw [hr, h4]
    simp

/-- The distance from the launch point, seen through the pocket. -/
def tht (s : Side) (e : ℝ) (m : Curve) (x₀ r : ℝ) : ℝ := s.sign * ((pk s m).atReal (s.sign * r + x₀) - e)

variable {m : Curve} {x₀ : ℝ}

theorem ray_mul (s : Side) (r x₀ : ℝ) : s.sign * (s.sign * r + x₀) = r + s.sign * x₀ := by
  rw [mul_add, ← mul_assoc, N7_3Fin.sign_sq, one_mul]

theorem tht_zero (hx : (pk s m).chart (realPt x₀) = realPt e) : tht s e m x₀ 0 = 0 := by
  have hat : (pk s m).atReal x₀ = e := by unfold Pocket.atReal; rw [hx]; rfl
  unfold tht
  rw [mul_zero, zero_add, hat, sub_self, mul_zero]

theorem tht_cont (hm : Line m) (hg : m ∈ Gd s) : Continuous (tht s e m x₀) := by
  have hq := side1_pk hm hg
  have h1 : Continuous (pk s m).atReal := continuous_iff_continuousAt.2 fun y => rv_cont hq.emb y
  exact continuous_const.mul ((h1.comp ((continuous_const.mul continuous_id).add continuous_const)).sub
    continuous_const)

theorem tht_real (hm : Line m) (hg : m ∈ Gd s) (h0 : 0 ≤ s.sign * x₀) {r : ℝ} (hr : 0 < r) :
    (pk s m).chart (realPt (s.sign * r + x₀)) = realPt (s.sign * tht s e m x₀ r + e) ∧
      0 < s.sign * (s.sign * tht s e m x₀ r + e) := by
  have h1 : 0 < s.sign * (s.sign * r + x₀) := by rw [ray_mul]; linarith
  obtain ⟨h2, h3⟩ := pk_ray hm hg h1
  have h4 : s.sign * tht s e m x₀ r + e = (pk s m).atReal (s.sign * r + x₀) := by
    unfold tht
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul, sub_add_cancel]
  rw [h4]
  exact ⟨h2, h3⟩

theorem tht_mono (hm : Line m) (hg : m ∈ Gd s) (h0 : 0 ≤ s.sign * x₀) : StrictMonoOn (tht s e m x₀) (Ici 0) := by
  have hq := side1_pk hm hg
  have hray : (pk s m).side.ray = s.ray := by rw [pk_side hq]
  have h3 := atReal_mono hq.chord
  rw [hray] at h3
  have h4 : StrictMonoOn (tht s e m x₀) (Ioi 0) := by
    intro a ha b hb hab
    have ha' : s.sign * a + x₀ ∈ s.ray := by
      show 0 < s.sign * _; rw [ray_mul]; linarith [show (0 : ℝ) < a from ha]
    have hb' : s.sign * b + x₀ ∈ s.ray := by
      show 0 < s.sign * _; rw [ray_mul]; linarith [show (0 : ℝ) < b from hb]
    unfold tht
    cases s
    · have := h3 hb' ha' (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this ⊢; linarith
    · have := h3 ha' hb' (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this ⊢; linarith
  intro a ha b hb hab
  rcases (mem_Ici.1 ha).lt_or_eq with h5 | h5
  · exact h4 h5 (h5.trans hab) hab
  · have hb0 : 0 < b := h5 ▸ hab
    have h6 : tht s e m x₀ 0 ≤ tht s e m x₀ (b / 2) := by
      refine le_of_tendsto (((tht_cont hm hg).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b / 2 by linarith)] with c hc
      exact (h4 hc.1 (show (0 : ℝ) < b / 2 by linarith) hc.2).le
    rw [← h5]
    exact h6.trans_lt (h4 (show (0 : ℝ) < b / 2 by linarith) hb0 (by linarith))

theorem tht_pos (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) {r : ℝ} (hr : 0 < r) : 0 < tht s e m x₀ r := by
  have := tht_mono (e := e) hm hg h0 (mem_Ici.2 le_rfl) hr.le hr
  rwa [tht_zero hx] at this

theorem tht_surj (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) (he : 0 ≤ s.sign * e) {q : ℝ} (hq0 : 0 < q) : ∃ r, 0 < r ∧ tht s e m x₀ r = q := by
  have hq := side1_pk hm hg
  have h1 : realPt (s.sign * q + e) ∈ (pk s m).base := by
    rw [hq.base, opp_opp]
    exact ⟨_, by show 0 < s.sign * _; rw [ray_mul]; linarith, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, h2⟩ := h1
  have hy' : 0 < s.sign * y := by
    have h3 : (pk s m).side.ray = s.ray := by rw [pk_side hq]
    rw [h3] at hy; exact hy
  have h4 : (pk s m).atReal y = s.sign * q + e := by unfold Pocket.atReal; rw [h2]; rfl
  have h5 : s.sign * (s.sign * (y - x₀)) + x₀ = y := by
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul, sub_add_cancel]
  have h6 : tht s e m x₀ (s.sign * (y - x₀)) = q := by
    unfold tht
    rw [h5, h4, add_sub_cancel_right, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  refine ⟨s.sign * (y - x₀), ?_, h6⟩
  by_contra hcon
  -- the points before the launch point are sent before it
  have h7 : s.sign * y ≤ s.sign * x₀ := by linarith [mul_sub s.sign y x₀]
  have hray : (pk s m).side.ray = s.ray := by rw [pk_side hq]
  have h8 := atReal_mono hq.chord
  rw [hray] at h8
  have hx0 : 0 < s.sign * x₀ := hy'.trans_le h7
  have hat : (pk s m).atReal x₀ = e := by unfold Pocket.atReal; rw [hx]; rfl
  have h9 : s.sign * (pk s m).atReal y ≤ s.sign * (pk s m).atReal x₀ := by
    cases s
    · have := h8.monotoneOn (show x₀ ∈ Side.left.ray from hx0) hy' (by simp only [Side.sign] at h7; linarith)
      simp only [Side.sign]; linarith
    · have := h8.monotoneOn hy' (show x₀ ∈ Side.right.ray from hx0) (by simp only [Side.sign] at h7; linarith)
      simp only [Side.sign]; linarith
  rw [h4, hat, ray_mul] at h9
  linarith

/-- **The partial sums in the pocket.** -/
theorem inner_cum (hk : ordinary k) (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) {r : ℝ} (hr : 0 ≤ r) :
    (wdOf k (hin k s w m) x₀).cum s r = (oword k s w e).cum s (tht s e m x₀ r) := by
  have hq := side1_pk hm hg
  have hray : (pk s m).side.ray = s.ray := by rw [pk_side hq]
  have hstp : Stp (hin k s w m) := (stp_pocket hq.chord w k).add (hh k s)
  have hmono := tht_mono (e := e) hm hg h0
  have hT0 : 0 ≤ tht s e m x₀ r := by
    rcases hr.lt_or_eq with h | h
    · exact (tht_pos hm hg hx h0 h).le
    · rw [← h, tht_zero hx]
  have n1 := near_word hk.1 hstp x₀ s hr
  have n2 := near_word hk.1 (stp_up (k := k) (s := s) w) e s hT0
  rw [← oword_eq] at n2
  have h3 : Tendsto (tht s e m x₀) (𝓝[>] r) (𝓝[>] (tht s e m x₀ r)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((tht_cont hm hg).tendsto r).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hmono hr (hr.trans (le_of_lt hz)) hz
  obtain ⟨z, hz, g1, g2⟩ := ((eventually_mem_nhdsWithin (a := r) (s := Ioi r)).and
    (n1.and (h3.eventually n2))).exists
  have hz0 : 0 < z := lt_of_le_of_lt hr hz
  have h5 : s.sign * z + x₀ ∈ s.ray := by show 0 < s.sign * _; rw [ray_mul]; linarith
  have h6 : s.sign * tht s e m x₀ z + e = (pk s m).atReal (s.sign * z + x₀) := by
    unfold tht; rw [← mul_assoc, N7_3Fin.sign_sq, one_mul, sub_add_cancel]
  have h8 : hin k s w m (s.sign * z + x₀) = w.heights k ((pk s m).atReal (s.sign * z + x₀)) + hh k s := by
    show (pk s m).pocketHeights w k _ + _ = _
    unfold Pocket.pocketHeights
    rw [ite_eq_left (by rw [hray]; exact h5)]
  rw [h6, ← h8] at g2
  have h7 := g1.symm.trans g2
  have h9 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk.1).ne') h7
  linarith

/-- **The marks in the pocket.** -/
theorem inner_site (hk : ordinary k) (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) {r : ℝ} (hr : 0 < r) :
    s.sign * r ∈ (wdOf k (hin k s w m) x₀).sites s ↔
      s.sign * tht s e m x₀ r ∈ (oword k s w e).sites s := by
  have hmono := tht_mono (e := e) hm hg h0
  have hc := tht_cont (e := e) (x₀ := x₀) hm hg
  have hT := tht_pos hm hg hx h0 hr
  have es : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  rw [site_iff (wdOf_ordered _ _ _) (gen_wdOf hk.1 _ _) (by rw [es]; exact hr), oword_eq,
    site_iff (wdOf_ordered _ _ _) (gen_wdOf hk.1 _ _) (by rw [es]; exact hT), es, es, ← oword_eq]
  refine not_congr ?_
  -- the parametrization carries left neighbourhoods to left neighbourhoods
  have h1 : map (tht s e m x₀) (𝓝[<] r) = 𝓝[<] (tht s e m x₀ r) := by
    refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto r).mono_left nhdsWithin_le_nhds, ?_⟩) ?_
    · filter_upwards [Ioo_mem_nhdsLT hr] with z hz
      exact hmono hz.1.le hr.le hz.2
    · intro U hU
      obtain ⟨a, ha, hU'⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hr).1 (mem_map.1 hU)
      refine mem_of_superset (Ioo_mem_nhdsLT (hmono ha.1 hr.le ha.2)) ?_
      intro q hq
      obtain ⟨b, hb, rfl⟩ := intermediate_value_Ioo ha.2.le hc.continuousOn hq
      exact hU' hb
  rw [← h1, eventually_map]
  refine eventually_congr ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with z hz
  rw [inner_cum hk hm hg hx h0 hz.1.le, inner_cum hk hm hg hx h0 hr.le]

/-- **The next marks correspond.** -/
theorem inner_next (hk : ordinary k) (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) (he : 0 ≤ s.sign * e) :
    (sit s (wdOf k (hin k s w m) x₀) = ∅ ↔ sit s (oword k s w e) = ∅) ∧
    (sit s (oword k s w e) ≠ ∅ → 0 < s.sign * nxt s (wdOf k (hin k s w m) x₀) ∧
      0 < s.sign * nxt s (oword k s w e) ∧
      (pk s m).chart (realPt (nxt s (wdOf k (hin k s w m) x₀) + x₀)) = realPt (nxt s (oword k s w e) + e)) := by
  have es : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have key1 : ∀ x ∈ sit s (wdOf k (hin k s w m) x₀), s.sign * tht s e m x₀ (s.sign * x) ∈ sit s (oword k s w e) := by
    rintro x ⟨h1, h2⟩
    have h2' : 0 < s.sign * x := h2
    refine ⟨(inner_site hk hm hg hx h0 h2').1 (by rw [es]; exact h1), ?_⟩
    show 0 < s.sign * _
    rw [es]; exact tht_pos hm hg hx h0 h2'
  have key2 : ∀ x ∈ sit s (oword k s w e), ∃ r, 0 < r ∧ tht s e m x₀ r = s.sign * x ∧
      s.sign * r ∈ sit s (wdOf k (hin k s w m) x₀) := by
    rintro x ⟨h1, h2⟩
    obtain ⟨r, hr, hr'⟩ := tht_surj hm hg hx h0 he h2
    refine ⟨r, hr, hr', (inner_site hk hm hg hx h0 hr).2 (by rw [hr', es]; exact h1), ?_⟩
    show 0 < s.sign * _
    rw [es]; exact hr
  have hiff : sit s (wdOf k (hin k s w m) x₀) = ∅ ↔ sit s (oword k s w e) = ∅ := by
    constructor
    · intro h
      refine eq_empty_of_forall_notMem fun x hx' => ?_
      obtain ⟨r, -, -, h3⟩ := key2 x hx'
      rw [h] at h3; exact h3
    · intro h
      refine eq_empty_of_forall_notMem fun x hx' => ?_
      have h3 := key1 x hx'
      rw [h] at h3; exact h3
  refine ⟨hiff, fun hne => ?_⟩
  have hne' : sit s (wdOf k (hin k s w m) x₀) ≠ ∅ := fun h => hne (hiff.1 h)
  obtain ⟨a1, a2⟩ := N7_3Fin.nextMark_spec hne'
  obtain ⟨b1, b2⟩ := N7_3Fin.nextMark_spec hne
  rw [N7_3Fin.mem_ahead] at a1 b1
  change nxt s _ ∈ sit s _ at a1
  change nxt s _ ∈ sit s _ at b1
  set x := nxt s (wdOf k (hin k s w m) x₀) with hxd
  set y := nxt s (oword k s w e) with hyd
  have hx0 : 0 < s.sign * x := a1.2
  have hy0 : 0 < s.sign * y := b1.2
  refine ⟨hx0, hy0, ?_⟩
  have h1 : s.sign * y ≤ tht s e m x₀ (s.sign * x) := by
    have := b2 _ (N7_3Fin.mem_ahead.2 (key1 x a1))
    rwa [es] at this
  obtain ⟨r, hr, hr1, hr2⟩ := key2 y b1
  have h2 : s.sign * x ≤ r := by
    have := a2 _ (N7_3Fin.mem_ahead.2 hr2)
    rwa [es] at this
  have h3 : tht s e m x₀ (s.sign * x) = s.sign * y :=
    le_antisymm (hr1 ▸ (tht_mono hm hg h0).monotoneOn hx0.le hr.le h2) h1
  have h4 := (tht_real (e := e) hm hg h0 hx0).1
  rwa [h3, es, es] at h4

end IGBlueprint.Lib.N7_4Fin
