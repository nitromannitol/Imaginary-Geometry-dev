import IGBlueprint.Lib.N8_4FinFar
import IGBlueprint.Lib.N8_4FinRel
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 8.4: the remote change on either side

`cp_mirror`: the couplings `Cp` are mirrored. `far_cp`: couplings of the chords of `w` with chords of
words whose heights are those of `w`, moved, up to a remote point after which they are neutral.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N1_1 (cmap iso_mirror cmap_invol measurable_cmap continuous_cmap mirror_mirror
  map_eq_cmap)
open IGBlueprint.Lib.N14_1 (chordal_eq_of_cum cum_list')
open IGBlueprint.Lib.N7_3Fin (spots mem_spots heights_cum cum_right_cont not_spot sign_ne lam_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The heights determine the partial sums. -/
theorem cum_of_heights {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered) {S : Set ℝ}
    (hS : S.Finite) (h : ∀ y ∉ S, w.heights k y = v.heights k y) (s : Side) (r : ℝ) (hr : 0 ≤ r) :
    w.cum s r = v.cum s r := by
  have hf : (S ∪ (spots w s ∪ spots v s : Set ℝ)).Finite :=
    hS.union ((Finset.finite_toSet _).union (Finset.finite_toSet _))
  have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' (S ∪ (spots w s ∪ spots v s : Set ℝ))).Finite :=
    hf.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
  obtain ⟨z, h1, h2, h3, h4⟩ := ((cum_right_cont hw s r).and ((cum_right_cont hv s r).and
    (((off_finite h5 r).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have h6 : r < z := h4
  have h7 := h3 (ne_of_gt h6)
  simp only [mem_preimage, mem_union, not_or] at h7
  have h8 : 0 < s.sign * (s.sign * z) := by rw [ss]; linarith
  have h9 := h _ h7.1
  rw [heights_cum hw s h8 (not_spot h7.2.1), heights_cum hv s h8 (not_spot h7.2.2), ss, h1, h2] at h9
  linarith [mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk).ne') h9]

/-! ### Mirrored couplings -/

theorem swap_twice (w : Word) : w.swap.swap = w := by
  obtain ⟨l, r⟩ := w
  simp [Word.swap, List.map_map, Function.comp_def]

/-- The mirrored homeomorphism. -/
def nT (T : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun x := -T (-x)
  invFun x := -T.symm (-x)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by intro a b; simp

theorem nT_apply (T : ℝ ≃o ℝ) (x : ℝ) : nT T x = -T (-x) := rfl

theorem mvW_swap (T : ℝ ≃o ℝ) (w : Word) : mvW (nT T) w.swap = (mvW T w).swap := by
  obtain ⟨l, r⟩ := w
  simp [Word.swap, mvW, mvM, List.map_map, Function.comp_def, nT_apply]

theorem heights_swap {k : ℝ} {w : Word} (hw : w.ordered) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, w.swap.heights k y = -w.heights k (-y) := by
  have ho := N15_3.ordered_swap hw
  refine ⟨insert 0 ((spots w .left ∪ spots w .right : Set ℝ) ∪ (spots w.swap .left ∪ spots w.swap .right ∪
    (Neg.neg ⁻¹' (spots w .left ∪ spots w .right : Set ℝ)))), ?_, fun y hy => ?_⟩
  · refine ((((Finset.finite_toSet _).union (Finset.finite_toSet _)).union
      (((Finset.finite_toSet _).union (Finset.finite_toSet _)).union ?_))).insert 0
    exact ((Finset.finite_toSet _).union (Finset.finite_toSet _)).preimage neg_injective.injOn
  · simp only [mem_insert_iff, mem_union, not_or, mem_preimage] at hy
    obtain ⟨h0, -, ⟨h1, h2⟩, h3, h4⟩ := hy
    have hl : w.swap.cum .left = w.cum .right := by
      funext r
      have := N15_3.cum_swap_right w.swap r
      rw [swap_twice] at this
      exact this.symm
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [heights_cum ho .left (by simp only [Side.sign]; linarith) (not_spot h1),
        heights_cum hw .right (by simp only [Side.sign]; linarith) (not_spot h4), hl]
      simp only [Side.sign, neg_mul, one_mul]
    · rw [heights_cum ho .right (by simp only [Side.sign]; linarith) (not_spot h2),
        heights_cum hw .left (by simp only [Side.sign]; linarith) (not_spot h3),
        show w.swap.cum .right (Side.right.sign * y) = _ from N15_3.cum_swap_right w _]
      simp only [Side.sign, neg_mul, one_mul, neg_neg, mul_neg]

/-- The mirror on curves. -/
def mir : Curve → Curve := cmap iso_mirror

theorem mir_mir (c : Curve) : mir (mir c) = c := cmap_invol iso_mirror mirror_mirror c

def mirE : Curve ≃ᵐ Curve := MeasurableEquiv.ofInvolutive mir mir_mir (measurable_cmap _)

theorem mirror_dilation (d : ℝ) : mirror ∘ dilation d = dilation d ∘ mirror := by
  funext p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show mirror (pt _) = dilation d (mirror (pt z))
    rw [N1_1.mirror_pt, N1_1.mirror_pt]
    show pt _ = pt _
    congr 1
    simp

theorem mir_dilation (c : Curve) {d : ℝ} (hd : 0 < d) :
    mir (c.map (dilation d)) = (mir c).map (dilation d) := by
  have hc := N61_1.continuous_dilation hd.ne'
  have hm : Continuous mirror := iso_mirror.continuous
  unfold mir
  rw [← map_eq_cmap, ← map_eq_cmap,
    N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _)
      hc.continuousOn (fun _ _ => mem_univ _) hm.continuousOn,
    N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _)
      hm.continuousOn (fun _ _ => mem_univ _) hc.continuousOn, mirror_dilation]

theorem mirror_real (x : ℝ) : mirror (realPt x) = realPt (-x) := by
  show mirror (pt _) = _
  rw [N1_1.mirror_pt]
  show pt _ = pt _
  congr 1
  simp

theorem mem_breaks_swap {w : Word} {x : ℝ} (h : x ∈ w.breaks) : -x ∈ w.swap.breaks := by
  unfold Word.breaks at h ⊢
  rcases Finset.mem_insert.1 h with rfl | h
  · simp
  · refine Finset.mem_insert_of_mem (List.mem_toFinset.2 ?_)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    refine List.mem_map.2 ⟨(-m.1, m.2), ?_, rfl⟩
    rcases List.mem_append.1 hm with h | h
    · exact List.mem_append.2 (.inr (List.mem_map.2 ⟨m, h, rfl⟩))
    · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨m, h, rfl⟩))

theorem cp_mirror {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {T : ℕ → ℝ ≃o ℝ} {W : ℕ → Word}
    (hW : ∀ n, (W n).ordered) {E E' : ℕ → Curve → Curve → Prop}
    (h : Cp k w.swap (fun n => nT (T n)) (fun n => chordal k (W n).swap) E)
    (hE : ∀ n c c', E n (mir c) (mir c') → E' n c c') : Cp k w T (fun n => chordal k (W n)) E' := by
  obtain ⟨J, B, g, h1, h2, h3, h4⟩ := h
  have hmm : ∀ {v : Word}, v.ordered → chordal k v = (chordal k v.swap).map mirE := fun {v} hv => by
    have := N15_3.chordal_swap hk (N15_3.ordered_swap hv)
    rw [swap_twice] at this
    exact this
  let F : Curve × Curve ≃ᵐ Curve × Curve := mirE.prodCongr mirE
  have hae : ∀ {v : Word}, v.ordered → ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k v.swap, p c) →
      ∀ᵐ c ∂chordal k v, p (mir c) := fun {v} hv {p} hp => by
    rw [hmm hv, mirE.measurableEmbedding.ae_map_iff]
    filter_upwards [hp] with c hc
    show p (mir (mir c))
    rwa [mir_mir]
  refine ⟨fun n => (J n).map F, fun m n => F ⁻¹' B m n, fun n c => g n (mir c), fun n => ⟨?_, ?_⟩,
    fun m => ?_, fun n => hae (hW n) (h3 n), ?_⟩
  · rw [Measure.map_map measurable_fst F.measurable, hmm hw, ← (h1 n).1,
      Measure.map_map mirE.measurable measurable_fst]
    rfl
  · have e := (h1 n).2
    beta_reduce at e ⊢
    rw [Measure.map_map measurable_snd F.measurable, hmm (hW n), ← e,
      Measure.map_map mirE.measurable measurable_snd]
    rfl
  · refine (h2 m).congr fun n => ?_
    rw [F.map_apply]
    congr 1
    ext p
    show p ∈ B m n ↔ (mir (mir p.1), mir (mir p.2)) ∈ B m n
    rw [mir_mir, mir_mir]
  · filter_upwards [hae hw h4] with c hc ns hns c' hg hB
    obtain ⟨h5, h6⟩ := hc ns hns (fun i => mir (c' i)) hg hB
    have hfin : (mir c).finish = mirror c.finish := N15_3.finish_cmap c
    constructor
    · intro hf
      obtain ⟨d, d1, d2, d3, d4⟩ := h5 (by
        rw [hfin]
        intro e
        refine hf ?_
        rw [← mirror_mirror c.finish, e]
        rfl)
      refine ⟨d, d1, d2, ?_, fun x hx he => ?_⟩
      · filter_upwards [d3] with i hi
        rw [← mir_dilation _ (NNReal.coe_pos.2 (d1 i))] at hi
        rw [← mir_mir (c' i), hi, mir_mir]
      · filter_upwards [d4 (-x) (mem_breaks_swap hx) (by rw [hfin, he, mirror_real])] with i hi
        rw [nT_apply, neg_neg, mul_neg] at hi
        linarith
    · intro hf
      obtain ⟨d1, d2⟩ := h6 (by rw [hfin, hf]; rfl)
      refine ⟨?_, d2.mono fun i hi => hE _ _ _ hi⟩
      have := ((continuous_cmap iso_mirror).tendsto _).comp d1
      have e : cmap iso_mirror (mir c) = c := mir_mir c
      rw [e] at this
      exact this.congr fun i => mir_mir _

/-! ### Neutral heights beyond a remote point -/

theorem cum_last {u : Word} {L : ℝ} (hL : 0 < L) (hb : Beyond u L) {r : ℝ} :
    (r < L → (u.lastLeft L).cum .left r = u.cum .left r) ∧
      (L ≤ r → (u.lastLeft L).cum .left r = -2) ∧ (u.lastLeft L).cum .right r = u.cum .right r := by
  have e : (u.lastLeft L).cum .left r = u.cum .left r + if |(-L)| ≤ r then -2 - u.total .left else 0 := by
    rw [cum_list', cum_list']
    show ((u.left ++ [(-L, -2 - u.total .left)]).map _).sum = (u.left.map _).sum + _
    rw [List.map_append, List.sum_append]
    simp
  rw [abs_neg, abs_of_pos hL] at e
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [e, ite_eq_right (not_le.2 h), add_zero]
  · have h1 : u.cum .left r = u.total .left := by
      rw [cum_list', N8_3Fin.total_eq_sum]
      congr 1
      refine List.map_congr_left fun m hm => ite_eq_left ?_
      exact ((hb _ (N8_3Fin.mem_marks_left hm)).trans_le h).le
    rw [e, ite_eq_left h, h1]
    ring
  · rw [cum_list', cum_list']
    rfl

theorem far_word {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {L : ℝ}
    (hL : 0 < L) (hb : Beyond (mvW T w) L) (hr : ((mvW T w).lastLeft L).ordered) {W : Word}
    (hWo : W.ordered) {S : Set ℝ} (hS : S.Finite)
    (h : ∀ z ∉ S, (L ≤ -(T z) → W.heights k (T z) = lam k) ∧
      (-(T z) < L → W.heights k (T z) = w.heights k z)) :
    chordal k W = chordal k ((mvW T w).lastLeft L) := by
  set u := mvW T w with hu
  have huo : u.ordered := mvW_ordered h0 hw
  have h' : ∀ y ∉ T '' S, (L ≤ -y → W.heights k y = lam k) ∧ (-y < L → W.heights k y = u.heights k y) :=
    fun y hy => by
      obtain ⟨z, rfl⟩ := T.surjective y
      have := h z fun hz => hy ⟨z, hz, rfl⟩
      rwa [← heights_mv h0 w k z] at this
  refine chordal_eq_of_cum hk hWo hr fun s r hr0 => ?_
  have hf : ((fun r : ℝ => s.sign * r) ⁻¹' (T '' S ∪ (spots W s ∪ spots u s : Set ℝ))).Finite :=
    ((hS.image T).union ((Finset.finite_toSet _).union (Finset.finite_toSet _))).preimage
      fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
  have h2 : ∀ᶠ z in 𝓝[>] r, z < L ↔ r < L := by
    rcases lt_or_ge r L with h3 | h3
    · filter_upwards [(gt_mem_nhds h3 : ∀ᶠ z in 𝓝 r, z < L).filter_mono nhdsWithin_le_nhds] with z hz
      exact iff_of_true hz h3
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact iff_of_false (not_lt.2 (h3.trans (le_of_lt hz))) (not_lt.2 h3)
  obtain ⟨z, g1, g2, g3, g4, g5⟩ := ((cum_right_cont hWo s r).and ((cum_right_cont huo s r).and
    (((off_finite hf r).filter_mono nhdsWithin_le_nhds).and (h2.and self_mem_nhdsWithin)))).exists
  have g6 : r < z := g5
  have g7 := g3 (ne_of_gt g6)
  simp only [mem_preimage, mem_union, not_or] at g7
  have g8 : 0 < s.sign * (s.sign * z) := by rw [ss]; linarith
  have g9 := h' _ g7.1
  rw [heights_cum hWo s g8 (not_spot g7.2.1), heights_cum huo s g8 (not_spot g7.2.2), ss, g1, g2] at g9
  have hl := lam_pos hk
  cases s
  · simp only [Side.sign, neg_mul, one_mul, neg_neg] at g9
    rcases lt_or_ge r L with h3 | h3
    · rw [(cum_last hL hb).1 h3]
      have := g9.2 (g4.2 h3)
      nlinarith [mul_left_cancel₀ hl.ne' (neg_injective this)]
    · rw [(cum_last hL hb).2.1 h3]
      have := g9.1 (not_lt.1 (g4.not.2 (not_lt.2 h3)))
      have h5 : lam k * (2 + W.cum .left r) = 0 := by linarith
      linarith [(mul_eq_zero.1 h5).resolve_left hl.ne']
  · simp only [Side.sign, one_mul] at g9
    rw [(cum_last hL hb).2.2]
    have := g9.2 (by linarith)
    linarith [mul_left_cancel₀ hl.ne' this]

end IGBlueprint.Lib.N8_4Fin
