import IGBlueprint.Lib.N79_1RulStyBas
import IGBlueprint.Lib.N79_1RulStyGeo
import IGBlueprint.Lib.N79_1RulStyMet
import IGBlueprint.Lib.N79_1RulStyLan
import IGBlueprint.Lib.N79_1RulMovPts

/-!
# Step 1b of 79.1: `StayStep`

`guest_of`: a complete held line and a lift of a stopped line of the other number form a `Guest`. `stayStep_of`: so the stopped line stays in the closed gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib N79_1Rul N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne pt_value)
open IGBlueprint.Lib.N79_1RulBas (EdgeNear Fine)
open IGBlueprint.Lib.N79_1Pos (turn)

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window}

/-- **A held line and a lift of a stopped line.** -/
theorem guest_of (hI : I.marked) {s s' : Bool} {A B : Curve} {j : ℤ} {e : Side} (gA : I.graphAt p h s A) (gB : Strand p I h s' B)
    (hMeet : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (full p s 0 A).pos u = (full p s' j B).pos v →
      ((full p s 0 A).pos u).re ∈ Ioo 0 I.modulus → Contact p.q (full p s 0 A) (full p s' j B) u v)
    (hf : Fine p I h) (nA : EdgeNear p I h s A) (nB : EdgeNear p I h s' B)
    (mA : ∀ (i : ℤ) (e : Bool), pt (deck i (value (I.start e))) ∉ A.openTrace)
    (mB : ∀ (i : ℤ) (e : Bool), pt (deck i (value (I.start e))) ∉ B.openTrace)
    (hthin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, A.run r ∉ I.base)
    (hst : 0 < -e.sign * ((deck j (value (I.start s'))).im - (deck 0 (value (I.start s))).im))
    (hoff : 0 < e.sign * ((-turn p s' - j * p.r) - -turn p s)) :
    Guest p.q 1 (full p s 0 A) (full p s' j B) (deck 0 (value (I.start s))) (deck j (value (I.start s'))) e := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have GA := graph_of hM gA
  obtain ⟨m, hm, GB⟩ := gB.2
  have ex : ∀ u, (full p s 0 A).pos u = deck 0 (ext A u) := fun _ => rfl
  have ey : ∀ v, (full p s' j B).pos v = deck j (ext B v) := fun _ => rfl
  have reB : ∀ t ∈ Ico (0:ℝ) 1, (ext B t).re ∈ Ico 0 I.modulus := fun t ht => by
    obtain ⟨z, e1, hz⟩ := line_trace hM gB.1 ⟨ht.1, ht.2.le⟩
    rw [Graph.ext_mid ⟨ht.1, ht.2.le⟩, e1]; exact hz
  -- the times of a contact
  have times : ∀ u v, v < 1 → (full p s 0 A).pos u = (full p s' j B).pos v → u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 := by
    intro u v hv1 eq
    rw [ex, ey] at eq
    have hre := congrArg Complex.re eq
    rw [deck_re, deck_re] at hre
    have hv0 : 0 ≤ v := by
      by_contra hn
      have hn := not_le.1 hn
      have h1 := GB.re_neg hn
      have hu : u < 0 := by by_contra hu; have := GA.re_nonneg (not_lt.1 hu); linarith
      have h2 := GA.re_neg hu
      have him := congrArg Complex.im eq
      rw [deck_im, deck_im, Graph.ext_neg u hu, Graph.ext_neg v hn, GA.start, GB.start] at him
      rw [deck_im, deck_im] at hst
      simp only [Complex.add_im, Complex.ofReal_im, add_zero] at him
      rw [him, sub_self, mul_zero] at hst
      exact lt_irrefl _ hst
    have hr := reB v ⟨hv0, hv1⟩
    have hu := GA.time_of (hre ▸ hr.1) (hre ▸ hr.2)
    have huv : u = 0 → v = 0 → False := by
      rintro rfl rfl
      rw [GA.ext_zero, GB.ext_zero] at eq
      rw [eq, sub_self, mul_zero] at hst
      exact lt_irrefl _ hst
    have h3 : 0 < u := by
      refine lt_of_le_of_ne hu.1 fun hu0 => ?_
      have h4 : 0 < v := lt_of_le_of_ne hv0 fun h => huv hu0.symm h.symm
      rw [← hu0, GA.ext_zero] at eq
      refine mB (0 - j) s ⟨v, ⟨h4, hv1⟩, ?_⟩
      rw [← GB.pt_ext ⟨hv0, hv1.le⟩, deck_back eq.symm]
    have h4 : 0 < v := by
      refine lt_of_le_of_ne hv0 fun h => ?_
      rw [← h, GB.ext_zero] at eq
      refine mA (j - 0) s' ⟨u, ⟨h3, hu.2⟩, ?_⟩
      rw [← GA.pt_ext ⟨hu.1, hu.2.le⟩, deck_back eq]
    exact ⟨⟨h3, hu.2⟩, h4, hv1⟩
  refine ⟨GA.line s 0, GB.line s' j, hst, ?_, fun u v hv eq hr => ?_, fun u v hv eq h0 => ?_, fun u v huv => ?_⟩
  · have e1 : (full p s' j B).offset - (full p s 0 A).offset = (-turn p s' - j * p.r) - -turn p s := by
      show (-(if s' then p.d else 0) - (j : ℝ) * p.r) - (-(if s then p.d else 0) - ((0 : ℤ) : ℝ) * p.r) = _
      unfold turn; push_cast; ring
    rw [e1]; exact hoff
  · obtain ⟨hu, hv'⟩ := times u v hv eq
    refine hMeet u hu v hv' eq ?_
    have h1 := reB v ⟨hv'.1.le, hv⟩
    have h2 : ((full p s 0 A).pos u).re = (ext B v).re := by rw [eq, ey, deck_re]
    rw [h2] at hr ⊢
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm hr), h1.2⟩
  · obtain ⟨hu, hv'⟩ := times u v hv eq
    cases e
    · refine (base_both hf GA GB nA nB (i := 0) (j := j) ?_ ?_ hu hv' eq h0).1
      · simpa [Side.sign] using hst
      · simp only [Side.sign] at hoff; push_cast; linarith
    · refine (base_both hf GB GA nB nA (i := j) (j := 0) ?_ ?_ hv' hu eq.symm ((congrArg Complex.re eq).symm.trans h0)).2
      · simpa [Side.sign] using hst
      · simp only [Side.sign] at hoff; push_cast; linarith
  · have key : ∃ r ∈ Ioo u v, (ext A r).re ≠ 0 := by
      rcases lt_or_ge u 0 with h1 | h1
      · obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min huv h1)
        have h3 := hr2.trans_le (min_le_right _ _)
        exact ⟨r, ⟨hr1, hr2.trans_le (min_le_left _ _)⟩, by rw [GA.re_neg h3]; exact h3.ne⟩
      rcases lt_or_ge u 1 with h2 | h2
      · obtain ⟨r, hr, hb⟩ := hthin u (min v 1) h1 (lt_min huv h2) (min_le_right _ _)
        have hrI : r ∈ Icc (0:ℝ) 1 := ⟨h1.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
        refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, fun h0 => hb ?_⟩
        rw [← GA.pt_ext hrI]; exact ⟨_, h0, rfl⟩
      · obtain ⟨r, hr1, hr2⟩ := exists_between huv
        exact ⟨r, ⟨hr1, hr2⟩, by rw [GA.re_ge (h2.trans hr1.le)]; have := h2.trans hr1.le; linarith⟩
    obtain ⟨r, hr, h0⟩ := key
    exact ⟨r, hr, by rw [ex, deck_re]; exact h0⟩

/-- Up to its end, the stopped line is not on the far side of the held line. -/
theorem Guest.closed {k : ℝ} {x y : Passage} {a b : ℂ} {e : Side} (g : Guest k 1 x y a b e) {t : ℝ} (ht : t ≤ 1) : y.pos t ∉ far e x.pos := by
  rw [← mem_near g.fst.line]
  have h1 : MapsTo y.pos (Iio 1) (closure (near e x.pos)) := fun u hu => (mem_near g.fst.line).2 (g.stay hu)
  have h2 := h1.closure g.snd.line.cont
  rw [closure_closure, closure_Iio] at h2
  exact h2 ht

/-- **`StayStep`** from the calibration of the lines and the lines of the edge in small windows. -/
theorem stayStep_of_parts (hC : CalStep) (hC' : CalLineStep) (hCov : N79_1Cov.CoverHalf) (hMeet : N79_1RulHld.CopyMeetStep) (hBase : N79_1RulHld.CopyBaseStep) :
    N79_1RulMov.StayStep := by
  intro p hp hL I hI hs hm second
  have hM : 0 < I.modulus := hI.2.2.2.1
  set Q : Set ℝ := range fun x : ℤ × Bool => (if x.2 then I.force else I.driver) + fullTurn * x.1 with hQd
  have hQ : Q.Countable := countable_range _
  have hd := hp.2.1
  have hr := hp.2.2
  have hs1 : I.driver < I.force := by linarith [hs.1]
  have hs2 : I.force < I.driver + fullTurn := by linarith [hs.2]
  filter_upwards [N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI _), ae_restrict_of_ae (lines_long hI (hL I hI hs)),
    ae_restrict_of_ae (ae_all_iff.2 fun j : ℤ => ae_all_iff.2 fun s : Bool => meet_line hC hC' j s (!s) p hp hL I hI hs),
    ae_restrict_of_ae (N79_1RulBas.ae_fine hp hI), ae_restrict_of_ae (N79_1RulBas.nearEdges_of hCov p hp hL I hI hs),
    ae_restrict_of_ae (ae_all_iff.2 fun s : Bool => N79_1Clo.ae_edges hCov hp hI s), ae_restrict_of_ae (N79_1RulMrk.markStep p hp hL I hI hs),
    ae_restrict_of_ae (ae_all_iff.2 fun s : Bool => line_off hp hI s hQ), ae_restrict_of_ae (hMeet p hp hL I hI hs), ae_restrict_of_ae (hBase p hp hL I hI hs)]
    with h gA hlong hmeet hfine hnear hedge hmark hoff h9 h10 L hL'
  obtain ⟨n, B, hn, hB, hf, h1, T, hT, e⟩ := hlong second L hL'
  have gB : Strand p I h second B := ⟨hB, _, hn, strand_of hM hB hn hf h1⟩
  obtain ⟨m, -, GB⟩ := gB.2
  set A := held second (I.experiment p h) with hA
  have GA := graph_of hM gA
  obtain ⟨m1, -, m3⟩ := hmark _ _ gA
  have mB : ∀ (i : ℤ) (e : Bool), pt (deck i (value (I.start e))) ∉ B.openTrace := by
    rintro i e ⟨t, ht, e1⟩
    exact hoff second B hB.1 hB.2.2.2.2 t ht _ ⟨(i, e), rfl⟩ (e1.trans (N79_1RulMrk.mark_eq I i e))
  have nB : EdgeNear p I h second B := fun t ht hst N hN =>
    N79_1Clo.near_base hM (hedge second) hB.1 hB.2.1 hB.2.2.2.1 hB.2.2.2.2 ht hst hN
  have hss : (!(!second)) = second := by cases second <;> rfl
  have G : ∀ (j : ℤ) (e : Side), 0 < -e.sign * ((deck j (value (I.start second))).im - (deck 0 (value (I.start (!second)))).im) →
      0 < e.sign * ((-turn p second - j * p.r) - -turn p (!second)) →
      ∀ t ≤ 1, deck j (ext B t) ∉ far e (deck 0 ∘ ext A) := fun j e a1 a2 t ht =>
    (guest_of hI gA gB (fun u hu v hv => by
      have := hmeet j (!second) A B gA (by rw [hss]; exact gB) u hu v hv
      rwa [hss] at this) hfine (hnear _ _ gA) nB m1 mB m3 a1 a2).closed ht
  have cp := N79_1RulHld.copy_pair hp hM gA (h9 _ _ gA) (h10 _ _ gA) m1 m3
  have hd0 : ∀ f : ℝ → ℂ, deck 0 ∘ f = f := fun f => funext fun t => deck_zero _
  -- the two sides
  have key : ∀ t ∈ Icc (0:ℝ) 1, ext B t ∈ closure (I.gap A second) := by
    intro t ht
    cases second
    · -- the held line is the second one
      have k1 := G 0 .right (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      have k2 := G 1 .left (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      rw [hd0] at k1 k2
      rw [deck_zero] at k1
      rw [show (1:ℤ) = -(-1) by norm_num, far_deck] at k2
      obtain ⟨c1, c2⟩ := cp.shift (j := -1) (X := (I.extendedLine A).translate (-1)) (Y := I.extendedLine A)
        (funext fun t => by show deck (-1) _ = deck (-1) (deck 0 _); rw [deck_zero]; rfl)
        (funext fun t => by show _ = deck (-1) (deck 1 _); rw [deck_deck, add_neg_cancel, deck_zero]; rfl)
      exact mem_gap (deck_proper GA.proper (j := -1) rfl) GA.proper rfl rfl c1 c2 k2 k1
    · have k1 := G 0 .left (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      have k2 := G (-1) .right (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      rw [hd0] at k1 k2
      rw [deck_zero] at k1
      rw [far_deck] at k2
      obtain ⟨c1, c2⟩ := cp.shift (j := 0) (X := I.extendedLine A) (Y := (I.extendedLine A).translate 1)
        (funext fun t => by show _ = deck 0 (deck 0 _); rw [deck_zero, deck_zero]; rfl)
        (funext fun t => by show _ = deck 0 (deck 1 _); rw [deck_zero]; rfl)
      exact mem_gap GA.proper (deck_proper GA.proper (j := 1) rfl) rfl rfl c1 c2 k1 k2
  -- the traces
  intro x hx
  refine ⟨?_, (hL'.2.2.2.1 hx).symm.symm⟩
  rw [← e, N15_1.trace_part B le_rfl hT.1 hT.2] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
  rw [← GB.pt_ext ht']
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, key t ht', rfl⟩

end IGBlueprint.Lib.N79_1RulSty
