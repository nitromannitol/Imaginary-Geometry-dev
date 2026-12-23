import IGBlueprint.Lib.N78_MobTxt
import IGBlueprint.Lib.N78_MirMea
import IGBlueprint.Lib.N78_MshTop
import IGBlueprint.Lib.N62_6FinQCWgt

/-!
# Node 78.1, `NoBankStep`: for `q ≤ 8/3` the continuation never comes back to the seed line

Seen from the chosen corner, the word of the slit has the weight sum `0` on the near bank of the seed line (`N78_Msh.shape_word`) and `2 - q` on the far bank
(`far_word`). Both are at least `avoid q = q/2 - 2` when `q ≤ 8/3`, so the chord does not touch the banks (`ae_free`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mos

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q A B : ℝ} {w : Word} {z : ℂ}

/-- **The weight sum on the far bank.** -/
theorem far_word (hq : flowing q) {h : HField} (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam)
    (hG : Goes (arr q w z h)) : ∀ t, |(arr q w z h).seam - (arr q w z h).port (arr q w z h).chosen| < t →
      t < |(arr q w z h).port (arr q w z h).chosen.opp - (arr q w z h).port (arr q w z h).chosen| →
        (contWord q w z h).cum (arr q w z h).chosen.opp t = 2 - q := by
  set a := arr q w z h with ha
  have hl := N62_7Fin.lam_pos hq
  have hP : period q = (4 - q) * lam q := (div_eq_iff hl.ne').1 (N62_6Fin.QC.period_lam hq)
  have hv : a.slitData.valid := N62_7Fin.slit_valid S (N7_1H.stepsOf_valid q w)
  obtain ⟨-, ht, -⟩ := hG
  have hmid : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  have hin : ∀ t, a.corners.1 ≤ t → t ≤ a.corners.2 → a.slitData.value t = arriveHeight q a.index (if t < a.seam then .left else .right) := fun t h1 h2 => by
    show (if t < a.corners.1 ∨ a.corners.2 < t then _ else _) = _
    rw [ite_eq_right (not_or.2 ⟨not_lt.2 h1, not_lt.2 h2⟩)]; rfl
  intro t ht0 ht1
  have htp : 0 ≤ t := (abs_nonneg _).trans ht0.le
  by_cases hi : a.index ≤ 0
  · have hch : a.chosen = .right := ite_eq_left hi
    have h0 : a.index = 0 := by
      have : a.turns = (-a.index).toNat := ite_eq_left hi
      omega
    have hr2 : arriveHeight q 0 .left = lam q - period q := by
      show lam q - period q + ((0:ℤ):ℝ) * period q = _
      simp
    show (a.slitData.word q (a.port a.chosen) 0).cum a.chosen.opp t = _
    rw [hch] at ht0 ht1 ⊢
    have ht0 : |a.seam - a.corners.2| < t := ht0
    have ht1 : t < |a.corners.1 - a.corners.2| := ht1
    rw [abs_of_neg (by linarith [hmid.2])] at ht0
    rw [abs_of_neg (by linarith [hmid.1, hmid.2])] at ht1
    have h1 := N5_2Fin.cum_left_lim (k := q) hq.1 hv a.corners.2 0 htp
    obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hv (-t + a.corners.2)).and
      (Ioo_mem_nhdsLT (show a.corners.1 < -t + a.corners.2 by linarith))).exists
    have h5 : y < a.seam := by linarith [h4.2]
    rw [hin y h4.1.le (h5.trans hmid.2).le, ite_eq_left h5, h0, hr2, hP] at h3
    rw [← h3, zero_mul, add_zero] at h1
    show (a.slitData.word q a.corners.2 0).cum .left t = _
    have h6 : lam q * ((a.slitData.word q a.corners.2 0).cum .left t - (2 - q)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hl.ne')
  · have hch : a.chosen = .left := ite_eq_right hi
    have h0 : a.index = 1 := by
      have : a.turns = (a.index - 1).toNat := ite_eq_right hi
      omega
    have hr1 : arriveHeight q 1 .right = -lam q + period q := by
      show -lam q + ((1:ℤ):ℝ) * period q = _
      simp
    show (a.slitData.word q (a.port a.chosen) 0).cum a.chosen.opp t = _
    rw [hch] at ht0 ht1 ⊢
    have ht0 : |a.seam - a.corners.1| < t := ht0
    have ht1 : t < |a.corners.2 - a.corners.1| := ht1
    rw [abs_of_pos (by linarith [hmid.1])] at ht0
    rw [abs_of_pos (by linarith [hmid.1, hmid.2])] at ht1
    have h1 := N5_2Fin.cum_right_lim (k := q) hq.1 hv a.corners.1 0 htp
    obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hv (t + a.corners.1)).and
      (Ioo_mem_nhdsGT (show t + a.corners.1 < a.corners.2 by linarith))).exists
    have h5 : a.seam < y := by linarith [h4.1]
    rw [hin y (hmid.1.trans h5).le h4.2.le, ite_eq_right (not_lt.2 h5.le), h0, hr1, hP] at h3
    rw [← h3, zero_mul, add_zero] at h1
    show (a.slitData.word q a.corners.1 0).cum .right t = _
    have h6 : lam q * ((a.slitData.word q a.corners.1 0).cum .right t - (2 - q)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hl.ne')

/-- **The banks are not touched.** -/
theorem ae_free (hq : flowing q) (hq' : q ≤ 8 / 3) {v : Word} (hv : v.legal) {s : Side} {m o : ℝ} (hm : 0 < s.sign * m) (hmo : s.sign * m < s.sign * o)
    (h0 : ∀ t, 0 < t → t < |m| → v.cum s t = 0) (h1 : ∀ t, |m| < t → t < |o| → v.cum s t = 2 - q) :
    ∀ᵐ h ∂v.field q, (graphPath q v h).trace ⊆ closure half ∧ ∀ y ∈ uIcc o 0 \ {0}, realPt y ∉ (graphPath q v h).trace := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hr := N5_2.ready_of_legal hv
  have hav : avoid q ≤ 2 - q := by unfold avoid; linarith
  have ho : o ≠ 0 := fun h => by rw [h, mul_zero] at hmo; exact lt_irrefl _ (hm.trans hmo)
  have hJ : OpenReading v s {y | s.sign * m < s.sign * y ∧ s.sign * y < s.sign * o} (2 - q) ∧
      uIcc o 0 \ {0} ⊆ (uIcc m 0 \ {0}) ∪ insert o {y | s.sign * m < s.sign * y ∧ s.sign * y < s.sign * o} := by
    cases s
    · have hm : 0 < (-1 : ℝ) * m := hm
      have hmo : (-1 : ℝ) * m < (-1 : ℝ) * o := hmo
      have e : {y : ℝ | Side.sign .left * m < Side.sign .left * y ∧ Side.sign .left * y < Side.sign .left * o} = Ioo o m := by
        ext y
        show ((-1 : ℝ) * m < (-1 : ℝ) * y ∧ (-1 : ℝ) * y < (-1 : ℝ) * o) ↔ _
        exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      rw [e]
      refine ⟨⟨isOpen_Ioo, ⟨nonempty_Ioo.2 (by linarith), isPreconnected_Ioo⟩, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
      · show 0 < (-1 : ℝ) * y
        linarith [hy.2]
      · refine h1 _ ?_ ?_
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
        · rw [abs_of_neg (by linarith [hy.2]), abs_of_neg (by linarith)]; linarith [hy.1]
      · rw [uIcc_of_le (by linarith)] at hy ⊢
        rcases le_or_gt m y with h | h
        · exact .inl ⟨⟨h, hy.1.2⟩, hy.2⟩
        · rcases hy.1.1.eq_or_lt with h2 | h2
          · exact .inr (.inl h2.symm)
          · exact .inr (.inr ⟨h2, h⟩)
    · have hm : 0 < (1 : ℝ) * m := hm
      have hmo : (1 : ℝ) * m < (1 : ℝ) * o := hmo
      have e : {y : ℝ | Side.sign .right * m < Side.sign .right * y ∧ Side.sign .right * y < Side.sign .right * o} = Ioo m o := by
        ext y
        show ((1 : ℝ) * m < (1 : ℝ) * y ∧ (1 : ℝ) * y < (1 : ℝ) * o) ↔ _
        exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [e]
      refine ⟨⟨isOpen_Ioo, ⟨nonempty_Ioo.2 (by linarith), isPreconnected_Ioo⟩, fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
      · show 0 < (1 : ℝ) * y
        linarith [hy.1]
      · refine h1 _ ?_ ?_
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hy.1])]; exact hy.1
        · rw [abs_of_pos (by linarith [hy.1]), abs_of_pos (by linarith)]; exact hy.2
      · rw [uIcc_of_ge (by linarith)] at hy ⊢
        rcases le_or_gt y m with h | h
        · exact .inl ⟨⟨hy.1.1, h⟩, hy.2⟩
        · rcases hy.1.2.eq_or_lt with h2 | h2
          · exact .inr (.inl h2)
          · exact .inr (.inr ⟨h, h2⟩)
  have h2 : ∀ᵐ h ∂v.field q, Disjoint (graphPath q v h).realTrace {y | s.sign * m < s.sign * y ∧ s.sign * y < s.sign * o} :=
    (N7_4Fin.ae_chordal hq.1 hv.1 (Q := fun c => Disjoint c.realTrace _)).1 (N5_1Full.n5_1_full q v s _ _ hk hr hJ.1 hav)
  filter_upwards [N78_Msh.ae_whole hq hv hm ho h0, h2] with h a b
  refine ⟨a.1.2.2.2, fun y hy hyt => ?_⟩
  rcases hJ.2 hy with h3 | rfl | h3
  · exact a.2.1 y h3 hyt
  · exact a.2.2 hyt
  · exact Set.disjoint_left.1 b hyt h3

/-- The curve `C` never comes to `L` inside the half-plane. -/
def Nob (C L : Curve) : Prop := ∀ t ∈ Ioo (0:ℝ) 1, C.run t ∈ half → C.run t ∉ L.trace

/-- **The image of a curve which does not touch the banks.** -/
theorem image_free {L : Curve} {x p : ℝ} {e : Side → ℝ} (S : Slit L z x e p) (s : Side) {c : Curve} (hc : c.trace ⊆ closure half)
    (ho : ∀ y ∈ uIcc (e s.opp - e s) 0 \ {0}, realPt y ∉ c.trace) : Nob (c.map (Fy L (e s))) L := by
  intro t ht h1 h2
  have hT : (c.map (Fy L (e s))).trace = Fy L (e s) '' c.trace := N19_2.trace_map_eq hc (Fy_cont S _)
  obtain ⟨u, hu, hu'⟩ : (c.map (Fy L (e s))).run t ∈ Fy L (e s) '' c.trace := hT ▸ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  rw [← hu'] at h1 h2
  by_cases hh : u ∈ half
  · have h3 : Fy L (e s) u ∈ pt '' N59_2Fin.ext L := Fy_half S (e s) ▸ mem_image_of_mem _ hh
    obtain ⟨v, hv, hv'⟩ := h3
    rw [← hv'] at h2
    exact (S.ext_sub_H hv).2 h2
  rcases N7_3Fin.closed_cases (hc hu) with h | h | ⟨r, rfl⟩
  · exact hh h
  · rw [h, Fy_pole S] at h1
    obtain ⟨v, -, hv⟩ := h1
    exact OnePoint.coe_ne_infty _ hv
  · by_cases h3 : r + e s ∈ Icc (e .left) (e .right)
    · by_cases h4 : r = 0
      · rw [h4, Fy_real S, zero_add, ← S.f_real, (S.corner _).2 (by cases s; exacts [.inl rfl, .inr rfl])] at h1
        obtain ⟨v, hv, hv'⟩ := h1
        rw [show v = (x : ℂ) from OnePoint.coe_injective hv'] at hv
        have : 0 < ((x : ℝ) : ℂ).im := hv
        simp at this
      · refine ho r ⟨?_, h4⟩ hu
        cases s
        · exact mem_uIcc.2 (.inr ⟨by linarith [h3.1], by show r ≤ e .right - e .left; linarith [h3.2]⟩)
        · exact mem_uIcc.2 (.inl ⟨by show e .left - e .right ≤ r; linarith [h3.1], by linarith [h3.2]⟩)
    · rw [Fy_real S, (S.out_real h3).2] at h1
      obtain ⟨v, hv, hv'⟩ := h1
      rw [OnePoint.coe_injective hv'] at hv
      have : 0 < (((N59_2Fin.hf L ((r + e s : ℝ) : ℂ)).re : ℝ) : ℂ).im := hv
      simp at this

theorem null_nob {μ : Measure HField} [IsFiniteMeasure μ] {C L : HField → Curve} (hC : AEMeasurable C μ) (hL : AEMeasurable L μ) :
    NullMeasurableSet {h | Nob (C h) (L h)} μ := by
  have hr : Measurable fun p : HField × ℝ => (hC.mk C p.1).run p.2 :=
    N79_1Cross.measurable_run.comp ((hC.measurable_mk.comp measurable_fst).prodMk measurable_snd)
  have h1 : MeasurableSet {p : HField × ℝ | (hC.mk C p.1).run p.2 ∈ half} := hr N1_2.isRegion_half.1.measurableSet
  have h2 : MeasurableSet {p : HField × ℝ | (hC.mk C p.1).run p.2 ∈ (hL.mk L p.1).trace} :=
    (hr.prodMk (hL.measurable_mk.comp measurable_fst)) ExtWangWuLevel.measurableSet_mem_trace_pair
  have h3 := N78_Mir.null_times (μ := μ) (h1.inter h2) (ι := Empty) (I := fun _ => univ) (fun i => i.elim) (R := fun _ => univ) fun i => i.elim
  refine h3.congr ?_
  filter_upwards [hC.ae_eq_mk, hL.ae_eq_mk] with h a b
  have h4 : Nob (hC.mk C h) (hL.mk L h) ↔ ∀ s ∈ Ioo (0:ℝ) 1, (h, s) ∈ {p : HField × ℝ | (hC.mk C p.1).run p.2 ∈ half} ∩
      {p : HField × ℝ | (hC.mk C p.1).run p.2 ∈ (hL.mk L p.1).trace} → ∃ i : Empty, s ∈ (univ : Set ℝ) ∧ h ∈ (univ : Set HField) :=
    ⟨fun a s hs c => absurd c.2 (a s hs c.1), fun a s hs c d => (a s hs ⟨c, d⟩).elim fun i _ => i.elim⟩
  exact propext (h4.symm.trans (iff_of_eq (congrArg₂ Nob a.symm b.symm)))

/-- **The continuation does not come back.** -/
theorem nob_ae (hq : flowing q) (hq' : q ≤ 8 / 3) (hw : (Word.adjacent A B).legal) (hz : z ∈ H) : ∀ᵐ h ∂(Word.adjacent A B).field q,
    Goes (arr q (Word.adjacent A B) z h) → Nob (contLine q (Word.adjacent A B) z h) (arr q (Word.adjacent A B) z h).stem := by
  set w := Word.adjacent A B with hwd
  have hj : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit → (arr q w z h).jumpLaw := by
    have h := N62_1Fin.jumps (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
    rwa [N43_2Fin.law_stepsOf w] at h
  have hstem : AEMeasurable (fun h => (arr q w z h).stem) (w.field q) :=
    (N62_5Fin.meas_crv (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).aemeasurable.congr (N78_Moc.ae_stem hq hz)
  have hN : NullMeasurableSet {h | Goes (arr q w z h) → Nob (contLine q w z h) (arr q w z h).stem} (w.field q) := by
    refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union (null_nob (aem_contLine hq hw hz) hstem))
    exact imp_iff_not_or.symm
  refine N43_5Fin.ae_of_fib (d := cod q w z) hN ?_
  filter_upwards [fibres (w := w) hq hz, hj] with h₀ F hj₀
  by_cases hG : Goes (arr q w z h₀)
  · obtain ⟨S, hc, hl, hs⟩ := F.goes hG
    obtain ⟨r1, r2⟩ := N78_Msh.shape_word hq hw S (hj₀ hG.1) hG
    obtain ⟨o1, -⟩ := N78_Msh.offsets S (arr q w z h₀).chosen
    have o2 : (arr q w z h₀).chosen.opp.sign * ((arr q w z h₀).seam - (arr q w z h₀).port (arr q w z h₀).chosen) <
        (arr q w z h₀).chosen.opp.sign * ((arr q w z h₀).port (arr q w z h₀).chosen.opp - (arr q w z h₀).port (arr q w z h₀).chosen) := by
      obtain ⟨m1, m2⟩ := S.mid
      cases (arr q w z h₀).chosen
      · show (1:ℝ) * _ < 1 * ((arr q w z h₀).port .right - _); linarith
      · show (-1:ℝ) * _ < -1 * ((arr q w z h₀).port .left - _); linarith
    have h1 := ae_free hq hq' r1 o1 o2 r2 (far_word hq S hG)
    rw [← hl] at h1
    have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
    filter_upwards [chord_fib hq hw F hG, F.same, hs, ae_of_ae_map hY.aemeasurable h1] with h a b c d hGh
    rw [← a.1] at d
    rw [contLine_eq hGh, b.2.1, c.1, Fy_map S _ d.1]
    exact image_free S (arr q w z h₀).chosen d.1 d.2
  · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

/-- **`NoBankStep`.** -/
theorem noBankStep : N78_Mob.NoBankStep := by
  intro p hp j z hz
  have hl := N78_Moc.moving_legal hp j
  by_cases hq : p.q ≤ 8 / 3
  · filter_upwards [N78_Msh.stem_seed (w := movingWord p j) hp.1 hz, (by
      cases j
      · exact nob_ae hp.1 hq hl hz
      · exact nob_ae hp.1 hq hl hz : ∀ᵐ h ∂(movingWord p j).field p.q,
        Goes (arr p.q (movingWord p j) z h) → Nob (contLine p.q (movingWord p j) z h) (arr p.q (movingWord p j) z h).stem)] with h a b _ hG
    rw [← a]; exact b hG
  · exact .of_forall fun h h' => absurd h' hq

end IGBlueprint.Lib.N78_Mos
