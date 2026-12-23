import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N66_1FinRSid
import IGBlueprint.Lib.N72_8FinGoiDefs

/-!
# Node 72.6, the banks which ride: the strand of a ride has its side heights

`rest_reg`: the rest of a strand is regular (COPY of `N62_8Fin.later_reg`, from `Rst` in place of the Borel set). `stage_sided`: a stage has side charts at the interior points of its
path (as `N62_8Fin.stage_banked`). `strand_hgt`: near a ride the strand has the flow line heights on both sides, in its own field, and side charts, at each time. There is no exceptional
time, and nothing random: the carrier gives the boundary heights `Reads` at a time shortly after.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Hlr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N66_1Fin (Sided reg_sided sided_carry)

variable {X : Stage} {w : Word} {q : ℝ≥0} {k : ℝ} {g : HField}

open InteractingSLE.MartChar.RealFlow InteractingSLE.Certify2426 in
/-- **The rest of a strand is regular.** -/
theorem rest_reg (hX : Reg w X) (R : Rst X (later X w q) q) (hq : (q : ℝ≥0∞) < X.life) (ho : (X.reword w q).ordered) : Reg (X.reword w q) (later X w q) := by
  have hi : InjOn (later X w q).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (later X w q).life} := fun s hs t ht hst => by
    have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
    have h2 : X.η (q + s) = X.η (q + t) := OnePoint.coe_injective ((h1 s).symm.trans ((congrArg (fun z => X.zipChart q (pt z)) hst).trans (h1 t)))
    have h3 : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) ≤ X.life - q → ((q + u : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun hu => by
      rw [ENNReal.coe_add]
      exact (add_le_add_right hu _).trans (add_tsub_cancel_of_le hq.le).le
    exact add_left_cancel (hX.inj (h3 hs) (h3 ht) h2)
  have hlen : ∀ s, ((X.reword w q).atSide s).length = (w.atSide s).length := fun s => by
    cases s <;> simp [Word.atSide, Side.select, Stage.reword]
  have hadd : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < X.life - q → ((q + u : ℝ≥0) : ℝ≥0∞) < X.life := fun {u} hu => by
    rw [ENNReal.coe_add, add_comm]; exact lt_tsub_iff_right.1 hu
  have hstop : ∀ t : ℝ≥0, Continuous ((later X w q).stopW t) ∧ (later X w q).stopW t 0 = 0 := fun t =>
    ⟨R.Wb.comp (continuous_const.min continuous_id), by simp [Drive.stopW, R.b0]⟩
  have hag : ∀ {t r : ℝ≥0}, r ≤ t → EqOn (fun s : ℝ => (later X w q).stopW t s.toNNReal) (later X w q).toDrive.realDriver
      (Icc 0 (r : ℝ)) := fun {t r} hr s hs => by
    show (later X w q).W (min t s.toNNReal) = (later X w q).W s.toNNReal
    rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hr)]
  refine ⟨⟨R.Wb, fun s i => ?_, fun s i hsi => ?_, fun t ht => ?_⟩, R.gb, R.b0, fun t ht => ⟨fun i => ?_, fun j => ?_⟩, hi⟩
  · show Continuous fun u => if i < (w.atSide s).length then X.V s i (q + u) - X.W q else 0
    split_ifs
    · exact ((hX.fr.2.1 s i).comp (continuous_const.add continuous_id)).sub continuous_const
    · exact continuous_const
  · rw [hlen] at hsi
    funext u
    show (if i < (w.atSide s).length then X.V s i (q + u) - X.W q else 0) = 0
    rw [ite_eq_right (not_lt.2 hsi)]
  · have h1 : X.life ≤ ((q + t : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_add, add_comm]; exact tsub_le_iff_right.1 ht
    have hf : X.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
    have h2 : q + (X.life - q).toNNReal = X.life.toNNReal := by
      have h3 : (q : ℝ≥0∞) + (X.life - q) = X.life := add_tsub_cancel_of_le hq.le
      have h4 : X.life - q ≠ ⊤ := ENNReal.sub_ne_top hf
      rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal h4, ENNReal.coe_toNNReal hf, h3]
    obtain ⟨h3, h4⟩ := hX.fr.2.2.2 _ h1
    refine ⟨?_, fun s i => ?_⟩
    · show X.W (q + t) - X.W q = X.W (q + (X.life - q).toNNReal) - X.W q
      rw [h2, h3]
    · show (if i < (w.atSide s).length then X.V s i (q + t) - X.W q else 0) =
        if i < (w.atSide s).length then X.V s i (q + (X.life - q).toNNReal) - X.W q else 0
      rw [h2, h4]
  · obtain ⟨v, hv, -⟩ := existsUnique_isLeftForceImage (hstop t).1 (hstop t).2 (ho.2.1 i)
    refine ⟨v, hv, fun r hr => ?_⟩
    have hi' : i.val < w.left.length := by have := i.2; simpa [Stage.reword] using this
    rw [(isLeftForceImage_iff.1 hv).2.2.2]
    have h1 := (later_marks hX (hadd ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht))).2 ⟨i, hi'⟩
    have h2 : (X.reword w q).xL i = X.toDrive.left w ⟨i, hi'⟩ q - X.W q := by
      exact congrArg Prod.fst (List.get_ofFn (fun i => (X.toDrive.left w i q - X.W q, w.ρL i)) i)
    show (if i.val < (w.atSide .left).length then X.V .left i (q + r) - X.W q else 0) = _
    rw [ite_eq_left (show i.val < (w.atSide .left).length from hi'), h2]
    refine Eq.trans h1 (congrArg Neg.neg ?_)
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr (later_drv hX).neg r.coe_nonneg
      (fun s hs => congrArg Neg.neg (hag hr.2 hs)) _).symm
  · obtain ⟨v, hv, -⟩ := existsUnique_isRightForceImage (hstop t).1 (hstop t).2 (ho.2.2.2 j)
    refine ⟨v, hv, fun r hr => ?_⟩
    have hj' : j.val < w.right.length := by have := j.2; simpa [Stage.reword] using this
    rw [(isRightForceImage_iff.1 hv).2.2.2]
    have h1 := (later_marks hX (hadd ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht))).1 ⟨j, hj'⟩
    have h2 : (X.reword w q).xR j = X.toDrive.right w ⟨j, hj'⟩ q - X.W q := by
      exact congrArg Prod.fst (List.get_ofFn (fun i => (X.toDrive.right w i q - X.W q, w.ρR i)) j)
    show (if j.val < (w.atSide .right).length then X.V .right j (q + r) - X.W q else 0) = _
    rw [ite_eq_left (show j.val < (w.atSide .right).length from hj'), h2]
    exact h1.trans (InteractingSLE.Sec7.Lemma71B.rightImg_congr (later_drv hX) r.coe_nonneg (hag hr.2) _).symm

/-- **A stage has side charts at the interior points of its path** (as `N62_8Fin.stage_banked`). -/
theorem stage_sided (hX : Reg w X) (R : Rst X (later X w q) q) (hb : Reg (X.reword w q) (later X w q)) {a : Passage} {τ : ℝ → ℝ≥0} (A : Rides a X.η X.life τ) (ha0 : a.offset = 0)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < X.life) (hup : ∀ s : ℝ≥0, q < s → s ≤ T → X.η s ∈ IGBlueprint.H) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hqr : q < τ r) (hrT : τ r < T) :
    Sided H a r := by
  have hqT : (q : ℝ) < T := hqr.trans hrT
  obtain ⟨L, h1, h2, h3⟩ := exists_zipTurn R hX
  obtain ⟨T₁, hTT, hT₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have hTT' : (T : ℝ) < T₁ := ENNReal.coe_lt_coe.1 hTT
  have hlife : ∀ s ∈ Ico (0 : ℝ) ((T₁ : ℝ) - q), ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < (later X w q).life := fun s hs => by
    show _ < X.life - q
    refine lt_tsub_iff_right.2 (lt_trans ?_ hT₁)
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ hs.1]
    linarith [hs.2]
  have hbc : Continuous fun s : ℝ => (later X w q).η s.toNNReal := hb.cont.comp continuous_real_toNNReal
  obtain ⟨arg, k1, k2⟩ := arc_secants (c := fun s : ℝ => (later X w q).η s.toNNReal) (u := (T : ℝ) - q) (u₁ := (T₁ : ℝ) - q)
    (by linarith) (by linarith) hbc.continuousOn (fun s hs t ht hst => by
      have := hb.inj (hlife s hs).le (hlife t ht).le hst
      rwa [Real.toNNReal_eq_toNNReal_iff hs.1 ht.1] at this) (by rw [Real.toNNReal_zero]; exact R.gb.1.1)
    (fun s hs => reg_im hb (hlife s hs).le)
  set v : Passage := ⟨Ioo 0 ((T : ℝ) - q), fun s => (later X w q).η s.toNNReal, arg, 0⟩ with hv
  have C := stage_carries R hX h1 h3 A ha0 (v := v) rfl hT rfl (fun _ => rfl) k1 k2 hup 4
  have hqT' : q ≤ T := (hqr.trans hrT).le
  have e1 : q + (T - q) = T := add_tsub_cancel_of_le hqT'
  have hlt : ((T - q : ℝ≥0) : ℝ≥0∞) < (later X w q).life := by
    show _ < X.life - q
    refine lt_tsub_iff_right.2 ?_
    rw [← ENNReal.coe_add, add_comm, e1]; exact hT
  have hB : Sided H v ((τ r : ℝ) - q) := by
    refine reg_sided (t := T - q) (u := (T : ℝ) - q) hb (tsub_pos_of_lt (hqr.trans hrT)) hlt.le (fun s hs => ?_)
      (by linarith) continuousOn_id strictMonoOn_id rfl (NNReal.coe_sub hqT').symm (fun _ _ => rfl) k1 k2 le_rfl ⟨sub_pos.2 hqr, by
        have : (τ r : ℝ) < T := hrT
        linarith⟩
    have hsT : q + s ≤ T := (add_le_add_right hs.2 q).trans e1.le
    exact (R.future hs.1 ((ENNReal.coe_le_coe.2 hsT).trans_lt hT) (hup _ (lt_add_of_pos_right q hs.1) hsT)).1
  have hP := zip_plate hX R.pos R.lt.le
  have hsub : QuantumZipper.H ⊆ insert 0 QuantumZipper.H := subset_insert _ _
  refine sided_carry QuantumZipper.isOpen_H hP.hol hP.inj hP.up (PairLift.mono' h1 hsub) h2 C ?_ rfl hB
  have h4 : ContinuousAt τ r := (A.cont r (Ioo_subset_Ico_self hr)).continuousAt (Ico_mem_nhds hr.1 hr.2)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2, h4.eventually (Ioo_mem_nhds hqr hrT)] with x hx hx'
  exact ⟨hx, hx'⟩

/-- A time of an interval which is good. -/
theorem exists_good {P : ℝ → Prop} {a b : ℝ} (hab : a < b) (h : ∀ᵐ s : ℝ, P s) : ∃ s ∈ Ioo a b, P s := by
  by_contra hn
  push Not at hn
  have h1 : volume (Ioo a b) = 0 := measure_mono_null (fun s hs => hn s hs) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- **Along a ride the strand has its side heights**, in its own field, and side charts. -/
theorem strand_hgt {C : Set Sample} (hC : ∀ p ∈ C, p.1.ready) (hR : ∀ p ∈ C, Reads k p.1 p.2.2) (hX : Reg w X) {b c : ℝ} (hb : 0 < b) (hc : ENNReal.ofReal c < X.life)
    (hgood : ∀ᵐ s : ℝ, s ∈ Ioo b c → Rst X (later X w s.toNNReal) s.toNNReal ∧ (X.reword w s.toNNReal, (X.liftedFuture s.toNNReal, X.active k g s.toNNReal)) ∈ C)
    (hup : ∀ s ∈ Ioo b c, X.η s.toNNReal ∈ H) {a : Passage} {τ : ℝ → ℝ≥0} (A : Rides a X.η X.life τ) (ha0 : a.offset = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hrb : (τ r : ℝ) ∈ Ioo b c) : Banked k g a r ∧ Sided H a r := by
  obtain ⟨q, hq, g1⟩ := exists_good hrb.1 hgood
  obtain ⟨T, hT, g2⟩ := exists_good hrb.2 hgood
  have hq0 : 0 < q := hb.trans hq.1
  have hT0 : 0 < T := hq0.trans (hq.2.trans hT.1)
  obtain ⟨R, m1⟩ := g1 ⟨hq.1, hq.2.trans hrb.2⟩
  obtain ⟨-, m2⟩ := g2 ⟨hrb.1.trans hT.1, hT.2⟩
  have hTl : ((T.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := (ENNReal.ofReal_le_ofReal hT.2.le).trans_lt hc
  have ho := (hC _ m1).1
  have hB := rest_reg hX R R.lt ho
  have hup' : ∀ s : ℝ≥0, q.toNNReal < s → s ≤ T.toNNReal → X.η s ∈ H := fun s h1 h2 => by
    have h3 : q < s := (Real.toNNReal_lt_iff_lt_coe hq0.le).1 h1
    have h4 : (s : ℝ) ≤ T := (Real.le_toNNReal_iff_coe_le hT0.le).1 h2
    have := hup s ⟨hq.1.trans h3, h4.trans_lt hT.2⟩
    rwa [Real.toNNReal_coe] at this
  have h5 : q.toNNReal < τ r := (Real.toNNReal_lt_iff_lt_coe hq0.le).2 hq.2
  have h6 : τ r < T.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hT.1
  exact ⟨stage_banked hX R hB ho A ha0 hTl (hR _ m2) hup' hr h5 h6, stage_sided hX R hB A ha0 hTl hup' hr h5 h6⟩

end IGBlueprint.Lib.N72_6Fin.Hlr
