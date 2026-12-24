import IGBlueprint.Lib.N62_8FinStRes
import IGBlueprint.Lib.N5_4FirstVisit
import IGBlueprint.Lib.N2_9T
import IGBlueprint.Lib.N11_4SdmPce

/-! # Node 11.4, seen twins: a fine stage restarted at an interior time

`later_fine`: the restarted stage is a fine stage for the remaining word. (`N62_8FinStRes` for `N11_1FinDefs.Fine`, where the path need not be injective at
the lifetime.) `simple_of`: a path which is injective before the lifetime is simple in the sense of 2.8. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N62_8Fin (later later_shift later_reword)
open InteractingSLE.MartChar.RealFlow InteractingSLE.Certify2426
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N62_8Fin (force_real)

variable {X : Stage} {w : Word} {q : ℝ≥0} {k : ℝ} {g : HField}

/-- **Simple up to the lifetime is enough.** -/
theorem simple_of {b : Stage} (hg : b.generated) (hW : Continuous b.W) (h0 : b.W 0 = 0) (hi : InjOn b.η {s : ℝ≥0 | (s : ℝ≥0∞) < b.life}) :
    N2_8.SimpleStage b := by
  have cutg : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < b.life → InteractingSLE.IsGeneratingTrace b.W t b.η ∧ InjOn b.η {s : ℝ≥0 | (s : ℝ≥0∞) ≤ t} := fun {t} ht =>
    ⟨InteractingSLE.LP.isGeneratingTrace_mono hg.1 ht.le, hi.mono fun s (hs : (s : ℝ≥0∞) ≤ t) => hs.trans_lt ht⟩
  refine ⟨hi, fun t ht0 ht him => ?_, fun s x hx t hs => ?_⟩
  · obtain ⟨h1, h2⟩ := cutg ht
    exact N2_8.exists_record (a := { b with life := (t : ℝ≥0∞) }) h1 hW h0 h2 ht0 le_rfl him
  · obtain ⟨hs0, hs1, hs2, hs3⟩ := hs
    have ht0 : 0 < t := pos_iff_ne_zero.2 hs0
    rcases lt_or_eq_of_le hs1 with ht | ht
    · obtain ⟨h1, h2⟩ := cutg ht
      exact N2_8.swallow_record (a := { b with life := (t : ℝ≥0∞) }) h1 hW h0 h2 hx ⟨hs0, le_rfl, hs2, hs3⟩
    · have hR := N2_8.realSwallowAt_of_swallows (a := b.toDrive) ⟨hs0, hs1, hs2, hs3⟩
      -- before the end the path meets no real point beyond `x`
      cases s with
      | right =>
        have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
        obtain ⟨c, hc, he⟩ := N2_8.visit_of_swallow hg.1 hW h0 hx0 hs1 hR
        have hc0 := hx0.trans_le hc
        refine ⟨⟨by rw [he, Complex.ofReal_im], by show 0 < (1 : ℝ) * _; rw [he, Complex.ofReal_re, one_mul]; exact hc0, fun u hu hu0 => ?_⟩, ?_⟩
        · show (1 : ℝ) * _ < (1 : ℝ) * _
          rw [he, Complex.ofReal_re, one_mul, one_mul]
          refine lt_of_lt_of_le (not_le.1 fun h => ?_) hc
          have hu' : (u : ℝ≥0∞) < b.life := (ENNReal.coe_lt_coe.2 hu).trans_le hs1
          exact N2_9.not_exposed_of_eta hg hW h0 hu' hx0 h (Complex.ext (by rw [Complex.ofReal_re]) (by rw [hu0, Complex.ofReal_im])) (hs3 u hu)
        · rw [he, Complex.ofReal_re, abs_of_pos hx0, abs_of_pos hc0]; exact hc
      | left =>
        have hx0 : x < 0 := by have h1 : 0 < (-1 : ℝ) * x := hx; linarith
        obtain ⟨c, hc, he⟩ := N2_8.visit_of_swallow (InteractingSLE.LP.isGeneratingTrace_reflect hg.1) hW.neg (by simp [h0]) (neg_pos.2 hx0) hs1
          (N2_8.realSwallowAt_neg hR)
        have hη : b.η t = ((-c : ℝ) : ℂ) := by
          have h1 := congrArg InteractingSLE.LP.reflectC he
          rwa [InteractingSLE.LP.reflectC_reflectC, N2_8.reflectC_ofReal] at h1
        have hc0 : 0 < c := (neg_pos.2 hx0).trans_le hc
        refine ⟨⟨by rw [hη, Complex.ofReal_im], by show 0 < (-1 : ℝ) * _; rw [hη, Complex.ofReal_re]; linarith, fun u hu hu0 => ?_⟩, ?_⟩
        · show (-1 : ℝ) * _ < (-1 : ℝ) * _
          rw [hη, Complex.ofReal_re]
          have hu' : (u : ℝ≥0∞) < b.life := (ENNReal.coe_lt_coe.2 hu).trans_le hs1
          have e : b.η u = (((b.η u).re : ℝ) : ℂ) := Complex.ext (by rw [Complex.ofReal_re]) (by rw [hu0, Complex.ofReal_im])
          have : x < (b.η u).re := not_le.1 fun h => by
            rcases h.lt_or_eq with h | h
            · exact N5_1.not_exposed_left hg hW h0 hu' e hx0 h (hs3 u hu)
            · have hu0' : 0 < u := pos_iff_ne_zero.2 fun e0 => by
                rw [e0, hg.1.1] at h; exact hx0.ne (by simpa using h.symm)
              exact N5_4.real_visit_not_exposed hg hW h0 hu0' hu'.le (h ▸ e) (hs3 u hu)
          linarith
        · rw [hη, Complex.ofReal_re, abs_of_neg hx0, abs_neg, abs_of_pos hc0]; exact hc

theorem future_gen (hX : Fine w X) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) : futureStage X q ∈ Gen := by
  obtain ⟨b, hb, hbW, -, -⟩ := exists_long hX hq0 hq.le
  have hW : Continuous b.W := hb.good.2.2.1.1
  have hγ : InteractingSLE.IsGeneratingTrace b.W ⊤ b.η := by have h := hb.good.1.1; rwa [hb.good.2.1] at h
  have htr : Tendsto (fun s => ‖b.η s‖) atTop atTop := by
    have h := PathMeasurable.tendsto_end hb.good.1
    exact N2_8Transfer.tendsto_norm_of_pole (by rwa [Stage.endPoint, ite_eq_left hb.good.2.1] at h)
  obtain ⟨η₂, hη₂, htr₂, -, -⟩ := InteractingSLE.Supp8.GB8.exists_restart_trace hW hb.good.2.2.2 hγ htr q
  rw [hbW] at hη₂
  set d : Drive := ⟨fun u => X.W (q + u) - X.W q, fun _ _ _ => 0, X.life - q⟩ with hd
  have hdW : Continuous d.W := (hX.traced.frozen.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have h1 : InteractingSLE.IsGeneratingTrace d.W d.life η₂ := InteractingSLE.LP.isGeneratingTrace_mono hη₂ le_top
  have h2 := StageLaw.generated_ctrace h1 hdW (by show X.W (q + 0) - X.W q = 0; rw [add_zero, sub_self]) fun _ => htr₂
  exact futureStage_gen (b := ⟨d, StageLaw.ctrace d⟩) hX.traced.frozen.1 h2 rfl rfl rfl

theorem later_gen (hX : Fine w X) (hG : futureStage X q ∈ Gen) : (later X w q).generated := by
  have h := generated_of_mem hG
  have e : (futureStage X q).W = (later X w q).W := by
    funext u
    show StageLaw.reg X.W (q + u) - StageLaw.reg X.W q = _
    rw [StageLaw.reg_eq hX.traced.frozen.1]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨e ▸ h1, h2, h3, h4⟩

theorem later_rst (hX : Fine w X) (hG : futureStage X q ∈ Gen) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) :
    N43_1Fin.Rst X (later X w q) q where
  ga := hX.traced.generated
  gb := later_gen hX hG
  Wa := hX.traced.frozen.1
  Wb := (hX.traced.frozen.1.comp (continuous_const.add continuous_id)).sub continuous_const
  a0 := hX.traced.zero
  b0 := by show X.W (q + 0) - X.W q = 0; rw [add_zero, sub_self]
  pos := hq0
  lt := hq
  life := rfl
  shift _ _ := rfl
  inj := hX.simple.1

theorem later_mem (hX : Fine w X) (hG : futureStage X q ∈ Gen) : later X w q ∈ Gen := by
  have h := later_gen (w := w) hX hG
  have e : (futureStage X q).W = (later X w q).W := by
    funext u
    show StageLaw.reg X.W (q + u) - StageLaw.reg X.W q = _
    rw [StageLaw.reg_eq hX.traced.frozen.1]; rfl
  refine ⟨⟨⟨(hX.traced.frozen.1.comp (continuous_const.add continuous_id)).sub continuous_const, fun s i => ?_, StageLaw.continuous_creg _⟩,
    by show X.W (q + 0) - X.W q = 0; rw [add_zero, sub_self], PathMeasurable.good_of_generated h⟩, h.1, ?_⟩
  · show Continuous fun u => if i < (w.atSide s).length then X.V s i (q + u) - X.W q else 0
    split_ifs
    · exact ((hX.traced.frozen.2.1 s i).comp (continuous_const.add continuous_id)).sub continuous_const
    · exact continuous_const
  · show StageLaw.ctrace (futureDrive X q) = _
    unfold StageLaw.ctrace
    rw [← e]; rfl

/-- The marks move with the restarted path. -/
theorem later_marks (hX : Fine w X) {u : ℝ≥0} (hu : ((q + u : ℝ≥0) : ℝ≥0∞) < X.life) :
    (∀ j, X.toDrive.right w j (q + u) - X.W q =
      rightImg (later X w q).toDrive.realDriver (X.toDrive.right w j q - X.W q) u) ∧
    ∀ i, X.toDrive.left w i (q + u) - X.W q =
      -rightImg (-(later X w q).toDrive.realDriver) (-(X.toDrive.left w i q - X.W q)) u := by
  have hc : Continuous X.toDrive.realDriver := hX.traced.frozen.1.comp continuous_real_toNNReal
  have hq : (q : ℝ≥0∞) < X.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) hu
  obtain ⟨r1, l1⟩ := force_real hX.traced.frozen.1 hX.traced.transports hq
  obtain ⟨r2, l2⟩ := force_real hX.traced.frozen.1 hX.traced.transports hu
  have e0 : X.W q = X.toDrive.realDriver q := by show _ = X.W (q : ℝ).toNNReal; rw [Real.toNNReal_coe]
  have ec : Continuous (InteractingSLE.Sec5.Prop59NodeTree.shiftDrv X.toDrive.realDriver q) :=
    (hc.comp (by fun_prop)).sub continuous_const
  have hag : EqOn (InteractingSLE.Sec5.Prop59NodeTree.shiftDrv X.toDrive.realDriver q) (later X w q).toDrive.realDriver (Icc 0 (u : ℝ)) :=
    fun s hs => (later_shift hs.1).symm
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [r1 j, r2 j, e0, NNReal.coe_add, ← InteractingSLE.Sec5.Prop59NodeTree.rightImg_shiftDrv hc q.coe_nonneg u.coe_nonneg]
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr ec u.coe_nonneg hag.symm _).symm
  · have h1 := InteractingSLE.Sec5.Prop59NodeTree.rightImg_shiftDrv hc.neg q.coe_nonneg u.coe_nonneg (-w.xL i)
    rw [l1 i, l2 i, e0, NNReal.coe_add]
    have h2 : -(-rightImg (-X.toDrive.realDriver) (-w.xL i) q - X.toDrive.realDriver q) =
        rightImg (-X.toDrive.realDriver) (-w.xL i) q - (-X.toDrive.realDriver) q := by
      simp only [Pi.neg_apply]; ring
    have ec' : Continuous (InteractingSLE.Sec5.Prop59NodeTree.shiftDrv (-X.toDrive.realDriver) q) :=
      (hc.neg.comp (by fun_prop)).sub continuous_const
    have h3 := InteractingSLE.Sec7.Lemma71B.rightImg_congr (w := -(later X w q).toDrive.realDriver) ec' u.coe_nonneg
      (fun s hs => by
        show -(later X w q).toDrive.realDriver s = -X.toDrive.realDriver (q + s) - -X.toDrive.realDriver q
        rw [later_shift hs.1]; show -(X.toDrive.realDriver (q + s) - X.toDrive.realDriver q) = _; ring)
      (rightImg (-X.toDrive.realDriver) (-w.xL i) q - (-X.toDrive.realDriver) q)
    rw [h2, h3, h1]
    simp only [Pi.neg_apply]; ring

theorem later_drv (hX : Fine w X) : Continuous (later X w q).toDrive.realDriver :=
  ((hX.traced.frozen.1.comp (continuous_const.add continuous_id)).sub continuous_const).comp continuous_real_toNNReal

/-- **The restarted stage is a fine stage for the remaining word.** -/
theorem later_fine (hX : Fine w X) (ho : w.ordered) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) :
    Fine (X.reword w q) (later X w q) := by
  have hG := future_gen hX hq0 hq
  have R := later_rst hX hG hq0 hq
  have ho := IGBlueprint.Lib.N4_1Gap.reword_ordered hX.traced ho hq.le
  have hi : InjOn (later X w q).η {s : ℝ≥0 | (s : ℝ≥0∞) < (later X w q).life} := fun s hs s' hs' e => by
    have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift s
    rw [e, N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift s'] at h1
    have hh : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < (later X w q).life → ((q + u : ℝ≥0) : ℝ≥0∞) < X.life := fun {u} hu => by
      rw [ENNReal.coe_add, add_comm]; exact lt_tsub_iff_right.1 hu
    exact (add_left_cancel (R.inj (hh hs') (hh hs) (N11_1FinGeo.pt_inj h1))).symm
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
  refine ⟨⟨⟨R.Wb, fun s i => ?_, fun s i hsi => ?_, fun t ht => ?_⟩, R.gb, R.b0, fun i => ?_, fun j => ?_, fun t ht => ⟨fun i => ?_, fun j => ?_⟩⟩,
    ⟨later_mem hX hG, tsub_pos_of_lt hq⟩, simple_of R.gb R.Wb R.b0 hi⟩
  · show Continuous fun u => if i < (w.atSide s).length then X.V s i (q + u) - X.W q else 0
    split_ifs
    · exact ((hX.traced.frozen.2.1 s i).comp (continuous_const.add continuous_id)).sub continuous_const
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
    obtain ⟨h3, h4⟩ := hX.traced.frozen.2.2.2 _ h1
    refine ⟨?_, fun s i => ?_⟩
    · show X.W (q + t) - X.W q = X.W (q + (X.life - q).toNNReal) - X.W q
      rw [h2, h3]
    · show (if i < (w.atSide s).length then X.V s i (q + t) - X.W q else 0) =
        if i < (w.atSide s).length then X.V s i (q + (X.life - q).toNNReal) - X.W q else 0
      rw [h2, h4]
  · have hi' : i.val < w.left.length := by have := i.2; simpa [Stage.reword] using this
    show (if i.val < (w.atSide .left).length then X.V .left i (q + 0) - X.W q else 0) = _
    rw [ite_eq_left (show i.val < (w.atSide .left).length from hi'), add_zero]
    exact (congrArg Prod.fst (List.get_ofFn (fun i => (X.toDrive.left w i q - X.W q, w.ρL i)) i)).symm
  · have hj' : j.val < w.right.length := by have := j.2; simpa [Stage.reword] using this
    show (if j.val < (w.atSide .right).length then X.V .right j (q + 0) - X.W q else 0) = _
    rw [ite_eq_left (show j.val < (w.atSide .right).length from hj'), add_zero]
    exact (congrArg Prod.fst (List.get_ofFn (fun i => (X.toDrive.right w i q - X.W q, w.ρR i)) j)).symm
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

end IGBlueprint.Lib.N11_4Sdm
