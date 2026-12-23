import IGBlueprint.Lib.N62_8FinBkEx
import IGBlueprint.Lib.N62_8FinRdTime
import IGBlueprint.Lib.N62_8FinDetMrk
import IGBlueprint.Lib.N43_1FinFut
import IGBlueprint.Lib.N4_6FieldCompose
import InteractingSLE.Spec.Sec5.Prop59NodeTreeFlow
import InteractingSLE.Spec.Sec5.MarkovFlow

/-!
# Node 62.8: the stage restarted at an interior time

`later X w q`: the restarted stage with its moved marks. `later_reg`: it is a regular stage for the remaining word.
`later_reword`, `later_active`: the words and the fields after a further time are those of the first stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N27_4Fin
open InteractingSLE.MartChar.RealFlow InteractingSLE.Certify2426

variable {X : Stage} {w : Word} {q : ℝ≥0} {k : ℝ} {g : HField}

/-- The stage after the time `q`. -/
def later (X : Stage) (w : Word) (q : ℝ≥0) : Stage :=
  ⟨⟨fun u => X.W (q + u) - X.W q, fun s i u => if i < (w.atSide s).length then X.V s i (q + u) - X.W q else 0, X.life - q⟩,
    (futureStage X q).η⟩

theorem later_driver : (later X w q).toDrive.realDriver = fun r => X.toDrive.realDriver (q + max r 0) - X.toDrive.realDriver q := by
  funext r
  show X.W (q + r.toNNReal) - X.W q = X.W ((q : ℝ) + max r 0).toNNReal - X.W (q : ℝ).toNNReal
  rw [Real.toNNReal_add q.coe_nonneg (le_max_right _ _), Real.toNNReal_coe]
  congr 3
  exact NNReal.eq (by simp [Real.coe_toNNReal'])

theorem later_shift {r : ℝ} (hr : 0 ≤ r) : (later X w q).toDrive.realDriver r = shiftDrive X.toDrive.realDriver q r := by
  rw [later_driver]; show _ = X.toDrive.realDriver (q + r) - _
  simp only [max_eq_left hr]

theorem later_gen (hX : Reg w X) (hG : futureStage X q ∈ Gen) : (later X w q).generated := by
  have h := generated_of_mem hG
  have e : (futureStage X q).W = (later X w q).W := by
    funext u
    show StageLaw.reg X.W (q + u) - StageLaw.reg X.W q = _
    rw [StageLaw.reg_eq hX.fr.1]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨e ▸ h1, h2, h3, h4⟩

theorem later_rst (hX : Reg w X) (hG : futureStage X q ∈ Gen) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life) :
    N43_1Fin.Rst X (later X w q) q where
  ga := hX.gen
  gb := later_gen hX hG
  Wa := hX.fr.1
  Wb := (hX.fr.1.comp (continuous_const.add continuous_id)).sub continuous_const
  a0 := hX.zero
  b0 := by show X.W (q + 0) - X.W q = 0; rw [add_zero, sub_self]
  pos := hq0
  lt := hq
  life := rfl
  shift _ _ := rfl
  inj := hX.inj.mono fun _ ht => (show ((_ : ℝ≥0) : ℝ≥0∞) < X.life from ht).le

/-- The marks move with the restarted path. -/
theorem later_marks (hX : Reg w X) {u : ℝ≥0} (hu : ((q + u : ℝ≥0) : ℝ≥0∞) < X.life) :
    (∀ j, X.toDrive.right w j (q + u) - X.W q =
      rightImg (later X w q).toDrive.realDriver (X.toDrive.right w j q - X.W q) u) ∧
    ∀ i, X.toDrive.left w i (q + u) - X.W q =
      -rightImg (-(later X w q).toDrive.realDriver) (-(X.toDrive.left w i q - X.W q)) u := by
  have hc : Continuous X.toDrive.realDriver := hX.fr.1.comp continuous_real_toNNReal
  have hq : (q : ℝ≥0∞) < X.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) hu
  obtain ⟨r1, l1⟩ := force_real hX.fr.1 hX.tr hq
  obtain ⟨r2, l2⟩ := force_real hX.fr.1 hX.tr hu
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

theorem later_drv (hX : Reg w X) : Continuous (later X w q).toDrive.realDriver :=
  ((hX.fr.1.comp (continuous_const.add continuous_id)).sub continuous_const).comp continuous_real_toNNReal

/-- **The restarted stage is regular for the remaining word.** -/
theorem later_reg (hX : Reg w X) (hG : futureStage X q ∈ Gen) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life)
    (ho : (X.reword w q).ordered) (hi : InjOn (later X w q).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (later X w q).life}) :
    Reg (X.reword w q) (later X w q) := by
  have R := later_rst hX hG hq0 hq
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

/-- The word after a further time. -/
theorem later_reword (u : ℝ≥0) : (later X w q).reword (X.reword w q) u = X.reword w (q + u) := by
  have key : ∀ (l : Marks) (V : ℕ → ℝ≥0 → ℝ),
      (List.ofFn fun i : Fin (List.ofFn fun i : Fin l.length => (V i q - X.W q, (l.get i).2)).length =>
        ((if i.val < l.length then V i (q + u) - X.W q else 0) - (X.W (q + u) - X.W q),
          ((List.ofFn fun i : Fin l.length => (V i q - X.W q, (l.get i).2)).get i).2)) =
        List.ofFn fun i : Fin l.length => (V i (q + u) - X.W (q + u), (l.get i).2) := fun l V => by
    refine List.ext_get (by simp) fun n h1 h2 => ?_
    simp
  exact congrArg₂ Word.mk (key w.left (X.V .left)) (key w.right (X.V .right))

/-- The field after a further time. -/
theorem later_active (hX : Reg w X) (u : ℝ≥0) :
    (later X w q).active k (X.active k g q) u = X.active k g (q + u) := by
  have hW : Continuous X.toDrive.realDriver := hX.fr.1.comp continuous_real_toNNReal
  have hW0 := drv_zero hX
  have hV : Continuous (later X w q).toDrive.realDriver := later_drv hX
  have hV0 : (later X w q).toDrive.realDriver 0 = 0 := by
    rw [later_shift le_rfl]; simp [shiftDrive]
  have hq := q.coe_nonneg
  have hu := u.coe_nonneg
  have e1 : (later X w q).unzip u = fwdMapInv (shiftDrive X.toDrive.realDriver q) u :=
    InteractingSLE.fwdMapInv_eq_of_eqOn hu (lt_add_one (u : ℝ)) fun r hr => later_shift hr.1
  have e2 : QuantumZipper.logDerivFwd (later X w q).toDrive.realDriver u =
      QuantumZipper.logDerivFwd (fun r => X.toDrive.realDriver (q + r) - X.toDrive.realDriver q) u :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hu fun r hr => later_shift hr.1
  have mb : MapsTo ((later X w q).unzip u) QuantumZipper.H QuantumZipper.H := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hV hV0 hu hz
  have hL : ∀ (Y : Stage) (_ : Continuous Y.toDrive.realDriver) (_ : Y.toDrive.realDriver 0 = 0) (t : ℝ≥0),
      ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd Y.toDrive.realDriver t (Y.unzip t z)).im) (points hWin) :=
    fun Y h1 h2 t z hz => by
      have hz' : z ∈ QuantumZipper.H := hz
      have h3 := N6_3Arg.continuousAt_logDerivFwd h1 t.coe_nonneg (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h1 h2 t.coe_nonneg hz')
      have h4 : ContinuousAt (Y.unzip t) z := ((QuantumZipper.RS.differentiableOn_fwdMapInv h1 h2 t.coe_nonneg) z hz').continuousWithinAt.continuousAt
        (QuantumZipper.isOpen_H.mem_nhds hz')
      exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (h3.comp h4))).continuousWithinAt
  unfold Stage.active
  refine (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := X.unzip q) (g := (later X w q).unzip u) (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hq)
    (QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hq) (fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hW hW0 hq hz) (hL X hW hW0 q)
    (QuantumZipper.RS.differentiableOn_fwdMapInv hV hV0 hu) (QuantumZipper.RS.injOn_fwdMapInv_H hV hV0 hu) mb (hL _ hV hV0 u) g).trans ?_
  have e3 : ∀ z ∈ QuantumZipper.H, X.unzip q ((later X w q).unzip u z) = X.unzip (q + u) z := fun z hz => by
    rw [e1]; exact (QuantumZipper.RS.fwdMapInv_add_shift hW hW0 hq hu hz).symm
  refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => e3 z hz) fun z hz => ?_
  have hz' : z ∈ QuantumZipper.H := hz
  have h1 : X.unzip (q + u) z ∈ QuantumZipper.H \ fwdHull X.toDrive.realDriver (q + u) :=
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 (add_nonneg hq hu) hz'
  have h2 := InteractingSLE.Sec5.Markov.logDerivFwd_add hW hq hu h1
  have h3 : fwdMap X.toDrive.realDriver q (X.unzip (q + u) z) = (later X w q).unzip u z := by
    rw [← e3 z hz']; exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hq (mb hz')
  rw [h3] at h2
  show chi k * (QuantumZipper.logDerivFwd X.toDrive.realDriver q (X.unzip q ((later X w q).unzip u z))).im + _ =
    chi k * (QuantumZipper.logDerivFwd X.toDrive.realDriver ((q + u : ℝ≥0) : ℝ) (X.unzip (q + u) z)).im
  rw [e3 z hz', NNReal.coe_add, h2, e2, Complex.add_im]; ring

end IGBlueprint.Lib.N62_8Fin
