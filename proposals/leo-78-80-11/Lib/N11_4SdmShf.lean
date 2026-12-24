import IGBlueprint.Lib.N11_4SdmSam
import IGBlueprint.Lib.N11_4SdmOrd
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-! # Node 11.4, seen twins: the rest of a path after a cut

`zip_data`: the chart of a fine stage up to a time `t`, possibly its lifetime. `Rest`: a stage for the word after the cut which runs through the rest of the
path, with the mean. `exists_rest`: it exists. If the path ends at `t` the stage is any fine one, read at the time 0 only. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint InteractingSLE
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinGeo (pt_inj)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1Rep (off mem_off Mean Up exists_up)
open IGBlueprint.Lib.N4_1Diff (activeMean continuousOn_activeMean)
open IGBlueprint.Lib.N62_8Fin (later later_shift later_reword)
open IGBlueprint.Lib.N11_4 (Cut)

variable {w v : Word} {a b : Stage} {t : ℝ≥0} {T : ℝ≥0∞} {k : ℝ} {m : ℂ → ℝ}

theorem drv_c (h : Fine w a) : Continuous a.toDrive.realDriver := h.traced.frozen.1.comp continuous_real_toNNReal
theorem drv_0 (h : Fine w a) : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact h.traced.zero

/-- **The chart of the past**, also at the lifetime. -/
theorem zip_data (h : Fine w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    N10_7Fin.Zp (a.zipChart t) ∧ a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole ∧
    (∀ z ∈ IGBlueprint.H, a.zipChart t (pt z) = pt (fwdMapInv a.toDrive.realDriver t z)) ∧
    a.zipChart t '' half = pt '' (IGBlueprint.H \ fwdHull a.toDrive.realDriver t) ∧ Cut (a.η '' Icc 0 t) (IGBlueprint.H \ fwdHull a.toDrive.realDriver t) := by
  obtain ⟨b, hb, hW, hη, hZ, -, -⟩ := exists_long h ht0 ht
  have hbg := hb.good.1
  have hbt : (t : ℝ≥0∞) < b.life := by rw [hb.good.2.1]; exact ENNReal.coe_lt_top
  have e : b.toDrive.realDriver = a.toDrive.realDriver := by funext r; show b.W _ = a.W _; rw [hW]
  obtain ⟨h1, h2, h3, -, h5, -⟩ := N10_7Fin.zp_stage (a := b) ⟨hbg, hb.good.2.2.1.1, hb.good.2.2.2⟩ ht0 hbt
  obtain ⟨-, -, h6, -⟩ := N4_6PostPhys.zipChart_geom hbg hb.good.2.2.1.1 hb.good.2.2.2 ht0 hbt
  rw [hZ] at h1 h2 h3 h5
  rw [e] at h5
  refine ⟨h1, by rw [h2, hη t le_rfl], h3, fun z hz => ?_, h5, ⟨isCompact_Icc.image_of_continuousOn
    (h.traced.generated.1.2.1.mono fun s hs => (ENNReal.coe_le_coe.2 hs.2).trans ht), ?_, ?_, ?_⟩⟩
  · rw [← hZ, h6 z hz, ← e]; rfl
  · rintro _ ⟨s, hs, rfl⟩
    exact h.traced.generated.2.1 s ((ENNReal.coe_le_coe.2 hs.2).trans ht)
  · have := (hbg.1.2.2 t hbt).1
    rw [image_congr fun s hs => hη s hs.2] at this
    exact e ▸ this
  · exact e ▸ (hbg.1.2.2 t hbt).2

/-- The words of two stages with one driver up to `t`. -/
theorem reword_same (h : Fine w a) (hb : Fine w b) (hw : w.ordered) (ht : (t : ℝ≥0∞) ≤ a.life) (htb : (t : ℝ≥0∞) ≤ b.life)
    (hW : ∀ s ≤ t, a.W s = b.W s) : a.reword w t = b.reword w t := by
  have e : EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc 0 (t : ℝ)) := fun r hr => hW _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have eL : ∀ i, a.toDrive.left w i t = b.toDrive.left w i t := fun i => by
    rw [N4_1Gap.left_img h.traced hw ht, N4_1Gap.left_img hb.traced hw htb]
    exact congrArg Neg.neg (Sec7.Lemma71B.rightImg_congr (drv_c h).neg t.coe_nonneg (fun r hr => congrArg Neg.neg (e hr).symm) _).symm
  have eR : ∀ i, a.toDrive.right w i t = b.toDrive.right w i t := fun i => by
    rw [N4_1Gap.right_img h.traced hw ht, N4_1Gap.right_img hb.traced hw htb]
    exact (Sec7.Lemma71B.rightImg_congr (drv_c h) t.coe_nonneg (fun r hr => (e hr).symm) _).symm
  exact congrArg₂ Word.mk (congrArg List.ofFn (funext fun i => by rw [eL, hW t le_rfl])) (congrArg List.ofFn (funext fun i => by rw [eR, hW t le_rfl]))

theorem zip_same (h : Fine w a) (hb : Fine v b) (hW : ∀ s ≤ t, a.W s = b.W s) : a.zipChart t = b.zipChart t := by
  have e : a.unzip t = b.unzip t := funext fun z =>
    InteractingSLE.LocalExt.fwdMapInv_congr_of_continuousOn (t' := t + 1) (drv_c h).continuousOn (drv_c hb).continuousOn t.coe_nonneg (lt_add_one _)
      (fun r hr => hW _ (Real.toNNReal_le_iff_le_coe.2 hr.2)) z
  unfold Stage.zipChart; rw [e]

/-- **A fine stage for every ordered word**, with the path of a given one. -/
theorem any_fine (h : Fine w a) (hv : v.ordered) : ∃ b : Stage, Fine v b := by
  have hW := drv_c h
  have h0 := drv_0 h
  set L : ℝ≥0 → ℝ≥0 := fun u => if a.life = ⊤ then u else min u a.life.toNNReal with hL
  have hLc : Continuous L := by
    by_cases hl : a.life = ⊤
    · simp only [hL, ite_eq_left hl]; exact continuous_id
    · simp only [hL, ite_eq_right hl]; exact continuous_id.min continuous_const
  have hLt : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) ≤ a.life → L u = u := fun {u} hu => by
    by_cases hl : a.life = ⊤
    · simp only [hL, ite_eq_left hl]
    · simp only [hL, ite_eq_right hl]
      exact min_eq_left (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact hu)
  set iR : ℝ → ℝ≥0 → ℝ := fun x u => rightImg a.toDrive.realDriver x u
  set iL : ℝ → ℝ≥0 → ℝ := fun x u => -rightImg (fun s => -a.toDrive.realDriver s) (-x) u
  have cR : ∀ x, Continuous (iR x) := fun x => (continuousOn_rightImg hW x).comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg
  have cL : ∀ x, Continuous (iL x) := fun x => ((continuousOn_rightImg hW.neg (-x)).comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg).neg
  let V : Side → ℕ → ℝ≥0 → ℝ := fun s i u => match s with
    | .left => if hi : i < v.left.length then iL (v.xL ⟨i, hi⟩) (L u) else 0
    | .right => if hi : i < v.right.length then iR (v.xR ⟨i, hi⟩) (L u) else 0
  let d : Drive := ⟨a.W, V, a.life⟩
  have hd : ∀ s i, Continuous (V s i) := fun s i => by
    cases s with
    | left => by_cases hi : i < v.left.length
              · simpa only [V, dite_eq_left hi, Function.comp_def] using (cL (v.xL ⟨i, hi⟩)).comp hLc
              · simpa only [V, dite_eq_right hi] using continuous_const
    | right => by_cases hi : i < v.right.length
               · simpa only [V, dite_eq_left hi, Function.comp_def] using (cR (v.xR ⟨i, hi⟩)).comp hLc
               · simpa only [V, dite_eq_right hi] using continuous_const
  have eL : ∀ (i : Fin v.left.length) (u : ℝ≥0), V .left i u = iL (v.xL i) (L u) := fun i u => dite_eq_left i.2
  have eR : ∀ (i : Fin v.right.length) (u : ℝ≥0), V .right i u = iR (v.xR i) (L u) := fun i u => dite_eq_left i.2
  have hstop : ∀ u : ℝ≥0, Continuous (d.stopW u) ∧ d.stopW u 0 = 0 := fun u =>
    ⟨h.traced.frozen.1.comp (continuous_const.min continuous_id), by simpa [Drive.stopW, d] using h.traced.zero⟩
  have hag : ∀ {u r : ℝ≥0}, r ≤ u → EqOn (fun s : ℝ => d.stopW u s.toNNReal) a.toDrive.realDriver (Icc 0 (r : ℝ)) := fun {u r} hr s hs => by
    show a.W (min u s.toNNReal) = a.W s.toNNReal
    rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hr)]
  refine ⟨⟨d, a.η⟩, ⟨⟨h.traced.frozen.1, hd, fun s i hi => ?_, fun u hu => ⟨(h.traced.frozen.2.2.2 u hu).1, fun s i => ?_⟩⟩, h.traced.generated, h.traced.zero,
    fun i => ?_, fun j => ?_, fun u hu => ⟨fun i => ?_, fun j => ?_⟩⟩, ⟨⟨⟨⟨h.reg.mem.1.1.1, hd, h.reg.mem.1.1.2.2⟩, h.reg.mem.1.2⟩, h.reg.mem.2⟩, h.reg.pos⟩, h.simple⟩
  · funext u
    cases s with
    | left => exact dite_eq_right (not_lt.2 hi)
    | right => exact dite_eq_right (not_lt.2 hi)
  · have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu
    have e : L u = L a.life.toNNReal := by
      simp only [hL, ite_eq_right hl]
      rw [min_self, min_eq_right (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact hu)]
    show V s i u = V s i a.life.toNNReal
    cases s with
    | left => simp only [V, e]
    | right => simp only [V, e]
  · show V .left i 0 = _
    rw [eL, hLt (by simp)]
    show -rightImg _ _ ((0 : ℝ≥0) : ℝ) = _
    have h1 := rightImg_zero (w := fun s => -a.toDrive.realDriver s) hW.neg (by simp [h0]) (neg_nonneg.2 (hv.2.1 i))
    rw [NNReal.coe_zero, h1, neg_neg]
  · show V .right j 0 = _
    rw [eR, hLt (by simp)]
    show rightImg _ _ ((0 : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_zero, rightImg_zero hW h0 (hv.2.2.2 j)]
  · obtain ⟨x, hx, -⟩ := InteractingSLE.Certify2426.existsUnique_isLeftForceImage (hstop u).1 (hstop u).2 (hv.2.1 i)
    refine ⟨x, hx, fun r hr => ?_⟩
    show V .left i r = _
    rw [(InteractingSLE.Certify2426.isLeftForceImage_iff.1 hx).2.2.2, eL, hLt ((ENNReal.coe_le_coe.2 hr.2).trans hu.le)]
    exact congrArg Neg.neg (Sec7.Lemma71B.rightImg_congr hW.neg r.coe_nonneg (fun s hs => congrArg Neg.neg (hag hr.2 hs)) _).symm
  · obtain ⟨x, hx, -⟩ := InteractingSLE.Certify2426.existsUnique_isRightForceImage (hstop u).1 (hstop u).2 (hv.2.2.2 j)
    refine ⟨x, hx, fun r hr => ?_⟩
    show V .right j r = _
    rw [(InteractingSLE.Certify2426.isRightForceImage_iff.1 hx).2.2.2, eR, hLt ((ENNReal.coe_le_coe.2 hr.2).trans hu.le)]
    exact (Sec7.Lemma71B.rightImg_congr hW r.coe_nonneg (hag hr.2) _).symm

/-- The stage `b` runs through the rest of the path of `a` between the times `t` and `T`; `m'` is its mean. -/
structure Rest (k : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) (T : ℝ≥0∞) (m : ℂ → ℝ) (b : Stage) (T' : ℝ≥0∞) (m' : ℂ → ℝ) : Prop where
  fine : Fine (a.reword w t) b
  le : T' ≤ b.life
  time : T' = T - t
  tip : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ T' → a.zipChart t (pt (b.η s)) = pt (a.η (t + s))
  mean : Mean k (a.reword w t) b T' m'
  eq : ∀ z ∈ off (cutE a T), z ∉ fwdHull a.toDrive.realDriver t →
    m z = m' (fwdMap a.toDrive.realDriver t z) - chi k * (logDerivFwd a.toDrive.realDriver t z).im

theorem exists_rest (hk : ordinary k) (hw : w.ordered) (h : Fine w a) (hT : T ≤ a.life) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ T) (hm : Mean k w a T m) :
    ∃ b T' m', Rest k w a t T m b T' m' := by
  have hW := drv_c h
  have h0 := drv_0 h
  have ho := N4_1Gap.reword_ordered h.traced hw (ht.trans hT)
  have hT0 : 0 < T := (ENNReal.coe_pos.2 ht0).trans_le ht
  rcases ht.lt_or_eq with hlt | rfl
  · have htl := hlt.trans_le hT
    have hb := later_fine h hw ht0 htl
    have hG := future_gen h ht0 htl
    have R := later_rst (w := w) h hG ht0 htl
    have hT' : T - t ≤ (later a w t).life := tsub_le_tsub_right hT _
    have hT'0 : 0 < T - (t : ℝ≥0∞) := tsub_pos_of_lt hlt
    obtain ⟨m', hm'⟩ := N11_1Rep.Ord.conv_ord k _ _ (T - t) hk ho hb hT'
    refine ⟨later a w t, T - t, m', hb, hT', rfl, fun s _ =>
      N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift s, hm', fun z hz hzt => ?_⟩
    have hzH : z ∈ QuantumZipper.H := hz.1
    have hzΩ : z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t := ⟨hzH, hzt⟩
    set z' := fwdMap a.toDrive.realDriver t z with hz'
    have hz'H : z' ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hzΩ
    have hinv : fwdMapInv a.toDrive.realDriver t z' = z := QuantumZipper.RS.fwdMapInv_fwdMap hW h0 t.coe_nonneg hzΩ
    have hs : ∀ {u : ℝ≥0}, ∀ r ∈ Icc (0 : ℝ) u, (later a w t).toDrive.realDriver r = shiftDrive a.toDrive.realDriver t r := fun r hr => later_shift hr.1
    have hh : ∀ u : ℝ≥0, z' ∈ (later a w t).toDrive.hull u ↔ z ∈ a.toDrive.hull (t + u) := fun u => by
      have e1 : (later a w t).toDrive.hull u = fwdHull (shiftDrive a.toDrive.realDriver t) u :=
        fwdHull_eq_of_eqOn u.coe_nonneg (lt_add_one (u : ℝ)) fun r hr => later_shift hr.1
      have e2 := Sec5.fwdHull_add_sdiff_eq_image hW h0 t.coe_nonneg u.coe_nonneg
      rw [e1]
      constructor
      · intro h1
        have h2 : z ∈ fwdHull a.toDrive.realDriver (t + u) \ fwdHull a.toDrive.realDriver t := e2 ▸ ⟨z', h1, hinv⟩
        show z ∈ fwdHull a.toDrive.realDriver ((t + u : ℝ≥0) : ℝ)
        rw [NNReal.coe_add]; exact h2.1
      · intro h1
        have h1' : z ∈ fwdHull a.toDrive.realDriver ((t + u : ℝ≥0) : ℝ) := h1
        rw [NNReal.coe_add] at h1'
        have h2 : z ∈ fwdHull a.toDrive.realDriver (t + u) \ fwdHull a.toDrive.realDriver t := ⟨h1', hzt⟩
        rw [e2] at h2
        obtain ⟨y, hy, e3⟩ := h2
        have : y = z' := QuantumZipper.RS.injOn_fwdMapInv_H hW h0 t.coe_nonneg hy.1 hz'H (e3.trans hinv.symm)
        exact this ▸ hy
    have hact : ∀ u : ℝ≥0, z ∉ a.toDrive.hull (t + u) → activeMean k w a (t + u) z =
        activeMean k (a.reword w t) (later a w t) u z' - chi k * (logDerivFwd a.toDrive.realDriver t z).im := fun u hu => by
      have hu' : z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver ((t : ℝ) + u) := ⟨hzH, by rw [← NNReal.coe_add]; exact hu⟩
      obtain ⟨-, e1⟩ := fwdMap_add_shift hW h0 t.coe_nonneg u.coe_nonneg hu'
      have e2 := Sec5.Markov.logDerivFwd_add hW t.coe_nonneg u.coe_nonneg hu'
      have e3 : fwdMap (later a w t).toDrive.realDriver u z' = fwdMap (shiftDrive a.toDrive.realDriver t) u z' := fwdMap_eq_of_eqOn u.coe_nonneg hs
      have e4 : logDerivFwd (later a w t).toDrive.realDriver u = logDerivFwd (fun r => a.toDrive.realDriver (t + r) - a.toDrive.realDriver t) u :=
        QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn u.coe_nonneg hs
      show ((a.reword w (t + u)).mean k) (fwdMap a.toDrive.realDriver ((t + u : ℝ≥0) : ℝ) z) - chi k * (logDerivFwd a.toDrive.realDriver ((t + u : ℝ≥0) : ℝ) z).im =
        (((later a w t).reword (a.reword w t) u).mean k) (fwdMap (later a w t).toDrive.realDriver u z') - chi k * (logDerivFwd (later a w t).toDrive.realDriver u z').im - _
      rw [later_reword, NNReal.coe_add, ← e1, e2, e3, e4, Complex.add_im]; ring
    obtain ⟨u, hu⟩ := exists_up hb hT'0 hz'H
    have hup : Up z a T fun j => t + u j := ⟨fun j => by
        rw [ENNReal.coe_add, add_comm]; exact lt_tsub_iff_right.1 (hu.lt j), fun j hj => hu.off j ((hh _).2 hj), fun r hr hzr => by
        rcases le_total r t with h1 | h1
        · exact Eventually.of_forall fun j => h1.trans le_self_add
        · obtain ⟨r', rfl⟩ := exists_add_of_le h1
          filter_upwards [hu.late r' (lt_tsub_iff_right.2 (by rw [add_comm, ← ENNReal.coe_add]; exact hr)) fun h2 => hzr ((hh _).1 h2)] with j hj
          exact add_le_add_right hj _⟩
    have hz'o : z' ∈ off (cutE (later a w t) (T - t)) := (mem_off hb hT' _).2 ⟨hz'H, fun s hs' e => ?_⟩
    · have h1 := hm.at_up h hT hz hup
      have h2 := (hm'.at_up hb hT' hz'o hu).sub_const (chi k * (logDerivFwd a.toDrive.realDriver t z).im)
      exact tendsto_nhds_unique h1 (h2.congr fun j => (hact (u j) (hup.off j)).symm)
    · have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift s
      rw [e, (zip_data h ht0 htl.le).2.2.2.1 _ hz'H, hinv] at h1
      refine ((mem_off h hT _).1 hz).2 (t + s) ?_ (pt_inj h1).symm
      rw [ENNReal.coe_add, add_comm]; exact (add_le_add hs' le_rfl).trans (tsub_add_cancel_of_le ht).le
  · obtain ⟨b, hb⟩ := any_fine h ho
    obtain ⟨m', hm'⟩ := N11_1Rep.Ord.conv_ord k _ _ 0 hk ho hb zero_le
    refine ⟨b, 0, m', hb, zero_le, (tsub_self _).symm, fun s hs => ?_, hm', fun z hz hzt => ?_⟩
    · have : s = 0 := by simpa using hs
      rw [this, hb.traced.generated.1.1, add_zero]
      exact (zip_data h ht0 hT).2.1
    · have hzH : z ∈ QuantumZipper.H := hz.1
      have hz'H : fwdMap a.toDrive.realDriver t z ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.coe_nonneg ⟨hzH, hzt⟩
      obtain ⟨s, hs⟩ := exists_up h hT0 hzH
      have h1 := hm.at_up h hT hz hs
      have h2 : Tendsto (fun j => activeMean k w a (s j) z) atTop (𝓝 (activeMean k w a t z)) := by
        refine ((continuousOn_activeMean h.traced.frozen.1 h.traced.frozen.2.1 k w hzH hzt) t self_mem_Iic).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun r hr => ?_, fun r hr => Eventually.of_forall fun j =>
            (ENNReal.coe_lt_coe.1 (hs.lt j)).trans hr⟩, Eventually.of_forall fun j => (ENNReal.coe_lt_coe.1 (hs.lt j)).le⟩)
        obtain ⟨r', h6, h7⟩ := exists_between hr
        filter_upwards [hs.late r' (ENNReal.coe_lt_coe.2 h7) fun hh => hzt (N4_1Diff.hull_mono h7.le hh)] with j hj
        exact h6.trans_le hj
      rw [tendsto_nhds_unique h1 h2, hm'.at_zero hb ((mem_off hb zero_le _).2 ⟨hz'H, fun r hr e => ?_⟩)]
      · rfl
      · have : r = 0 := by simpa using hr
        rw [this, hb.traced.generated.1.1] at e
        rw [← e] at hz'H
        exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from hz'H)

end IGBlueprint.Lib.N11_4Sdm
