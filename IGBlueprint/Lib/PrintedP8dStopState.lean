import IGBlueprint.Lib.PrintedP8dHeights
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N25_6FinCont
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N26_1FinLabel
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N23_1Strict
import IGBlueprint.Lib.N27_5ExitTipLog
import IGBlueprint.Lib.N30_2FinB1

/-!
# IG IV, Theorem 1.7: the state of a stopped line at one level of the exhaustion

The line from `0` is the increasing union of the exit rays of an exhaustion of the domain. Here one exit ray `e`
is read. Its state at a time `s` is `(s, e.absolute s)`; what is seen of it is the prefix and the logarithm of
the tip. The two determine each other by Borel maps, and a stopping time of the line cut off at the exit of the
window is a stopping time of the exit ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib

/-! ### The logarithm of the tip as a function of the ray and the time -/

/-- A Borel version of the logarithm of the tip at the time `t`. -/
def tipAtFixed (t : ℝ) : PlaneRay → ℂ := Classical.choose (Lib.N27_5.exit_measurable_tipLog t)

theorem measurable_tipAtFixed (t : ℝ) : Measurable (tipAtFixed t) :=
  (Classical.choose_spec (Lib.N27_5.exit_measurable_tipLog t)).1

theorem tipAtFixed_eq {t : ℝ} {e : PlaneRay} (hg : e.geometricTo t) (hne : e.η t ≠ 0) :
    tipAtFixed t e = e.tipLog t :=
  (Classical.choose_spec (Lib.N27_5.exit_measurable_tipLog t)).2 e hg hne

/-- The dyadic times below `t`. -/
def dyad (t : ℝ) (k : ℕ) : ℝ := (⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k

theorem dyad_le (t : ℝ) (k : ℕ) : dyad t k ≤ t := by
  unfold dyad
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem tendsto_dyad (t : ℝ) : Tendsto (dyad t) atTop (𝓝[≤] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (dyad_le t)⟩
  have hlow : ∀ k : ℕ, t - (1 / 2 : ℝ) ^ k ≤ dyad t k := by
    intro k
    unfold dyad
    rw [le_div_iff₀ (by positivity)]
    have h1 := Int.sub_one_lt_floor (t * 2 ^ k)
    have h2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
      rw [← mul_pow]; norm_num
    rw [sub_mul, h2]
    exact h1.le
  have h0 : Tendsto (fun k : ℕ => t - (1 / 2 : ℝ) ^ k) atTop (𝓝 t) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub t
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlow (dyad_le t)

/-- The logarithm of the tip at a variable time, as a limit along dyadic times from below. -/
def tipAt (b : PlaneRay) (t : ℝ) : ℂ :=
  ⟨limsup (fun k => (tipAtFixed (dyad t k) b).re) atTop, limsup (fun k => (tipAtFixed (dyad t k) b).im) atTop⟩

theorem measurable_tipAt_dyad (k : ℕ) : Measurable fun s : ℝ × PlaneRay => tipAtFixed (dyad s.1 k) s.2 := by
  have h := measurable_glue (α := ℝ × PlaneRay) (β := ℂ) (ι := ℤ)
    (fun j s => tipAtFixed ((j : ℝ) / 2 ^ k) s.2)
    (fun j => (measurable_tipAtFixed ((j : ℝ) / 2 ^ k)).comp measurable_snd)
    (fun s => ⌊s.1 * 2 ^ k⌋) (Int.measurable_floor.comp (measurable_fst.mul_const _))
  exact h

theorem measurable_tipAt : Measurable fun s : ℝ × PlaneRay => tipAt s.2 s.1 := by
  have hk := measurable_tipAt_dyad
  have hre : Measurable fun s : ℝ × PlaneRay => limsup (fun k => (tipAtFixed (dyad s.1 k) s.2).re) atTop :=
    Measurable.limsup fun k => Complex.measurable_re.comp (hk k)
  have him : Measurable fun s : ℝ × PlaneRay => limsup (fun k => (tipAtFixed (dyad s.1 k) s.2).im) atTop :=
    Measurable.limsup fun k => Complex.measurable_im.comp (hk k)
  exact Complex.measurableEquivRealProd.symm.measurable.comp (hre.prodMk him)

theorem tipAt_eq {b : PlaneRay} {t : ℝ} {f : ℝ → ℂ} (h : ∀ q ≤ t, tipAtFixed q b = f q)
    (hc : ContinuousWithinAt f (Iic t) t) : tipAt b t = f t := by
  have hl : Tendsto (fun k => tipAtFixed (dyad t k) b) atTop (𝓝 (f t)) := by
    refine (hc.tendsto.comp (tendsto_dyad t)).congr fun k => ?_
    exact (h _ (dyad_le t k)).symm
  refine Complex.ext ?_ ?_
  · exact ((Complex.continuous_re.tendsto _).comp hl).limsup_eq
  · exact ((Complex.continuous_im.tendsto _).comp hl).limsup_eq

/-! ### One exit ray -/

/-- What holds almost surely for the exit ray of a window. -/
structure ExitReg (p : Seed) (W : Window) (e : PlaneRay) : Prop where
  adm : Lib.N22_1Fin.Adm p W e
  ne : ∀ t ≤ e.exitTime W, e.η t ≠ 0

namespace ExitReg

variable {p : Seed} {W : Window} {e : PlaneRay} {t q : ℝ}

theorem geo (h : ExitReg p W e) (ht : t ≤ e.exitTime W) : e.geometricTo t :=
  Lib.N30_1PastGeometry.geometricTo_mono h.adm.2.1.1 ht

theorem regular (h : ExitReg p W e) : e ∈ Lib.N22_1.PrefixRegular := by
  refine ⟨⟨⟨h.adm.continuous_U, h.adm.continuous_η⟩, h.adm.continuous_X⟩, fun k => ?_⟩
  have h1 : ∀ᶠ s in atBot, ‖e.η s‖ ≤ 1 / ((k : ℝ) + 1) := by
    have := h.adm.tendsto.norm
    rw [norm_zero] at this
    exact this.eventually_le_const (by positivity)
  obtain ⟨a, ha⟩ := eventually_atBot.1 h1
  obtain ⟨N, hN⟩ := exists_nat_ge (-a)
  exact ⟨N, fun r hr => ha _ (hr.trans (by linarith))⟩

theorem regular_absolute (h : ExitReg p W e) (t : ℝ) : e.absolute t ∈ Lib.N22_1.PrefixRegular := by
  obtain ⟨⟨⟨hU, hη⟩, hX⟩, h0⟩ := h.regular
  refine ⟨⟨⟨hU.comp (continuous_const.min continuous_id), hη.comp (continuous_const.min continuous_id)⟩,
    hX.comp (continuous_const.min continuous_id)⟩, fun k => ?_⟩
  obtain ⟨N, hN⟩ := h0 k
  obtain ⟨M, hM⟩ := exists_nat_ge (max (-t) (N : ℝ))
  refine ⟨M, fun r hr => ?_⟩
  have h1 : (r : ℝ) ≤ t := hr.trans (by linarith [le_max_left (-t) (N : ℝ)])
  show ‖e.η (min t r)‖ ≤ _
  rw [min_eq_right h1]
  exact hN r (hr.trans (by linarith [le_max_right (-t) (N : ℝ)]))

theorem prefix_read (h : ExitReg p W e) : Lib.N22_1.prefixRead (t, e) = e.prefixTo t :=
  Lib.N22_1.prefixRead_eq h.regular t

theorem prefix_absolute (h : ExitReg p W e) : Lib.N22_1.prefixRead (t, e.absolute t) = e.prefixTo t := by
  rw [Lib.N22_1.prefixRead_eq (h.regular_absolute t)]
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 2
  funext c
  refine propext (forall_congr' fun u => ?_)
  have hu : ((u : ℝ) ≤ 0 → False) → min t (t + Real.log (u : ℝ)) = t + Real.log (u : ℝ) := by
    intro _
    refine min_eq_right ?_
    have := Real.log_nonpos u.2.1 u.2.2
    linarith
  have he : (if (u : ℝ) ≤ 0 then pt 0 else pt ((e.absolute t).η (t + Real.log (u : ℝ))))
      = if (u : ℝ) ≤ 0 then pt 0 else pt (e.η (t + Real.log (u : ℝ))) := by
    split_ifs with h0
    · rfl
    · show pt (e.η (min t (t + Real.log (u : ℝ)))) = _
      rw [hu h0]
  dsimp only
  rw [he]

theorem tip_fixed (h : ExitReg p W e) (ht : t ≤ e.exitTime W) : tipAtFixed t e = e.tipLog t :=
  tipAtFixed_eq (h.geo ht) (h.ne t ht)

theorem tip_fixed_absolute (h : ExitReg p W e) (ht : t ≤ e.exitTime W) (hq : q ≤ t) :
    tipAtFixed q (e.absolute t) = e.tipLog q := by
  have hg : (e.absolute t).geometricTo q :=
    Lib.N30_1PastGeometry.geometricTo_mono (Lib.N26_1.geometricTo_absolute (h.geo ht)) hq
  have hη : (e.absolute t).η q = e.η q := by
    show e.η (min t q) = _
    rw [min_eq_right hq]
  rw [tipAtFixed_eq hg (by rw [hη]; exact h.ne q (hq.trans ht)), Lib.N29_1.tipLog_absolute hq]

/-- What is seen of the stopped ray is a function of its state. -/
def seen (s : ℝ × PlaneRay) : Curve × ℂ := (Lib.N22_1.prefixRead s, tipAt s.2 s.1)

theorem measurable_seen : Measurable seen := Lib.N22_1.measurable_prefixRead.prodMk measurable_tipAt

theorem seen_state (h : ExitReg p W e) (ht : t ≤ e.exitTime W)
    (hc : ContinuousWithinAt e.tipLog (Iic t) t) : seen (t, e.absolute t) = (e.prefixTo t, e.tipLog t) := by
  refine Prod.ext h.prefix_absolute ?_
  exact tipAt_eq (fun q hq => h.tip_fixed_absolute ht hq) hc

theorem tip_eq (h : ExitReg p W e) (ht : t ≤ e.exitTime W)
    (hc : ContinuousWithinAt e.tipLog (Iic t) t) : tipAt e t = e.tipLog t :=
  tipAt_eq (fun q hq => h.tip_fixed (hq.trans ht)) hc

/-- The state is a function of what is seen: the sheet is read from the imaginary part of the logarithm. -/
def state (G : Curve → ℝ × PlaneRay) (w : Curve × ℂ) : ℝ × PlaneRay :=
  ((G w.1).1, (G w.1).2.addIndex ⌊(w.2.im - (tipAt (G w.1).2 (G w.1).1).im) / fullTurn + 1 / 2⌋)

theorem measurable_state {G : Curve → ℝ × PlaneRay} (hG : Measurable G) : Measurable (state G) := by
  have hb : Measurable fun w : Curve × ℂ => G w.1 := hG.comp measurable_fst
  have htip : Measurable fun w : Curve × ℂ => tipAt (G w.1).2 (G w.1).1 := measurable_tipAt.comp hb
  have hi : Measurable fun w : Curve × ℂ =>
      ⌊(w.2.im - (tipAt (G w.1).2 (G w.1).1).im) / fullTurn + 1 / 2⌋ :=
    Int.measurable_floor.comp
      (((((Complex.measurable_im.comp measurable_snd).sub (Complex.measurable_im.comp htip)).div_const _)).add_const _)
  exact (measurable_fst.comp hb).prodMk
    (Lib.N26_1.measurable_addIndex.comp ((measurable_snd.comp hb).prodMk hi))

theorem state_seen (h : ExitReg p W e) (ht : t ≤ e.exitTime W)
    (hc : ContinuousWithinAt e.tipLog (Iic t) t) {G : Curve → ℝ × PlaneRay}
    (hG : G (e.prefixTo t) = (t, e.noLift t)) : state G (e.prefixTo t, e.tipLog t) = (t, e.absolute t) := by
  set b := e.noLift t with hb
  set i := e.index t with hi
  have habs : b.addIndex i = e.absolute t := Lib.N26_1.noLift_addIndex_eq_absolute e t
  have hdeck : ∀ q ≤ t, e.tipLog q = deck i (b.tipLog q) := by
    intro q hq
    rw [← Lib.N29_1.tipLog_addIndex, habs, Lib.N29_1.tipLog_absolute hq]
  have hbt : ∀ q ≤ t, b.tipLog q = e.tipLog q - fullTurn * i * Complex.I := by
    intro q hq
    rw [hdeck q hq, deck]; ring
  have hcb : ContinuousWithinAt b.tipLog (Iic t) t :=
    (hc.sub continuousWithinAt_const).congr (fun q hq => hbt q hq) (hbt t le_rfl)
  have hgeo : b.geometricTo t := Lib.N26_1.geometricTo_noLift (h.geo ht)
  have hbη : ∀ q ≤ t, b.η q = e.η q := by
    intro q hq
    show e.η (min t q) = _
    rw [min_eq_right hq]
  have htip : tipAt b t = b.tipLog t := by
    refine tipAt_eq (fun q hq => ?_) hcb
    exact tipAtFixed_eq (Lib.N30_1PastGeometry.geometricTo_mono hgeo hq)
      (by rw [hbη q hq]; exact h.ne q (hq.trans ht))
  have hdiff : ((e.tipLog t).im - (tipAt b t).im) / fullTurn = i := by
    rw [htip, hbt t le_rfl]
    have h0 : fullTurn ≠ 0 := by unfold fullTurn; positivity
    have h1 : (fullTurn * i * Complex.I : ℂ).im = fullTurn * i := by
      simp [Complex.mul_im]
    rw [Complex.sub_im, h1]
    field_simp
    ring
  have hfloor : ⌊((e.tipLog t).im - (tipAt b t).im) / fullTurn + 1 / 2⌋ = i := by
    rw [hdiff, Int.floor_intCast_add]
    norm_num
  unfold state
  dsimp only
  rw [hG]
  exact Prod.ext rfl (by rw [hfloor, habs])

end ExitReg

/-! ### A stopping time cut off at the exit -/

/-- What is seen of the exit ray at the time `t`. -/
def seenAt (t : ℝ) (e : PlaneRay) : Curve × ℂ := (Lib.N22_1.prefixRead (t, e), tipAtFixed t e)

theorem measurable_seenAt (t : ℝ) : Measurable (seenAt t) :=
  (Lib.N22_1.measurable_prefixRead.comp (measurable_const.prodMk measurable_id)).prodMk (measurable_tipAtFixed t)

/-- The first rational time, before `X`, at which the past of the ray lies in the given set; `X` if there is
none. -/
def stopAt (X : PlaneRay → ℝ) (C : ℝ → Set (Curve × ℂ)) (e : PlaneRay) : ℝ :=
  let v : EReal := min (X e : EReal)
    (⨅ r : ℚ, if (r : ℝ) ≤ X e ∧ seenAt r e ∈ C r then ((r : ℝ) : EReal) else ⊤)
  if v = ⊥ then X e else v.toReal

theorem measurable_stopAt {X : PlaneRay → ℝ} (hX : Measurable X) {C : ℝ → Set (Curve × ℂ)}
    (hC : ∀ t, MeasurableSet (C t)) : Measurable (stopAt X C) := by
  have hv : Measurable fun e => min (X e : EReal)
      (⨅ r : ℚ, if (r : ℝ) ≤ X e ∧ seenAt r e ∈ C r then ((r : ℝ) : EReal) else ⊤) := by
    refine (measurable_coe_real_ereal.comp hX).min (Measurable.iInf fun r => ?_)
    refine Measurable.ite (MeasurableSet.inter ?_ (measurable_seenAt r (hC r))) measurable_const measurable_const
    exact measurableSet_le measurable_const hX
  exact Measurable.ite (hv (measurableSet_singleton _)) hX (measurable_ereal_toReal.comp hv)

theorem stopAt_le (X : PlaneRay → ℝ) (C : ℝ → Set (Curve × ℂ)) (e : PlaneRay) : stopAt X C e ≤ X e := by
  unfold stopAt
  set v : EReal := min (X e : EReal)
    (⨅ r : ℚ, if (r : ℝ) ≤ X e ∧ seenAt r e ∈ C r then ((r : ℝ) : EReal) else ⊤) with hv
  dsimp only
  split_ifs with h
  · exact le_rfl
  · have h1 : v ≤ (X e : EReal) := min_le_left _ _
    have h2 := EReal.toReal_le_toReal h1 h (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at h2

theorem stopAt_eq {X : PlaneRay → ℝ} {C : ℝ → Set (Curve × ℂ)} {e : PlaneRay} {T : ℝ}
    (h : ∀ r : ℚ, (r : ℝ) ≤ X e → (seenAt r e ∈ C r ↔ T ≤ r)) : stopAt X C e = min T (X e) := by
  set f : ℚ → EReal := fun r => if (r : ℝ) ≤ X e ∧ seenAt r e ∈ C r then ((r : ℝ) : EReal) else ⊤ with hf
  have hlow : (T : EReal) ≤ ⨅ r, f r := by
    refine le_iInf fun r => ?_
    simp only [hf]
    split_ifs with hr
    · exact EReal.coe_le_coe_iff.2 ((h r hr.1).1 hr.2)
    · exact le_top
  have hv : min (X e : EReal) (⨅ r, f r) = ((min T (X e) : ℝ) : EReal) := by
    rw [EReal.coe_strictMono.monotone.map_min]
    rcases lt_or_ge T (X e) with hT | hT
    · have hup : (⨅ r, f r) ≤ (T : EReal) := by
        refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
        have hTz : T < min z (X e) := lt_min (EReal.coe_lt_coe_iff.1 hz) hT
        obtain ⟨r, h1, h2⟩ := exists_rat_btwn hTz
        have hrX : (r : ℝ) ≤ X e := (h2.trans_le (min_le_right _ _)).le
        refine (iInf_le f r).trans ?_
        simp only [hf]
        rw [if_pos ⟨hrX, (h r hrX).2 h1.le⟩]
        exact EReal.coe_le_coe_iff.2 (h2.trans_le (min_le_left _ _)).le
      rw [le_antisymm hup hlow, min_comm]
    · have h1 : (X e : EReal) ≤ ⨅ r, f r := (EReal.coe_le_coe_iff.2 hT).trans hlow
      rw [min_eq_left h1, min_eq_right (EReal.coe_le_coe_iff.2 hT)]
  unfold stopAt
  dsimp only
  rw [← hf] at *
  rw [hv, if_neg (EReal.coe_ne_bot _), EReal.toReal_coe]

end IGBlueprint.PrintedIV.P8d
