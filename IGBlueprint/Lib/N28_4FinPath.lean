import IGBlueprint.S28GraphData
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N29_1TailShare
import IGBlueprint.Lib.N30_1RawClock

/-!
# Node 28.4: directed curves of transient paths

`Ridge x z`: `x : ℝ → ℂ` is continuous, comes from `z`, goes to infinity and is locally injective.
Its directed curve is `crv x z`, with canonical clock `ck`. Two terminal parts of such curves
agree iff there is an order isomorphism of the time half-lines matching the positions
(`tail_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_mem sig_strictMono log_sig log_div_eq
  tendsto_pt_cobounded)
open IGBlueprint.Lib.N24_5 (tailMap)

structure Ridge (x : ℝ → ℂ) (z : ℂ) : Prop where
  cont : Continuous x
  bot : Tendsto x atBot (𝓝 z)
  top : Tendsto x atTop (Bornology.cobounded ℂ)
  arc : ∀ s, LocArc x s

def pathX (x : ℝ → ℂ) (z : ℂ) (t : ℝ) : Sph :=
  if t ≤ 0 then pt z else if t < 1 then pt (x (Real.log (t/(1-t)))) else pole

def crv (x : ℝ → ℂ) (z : ℂ) : Curve := Curve.ofFun (pathX x z)

variable {x y : ℝ → ℂ} {z w : ℂ}

theorem pathX_sig (u : ℝ) : pathX x z (sig u) = pt (x u) := by
  unfold pathX
  simp only [not_le.2 (sig_pos u), sig_lt_one u, ↓reduceIte, log_sig]

theorem pathX_zero : pathX x z 0 = pt z := by
  unfold pathX
  simp only [le_refl, ↓reduceIte]

theorem pathX_one : pathX x z 1 = pole := by
  unfold pathX
  simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]

theorem Ridge.cont_path (h : Ridge x z) : Continuous (pathX x z) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun _ => pt z) =ᶠ[𝓝 t] pathX x z := by
      filter_upwards [gt_mem_nhds ht] with s hs
      unfold pathX
      simp only [hs.le, ↓reduceIte]
    exact continuousAt_const.congr heq
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b := pt z)).congr (fun s hs => ?_) pathX_zero
      unfold pathX
      simp only [show s ≤ 0 from hs, ↓reduceIte]
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (pathX x z) (𝓝[>] 0) (𝓝 (pathX x z 0))
      rw [pathX_zero]
      have hlog : Tendsto (fun s : ℝ => Real.log (s/(1-s))) (𝓝[>] 0) atBot := by
        have h2 : Tendsto (fun s : ℝ => -Real.log (1-s)) (𝓝[>] 0) (𝓝 (-Real.log (1-0))) :=
          ((((continuous_const.sub continuous_id).continuousAt (x := (0 : ℝ))).tendsto).log
            (by norm_num)).neg.mono_left nhdsWithin_le_nhds
        have h3 := Real.tendsto_log_nhdsGT_zero.atBot_add h2
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
          with s hs hs1
        exact (log_div_eq hs hs1.2).symm
      have h4 : Tendsto (fun s : ℝ => pt (x (Real.log (s/(1-s))))) (𝓝[>] 0) (𝓝 (pt z)) :=
        (OnePoint.continuous_coe.tendsto z).comp (h.bot.comp hlog)
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
        with s hs hs1
      unfold pathX
      simp only [not_le.2 (show (0 : ℝ) < s from hs), hs1.2, ↓reduceIte]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · have heq : (fun s => pt (x (Real.log (s/(1-s))))) =ᶠ[𝓝 t] pathX x z := by
      filter_upwards [lt_mem_nhds ht, gt_mem_nhds h1] with s hs0 hs1
      unfold pathX
      simp only [not_le.2 hs0, hs1, ↓reduceIte]
    refine ContinuousAt.congr ?_ heq
    have hq : ContinuousAt (fun s : ℝ => s/(1-s)) t :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
    have hl : ContinuousAt (fun s : ℝ => Real.log (s/(1-s))) t :=
      hq.log (div_pos ht (by linarith)).ne'
    exact OnePoint.continuous_coe.continuousAt.comp (h.cont.continuousAt.comp hl)
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto (pathX x z) (𝓝[<] 1) (𝓝 (pathX x z 1))
      rw [pathX_one]
      have hlog : Tendsto (fun s : ℝ => Real.log (s/(1-s))) (𝓝[<] 1) atTop := by
        have h1 : Tendsto (fun s : ℝ => Real.log s) (𝓝[<] 1) (𝓝 (Real.log 1)) :=
          ((Real.continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
              (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact sub_pos.2 (show s < 1 from hs)
        have h3 : Tendsto (fun s : ℝ => -Real.log (1-s)) (𝓝[<] 1) atTop :=
          tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)
        refine (h1.add_atTop h3).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
        exact (log_div_eq hs.1 hs.2).symm
      have h4 : Tendsto (fun s : ℝ => pt (x (Real.log (s/(1-s))))) (𝓝[<] 1) (𝓝 pole) :=
        tendsto_pt_cobounded.comp (h.top.comp hlog)
      refine h4.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      unfold pathX
      simp only [not_le.2 hs.1, hs.2, ↓reduceIte]
    · refine (continuousWithinAt_const (b := pole)).congr (fun s hs => ?_) pathX_one
      unfold pathX
      simp only [show ¬ (s ≤ 0) by linarith [show (1 : ℝ) ≤ s from hs],
        not_lt.2 (show (1 : ℝ) ≤ s from hs), ↓reduceIte]
  · have heq : (fun _ => pole) =ᶠ[𝓝 t] pathX x z := by
      filter_upwards [lt_mem_nhds h1] with s hs
      unfold pathX
      simp only [show ¬ (s ≤ 0) by linarith, not_lt.2 hs.le, ↓reduceIte]
    exact continuousAt_const.congr heq

/-- The raw curve. -/
def rawX (h : Ridge x z) : RawCurve := ⟨fun u => pathX x z u, h.cont_path.comp continuous_subtype_val⟩

theorem crv_eq (h : Ridge x z) : crv x z = Curve.ofRaw (rawX h) := N17_2Chart.ofFun_eq fun _ => rfl

/-- The unit interval point of a capacity time. -/
def sg (s : ℝ) : I := ⟨sig s, sig_mem s⟩

theorem sg_strictMono : StrictMono sg := fun _ _ h => sig_strictMono h

theorem rawX_sg (h : Ridge x z) (s : ℝ) : rawX h (sg s) = pt (x s) := pathX_sig s

theorem sig_log' {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : sig (Real.log (s/(1-s))) = s := by
  unfold sig
  rw [Real.exp_log (div_pos h0 (by linarith))]
  have : (1 : ℝ) - s ≠ 0 := by linarith
  field_simp
  ring

theorem exists_sg {u : I} (h0 : u ≠ 0) (h1 : u ≠ 1) : ∃ s, sg s = u := by
  have h0' : 0 < (u : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
  have h1' : (u : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  exact ⟨_, Subtype.ext (sig_log' h0' h1')⟩

theorem sg_ne_zero (s : ℝ) : sg s ≠ 0 := fun h => (sig_pos s).ne' (congrArg Subtype.val h)
theorem sg_ne_one (s : ℝ) : sg s ≠ 1 := fun h => (sig_lt_one s).ne (congrArg Subtype.val h)

theorem exists_sg_between {a b : I} (hab : a < b) : ∃ s t, s < t ∧ a < sg s ∧ sg t < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have hc0 : c ≠ 0 := (lt_of_le_of_lt (show (0 : I) ≤ a from a.2.1) hac).ne'
  have hd0 : d ≠ 0 := (lt_of_le_of_lt (show (0 : I) ≤ c from c.2.1) hcd).ne'
  have hd1 : d ≠ 1 := (lt_of_lt_of_le hdb (show b ≤ 1 from b.2.2)).ne
  have hc1 : c ≠ 1 := (lt_of_lt_of_le hcd (show d ≤ 1 from d.2.2)).ne
  obtain ⟨s, rfl⟩ := exists_sg hc0 hc1
  obtain ⟨t, rfl⟩ := exists_sg hd0 hd1
  exact ⟨s, t, sg_strictMono.lt_iff_lt.1 hcd, hac, hdb⟩

theorem Ridge.moves (h : Ridge x z) {s t : ℝ} (hst : s < t) : ∃ r ∈ Icc s t, x r ≠ x s := by
  obtain ⟨d, hd, -, hi⟩ := h.arc s
  have hm : 0 < min d (t - s) := lt_min hd (by linarith)
  refine ⟨s + min d (t - s), ⟨by linarith, by linarith [min_le_right d (t - s)]⟩, fun he => ?_⟩
  have := hi ⟨by linarith, by linarith [min_le_left d (t - s)]⟩ ⟨by linarith, by linarith⟩ he
  linarith

theorem rawX_moves (h : Ridge x z) (a b : I) (hab : a < b) : ∃ u ∈ Icc a b, rawX h u ≠ rawX h a := by
  obtain ⟨s, t, hst, has, htb⟩ := exists_sg_between hab
  obtain ⟨r, hr, hne⟩ := h.moves hst
  by_cases hs : rawX h (sg s) = rawX h a
  · refine ⟨sg r, ⟨has.le.trans (sg_strictMono.monotone hr.1),
      (sg_strictMono.monotone hr.2).trans htb.le⟩, fun he => hne ?_⟩
    rw [← hs, rawX_sg, rawX_sg] at he
    exact OnePoint.coe_injective he
  · exact ⟨sg s, ⟨has.le, (sg_strictMono.monotone hst.le).trans htb.le⟩, hs⟩

/-- The canonical clock of the curve at a capacity time. -/
def ck (h : Ridge x z) (s : ℝ) : ℝ := Phi (rawX h) (sg s)

theorem clock_pos (h : Ridge x z) : 0 < Curve.clock (rawX h) 1 :=
  (N30_1RawClock.strictMono_Phi_of_no_constant (rawX_moves h)).1

theorem Phi_strict (h : Ridge x z) : StrictMono (Phi (rawX h)) :=
  (N30_1RawClock.strictMono_Phi_of_no_constant (rawX_moves h)).2

theorem ck_strictMono (h : Ridge x z) : StrictMono (ck h) := fun _ _ hab =>
  Phi_strict h (sg_strictMono hab)

theorem ck_mem (h : Ridge x z) (s : ℝ) : ck h s ∈ Ioo (0 : ℝ) 1 := by
  have h0 : Phi (rawX h) 0 < Phi (rawX h) (sg s) :=
    Phi_strict h (unitInterval.pos_iff_ne_zero.2 (sg_ne_zero s))
  have h1 : Phi (rawX h) (sg s) < Phi (rawX h) 1 :=
    Phi_strict h (unitInterval.lt_one_iff_ne_one.2 (sg_ne_one s))
  rw [Phi_zero _ (clock_pos h)] at h0
  rw [Phi_one _ (clock_pos h)] at h1
  exact ⟨h0, h1⟩

theorem exists_ck (h : Ridge x z) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : ∃ s, ck h s = q := by
  obtain ⟨u, hu⟩ := Phi_surj (rawX h) (clock_pos h) ⟨q, hq.1.le, hq.2.le⟩
  have h0 : u ≠ 0 := by
    rintro rfl
    rw [Phi_zero _ (clock_pos h)] at hu
    exact hq.1.ne (congrArg Subtype.val hu)
  have h1 : u ≠ 1 := by
    rintro rfl
    rw [Phi_one _ (clock_pos h)] at hu
    exact hq.2.ne' (congrArg Subtype.val hu)
  obtain ⟨s, rfl⟩ := exists_sg h0 h1
  exact ⟨s, congrArg Subtype.val hu⟩

theorem run_ck (h : Ridge x z) (s : ℝ) : (crv x z).run (ck h s) = pt (x s) := by
  rw [crv_eq h]
  show (Curve.ofRaw (rawX h)).run (Phi (rawX h) (sg s)) = _
  rw [N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi (clock_pos h), rawX_sg]

theorem run_zero (h : Ridge x z) : (crv x z).run 0 = pt z := by
  have e := N1_1.rep_ofRaw_Phi (clock_pos h) 0
  rw [Phi_zero _ (clock_pos h)] at e
  rw [crv_eq h]
  exact (N1_2.run_eq_rep _ (0 : I)).trans (e.trans pathX_zero)

theorem run_one (h : Ridge x z) : (crv x z).run 1 = pole := by
  have e := N1_1.rep_ofRaw_Phi (clock_pos h) 1
  rw [Phi_one _ (clock_pos h)] at e
  rw [crv_eq h]
  exact (N1_2.run_eq_rep _ (1 : I)).trans (e.trans pathX_one)

end IGBlueprint.Lib.N28_4Fin
