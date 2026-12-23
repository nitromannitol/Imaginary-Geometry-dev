import IGBlueprint.Lib.N65_3FinTal
import IGBlueprint.Lib.N65_4FinMat
import IGBlueprint.Lib.N57_2FinCvg

/-!
# Node 65.4, `MeasStep`: the end of a curve after its last visit of a ball

`lv c q r`: the last time at which `c` is in the ball of radius `r` round `q`. `tailOf c q r`: the curve from this time on, a measurable function of `c` and `q`.
`tail_part`: it is the same for each end of `c` which starts in the ball. `tail_lim`: if `c` is at `q` at most at the time `0`, then the ends
converge to `c`. `pick_meas`: the first of countably many measurable curves is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_3Fin (sub_clock)
open IGBlueprint.Lib.N60_4Fin (part_start part_all run_cont)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {c c' : Curve} {q : Sph} {r : ℝ}

/-- The last time in the ball. -/
def lv (c : Curve) (q : Sph) (r : ℝ) : ℝ := ⨆ x : ℚ, if (x : ℝ) ∈ I ∧ dist (c.run x) q < r then (x : ℝ) else 0

/-- The curve after the last visit of the ball. -/
def tailOf (c : Curve) (q : Sph) (r : ℝ) : Curve := c.part (lv c q r) 1

theorem lv_bdd (c : Curve) (q : Sph) (r : ℝ) : BddAbove (range fun x : ℚ => if (x : ℝ) ∈ I ∧ dist (c.run x) q < r then (x : ℝ) else 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  split_ifs with h
  · exact h.1.2
  · exact zero_le_one

theorem lv_mem (c : Curve) (q : Sph) (r : ℝ) : lv c q r ∈ I := by
  constructor
  · refine le_trans ?_ (le_ciSup (lv_bdd c q r) 0)
    split_ifs <;> simp
  · refine ciSup_le fun x => ?_
    split_ifs with h
    · exact h.1.2
    · exact zero_le_one

theorem le_lv {t : ℝ} (ht : t ∈ I) (h : dist (c.run t) q < r) : t ≤ lv c q r := by
  refine le_of_forall_lt fun s hs => ?_
  rcases ht.1.eq_or_lt with h0 | h0
  · exact (hs.trans_eq h0.symm).trans_le (lv_mem c q r).1
  have h1 : {x : ℝ | dist (c.run x) q < r} ∈ 𝓝 t := (((run_cont c).dist continuous_const).isOpen_preimage _ isOpen_Iio).mem_nhds h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show max (max s 0) (t - ε) < t from max_lt (max_lt hs h0) (by linarith))
  have h2 := (le_max_left _ _).trans_lt hx1
  have h3 : (x : ℝ) ∈ I ∧ dist (c.run x) q < r := ⟨⟨((le_max_right _ _).trans_lt h2).le, hx2.le.trans ht.2⟩, hb (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right _ _).trans_lt hx1])⟩
  refine ((le_max_left _ _).trans_lt h2).trans_le ?_
  refine le_trans ?_ (le_ciSup (lv_bdd c q r) x)
  rw [ite_eq_left h3]

theorem lv_lt {s : ℝ} (hs : 0 ≤ s) (h : s < lv c q r) : ∃ t ∈ I, s < t ∧ dist (c.run t) q < r := by
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup h
  split_ifs at hx with h1
  · exact ⟨x, h1.1, hx, h1.2⟩
  · exact absurd hx (not_lt.2 hs)

theorem lv_unique {L : ℝ} (hL : L ∈ I) (h1 : ∀ t ∈ I, dist (c.run t) q < r → t ≤ L)
    (h2 : ∀ s, 0 ≤ s → s < L → ∃ t ∈ I, s < t ∧ dist (c.run t) q < r) : lv c q r = L := by
  refine le_antisymm (le_of_forall_lt fun s hs => ?_) (le_of_forall_lt fun s hs => ?_)
  · rcases lt_or_ge s 0 with h | h
    · exact h.trans_le hL.1
    · obtain ⟨t, ht, h3, h4⟩ := lv_lt h hs
      exact h3.trans_le (h1 t ht h4)
  · rcases lt_or_ge s 0 with h | h
    · exact h.trans_le (lv_mem c q r).1
    · obtain ⟨t, ht, h3, h4⟩ := h2 s h hs
      exact h3.trans_le (le_lv ht h4)

/-- The part from the end on is a point. -/
theorem part_one (c : Curve) : c.part 1 1 = Curve.const (c.run 1) := by
  show Curve.ofFun _ = Curve.ofFun _
  congr 1; funext s; norm_num

theorem const_part (a : Sph) {x : ℝ} (hx : x ∈ I) : (Curve.const a).part x 1 = Curve.const a := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : (Curve.const a).run (x + (1 - x) * s) ∈ (Curve.const a).trace := ⟨_, ⟨by nlinarith [hx.1, hx.2, hs.1], by nlinarith [hx.2, hs.2]⟩, rfl⟩
  rw [DefectA06.trace_const] at h1; exact h1

/-- **The end after the last visit of a ball is an end of each end which starts in the ball.** -/
theorem tail_part {y : ℝ} (hy : y ∈ I) (h : dist (c.run y) q < r) : tailOf (c.part y 1) q r = tailOf c q r := by
  rcases hy.2.eq_or_lt with rfl | hy1
  · have h1 : lv c q r = 1 := le_antisymm (lv_mem c q r).2 (le_lv hy h)
    unfold tailOf
    rw [h1, part_one, const_part _ (lv_mem _ q r)]
  obtain ⟨κ, k0, k1, ks, km, kmo, hk⟩ := sub_clock c y 1
  set D := c.part y 1 with hD
  have hp : 0 < 1 - y := by linarith
  have hrun : ∀ a ∈ I, D.run (κ a) = c.run (y + (1 - y) * a) := fun a ha => by
    have h1 := hk a 1 ha.1 ha.2 le_rfl
    rw [← part_start D (κ a) (κ 1), h1, part_start]
  have hin : ∀ {a : ℝ}, a ∈ I → y + (1 - y) * a ∈ I := fun ha => ⟨by nlinarith [ha.1, hy.1], by nlinarith [ha.2]⟩
  set L := lv c q r with hL
  have hyL : y ≤ L := le_lv hy h
  have hL1 : L ≤ 1 := (lv_mem c q r).2
  set a₀ := (L - y) / (1 - y) with ha₀
  have ha : a₀ ∈ I := ⟨div_nonneg (sub_nonneg.2 hyL) hp.le, (div_le_one hp).2 (by linarith)⟩
  have e : y + (1 - y) * a₀ = L := by rw [ha₀]; field_simp; ring
  have key : lv D q r = κ a₀ := by
    refine lv_unique (km ha) (fun s hs hs1 => ?_) fun s hs hs1 => ?_
    · obtain ⟨a, haI, rfl⟩ := ks hs
      rw [hrun a haI] at hs1
      refine kmo haI ha ?_
      have h2 := le_lv (hin haI) hs1
      rw [← hL, ← e] at h2
      exact le_of_mul_le_mul_left (by linarith) hp
    · obtain ⟨a, haI, e1⟩ := ks (show (s + κ a₀) / 2 ∈ I from ⟨by linarith [(km ha).1], by linarith [(km ha).2]⟩)
      have h2 : a < a₀ := not_le.1 fun h3 => by have := kmo ha haI h3; linarith
      obtain ⟨t, ht, h3, h4⟩ := lv_lt (hin haI).1 (show y + (1 - y) * a < lv c q r by rw [← hL, ← e]; nlinarith)
      have h5 : y + (1 - y) * ((t - y) / (1 - y)) = t := by field_simp; ring
      have h6 : a < (t - y) / (1 - y) := by rw [lt_div_iff₀ hp]; linarith
      have h7 : (t - y) / (1 - y) ∈ I := ⟨haI.1.trans h6.le, (div_le_one hp).2 (by linarith [ht.2])⟩
      refine ⟨κ ((t - y) / (1 - y)), km h7, ?_, by rw [hrun _ h7, h5]; exact h4⟩
      have := kmo haI h7 h6.le
      linarith
  show D.part (lv D q r) 1 = c.part (lv c q r) 1
  have h1 := hk a₀ 1 ha.1 ha.2 le_rfl
  rw [key, ← hL]
  rw [k1, e] at h1
  rw [h1]; congr 1; ring

/-- Two curves with a common end which starts in the ball have the same end after the last visit. -/
theorem tail_eq {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (e : c.part x 1 = c'.part y 1) (h : dist (c.run x) q < r) : tailOf c q r = tailOf c' q r := by
  have h1 : c'.run y = c.run x := by rw [← part_start c x 1, e, part_start]
  rw [← tail_part hx h, e, tail_part hy (h1 ▸ h)]

/-- **The ends converge to the curve.** -/
theorem tail_lim (h : ∀ t ∈ Ioc (0 : ℝ) 1, c.run t ≠ q) :
    Tendsto (fun m : ℕ => (tailOf c q (1 / ((m : ℝ) + 1))).fd c) atTop (𝓝 0) := by
  have hc := run_cont c
  have hu : UniformContinuousOn c.run I := isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / (2 * π)) (by positivity)
  have hex : ∃ ρ > 0, ∀ t ∈ I, δ / 2 ≤ t → ρ ≤ dist (c.run t) q := by
    have hK : IsCompact (I ∩ Ici (δ / 2)) := isCompact_Icc.inter_right isClosed_Ici
    have hcd : ContinuousOn (fun t => dist (c.run t) q) (I ∩ Ici (δ / 2)) := (hc.dist continuous_const).continuousOn
    rcases (I ∩ Ici (δ / 2)).eq_empty_or_nonempty with h1 | h1
    · exact ⟨1, one_pos, fun t ht h2 => absurd (show t ∈ I ∩ Ici (δ / 2) from ⟨ht, h2⟩) (h1 ▸ notMem_empty t)⟩
    · obtain ⟨t₀, ht₀, hm⟩ := hK.exists_isMinOn h1 hcd
      exact ⟨dist (c.run t₀) q, dist_pos.2 (h t₀ ⟨(half_pos hδ).trans_le ht₀.2, ht₀.1.2⟩), fun t ht h2 => isMinOn_iff.1 hm t ⟨ht, h2⟩⟩
  obtain ⟨ρ, hρ, hm⟩ := hex
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hρ
  refine ⟨n₀, fun n hn => ?_⟩
  have hr : 1 / ((n : ℝ) + 1) < ρ := (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hn₀
  unfold tailOf
  set v := lv c q (1 / ((n : ℝ) + 1))
  have hvI : v ∈ I := lv_mem c q (1 / ((n : ℝ) + 1))
  have hvd : v ≤ δ / 2 := not_lt.1 fun h1 => by
    obtain ⟨t, ht, h2, h3⟩ := lv_lt (half_pos hδ).le h1
    exact absurd (hm t ht h2.le) (not_le.2 (h3.trans hr))
  have hin : ∀ s ∈ I, v + (1 - v) * s ∈ I := fun s hs => ⟨by nlinarith [hvI.1, hvI.2, hs.1], by nlinarith [hvI.2, hs.2]⟩
  have hle : (c.part v 1).fd c ≤ ε / 2 := by
    conv_lhs => rw [← part_all c, part_all c]
    have h1 := N57_2Fin.fd_le_of (F := fun s => c.run (v + (1 - v) * s)) (G := fun s => c.run (0 + (1 - 0) * s)) (hc.comp (by fun_prop)).continuousOn
      (hc.comp (by fun_prop)).continuousOn (η := ε / 2) fun s hs => by
        refine (CurveBorel.sdist_le_dist _ _).trans ?_
        have h2 : dist (c.run (v + (1 - v) * s)) (c.run (0 + (1 - 0) * s)) ≤ ε / (2 * π) := by
          rw [show 0 + (1 - 0) * s = s by ring]
          refine (hd _ (hin s hs) s hs ?_).le
          rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hvI.1, hs.1, hs.2, hvd]
        calc π / 2 * dist (c.run (v + (1 - v) * s)) (c.run (0 + (1 - 0) * s)) ≤ π / 2 * (ε / (2 * π)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ ε / 2 := by field_simp; norm_num
    have h2 : (c.part v 1).fd (c.part 0 1) ≤ ε / 2 := h1
    rwa [part_all] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (IGBlueprint.Lib.fd_nonneg _ _)]
  linarith

/-! ### Measurability -/

theorem lv_meas (r : ℝ) : Measurable fun p : Curve × Sph => lv p.1 p.2 r := by
  refine Measurable.iSup fun x => ?_
  by_cases hx : (x : ℝ) ∈ I
  · have h1 : Measurable fun p : Curve × Sph => dist (p.1.run x) p.2 := ((N1_1.measurable_run x).comp measurable_fst).dist measurable_snd
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_lt h1 measurable_const)) measurable_const measurable_const
  · have : (fun p : Curve × Sph => if (x : ℝ) ∈ I ∧ dist (p.1.run x) p.2 < r then (x : ℝ) else 0) = fun _ => 0 := by
      funext p; exact ite_eq_right fun h => hx h.1
    rw [this]; exact measurable_const

theorem tail_meas (r : ℝ) : Measurable fun p : Curve × Sph => tailOf p.1 p.2 r :=
  CurveMeas.measurable_part.comp (measurable_fst.prodMk ((lv_meas r).prodMk measurable_const))

/-- **The first of countably many measurable maps which is defined.** -/
theorem pick_meas {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {S : ℕ → Set Ω} (hS : ∀ i, NullMeasurableSet (S i) P)
    {f : ℕ → Ω → Y} (hf : ∀ i, AEMeasurable (f i) (P.restrict (S i))) (h : ∀ᵐ ω ∂P, ∃ i, ω ∈ S i) :
    AEMeasurable (fun ω => f (sInf {i | ω ∈ S i}) ω) P := by
  set sel : Ω → ℕ := fun ω => sInf {i | ω ∈ S i}
  have h1 : AEMeasurable (fun ω => f (sel ω) ω) (P.restrict (⋃ i, S i ∩ {ω | sel ω = i})) := by
    refine aemeasurable_iUnion_iff.2 fun i => ?_
    have m1 : NullMeasurableSet (S i ∩ {ω | sel ω = i}) P := by
      have h2 : S i ∩ {ω | sel ω = i} = S i ∩ ⋂ j ∈ Finset.range i, (S j)ᶜ := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_compl_iff]
        refine and_congr_right fun h3 => ⟨fun h4 j hj h5 => ?_, fun h4 => ?_⟩
        · exact absurd (Nat.sInf_le (s := {i | ω ∈ S i}) h5) (not_le.2 (show j < sel ω by rw [h4]; exact hj))
        · refine le_antisymm (Nat.sInf_le (s := {i | ω ∈ S i}) h3) (not_lt.1 fun h5 => ?_)
          exact h4 _ h5 (Nat.sInf_mem (s := {i | ω ∈ S i}) ⟨i, h3⟩)
      rw [h2]
      exact (hS i).inter (Finset.nullMeasurableSet_biInter _ fun j _ => (hS j).compl)
    refine ((hf i).mono_measure (Measure.restrict_mono_set _ inter_subset_left)).congr ((ae_restrict_iff'₀ m1).2 (ae_of_all _ fun ω hω => ?_))
    show _ = f (sel ω) ω
    rw [show sel ω = i from hω.2]
  have h2 : ∀ᵐ ω ∂P, ω ∈ ⋃ i, S i ∩ {ω | sel ω = i} := h.mono fun ω ⟨i, hi⟩ => mem_iUnion.2 ⟨sel ω, Nat.sInf_mem (s := {i | ω ∈ S i}) ⟨i, hi⟩, rfl⟩
  rwa [Measure.restrict_eq_self_of_ae_mem h2] at h1

end IGBlueprint.Lib.N65_4Fin
