import IGBlueprint.S76Quantum
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N77_3FinPull
import IGBlueprint.Lib.N78_MhdTrn
import MoT.S13C0Def
import MoT.S12R4D
import MoT.S08CA
import MoT.S08CC

/-!
# Piece 8.S1, part A: along whole-plane `SLE_k(w-2)` the times of points visited once are dense

At a deterministic time the angular gap is not `0` or `2π`, so no rational time is a repeat time. If all points of an interval of time were visited
again later, the contact pairs would be ordered like that interval, without gaps; but a rational time makes a gap in the repeat times.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08S1

open MoT.S13C0 MoT.S08C

attribute [-instance] curveTopology

/-- The property passes from a path to the curve which it represents. -/
theorem onceDense_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∀ u ∈ Icc (0 : ℝ) 1, F u = F t → u = t) :
    OnceDense (Curve.ofFun F) := by
  obtain ⟨φ, hφ⟩ := N28_4.run_param_of_noPause hF fun x y hxy hc => by
    obtain ⟨t, ht, hu⟩ := h x y x.2.1 hxy y.2.2
    have h1 := hc ⟨t, x.2.1.trans ht.1.le, ht.2.le.trans y.2.2⟩ ⟨ht.1.le, ht.2.le⟩
    exact ht.1.ne (hu x x.2 h1.symm)
  intro a b ha hab hb
  have hlt : φ ⟨a, ha, hab.le.trans hb⟩ < φ ⟨b, ha.trans hab.le, hb⟩ := φ.lt_iff_lt.2 hab
  obtain ⟨t, ht, hu⟩ := h _ _ (φ ⟨a, ha, hab.le.trans hb⟩).2.1 hlt (φ ⟨b, ha.trans hab.le, hb⟩).2.2
  let t' : unitInterval := ⟨t, (φ ⟨a, ha, hab.le.trans hb⟩).2.1.trans ht.1.le, ht.2.le.trans (φ ⟨b, ha.trans hab.le, hb⟩).2.2⟩
  have e : φ (φ.symm t') = t' := φ.apply_symm_apply t'
  refine ⟨φ.symm t', ⟨?_, ?_⟩, fun u hu' he => ?_⟩
  · exact (φ.lt_symm_apply (x := ⟨a, ha, hab.le.trans hb⟩)).2 ht.1
  · have h1 : φ (φ.symm t') < φ ⟨b, ha.trans hab.le, hb⟩ := by rw [e]; exact ht.2
    exact φ.lt_iff_lt.1 h1
  · have h1 := hφ ⟨u, hu'⟩
    rw [h1, hφ (φ.symm t'), e] at he
    have h2 : φ ⟨u, hu'⟩ = t' := Subtype.ext (hu _ (φ ⟨u, hu'⟩).2 he)
    rw [← h2, φ.symm_apply_apply]

/-- It passes to the curve read backwards, and to the image under an injective continuous map. -/
theorem OnceDense.invertedReverse {c : Curve} (h : OnceDense c) {g : Sph → Sph} (hg : Continuous g) (hi : Function.Injective g) :
    OnceDense ((c.map g).rev) := by
  have h1 : OnceDense (c.map g) := onceDense_ofFun (hg.comp_continuousOn (N1_2.continuousOn_run c)) fun a b ha hab hb => by
    obtain ⟨t, ht, hu⟩ := h a b ha hab hb
    exact ⟨t, ht, fun u hu' he => hu u hu' (hi he)⟩
  refine onceDense_ofFun (F := fun s => (c.map g).run (1 + (0 - 1) * s))
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn fun a b ha hab hb => ?_
  obtain ⟨t, ht, hu⟩ := h1 (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun u hu' he => ?_⟩
  have h2 := hu (1 + (0 - 1) * u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩ (by
    have e : 1 + (0 - 1) * (1 - t) = t := by ring
    simpa only [e] using he)
  linarith

section Ray
variable {e : PlaneRay} (h : N37_4Fin.Ln e)
include h

/-- A point which is visited later and was not visited before: its time is the earlier time of a contact pair. -/
theorem exists_pair_min {t u : ℝ} (ht : t ∉ repeatTimes e.η) (htu : t < u) (hu : e.η u = e.η t) :
    ∃ x ∈ contactPairs e.tipLog, min x.1 x.2 = t := by
  -- the visits have no accumulation point at `t`; take the first one after `t`
  have hc := h.fine.cont
  have hcη : Continuous e.η := by
    have : e.η = fun t => Complex.exp (e.tipLog t) := funext fun t => (h.fine.exp t).symm
    rw [this]; fun_prop
  have hiso : ∀ᶠ r in 𝓝[>] t, e.η r ≠ e.η t := by
    have h1 : ∀ᶠ r in 𝓝 t, |(e.tipLog r - e.tipLog t).im| < 2 * π := by
      have h2 : ContinuousAt (fun r => |(e.tipLog r - e.tipLog t).im|) t := by fun_prop
      refine h2.eventually (gt_mem_nhds ?_)
      simp [Real.pi_pos]
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with r hr hrt he
    rw [← h.fine.exp, ← h.fine.exp] at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h3 : (e.tipLog r - e.tipLog t).im = n * (2 * π) := by rw [hn, add_sub_cancel_left]; simp
    rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at hr
    have h4 : |(n : ℝ)| < 1 := by
      by_contra! h4
      nlinarith [Real.two_pi_pos]
    have h5 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 this
    rw [h5, Int.cast_zero, zero_mul, add_zero] at hn
    exact (ne_of_gt hrt) (h.fine.line.inj hn)
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hiso
  have hdu : d ≤ u := by
    by_contra! h1
    exact hd' ⟨htu, h1⟩ hu
  have hK : IsCompact {r ∈ Icc d u | e.η r = e.η t} :=
    (isCompact_Icc (a := d) (b := u)).inter_right (isClosed_eq hcη continuous_const)
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩ := hK.exists_isLeast ⟨u, ⟨hdu, le_rfl⟩, hu⟩
  have htr : t < r := lt_of_lt_of_le hd hr1
  obtain ⟨w, hw1, hw2, hw3⟩ := next h.fine.line h.below htr (by rw [h.fine.exp, h.fine.exp]; exact hr3.symm)
  have hwη : e.η w = e.η t := by
    rw [← hr3, ← h.fine.exp, ← h.fine.exp]
    rcases hw3 with h5 | h5 <;> rw [h5]
    · rw [N29_5Fin.exp_deck]
    · rw [N29_5Fin.exp_deck]
  have hwt : w = t := by
    rcases hw1.lt_or_eq with h1 | h1
    · by_cases h2 : w < d
      · exact absurd hwη (hd' ⟨h1, h2⟩)
      · exact absurd (hr4 ⟨⟨not_lt.1 h2, hw2.le.trans hr2⟩, hwη⟩) (not_le.2 hw2)
    · exact h1.symm
  subst hwt
  rcases hw3 with h5 | h5
  · exact ⟨(r, w), (mem_pairs h hc h.fine.exp _).2 h5, min_eq_right hw2.le⟩
  · exact ⟨(w, r), (mem_pairs h hc h.fine.exp _).2 h5, min_eq_left hw2.le⟩

/-- **The times of points visited once are dense**, if no rational time is a collision. -/
theorem once_dense_ray (hX : ∀ q : ℚ, e.X q ∈ Ioo 0 (2 * π)) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ u, e.η u = e.η t → u = t := by
  have hR := isClosed_repeatTimes h
  have hq : ∀ q : ℚ, (q : ℝ) ∉ repeatTimes e.η := fun q hq => by
    rw [repeatTimes_eq h] at hq
    rcases hq with h1 | h1
    · exact (hX q).1.ne' h1
    · exact (hX q).2.ne h1
  by_contra! hn
  -- an interval without repeats
  obtain ⟨q₀, hq1, hq2⟩ := exists_rat_btwn hab
  have hO : IsOpen (Ioo a b ∩ (repeatTimes e.η)ᶜ) := isOpen_Ioo.inter hR.isOpen_compl
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hO q₀ ⟨⟨hq1, hq2⟩, hq q₀⟩
  rw [Real.ball_eq_Ioo] at hsub
  have key : ∀ t ∈ Ioo ((q₀ : ℝ) - ε) (q₀ + ε), ∃ x ∈ contactPairs e.tipLog, min x.1 x.2 = t := fun t ht => by
    obtain ⟨h1, h2⟩ := hsub ht
    obtain ⟨u, hu, hut⟩ := hn t h1
    rcases lt_or_gt_of_ne hut with h3 | h3
    · exact absurd ⟨u, h3, hu⟩ h2
    · exact exists_pair_min h h2 h3 hu
  have hc := h.fine.cont
  have he := h.fine.exp
  -- both times of the pairs are ordered in the same way
  have omin : ∀ x ∈ contactPairs e.tipLog, ∀ y ∈ contactPairs e.tipLog, x.1 < y.1 → min x.1 x.2 < min y.1 y.2 :=
    fun x hx y hy h1 => min_lt_min h1 ((pair_order h hc he hx hy).1 h1)
  have key2 : ∀ x ∈ contactPairs e.tipLog, ∀ y ∈ contactPairs e.tipLog, min x.1 x.2 < min y.1 y.2 → x.1 < y.1 := by
    intro x hx y hy h1
    by_contra! h2
    rcases h2.lt_or_eq with h3 | h3
    · exact absurd h1 (not_lt.2 (omin y hy x hx h3).le)
    · have h4 : x.2 = y.2 := le_antisymm (not_lt.1 fun h4 => ((pair_order h hc he hy hx).2 h4).ne h3)
        (not_lt.1 fun h4 => ((pair_order h hc he hx hy).2 h4).ne' h3)
      rw [h3, h4] at h1; exact lt_irrefl _ h1
  have hlt : (q₀ : ℝ) - ε / 2 < q₀ + ε / 2 := by linarith
  obtain ⟨x, hx, hx'⟩ := key (q₀ - ε / 2) ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, hy'⟩ := key (q₀ + ε / 2) ⟨by linarith, by linarith⟩
  have hxy := key2 x hx y hy (by rw [hx', hy']; exact hlt)
  have hM := max_lt_of_lt h hc he hx hy hxy
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hM
  -- the pairs next to `q`
  have hmem : ∀ z ∈ contactPairs e.tipLog, max z.1 z.2 ∈ repeatTimes e.η := fun z hz => by
    rw [← range_max h hc he]; exact ⟨⟨z, hz⟩, rfl⟩
  have hback : ∀ v ∈ repeatTimes e.η, ∃ z ∈ contactPairs e.tipLog, max z.1 z.2 = v := fun v hv => by
    rw [← range_max h hc he] at hv
    obtain ⟨z, hz⟩ := hv
    exact ⟨z.1, z.2, hz⟩
  obtain ⟨r₁, ⟨hr1, hr1q⟩, hr1m⟩ := ((isCompact_Icc (a := max x.1 x.2) (b := (q : ℝ))).inter_left hR).exists_isGreatest
    ⟨_, hmem x hx, le_rfl, hq1.le⟩
  obtain ⟨r₂, ⟨hr2, hr2q⟩, hr2m⟩ := ((isCompact_Icc (a := (q : ℝ)) (b := max y.1 y.2)).inter_left hR).exists_isLeast
    ⟨_, hmem y hy, hq2.le, le_rfl⟩
  have hr1' : r₁ < q := lt_of_le_of_ne hr1q.2 fun h1 => hq q (h1 ▸ hr1)
  have hr2' : (q : ℝ) < r₂ := lt_of_le_of_ne hr2q.1 fun h1 => hq q (h1 ▸ hr2)
  obtain ⟨z₁, hz1, rfl⟩ := hback _ hr1
  obtain ⟨z₂, hz2, rfl⟩ := hback _ hr2
  have lt_of : ∀ x ∈ contactPairs e.tipLog, ∀ y ∈ contactPairs e.tipLog, max x.1 x.2 < max y.1 y.2 → min x.1 x.2 < min y.1 y.2 :=
    fun x hx y hy h1 => omin x hx y hy ((max_lt_iff_lt h hc he hx hy).2 h1)
  have le_of : ∀ x ∈ contactPairs e.tipLog, ∀ y ∈ contactPairs e.tipLog, max x.1 x.2 ≤ max y.1 y.2 → min x.1 x.2 ≤ min y.1 y.2 :=
    fun x hx y hy h1 => not_lt.1 fun h2 => absurd (max_lt_of_lt h hc he hy hx (key2 y hy x hx h2)) (not_lt.2 h1)
  obtain ⟨t, ht1, ht2⟩ := exists_between (lt_of z₁ hz1 z₂ hz2 (hr1'.trans hr2'))
  have h5 := le_of x hx z₁ hz1 hr1q.1
  have h6 := le_of z₂ hz2 y hy hr2q.2
  rw [hx'] at h5
  rw [hy'] at h6
  obtain ⟨z, hz, rfl⟩ := key t ⟨by linarith, by linarith⟩
  have h7 := max_lt_of_lt h hc he hz1 hz (key2 _ hz1 _ hz ht1)
  have h8 := max_lt_of_lt h hc he hz hz2 (key2 _ hz _ hz2 ht2)
  rcases le_total (max z.1 z.2) (q : ℝ) with h9 | h9
  · exact absurd (hr1m ⟨hmem z hz, hr1q.1.trans h7.le, h9⟩) (not_le.2 h7)
  · exact absurd (hr2m ⟨hmem z hz, h9, h8.le.trans hr2q.2⟩) (not_le.2 h8)

/-- The path of such a ray. -/
theorem onceDense_path (hX : ∀ q : ℚ, e.X q ∈ Ioo 0 (2 * π)) : OnceDense e.path := by
  have ht := S12R4.tendsto_ray h
  refine onceDense_ofFun (F := N24_5.pathF e) (N24_5.continuous_pathF (N24_5.mem_regSet h.fine.gen ht)).continuousOn ?_
  intro a b ha hab hb
  let L : ℝ → ℝ := fun t => Real.log (t / (1 - t))
  have hL : StrictMonoOn L (Ioo 0 1) := fun x hx y hy hxy => by
    refine Real.log_lt_log (div_pos hx.1 (by linarith [hx.2])) ?_
    rw [div_lt_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
    nlinarith
  have hs : ∀ v : ℝ, Real.exp v / (1 + Real.exp v) ∈ Ioo (0 : ℝ) 1 ∧ L (Real.exp v / (1 + Real.exp v)) = v := fun v => by
    have h1 := Real.exp_pos v
    refine ⟨⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
    show Real.log _ = v
    rw [show Real.exp v / (1 + Real.exp v) / (1 - Real.exp v / (1 + Real.exp v)) = Real.exp v by field_simp; ring, Real.log_exp]
  obtain ⟨a', ha1, ha2⟩ := exists_between hab
  obtain ⟨b', hb1, hb2⟩ := exists_between ha2
  have hA : a' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hB : b' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, hu⟩ := once_dense_ray h hX (hL hA hB hb1)
  obtain ⟨h1, h2⟩ := hs v
  set t := Real.exp v / (1 + Real.exp v)
  have h3 : a' < t := (hL.lt_iff_lt hA h1).1 (by rw [h2]; exact hv.1)
  have h4 : t < b' := (hL.lt_iff_lt h1 hB).1 (by rw [h2]; exact hv.2)
  have hFt : N24_5.pathF e t = pt (e.η v) := by
    unfold N24_5.pathF
    rw [ite_eq_right (not_le.2 h1.1), ite_eq_left h1.2]
    exact congrArg (fun x => pt (e.η x)) h2
  refine ⟨t, ⟨ha1.trans h3, h4.trans hb2⟩, fun u hu' he => ?_⟩
  rw [hFt] at he
  unfold N24_5.pathF at he
  split_ifs at he with h5 h6
  · exact absurd (OnePoint.coe_injective he).symm (h.fine.ne v)
  · have h7 := hu _ (OnePoint.coe_injective he)
    exact hL.injOn ⟨not_le.1 h5, h6⟩ h1 (h7.trans h2.symm)
  · exact absurd he (OnePoint.infty_ne_coe _)

end Ray

/-- **8.S1, the curve**: almost surely every interval of time of whole-plane `SLE_k(w-2)` contains the time of a point visited once. -/
theorem onceDense_wp {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) : ∀ᵐ c ∂wpTrace k (w - 2) 0, OnceDense c := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have h1 := S08C.ae_ln hp hk
  have h2 := N24_5.planeLaw_rayLaw hp
  rw [show (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at h1 h2
  have h2' : PlaneLaw k (w - 2) 0 (wpLaw k (w - 2) 0) := by simpa [Seed.μ] using h2
  have := h2'.1
  have h3 : ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ q : ℚ, a.X q ∈ Ioo 0 (2 * π) :=
    ae_all_iff.2 fun q => N28_1Fin.ae_interior hk0 (by linarith) h2' q
  have h := N76_7Fin.ae_path (S := {e : PlaneRay | OnceDense e.path}) (P := wpLaw k (w - 2) 0) (by
    filter_upwards [h1, h3, h2'.2.1] with e he hX hg
    exact ⟨onceDense_path he hX, ⟨he.fine.gen, S12R4.tendsto_ray he⟩, hg.2.1⟩)
  unfold wpTrace
  filter_upwards [h] with c ⟨e, he, hec⟩
  exact hec ▸ he

/-- The same for the inward curve read backwards. -/
theorem onceDense_oriented {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ c ∂zipperOrientedLaw γ w, OnceDense c := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hi : Continuous invert := SphereTopology.continuous_invert
  have hinj : Function.Injective invert := by
    have : Function.Involutive invert := fun x => by
      induction x using OnePoint.rec with
      | infty => simp [invert, pole, pt]
      | coe z =>
        by_cases hz : z = 0
        · simp [invert, pole, pt, hz]
        · simp [invert, pole, pt, hz]
    exact this.injective
  have m1 : Measurable fun A : Curve => A.map invert := (N17_2Chart.continuous_mapCurve hi).measurable
  have m2 : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (w - 2) 0) := by
    have := (N73_1Fin.wp_law (ρ := w - 2) 0 hk (by linarith)).1
    unfold wpTrace; infer_instance
  unfold zipperOrientedLaw thinInwardLaw
  rw [Measure.map_map m2 m1]
  refine IGBlueprint.Lib.N78_Mhd.ae_map_of_ae _ (m2.comp m1) _ ?_
  filter_upwards [onceDense_wp hk hk4 hw] with c hc
  exact OnceDense.invertedReverse hc hi hinj

end MoT.S08S1
