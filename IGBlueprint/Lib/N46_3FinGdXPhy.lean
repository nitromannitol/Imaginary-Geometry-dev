import IGBlueprint.Lib.N46_3FinGdXArb
import IGBlueprint.Lib.N42_4FinCpt
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N14_1Labels

/-!
# Node 46.3, `GoodStep`: the physical curve of an arm

`phy_eq`: the physical curve of an arm to infinity is the path `exp ∘ u` in the clock `t / (1 + t)`, with the pole.
`phy_same`: two arms with the same initial pieces have the same physical curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_5Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- An arm from `u` to infinity. -/
structure Ari (a : OffRay) (u : ℂ) : Prop where
  cont : Continuous a.u
  base : ∀ t ≤ 0, a.u t = u
  inf : a.toInfinity

/-- The clock. -/
def lk (t : ℝ) : ℝ := t / (1 - t)

theorem lk_cont {t : ℝ} (h : t < 1) : ContinuousAt lk t := continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h).ne'

theorem lk_mono : StrictMonoOn lk (Iio 1) := fun s hs t ht hst => by
  have h1 : 0 < 1 - s := sub_pos.2 hs
  have h2 : 0 < 1 - t := sub_pos.2 ht
  show s / (1 - s) < t / (1 - t)
  rw [div_lt_div_iff₀ h1 h2]; nlinarith

theorem lk_top : Tendsto lk (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (show t < 1 from ht)
  exact Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) h1

/-- The clock back. -/
def lb (s : ℝ) : ℝ := s / (1 + s)

theorem lb_mem {s : ℝ} (hs : 0 ≤ s) : lb s ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg hs (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem lk_lb {s : ℝ} (hs : 0 ≤ s) : lk (lb s) = s := by
  unfold lk lb
  have : 1 + s ≠ 0 := by linarith
  field_simp; ring

theorem lb_top : Tendsto lb atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => 1 - (1 + s)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have : 1 + s ≠ 0 := by linarith
  unfold lb; field_simp; ring

/-- The physical path in the clock. -/
def gn (a : OffRay) (t : ℝ) : Sph := if t < 1 then pt (a.pos (lk t)) else pole

theorem gn_lt {a : OffRay} {t : ℝ} (ht : t < 1) : gn a t = pt (a.pos (lk t)) := ite_eq_left ht

theorem gn_one {a : OffRay} : gn a 1 = pole := ite_eq_right (lt_irrefl _)

/-- The packed path in the clock. -/
def fn (a : OffRay) (t : ℝ) : ℂ := if t < 1 then pk (a.u (lk t)) else 1

variable {a b : OffRay} {u v : ℂ}

theorem fn_cont (h : Ari a u) : ContinuousOn (fn a) (Icc 0 1) := by
  intro t ht
  rcases ht.2.lt_or_eq with h1 | rfl
  · refine ContinuousAt.continuousWithinAt ?_
    have h3 : ContinuousAt (fun t : ℝ => pk (a.u (lk t))) t := (continuous_pk.comp h.cont).continuousAt.comp (lk_cont h1)
    refine h3.congr ?_
    filter_upwards [Iio_mem_nhds h1] with s hs
    exact (ite_eq_left hs).symm
  · have h1 : Tendsto (fn a) (𝓝[<] 1) (𝓝 1) := by
      refine (tendsto_pk_right (g := fun t => a.u (lk t)) (h.inf.comp lk_top)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left hs).symm
    have h2 : ContinuousWithinAt (fn a) (insert 1 (Iio 1)) 1 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, show fn a 1 = 1 from ite_eq_right (lt_irrefl _)]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id

theorem fn_mem (t : ℝ) : fn a t ∈ {w | w ∈ Diam ∨ w = 1 ∨ w = -1} := by
  unfold fn; split_ifs
  · exact .inl (pk_mem _)
  · exact .inr (.inl rfl)

theorem exp_fn (t : ℝ) : expPacked (pt (fn a t)) = gn a t := by
  unfold fn gn; split_ifs
  · exact N34_5FinPrj.expPacked_pk _
  · exact N42_4Fin.expPacked_one

theorem gn_cont (h : Ari a u) : ContinuousOn (gn a) I := by
  have := N42_4Fin.expPacked_cont.comp (fn_cont h) fun t _ => fn_mem t
  exact this.congr fun t _ => (exp_fn t).symm

/-- **The physical curve.** -/
theorem phy_eq (h : Ari a u) : a.physical = Curve.ofFun (gn a) := by
  have h1 : ContinuousOn (fun t => pt (fn a t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (fn_cont h)
  have h2 : ContinuousOn (fun t => expPacked (pt (fn a t))) (Icc 0 1) := (gn_cont h).congr fun t _ => exp_fn t
  have h5 : a.packedArc = Curve.ofFun fun t => pt (fn a t) := by
    unfold OffRay.packedArc
    congr 1; funext t
    unfold fn; split_ifs <;> rfl
  unfold OffRay.physical
  rw [h5]
  have h6 := N62_7Fin.map_ofFun (F := fun t => pt (fn a t)) h1 h2
  rw [h6]
  congr 1; funext t; exact exp_fn t

/-- The raw curve. -/
def rw' (h : Ari a u) : RawCurve := ⟨fun t => gn a t, continuousOn_iff_continuous_domRestrict.1 (gn_cont h)⟩

theorem phy_raw (h : Ari a u) : a.physical = Curve.ofRaw (rw' h) := by
  rw [phy_eq h]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl

/-- **An initial piece in the clock.** -/
theorem front_raw (h : Ari a u) {s : ℝ} (hs : 0 < s) : a.front s = Curve.ofRaw (CurveMeas.partOf (rw' h) 0 (lb s)) := by
  obtain ⟨h0, h1⟩ := lb_mem hs.le
  have h0' : 0 < lb s := div_pos hs (by linarith)
  have hc : Continuous a.pos := Complex.continuous_exp.comp h.cont
  have hl : ContinuousOn lk (Icc 0 (lb s)) := fun t ht => (lk_cont (ht.2.trans_lt h1)).continuousWithinAt
  have hz : lk 0 = 0 := by unfold lk; simp
  have h2 := arc_of_fol (α := fun t => a.pos (lk t)) (β := a.pos) (σ := lk) h0' (hc.comp_continuousOn hl) hc.continuousOn
    ⟨hl, lk_mono.mono fun t ht => ht.2.trans_lt h1, fun _ _ => rfl⟩
  rw [hz, lk_lb hs.le] at h2
  show arc a.pos 0 s = _
  rw [← h2]
  refine N1_2.ofFun_eq_ofRaw fun r => ?_
  have h3 : 0 + (lb s - 0) * (r : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rw [zero_add, sub_zero]; exact ⟨mul_nonneg h0 r.2.1, (mul_le_of_le_one_right h0 r.2.2).trans h1.le⟩
  have h4 : 0 + (lb s - 0) * (r : ℝ) < 1 := by
    rw [zero_add, sub_zero]; exact (mul_le_of_le_one_right h0 r.2.2).trans_lt h1
  show gn a (projIcc 0 1 zero_le_one (0 + (lb s - 0) * (r : ℝ))) = _
  rw [projIcc_of_mem _ h3]
  exact gn_lt h4

theorem front_tend (h : Ari a u) {ι : Type} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l atTop) :
    Tendsto (fun i => a.front (s i)) l (𝓝 a.physical) := by
  have h1 : Tendsto (fun i => Curve.ofRaw (CurveMeas.partOf (rw' h) 0 (lb (s i)))) l (𝓝 (Curve.ofRaw (CurveMeas.partOf (rw' h) 0 1))) :=
    ((CurveBorel.continuous_ofRaw.comp CurveMeas.continuous_partOf).tendsto (rw' h, 0, 1)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (lb_top.comp hs)))
  have h2 : CurveMeas.partOf (rw' h) 0 1 = rw' h := by
    ext r
    show gn a (projIcc 0 1 zero_le_one (0 + (1 - 0) * (r : ℝ))) = gn a r
    rw [zero_add, sub_zero, one_mul, projIcc_of_mem _ r.2]
  rw [h2, ← phy_raw h] at h1
  refine h1.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with i hi using (front_raw h hi).symm

/-- **The same initial pieces, the same physical curve.** -/
theorem phy_same (ha : Ari a u) (hb : Ari b v) (h : a.same b) : a.physical = b.physical := by
  have h1 : ∀ n : ℕ, ∃ t, 0 ≤ t ∧ b.front t = a.front n := fun n => by
    obtain ⟨t, ht, e⟩ : a.front n ∈ b.front '' Ici 0 := h ▸ ⟨(n : ℝ), mem_Ici.2 (Nat.cast_nonneg n), rfl⟩
    exact ⟨t, ht, e⟩
  choose t ht he using h1
  have ca : Continuous a.pos := Complex.continuous_exp.comp ha.cont
  have cb : Continuous b.pos := Complex.continuous_exp.comp hb.cont
  have h2 : ∀ n : ℕ, ‖b.pos (t n)‖ = Real.exp (a.u n).re := fun n => by
    have h3 : b.pos (t n) = a.pos n := arc_finish (α := b.pos) (β := a.pos) (ht n) (Nat.cast_nonneg n) cb.continuousOn ca.continuousOn (he n)
    rw [h3]; exact Complex.norm_exp _
  have h3 : Tendsto (fun n : ℕ => ‖b.pos (t n)‖) atTop atTop := by
    simp only [h2]; exact Real.tendsto_exp_atTop.comp (ha.inf.comp tendsto_natCast_atTop_atTop)
  have h4 : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun T => ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn cb.continuousOn
    filter_upwards [h3.eventually_gt_atTop C] with n hn
    by_contra hlt
    exact absurd (hC _ ⟨ht n, (not_le.1 hlt).le⟩) (not_le.2 hn)
  exact tendsto_nhds_unique (front_tend ha tendsto_natCast_atTop_atTop) ((front_tend hb h4).congr he)

end IGBlueprint.Lib.N46_3Fin
