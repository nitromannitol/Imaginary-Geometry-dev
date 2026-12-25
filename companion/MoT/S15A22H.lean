import IGBlueprint.Lib.N11_4ShkStg
import MoT.S15A22G
import MoT.S15A21C

/-!
# 15.A22, part H: the path to a given point

Under the law with the force `-4` at `x`, the point `x` is not swallowed before the end of the path (`ae_alive`), and the path ends at `x` at a finite time. So for
points `q ↑ x` which are swallowed before the end, the swallowing times tend to the end, and the path up to these times tends to the whole path (`limsup_Fq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

attribute [-instance] IGBlueprint.curveTopology

variable {a b : Stage} {t : ℝ≥0} {q x β k r : ℝ} {s : ℝ≥0} {w : Dr} {g : Curve → ℝ≥0∞}

/-! ## The swallowing of `x` -/

/-- When `x` is swallowed, the image of `0` is at the driver. -/
theorem im_at_sw (h0 : w 0 = 0) (hx : 0 < x) (h : gp x w (sw x w) = 0) : im 0 w (sw x w) = w (sw x w) := by
  set τ := sw x w with hτ
  by_contra hne
  have hK : IsCompact ({s | gap0 w s = 0} ∩ Icc 0 τ) := isCompact_Icc.inter_left (isClosed_eq (gap0 w).continuous continuous_const)
  obtain ⟨S, ⟨hS0, hS1⟩, hS⟩ := hK.exists_isGreatest ⟨0, by show gap0 w 0 = 0; rw [gap0_apply, im_zero h0 le_rfl, h0, sub_self], le_rfl, bot_le⟩
  have hS0 : gap0 w S = 0 := hS0
  have hSτ : S < τ := lt_of_le_of_ne hS1.2 fun e => hne (by rw [e, gap0_apply] at hS0; linarith)
  refine hne ?_
  have key := InteractingSLE.Theorem14.SB.Vo.rightImg_eq_of_not_alive_after (continuous_rl w) (S := S) (T := τ) (a := 0) (x := x) S.coe_nonneg
    (by exact_mod_cast hSτ) (by rw [rl_coe, ← im_apply]; rw [gap0_apply] at hS0; linarith) (fun t ht => ?_) (alive_of_gp hx (gp_ne_of_lt hSτ))
    ((gp_eq_zero_iff hx).1 h)
  · rw [im_apply, key, rl_coe]
  · have ht0 : 0 ≤ t := S.coe_nonneg.trans ht.1.le
    lift t to ℝ≥0 using ht0
    have h1 : S < t := by exact_mod_cast ht.1
    have h2 : t < τ := by exact_mod_cast ht.2
    rw [rl_coe, ← im_apply]
    refine lt_of_le_of_ne (le_im 0 w t) fun e => ?_
    exact (hS ⟨by show gap0 w t = 0; rw [gap0_apply]; linarith, bot_le, h2.le⟩).not_gt h1

/-- Before the threshold `x` is alive. -/
theorem gp_ne_of_path (hr : r ≤ 2) (hx : 0 < x) {vL : Fin 0 → ℝ≥0 → ℝ} {vR : Fin 2 → ℝ≥0 → ℝ} {B : ℝ≥0 → ℝ} {σ : ℝ≥0∞} {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (hp : IsSLEPathUpTo k (pw r x).xL (pw r x).xR (pw r x).ρL (pw r x).ρR W vL vR B σ) (hw : ∀ t, w t = W t)
    (ht : (t : ℝ≥0∞) < σ) : gp x w t ≠ 0 := by
  intro h
  have h0 : w 0 = 0 := (hw 0).trans hp.w_zero
  have h1 := gp_sw h
  have h2 : (sw x w : ℝ≥0∞) < σ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (sw_le h)) ht
  have h3 := im_at_sw h0 hx h1
  have e : (fun s : ℝ => W s.toNNReal) = rl w := funext fun s => (hw _).symm
  have h4 : ∀ j : Fin 2, vR j (sw x w) = im ((pw r x).xR j) w (sw x w) := fun j => by
    rw [Lib.N6_1.path_imgR hp hW h2 j, e, im_apply]; rfl
  refine hp.not_threshold h2 (thr_pw hr _ _ _ ?_ ?_)
  · show vR 0 _ = _
    rw [h4, ← hw]; exact h3
  · show vR 1 _ = _
    rw [h4, ← hw]
    have h5 : im x w (sw x w) - im 0 w (sw x w) = 0 := h1
    show im x w _ = _
    linarith

/-- **Under the law with the force `-4` at `x`, the point `x` is not swallowed before the end.** -/
theorem ae_alive (hk : 0 < k) (hr : r ≤ 2) (hx : 0 < x) : ∀ᵐ b ∂stageLaw k (pw r x), ∀ t : ℝ≥0, (t : ℝ≥0∞) < b.life → gp x (drv b) t ≠ 0 := by
  have hS : IsStageLaw k (pw r x) (stageLaw k (pw r x)) := Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw hk (pw_ordered r hx))
  obtain ⟨e, X, ⟨-, ⟨F, B, hEv⟩, hfg⟩, hXa, hlaw⟩ := hS
  have hm : MeasurableSet {b : Stage | ∀ m, (S08I.pt' m : ℝ≥0∞) < b.life → gp x (drv b) (S08I.pt' m) ≠ 0} := by
    have e : {b : Stage | ∀ m, (S08I.pt' m : ℝ≥0∞) < b.life → gp x (drv b) (S08I.pt' m) ≠ 0} =
        ⋂ m, ({b : Stage | (S08I.pt' m : ℝ≥0∞) < b.life}ᶜ ∪ {b : Stage | gp x (drv b) (S08I.pt' m) = 0}ᶜ) := by
      ext b; simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or, ne_eq]
    rw [e]
    exact MeasurableSet.iInter fun m => (measurableSet_lt measurable_const measurable_life).compl.union
      (((measurable_ev (S08I.pt' m)).comp ((measurable_gpD x).comp measurable_drv)) (measurableSet_singleton 0)).compl
  have h1 : ∀ᵐ b ∂stageLaw k (pw r x), b ∈ {b : Stage | ∀ m, (S08I.pt' m : ℝ≥0∞) < b.life → gp x (drv b) (S08I.pt' m) ≠ 0} := by
    rw [← hlaw]
    refine (ae_map_iff hXa hm).2 ?_
    filter_upwards [hEv.2.2.2.2.2, hfg] with ω hp hf m hm'
    exact gp_ne_of_path (k := k) hr hx hf.1.1 (hp.isSLEPathUpTo le_rfl) (drv_eq hf.1.1) hm'
  filter_upwards [h1] with b hb t ht h
  obtain ⟨u, hu1, hu2⟩ : ∃ u : ℝ≥0, t < u ∧ (u : ℝ≥0∞) < b.life := by
    obtain ⟨c, hc1, hc2⟩ := exists_between ht
    lift c to ℝ≥0 using (hc2.trans_le le_top).ne
    exact ⟨c, by exact_mod_cast hc1, hc2⟩
  obtain ⟨m, hm1, hm2⟩ := exists_pt hu1
  exact hb m (lt_trans (ENNReal.coe_lt_coe.2 hm2) hu2) (gp_absorb hx.le hm1.le h)

theorem ae_generated (hk : 0 < k) (hx : 0 < x) : ∀ᵐ b ∂stageLaw k (pw r x), b.generated := by
  exact (Lib.N8_2Arc.ae_gen_stageLaw hk (pw_ordered r hx)).mono fun _ h => Lib.N4_6Gen.generated_of_mem h

/-! ## The limit of the paths up to the swallowing times -/

theorem continuous_seg (b : Stage) : Continuous fun t => seg b t := by
  refine Lib.CurveBorel.continuous_ofRaw.comp (g := Curve.ofRaw) (f := fun t => Lib.N42_1StageCurve.rawSegment (b, t)) ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : ℝ≥0 × unitInterval => pt (Lib.StageLaw.creg b.η ((p.1 : ℝ) * p.2).toNNReal)
  exact OnePoint.continuous_coe.comp ((Lib.StageLaw.continuous_creg _).comp (continuous_real_toNNReal.comp
    ((NNReal.continuous_coe.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))))

/-- What is known of a sample of the path to `x`. -/
structure Pd (x : ℝ) (b : Stage) : Prop where
  gen : b.generated
  alive : ∀ t : ℝ≥0, (t : ℝ≥0∞) < b.life → gp x (drv b) t ≠ 0
  fin : b.life ≠ ⊤

theorem Pd.path (h : Pd x b) : b.path = seg b b.life.toNNReal := by
  rw [IGBlueprint.Lib.N11_4Shk.path_life h.gen h.fin]
  exact (Lib.N42_1StageCurve.segment_eq b _ (Lib.N2_5.continuous_eta_of_generated h.gen)).symm

theorem ae_pd {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) : ∀ᵐ b ∂stageLaw (γ ^ 2) (pw (w - 2) x), Pd x b := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h1 : ∀ᵐ c ∂(stageLaw (γ ^ 2) (pw (w - 2) x)).map Stage.path, c.finish = realPt x := (S15A21.point_facts hγ hw hw' hx).2.mono fun c h => h.2.2.1
  have h2 := ae_of_ae_map (Lib.PathMeasurable.aemeasurable_path hk (pw_ordered (w - 2) hx)) h1
  filter_upwards [h2, ae_generated hk hx, ae_alive hk (by linarith) hx] with b h3 h4 h5
  refine ⟨h4, h5, fun h6 => ?_⟩
  rw [Lib.N6_3Fin.path_finish_eq h4, Stage.endPoint, ite_eq_left h6] at h3
  exact OnePoint.infty_ne_coe _ h3

theorem limsup_Fq (hx : 0 < x) (h : Pd x b) (hg : Continuous g) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 x)) :
    limsup (fun n => Fq g (p n) b) atTop ≤ g b.path := by
  rw [h.path]
  refine le_of_forall_gt fun c hc => ?_
  have hc1 : ∀ᶠ t in 𝓝 b.life.toNNReal, g (seg b t) < c := (hg.comp (continuous_seg b)).continuousAt.eventually_lt_const hc
  obtain ⟨c', hc', hc''⟩ := exists_between hc
  have hc1 : ∀ᶠ t in 𝓝 b.life.toNNReal, g (seg b t) < c' := (hg.comp (continuous_seg b)).continuousAt.eventually_lt_const hc'
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hc''
  have hlc : (b.life.toNNReal : ℝ≥0∞) = b.life := ENNReal.coe_toNNReal h.fin
  -- a time `t` before the end such that the bound holds between `t` and the end
  have h1 : ∀ᶠ n in atTop, ∀ (hn : Hit (p n) (drv b)), (sw (p n) (drv b) : ℝ≥0∞) < b.life → g (seg b (sw (p n) (drv b))) < c' := by
    rcases eq_or_lt_of_le (show 0 ≤ b.life.toNNReal from bot_le) with e | hpos
    · refine Eventually.of_forall fun n _ hn => absurd hn ?_
      rw [← hlc, ← e]; simp
    obtain ⟨t, ht, htc⟩ : ∃ t < b.life.toNNReal, Ioc t b.life.toNNReal ⊆ {t | g (seg b t) < c'} :=
      exists_Ioc_subset_of_mem_nhds hc1 ⟨0, hpos⟩
    obtain ⟨t', ht1, ht2⟩ := exists_between ht
    have hal := alive_of_gp hx (h.alive t' (by rw [← hlc]; exact_mod_cast ht2))
    obtain ⟨y, hy1, hy2, hy3⟩ := InteractingSLE.Sec7.ColCov.exists_alive_lt (continuous_rl _) t'.coe_nonneg hal hx
    filter_upwards [hp.eventually_const_lt hy2] with n hn hh hlt
    have hpn : 0 < p n := hy1.trans hn
    have h2 : gp (p n) (drv b) t' ≠ 0 := ((gp_pos_iff hpn).2 (hy3.of_le (continuous_rl _) hn.le t'.coe_nonneg)).ne'
    refine htc ⟨ht1.trans_le ?_, by rw [← hlc] at hlt; exact_mod_cast hlt.le⟩
    by_contra hcon
    exact h2 (gp_absorb hpn.le (not_le.1 hcon).le hh)
  filter_upwards [h1] with n hn
  unfold Fq
  split_ifs with h2
  · exact (hn h2.1 h2.2).le
  · exact zero_le

end MoT.S15A22
