import IGBlueprint.Lib.N23_1Strict
import IGBlueprint.Lib.N23_1FutureVisit
import IGBlueprint.Lib.N38_6FinFresh
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 78.1: at a fixed capacity the tip is visited once

For a fixed capacity `s`, almost surely the point `η s` is visited at the time `s` only. No node states
this. For a rational `t > s` the point `η s` has finitely many preimages in `(-∞,t]` (node 23.1: the
path has a simple lift), hence finitely many accesses from the unbounded component at the capacity `t`.
The path after `t` is the image of a radial path (restart of the plane law), and a radial path misses
each fixed boundary point other than its start (node 23.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_TipOnce

open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay}

/-- A path with a simple lift visits a point other than `0` finitely often before a capacity. -/
theorem finite_visits {s t : ℝ} (hcont : ContinuousOn e.η (Iic t)) (h0 : Tendsto e.η atBot (𝓝 0))
    (hne : e.η s ≠ 0) (hl : e.simpleLiftTo t) : (Iic t ∩ e.η ⁻¹' {e.η s}).Finite := by
  obtain ⟨l, hlc, hli, hle⟩ := hl
  set S := Iic t ∩ e.η ⁻¹' {e.η s} with hS
  have hSc : IsCompact S := by
    have h1 : ∀ᶠ v in atBot, ‖e.η v‖ < ‖e.η s‖ := by
      have := h0.norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds (norm_pos_iff.2 hne))
    obtain ⟨M, hM⟩ := eventually_atBot.1 h1
    refine isCompact_Icc.of_isClosed_subset (s := Icc M t)
      (hcont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_singleton) fun v hv => ⟨?_, hv.1⟩
    by_contra hn
    have := hM v (not_le.1 hn).le
    rw [show e.η v = e.η s from hv.2] at this
    exact lt_irrefl _ this
  have hU : ∀ v ∈ S, {w | w ∈ Iic t → ‖l w - l v‖ < 1} ∈ 𝓝[S] v := by
    intro v hv
    have h1 : ∀ᶠ w in 𝓝[Iic t] v, ‖l w - l v‖ < 1 :=
      ((hlc v hv.1).eventually (Metric.ball_mem_nhds (l v) one_pos)).mono fun w hw => by
        rwa [dist_eq_norm] at hw
    exact nhdsWithin_mono v inter_subset_left (eventually_nhdsWithin_iff.1 h1 |>.filter_mono
      nhdsWithin_le_nhds)
  obtain ⟨F, _, hF⟩ := hSc.elim_nhdsWithin_subcover _ hU
  refine F.finite_toSet.subset fun w hw => ?_
  obtain ⟨v, hv⟩ := mem_iUnion.1 (hF hw)
  obtain ⟨hvF, hv1⟩ := mem_iUnion.1 hv
  have hvS : v ∈ S := by
    have := ‹∀ x ∈ F, x ∈ S›
    exact this v hvF
  have hn := hv1 hw.1
  have hexp : Complex.exp (l w) = Complex.exp (l v) := by
    rw [hle w hw.1, hle v hvS.1, show e.η w = e.η s from hw.2, show e.η v = e.η s from hvS.2]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2 : ‖l w - l v‖ = |(k : ℝ)| * (2 * π) := by
      rw [hk, add_sub_cancel_left, norm_mul, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    have h3 := Real.pi_gt_three
    nlinarith
  have : l w = l v := by rw [hk, hk0]; simp
  rw [hli hw.1 hvS.1 this]
  exact hvF

/-- A map which is constant on the fibres of a map with finite range has finite range. -/
theorem finite_image_of_key {α β γ : Type} [Nonempty α] {f : α → β} {g : α → γ} {D : Set α}
    (hg : (g '' D).Finite) (h : ∀ v ∈ D, ∀ w ∈ D, g v = g w → f v = f w) : (f '' D).Finite := by
  refine (hg.image (f ∘ Function.invFunOn g D)).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨g v, mem_image_of_mem _ hv, ?_⟩
  have h1 : ∃ a ∈ D, g a = g v := ⟨v, hv, rfl⟩
  exact h _ (Function.invFunOn_mem h1) v hv (Function.invFunOn_eq h1)

/-- The trace without a point which is visited finitely often has finitely many components. -/
theorem finite_components {s t : ℝ} (hcont : Continuous e.η)
    (hfin : (Iic t ∩ e.η ⁻¹' {e.η s}).Finite) :
    (componentsOf ((pt '' e.trace t) \ {pt (e.η s)})).Finite := by
  set X := (pt '' e.trace t) \ {pt (e.η s)} with hX
  set S := Iic t ∩ e.η ⁻¹' {e.η s} with hS
  set D := Iic t \ S with hD
  have hmem : ∀ v ∈ D, pt (e.η v) ∈ X := fun v hv =>
    ⟨mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ hv.1)),
      fun h => hv.2 ⟨hv.1, OnePoint.coe_injective h⟩⟩
  have hkey : ((fun v => S ∩ Iio v) '' D).Finite :=
    hfin.finite_subsets.subset (by rintro _ ⟨v, _, rfl⟩; exact inter_subset_left)
  have hf : ((fun v => connectedComponentIn X (pt (e.η v))) '' D).Finite := by
    refine finite_image_of_key hkey fun v hv w hw h => ?_
    have hsub : uIcc v w ⊆ D := by
      intro x hx
      have hxt : x ≤ t := hx.2.trans (max_le hv.1 hw.1)
      refine ⟨hxt, fun hxS => ?_⟩
      have hxv : x ≠ v := fun hh => hv.2 (hh ▸ hxS)
      have hxw : x ≠ w := fun hh => hw.2 (hh ▸ hxS)
      have hiff : x < v ↔ x < w := by
        constructor
        · intro hh
          have : x ∈ S ∩ Iio v := ⟨hxS, hh⟩
          rw [show S ∩ Iio v = S ∩ Iio w from h] at this
          exact this.2
        · intro hh
          have : x ∈ S ∩ Iio w := ⟨hxS, hh⟩
          rw [← show S ∩ Iio v = S ∩ Iio w from h] at this
          exact this.2
      rcases le_total v w with hvw | hvw
      · rw [uIcc_of_le hvw] at hx
        have h1 : v < x := lt_of_le_of_ne hx.1 hxv.symm
        have h2 : x < w := lt_of_le_of_ne hx.2 hxw
        exact lt_asymm h1 (hiff.2 h2)
      · rw [uIcc_of_ge hvw] at hx
        have h1 : w < x := lt_of_le_of_ne hx.1 hxw.symm
        have h2 : x < v := lt_of_le_of_ne hx.2 hxv
        exact lt_asymm h1 (hiff.1 h2)
    have hP : IsPreconnected ((fun x => pt (e.η x)) '' uIcc v w) :=
      isPreconnected_uIcc.image _ (OnePoint.continuous_coe.comp hcont).continuousOn
    have h1 := hP.subset_connectedComponentIn (x := pt (e.η v)) (F := X)
      (mem_image_of_mem _ left_mem_uIcc) (image_subset_iff.2 fun x hx => hmem x (hsub hx))
    exact connectedComponentIn_eq (h1 (mem_image_of_mem _ right_mem_uIcc))
  refine (hf.insert (connectedComponentIn X (pt 0))).subset ?_
  rintro U ⟨x, hx, rfl⟩
  obtain ⟨⟨z, hz, rfl⟩, hxne⟩ := hx
  rcases hz with rfl | ⟨v, hv, rfl⟩
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ ⟨v, ⟨hv, fun hvS => hxne ?_⟩, rfl⟩
    rw [show e.η v = e.η s from hvS.2]
    rfl

/-- The accesses of the point `η s` at the capacity `t` come from finitely many circle points. -/
theorem finite_preimage {s t : ℝ} (hg : e.generated) (hne : e.η s ≠ 0) (hl : e.simpleLiftTo t) :
    {y ∈ circle | e.inv t (pt y) = pt (e.η s)}.Finite := by
  have hcont := N24_5.continuous_η_of_generated hg
  have hfin := finite_visits hcont.continuousOn (hg t).1 hne hl
  have hcomp := finite_components (s := s) hcont hfin
  have hF := N28_1Fin.isClosed_pt_trace hg t
  have hU : IsComp (pt '' e.trace t)ᶜ (unboundedComp (e.trace t)) := ⟨pole, by simp [pole, pt], rfl⟩
  have hat := N24_5Ray.atTip_of_generated hg t
  have hle := SectorSeparation.accesses_le hF hU hat.1.1 (pt (e.η s)) hcomp
  have ha : (accesses (e.inv t) (pt (e.η s))).Finite :=
    Set.encard_lt_top_iff.1 (hle.trans_lt hcomp.encard_lt_top)
  refine (ha.preimage (OnePoint.coe_injective.injOn (s := pt ⁻¹' _))).subset fun y hy => ?_
  exact ⟨mem_image_of_mem _ hy.1, hy.2⟩

/-- **No return after a rational capacity.** -/
theorem ae_no_return (p : Seed) (hp : p.good) (hq : p.q < 4) {s t : ℝ} (hst : s < t) :
    ∀ᵐ a ∂p.rayLaw, ∀ v : ℝ≥0, a.η (t + v) ≠ a.η s := by
  obtain ⟨hq0, hρ⟩ := id hp
  have hL := N38_6Fin.wp_law' (ρ := p.ρ) p.μ hq0 hρ
  have h23 := N23_1Strict.n23_1_strict p hp hq
  have hrl : p.rayLaw = wpLaw p.q p.ρ p.μ := rfl
  have hords := h23.1
  have hpol := h23.2.2.2
  rw [hrl] at hords ⊢
  set P := wpLaw p.q p.ρ p.μ with hP
  have : IsProbabilityMeasure P := hL.1
  have : Nonempty Radial := ⟨⟨0, 0, 0⟩⟩
  have hG := (hL.2.2 t).2.2
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  obtain ⟨F, hFm, hFread⟩ := N23_1.exists_record_chart t
  set E : Set (N23_1.CutRecord × Radial) :=
    {x | ((x.1, x.2.W), pt ((x.1.2.1 s).2.2)) ∈ N23_1.futureTargetHit F} with hEdef
  have hE : MeasurableSet E := by
    have h1 : Measurable
        fun x : N23_1.CutRecord × Radial => ((x.1, x.2.W), pt ((x.1.2.1 s).2.2)) := by
      refine (measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd)).prodMk ?_
      have hpt : Measurable pt := by
        haveI : BorelSpace Sph := ⟨rfl⟩
        exact OnePoint.continuous_coe.measurable
      refine hpt.comp ?_
      exact measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    exact h1 (N23_1.measurableSet_futureTargetHit hFm)
  have hgen : ∀ᵐ a ∂P, a.generated := hL.2.1.mono fun a h => h.1
  have hp_rec : ∀ a : PlaneRay, pt (((a.record p.ρ t).2.1 s).2.2) = pt (a.η s) := by
    intro a
    change pt (a.η (min s t)) = _
    rw [min_eq_left hst.le]
  have hzero : ∀ᵐ a ∂P, κ (a.record p.ρ t) (Prod.mk (a.record p.ρ t) ⁻¹' E) = 0 := by
    filter_upwards [hgen, hords, N38_6Fin.freshStep p.q p.ρ p.μ hq0 hρ s,
      N38_6Fin.freshStep p.q p.ρ p.μ hq0 hρ t, ae_of_ae_map hG.1 hκK] with a hg hord hs ht hk
    rw [hk]
    have hfin := finite_preimage (s := s) (t := t) hg hs.1 (hord t).2.1
    have hat := N24_5Ray.atTip_of_generated hg t
    have hX := ((hg t).2.2.2 t le_rfl).1
    have hx : a.v t + 2 * π - a.w t ∈ Icc (0 : ℝ) (2 * π) := by
      have h1 : a.v t + 2 * π - a.w t = 2 * π - a.X t := by unfold PlaneRay.v; ring
      rw [h1]
      have h2 : a.X t ∈ Icc (0 : ℝ) (2 * π) := hX
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hstart : ∀ y ∈ {y ∈ circle | a.inv t (pt y) = pt (a.η s)}, y ≠ cis (a.w t) := by
      rintro y hy rfl
      have h1 : a.inv t (pt (cis (a.w t))) = pt (a.η t) := hat.2
      exact ht.2 ⟨s, hst, (OnePoint.coe_injective (h1.symm.trans hy.2)).symm⟩
    have hmap := N28_1Fin.radial_reciprocal_map (q := p.q) (μ := -p.μ) (w := a.w t)
      (v := a.v t) hρ hx
    have hrad : ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) (a.w t) (a.v t + 2 * π - a.w t),
        (r.life = ⊤ ∧ r.valid ∧ Continuous r.W) ∧
        ∀ y ∈ {y ∈ circle | a.inv t (pt y) = pt (a.η s)}, y ∉ range r.tip := by
      refine ((N20_1G.good hq0 hρ hx).mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩).and ?_
      exact (ae_ball_iff hfin.countable).2 fun y hy => hpol _ _ hx y hy.1 (hstart y hy)
    rw [← hmap] at hrad
    have hrad' := ae_of_ae_map (N20_1R.measurable_Sh _).aemeasurable hrad
    change radial p.q (-p.μ) (a.initial p.ρ t) _ = 0
    refine measure_eq_zero_iff_ae_notMem.2 (hrad'.mono fun r hr hrE => ?_)
    obtain ⟨⟨hlife, hvalid, hW⟩, hmiss⟩ := hr
    have hW' : Continuous r.W := hW
    have hv' : r.valid := hvalid
    have hl' : r.life = ⊤ := hlife
    have hhit : ((a.record p.ρ t, r.W), pt (a.η s)) ∈ N23_1.futureTargetHit F := by
      have := hrE
      rw [← hp_rec a]
      exact this
    obtain ⟨τ, hτ⟩ := (N23_1.futureTargetHit_iff hg (hFread a hg p.ρ) hW' hv' hl' _).1 hhit
    have htip : r.tip τ ∈ closure D :=
      RadSew.tip_mem_closure hW' (hv'.2 τ (by rw [hl']; exact ENNReal.coe_lt_top))
    rcases N28_1Fin.closure_D_cases htip with hD | hc
    · have h1 := hat.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hD)
      rw [hτ] at h1
      have hmem : pt (a.η s) ∈ pt '' a.trace t :=
        mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hst.le)))
      exact connectedComponentIn_subset _ _ h1 hmem
    · exact hmiss _ ⟨hc, hτ⟩ ⟨τ, rfl⟩
  have hmeas : Measurable fun z => κ z (Prod.mk z ⁻¹' E) := Kernel.measurable_kernel_prodMk_left hE
  have hpair : AEMeasurable (fun a => (a.record p.ρ t, a.inward t)) P := hG.1.prodMk hG.2.1
  have hnull : P.map (fun a => (a.record p.ρ t, a.inward t)) E = 0 := by
    rw [hlaw, Measure.compProd_apply hE, lintegral_map' hmeas.aemeasurable hG.1]
    exact (lintegral_congr_ae hzero).trans lintegral_zero
  have hnot : ∀ᵐ a ∂P, (a.record p.ρ t, a.inward t) ∉ E :=
    ae_of_ae_map hpair (measure_eq_zero_iff_ae_notMem.1 hnull)
  filter_upwards [hnot, hgen] with a ha hg v hv
  apply ha
  have hW : Continuous (a.inward t).W := (N28_1Fin.inward_allGen hg t).cont
  have hvalid : (a.inward t).valid := by
    refine ⟨?_, fun τ _ => (N28_1Fin.step_at hg t τ).1⟩
    refine continuousOn_of_forall_continuousAt fun τ _ => ?_
    have h1 := ((hg (t + (τ + 1 : ℝ≥0))).2.2.2 t (by linarith [(τ + 1).coe_nonneg])).2.2.1
    refine h1.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one τ)) fun x hx => ?_)
    have : (x : ℝ) ≤ (τ + 1 : ℝ≥0) := by exact_mod_cast (mem_Iio.1 hx).le
    exact add_le_add_right this t
  change ((a.record p.ρ t, (a.inward t).W), pt (((a.record p.ρ t).2.1 s).2.2)) ∈
    N23_1.futureTargetHit F
  rw [hp_rec a]
  refine (N23_1.futureTargetHit_iff hg (hFread a hg p.ρ) hW hvalid rfl _).2 ⟨v, ?_⟩
  have h1 := (N28_1Fin.step_at hg t v).2.1
  rw [hv] at h1
  exact h1

/-- **At a fixed capacity the tip is visited once** (node 78.1; no node states it). -/
theorem ae_tip_once (p : Seed) (hp : p.good) (hq : p.q < 4) (s : ℝ) :
    ∀ᵐ e ∂p.rayLaw, e.generated ∧ e.η s ≠ 0 ∧ ∀ u, e.η u = e.η s → u = s := by
  obtain ⟨hq0, hρ⟩ := id hp
  have hrl : p.rayLaw = wpLaw p.q p.ρ p.μ := rfl
  have hgen : ∀ᵐ e ∂p.rayLaw, e.generated :=
    (N38_6Fin.wp_law' (ρ := p.ρ) p.μ hq0 hρ).2.1.mono fun a h => h.1
  have hfresh : ∀ᵐ e ∂p.rayLaw, e.η s ≠ 0 ∧ e.η s ∉ e.η '' Iio s :=
    N38_6Fin.freshStep p.q p.ρ p.μ hq0 hρ s
  have hret : ∀ᵐ e ∂p.rayLaw, ∀ t : ℚ, s < (t : ℝ) → ∀ v : ℝ≥0, e.η ((t : ℝ) + v) ≠ e.η s := by
    refine ae_all_iff.2 fun t => ?_
    by_cases hst : s < (t : ℝ)
    · exact (ae_no_return p hp hq hst).mono fun e h _ => h
    · exact Eventually.of_forall fun e h => absurd h hst
  filter_upwards [hgen, hfresh, hret] with e hg hf hr
  refine ⟨hg, hf.1, fun u hu => ?_⟩
  rcases lt_trichotomy u s with h | h | h
  · exact absurd ⟨u, h, hu⟩ hf.2
  · exact h
  · obtain ⟨t, hst, htu⟩ := exists_rat_btwn h
    refine absurd ?_ (hr t hst (u - t).toNNReal)
    rw [Real.coe_toNNReal _ (sub_nonneg.2 htu.le), add_sub_cancel]
    exact hu

end IGBlueprint.Lib.N78_TipOnce
