import IGBlueprint.Lib.N11_4CupDisc
import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N10_4FinChart
import IGBlueprint.Lib.N10_6Restart
import IGBlueprint.Lib.ExtYuSide
import IGBlueprint.Lib.CurvePartClock
import InteractingSLE.Foundations.Loewner.YuanTrace
import InteractingSLE.Spec.Supplement.RLCG8DetRelBoundary

/-!
# Node 11.4: room beyond a slit in the chart of the example

For every slit whose image in the chart `cup` is a front of the box, the survivor has room in the
small tube: the marks of the cut stay apart from the trail, uniformly in the slit and in its time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N10_7Fin (Zp zp_stage)
open QuantumZipper (H fwdHull fwdMap fwdMapInv IsForwardSol)

variable {η : ℝ} {K : Set Curve}

/-! ## Slits -/

/-- A slit of any stage is a slit of a stage with a continuous driver. -/
theorem stage_cut {a : Stage} {t : ℝ≥0} (h : SlitMap a t) :
    ∃ b : Stage, b ∈ N10_6Fin.GSt ∧ (t : ℝ≥0∞) < b.life ∧ b.zipChart t = a.zipChart t ∧
      (∀ s ≤ t, b.η s = a.η s) ∧ (Continuous a.W → b = a) := by
  obtain ⟨hg, ht, ht0, -⟩ := h
  by_cases hc : Continuous a.W
  · exact ⟨a, ⟨hg, hc, N10_4Fin.driver_zero hg (lt_of_le_of_lt zero_le ht)⟩, ht, rfl,
      fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨T, htT, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT' : t < T := ENNReal.coe_lt_coe.1 htT
  set b : Stage := ⟨⟨fun s => a.W (min s T), a.V, T⟩, fun s => a.η (min s T)⟩ with hb
  have hrd : ∀ r ∈ Icc (0 : ℝ) T, b.toDrive.realDriver r = a.toDrive.realDriver r := fun r hr => by
    show a.W (min r.toNNReal T) = a.W r.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hη : ∀ s ≤ T, b.η s = a.η s := fun s hs => by
    show a.η (min s T) = a.η s
    rw [min_eq_left hs]
  have hW : Continuous b.W := by
    have h1 : b.W = fun s : ℝ≥0 => a.toDrive.realDriver (((min s T : ℝ≥0)) : ℝ) := by
      funext s
      show a.W (min s T) = a.W (((min s T : ℝ≥0)) : ℝ).toNNReal
      rw [Real.toNNReal_coe]
    rw [h1]
    exact (N10_4Fin.driver_cont hg hT).comp_continuous (by fun_prop) fun s =>
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  have hgb : b.generated := by
    refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun e => ?_⟩
    · rw [hη 0 zero_le]; exact hg.1.1
    · refine (hg.1.2.1.mono fun s (hs : (s : ℝ≥0∞) ≤ T) => hs.trans hT.le).congr fun s hs => ?_
      exact hη s (ENNReal.coe_le_coe.1 hs)
    · have hsT : s < T := ENNReal.coe_lt_coe.1 hs
      have h1 := hg.1.2.2 s ((ENNReal.coe_lt_coe.2 hsT).trans hT)
      have e1 : fwdHull (fun x : ℝ => b.W x.toNNReal) s = fwdHull (fun x : ℝ => a.W x.toNNReal) s :=
        fwdHull_eq_of_eqOn s.coe_nonneg (NNReal.coe_lt_coe.2 hsT) hrd
      have e2 : b.η '' Icc 0 s = a.η '' Icc 0 s := image_congr fun r hr => hη r (hr.2.trans hsT.le)
      rw [e1, e2]
      exact h1
    · rw [hη s (ENNReal.coe_le_coe.1 hs)]
      exact hg.2.1 s (hs.trans hT.le)
    · have h1 : T ≤ s := ENNReal.coe_le_coe.1 hs
      show a.η (min s T) = a.η (min (T : ℝ≥0∞).toNNReal T)
      rw [min_eq_right h1, ENNReal.toNNReal_coe, min_self]
    · exact absurd e ENNReal.coe_ne_top
  have hb0 : b ∈ N10_6Fin.GSt := ⟨hgb, hW, by
    show a.W (min 0 T) = 0
    rw [min_eq_left zero_le]
    exact N10_4Fin.driver_zero hg (lt_of_le_of_lt zero_le hT)⟩
  have e : b.zipChart t = a.zipChart t := by
    have e1 : b.unzip t = a.unzip t :=
      fwdMapInv_eq_of_eqOn t.coe_nonneg (NNReal.coe_lt_coe.2 htT') hrd
    unfold Stage.zipChart
    rw [e1]
  exact ⟨b, hb0, htT, e, fun s hs => hη s (hs.trans htT'.le), fun h => absurd h hc⟩

theorem seg_cont {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    ContinuousOn (fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal)) unitInterval := by
  refine pt_cont.comp_continuousOn (hg.1.2.1.comp
    (continuous_real_toNNReal.comp (by fun_prop : Continuous fun u : ℝ => (t:ℝ) * u)).continuousOn
    fun u hu => ?_)
  show (((((t : ℝ) * u).toNNReal : ℝ≥0)) : ℝ≥0∞) ≤ a.life
  refine le_trans (ENNReal.coe_le_coe.2 ?_) ht.le
  exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hu.2)

theorem seg_trace {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < a.life) : (a.segment t).trace = pt '' (a.η '' Icc 0 t) := by
  have h0 : (0:ℝ) < t := NNReal.coe_pos.2 ht0
  rw [Stage.segment, N30_2Trace.trace_ofFun (seg_cont hg ht)]
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨((t : ℝ) * u).toNNReal, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩
    exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hu.2)
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨(s : ℝ) / t, ⟨div_nonneg s.coe_nonneg h0.le,
      (div_le_one h0).2 (NNReal.coe_le_coe.2 hs.2)⟩, ?_⟩
    show pt (a.η ((t : ℝ) * ((s : ℝ) / t)).toNNReal) = pt (a.η s)
    rw [mul_div_cancel₀ _ h0.ne', Real.toNNReal_coe]

theorem seg_finish {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    (a.segment t).finish = pt (a.η t) := by
  change (Curve.ofRaw _).finish = _
  rw [N4_3Rep.finish_ofRaw]
  refine (N1_2.ofFun_spec (seg_cont hg ht) 1).trans ?_
  show pt (a.η ((t:ℝ) * 1).toNNReal) = pt (a.η t)
  rw [mul_one, Real.toNNReal_coe]

/-- A path which is nowhere constant and whose curve is simple is injective. -/
theorem inj_of_simple {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (hne : ∀ a b : ℝ, a ∈ unitInterval → b ∈ unitInterval → a < b → ∃ u ∈ Icc a b, F u ≠ F a)
    (hs : (Curve.ofFun F).Simple) : InjOn F unitInterval := by
  have hp : ∀ u : unitInterval, N5_2.rawOf F u = F u := fun u => N1_2.ofFun_spec hF u
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := by
    refine lt_of_le_of_ne (N4_3Rep.clock_nonneg _ _) fun h => ?_
    obtain ⟨u, hu, hu0⟩ := hne 0 1 unitInterval.zero_mem unitInterval.one_mem one_pos
    apply hu0
    set w : unitInterval := ⟨u, hu⟩ with hw
    have h0 : Curve.clock (N5_2.rawOf F) w = 0 :=
      le_antisymm (h ▸ N4_3Rep.clock_mono _ (unitInterval.le_one')) (N4_3Rep.clock_nonneg _ _)
    have := N4_3Rep.eq_of_clock_eq (N5_2.rawOf F) (a := 0) (b := w) unitInterval.nonneg'
      (by rw [N4_3Rep.clock_zero, h0])
    rw [hp, hp] at this
    exact this.symm
  have hrun : ∀ u : unitInterval,
      (Curve.ofFun F).run (N4_3Rep.Phi (N5_2.rawOf F) u) = F u := fun u => N5_2.run_Phi hF hL u
  have key : ∀ a b : unitInterval, (a : ℝ) < b → F a ≠ F b := by
    intro a b hab heq
    have h1 : N4_3Rep.Phi (N5_2.rawOf F) a = N4_3Rep.Phi (N5_2.rawOf F) b := by
      refine Subtype.ext (hs (N4_3Rep.Phi (N5_2.rawOf F) a).2 (N4_3Rep.Phi (N5_2.rawOf F) b).2 ?_)
      rw [hrun, hrun, heq]
    obtain ⟨u, hu, hua⟩ := hne a b a.2 b.2 hab
    apply hua
    have huI : u ∈ unitInterval := ⟨le_trans a.2.1 hu.1, le_trans hu.2 b.2.2⟩
    set w : unitInterval := ⟨u, huI⟩ with hw
    have h2 : N4_3Rep.Phi (N5_2.rawOf F) w = N4_3Rep.Phi (N5_2.rawOf F) a := by
      refine le_antisymm ?_ (N4_3Rep.Phi_mono _ (show a ≤ w from hu.1))
      rw [h1]
      exact N4_3Rep.Phi_mono _ (show w ≤ b from hu.2)
    have h3 := hrun w
    rw [h2, hrun] at h3
    exact h3.symm
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key ⟨a, ha⟩ ⟨b, hb⟩ h)
  · exact h
  · exact absurd hab.symm (key ⟨b, hb⟩ ⟨a, ha⟩ h)

/-- **The tip of a simple slit is new.** -/
theorem tip_new {a : Stage} (ha : a ∈ N10_6Fin.GSt) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < a.life) (hs : (a.segment t).Simple) : ∀ s < t, a.η s ≠ a.η t := by
  have hg := ha.1
  have h0 : (0:ℝ) < t := NNReal.coe_pos.2 ht0
  have hF := seg_cont hg ht
  have hne : ∀ x y : ℝ, x ∈ unitInterval → y ∈ unitInterval → x < y → ∃ u ∈ Icc x y,
      pt (a.η ((t : ℝ) * u).toNNReal) ≠ pt (a.η ((t : ℝ) * x).toNNReal) := by
    intro x y hx hy hxy
    by_contra! hc
    set p := ((t : ℝ) * x).toNNReal with hp
    set q := ((t : ℝ) * y).toNNReal with hq
    have hpc : (p:ℝ) = t * x := Real.coe_toNNReal _ (mul_nonneg h0.le hx.1)
    have hqc : (q:ℝ) = t * y := Real.coe_toNNReal _ (mul_nonneg h0.le hy.1)
    have hpq : p < q := by
      rw [← NNReal.coe_lt_coe, hpc, hqc]
      exact mul_lt_mul_of_pos_left hxy h0
    have hqt : q ≤ t := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hy.2)
    have hconst : ∀ r ∈ Icc p q, a.η r = a.η p := by
      intro r hr
      have h1 : (p:ℝ) ≤ r := NNReal.coe_le_coe.2 hr.1
      have h2 : (r:ℝ) ≤ q := NNReal.coe_le_coe.2 hr.2
      rw [hpc] at h1
      rw [hqc] at h2
      have e := pt_inj (hc ((r:ℝ) / t) ⟨(le_div_iff₀ h0).2 (by rwa [mul_comm]),
        (div_le_iff₀ h0).2 (by rwa [mul_comm])⟩)
      rwa [mul_div_cancel₀ _ h0.ne', Real.toNNReal_coe] at e
    have himg : a.η '' Icc 0 q = a.η '' Icc 0 p := by
      refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc_right hpq.le))
      rintro _ ⟨r, hr, rfl⟩
      rcases le_total r p with h | h
      · exact ⟨r, ⟨hr.1, h⟩, rfl⟩
      · exact ⟨p, ⟨zero_le, le_rfl⟩, (hconst r ⟨h, hr.2⟩).symm⟩
    have hq' : (q : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hqt).trans_lt ht
    have hp' : (p : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hpq).trans hq'
    have h1 := N10_4Fin.hull_fill hg hp'
    have h2 := N10_4Fin.hull_fill hg hq'
    rw [himg, ← h1] at h2
    exact InteractingSLE.fwdHull_ne_of_lt (N10_6Fin.contRD ha) (N10_6Fin.zeroRD ha) p.coe_nonneg
      (NNReal.coe_lt_coe.2 hpq) h2.symm
  have hinj := inj_of_simple hF hne hs
  intro s hst heq
  have hsm : (s:ℝ) / t ∈ unitInterval := ⟨div_nonneg s.coe_nonneg h0.le,
    (div_le_one h0).2 (NNReal.coe_le_coe.2 hst.le)⟩
  have e : (s:ℝ) / t = 1 := by
    refine hinj hsm unitInterval.one_mem ?_
    show pt (a.η ((t : ℝ) * ((s:ℝ) / t)).toNNReal) = pt (a.η ((t : ℝ) * 1).toNNReal)
    rw [mul_div_cancel₀ _ h0.ne', mul_one, Real.toNNReal_coe, Real.toNNReal_coe, heq]
  rw [div_eq_one_iff_eq h0.ne'] at e
  exact hst.ne (NNReal.coe_injective e)

/-! ## The front -/

theorem cup_val (p : Sph) : cup p = pt ((cup p).elim 0 id) := by
  induction p using OnePoint.rec <;> rfl

/-- What a front of the box says about the slit. -/
theorem front_frt (he : Eta η) (hK : ∀ c ∈ K, (cupData η K).box.across c) {S : Set ℂ}
    {c : Curve} {τ : ℂ} (hc : (cupData η K).front c) (htr : c.trace = pt '' (cupF '' S))
    (hfin : c.finish = pt (cupF τ)) :
    ∃ k ∈ K, Frt η k S ∧ (cupF τ).im = 1 - 2 * η ∧ |(cupF τ).re| ≤ η := by
  have h1 := he.pos
  have h2 := he.le
  obtain ⟨e1, hw, h3, h4, -⟩ := hc
  set F := cupData η K with hF
  set k := F.box.crossing c with hk
  have hcr : k = (c.rev.through F.box.v).rev := by rw [hk, EndBox.crossing, ← e1]
  have hto : (F.box.toV c).rev = c.rev.after (c.rev.through F.box.v) := by
    rw [EndBox.toV, rev_rev', ← hk, hcr, rev_rev', ← e1]
  have htrace : c.trace = k.trace ∪ (F.box.toV c).rev.trace := by
    rw [hto, hcr, trace_rev', ← trace_after_through c.rev F.box.v, trace_rev']
  have hout : (F.box.toV c).rev.trace ⊆ pt '' {w : ℂ | ‖w‖ < 1 - 18 / 5 * η} :=
    follows_one (T := F.outer) rfl h4
  have hkc : k.trace ⊆ c.trace := htrace ▸ subset_union_left
  have hacr : F.box.across k := hK _ h3
  have hbox : ∀ p ∈ k.trace, ∃ z : ℂ, |z.im| < 1 ∧ z.re ∈ Icc (0:ℝ) 2 ∧ p = pt (boxF η z) := by
    intro p hp
    obtain ⟨z, ⟨⟨_, him⟩, hre⟩, rfl⟩ := hacr.2.2.2.1 hp
    exact ⟨z, him, hre, rfl⟩
  have hdich : ∀ w : ℂ, pt w ∈ c.trace → pt w ∈ k.trace ∨ ‖w‖ < 1 - 18 / 5 * η := by
    intro w hw
    rw [htrace] at hw
    rcases hw with hw | hw
    · exact Or.inl hw
    obtain ⟨z, hz, e⟩ := hout hw
    exact Or.inr (pt_inj e ▸ hz)
  have hkim : ∀ w : ℂ, pt w ∈ k.trace → w.im ≤ 1 - 2 * η ∧ ‖w‖ < 1 - 5 / 4 * η := by
    intro w hw
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, hre, e⟩ := hbox _ hw
      rw [pt_inj e, boxF_im]
      nlinarith [hre.2]
    · obtain ⟨z, hz, e⟩ := crossing_small he hacr hw
      exact pt_inj e ▸ hz.1
  have hmem : ∀ s ∈ S, pt (cupF s) ∈ c.trace := fun s hs => htr ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hFrt : Frt η k S := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs hb => ?_, hkc.trans htr.le⟩
    · rcases hdich _ (hmem s hs) with h | h
      · exact (hkim _ h).1
      · have := (le_abs_self _).trans (Complex.abs_im_le_norm (cupF s))
        linarith
    · rcases hdich _ (hmem s hs) with h | h
      · exact (hkim _ h).2
      · linarith
    · rcases hdich _ (hmem s hs) with h | h
      · exact h
      · linarith
  have htipim : (cupF τ).im = 1 - 2 * η := by
    obtain ⟨z, ⟨-, hz⟩, e⟩ := hw
    have e' : boxF η z = cupF τ := pt_inj (e.trans hfin)
    rw [← e', boxF_im, hz]
    ring
  have htipc : pt (cupF τ) ∈ c.trace := hfin ▸ ⟨1, unitInterval.one_mem, rfl⟩
  refine ⟨k, h3, hFrt, htipim, ?_⟩
  rcases hdich _ htipc with h | h
  · obtain ⟨z, hz, -, e⟩ := hbox _ h
    have e' : (cupF τ).re = -(η * z.im) := by
      rw [pt_inj e, boxF_eq]
      simp
    rw [e', abs_neg, abs_mul, abs_of_pos h1]
    exact mul_le_of_le_one_right h1.le hz.le
  · have := (le_abs_self _).trans (Complex.abs_im_le_norm (cupF τ))
    linarith

theorem tip_geom (he : Eta η) {w : ℂ} (him : w.im = 1 - 2 * η) (hre : |w.re| ≤ η) :
    ‖w‖ ≤ 1 - 3 / 2 * η ∧ 2 * η ≤ ‖w - I‖ ∧ ‖w - I‖ ≤ 9 / 4 * η := by
  have h1 := he.pos
  have h2 := he.le
  have h3 : w.re ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have e : ‖w - I‖ ^ 2 = w.re ^ 2 + (2 * η) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, him]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h4 : ‖w‖ ^ 2 ≤ (1 - 3 / 2 * η) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, him]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h4
  · refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
    rw [e]
    nlinarith [sq_nonneg w.re]
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
    rw [e]
    nlinarith

attribute [-instance] curveTopology in
theorem K_compact (hKc : compactCurves K) : @IsCompact Curve IGBlueprint.curveTopology K := by
  rw [N74_1Scale.curveTopology_eq]
  refine IsSeqCompact.isCompact fun f hf => ?_
  obtain ⟨c, hc, u, hu, h⟩ := hKc.2 f hf
  exact ⟨c, hc, u, hu, (CurveMeas.directedLimit_iff _ _).1 h⟩

/-! ## The room -/

set_option maxHeartbeats 1000000 in
/-- **Room beyond every front**, uniformly: the condition on the small tube. -/
theorem small_beyond (he : Eta η) (hKc : compactCurves K)
    (hK : ∀ c ∈ K, (cupData η K).box.across c) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 → ∀ r : Side → ℝ, ∀ c : Curve,
      (cupData η K).front c → (cupData η K).small.beyond (cutStage r) (fun _ => 0) δ c := by
  have h1 := he.pos
  have h2 := he.le
  obtain ⟨ρ, hρ, hmod⟩ := N74_1Mod.arc_modulus' (K_compact hKc) (fun A hA => (hK A hA).1)
    (show (0:ℝ) < η / 16 by positivity)
  set ℓ := min (η / 32) (ρ / 8) with hℓd
  have hℓ : 0 < ℓ := lt_min (by positivity) (by positivity)
  have hℓη : ℓ ≤ η / 32 := min_le_left _ _
  have hℓρ : π * (2 * ℓ) < ρ := by
    have h3 : 2 * ℓ ≤ ρ / 4 := by
      have := min_le_right (η / 32) (ρ / 8)
      linarith
    refine (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le).trans_lt ?_
    nlinarith [Real.pi_lt_four]
  obtain ⟨δ2, hδ2, hdisc⟩ := disc_modulus (c₀ := η) (ℓ := ℓ) (ε' := η / 4) (ε := η) hℓ h1
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  set δ1 := min δ2 1 with hδ1d
  have hδ1 : 0 < δ1 := lt_min hδ2 one_pos
  have hδ11 : δ1 ≤ 1 := min_le_right _ _
  refine ⟨δ1 ^ 3 / 40, by positivity, fun δ hδ hδ0 r c hc a t hsl hseg => ?_⟩
  obtain ⟨b, hb, hbt, hzc, hbη, hba⟩ := stage_cut hsl
  have ht0 : 0 < t := hsl.2.2.1
  have hbseg : b.segment t = a.segment t := by
    unfold Stage.segment Curve.ofFun
    refine congrArg _ (congrArg _ (funext fun p => propext (forall_congr' fun u => ?_)))
    dsimp only
    rw [hbη _ (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2))]
  have hbg := hb.1
  have hsimple : (b.segment t).Simple := hbseg ▸ hsl.2.2.2
  set Wr := b.toDrive.realDriver with hWr
  have hWc : Continuous Wr := N10_6Fin.contRD hb
  have hW0 : Wr 0 = 0 := N10_6Fin.zeroRD hb
  have ht' : (0:ℝ) ≤ t := t.coe_nonneg
  set S := b.η '' Icc 0 t with hS
  set Ω := H \ fwdHull Wr t with hΩ
  set τ := b.η t with hτ
  have hcut : Cut S Ω := by
    refine ⟨isCompact_Icc.image_of_continuousOn (hbg.1.2.1.mono fun s hs =>
      (ENNReal.coe_le_coe.2 hs.2).trans hbt.le), ?_, (hbg.1.2.2 t hbt).1, (hbg.1.2.2 t hbt).2⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hbg.2.1 s ((ENNReal.coe_le_coe.2 hs.2).trans hbt.le)
  have hScl : (b.segment t).trace ⊆ closure half := by
    rw [seg_trace hbg ht0 hbt]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closure_pt.2 (hcut.im z hz)
  have hcc : c = (b.segment t).map cup := by
    rw [hbseg]
    exact hseg.symm
  have htr : c.trace = pt '' (cupF '' S) := by
    rw [hcc, trace_map_on _ cup_cont hScl, seg_trace hbg ht0 hbt, hS]
    simp only [image_image]
    exact image_congr fun z _ => cup_pt _
  have hfin : c.finish = pt (cupF τ) := by
    rw [hcc, N15_4Fin.finish_map_on cup_cont hScl, seg_finish hbg hbt]
    exact cup_pt _
  obtain ⟨k, hkK, hFrt, htim, htre⟩ := front_frt he hK hc htr hfin
  obtain ⟨htn, htI, htI'⟩ := tip_geom he htim htre
  have htHD : cupF τ ∈ HD := ⟨by linarith, by rw [htim]; linarith⟩
  have hτ0 : 0 ≤ τ.im := hbg.2.1 t hbt.le
  have hτim : 0 < τ.im := by
    refine lt_of_le_of_ne hτ0 fun h => ?_
    have e : ((τ.re : ℝ) : ℂ) = τ := Complex.ext (by simp) (by simp [← h])
    rcases cupF_real τ.re with ⟨x, -, hx⟩ | ⟨hx, -⟩
    · rw [e] at hx
      rw [hx, Complex.ofReal_im] at htim
      linarith
    · rw [e] at hx
      linarith
  -- the chart of the slit
  obtain ⟨hZ, hZ0, hZp, hZfib, hZim, hZtip⟩ := zp_stage hb ht0 hbt
  obtain ⟨hΦc, hΦm, hΦv, -⟩ := N4_6PostPhys.zipChart_geom hbg hb.2.1 hb.2.2 ht0 hbt
  set Φ := b.zipChart t with hΦ
  set g := fwdMapInv Wr t with hg
  have hΦg : ∀ z ∈ H, Φ (pt z) = pt (g z) := hΦv
  set p0 : ℂ := I * ((1 - η : ℝ):ℂ) with hp0
  have hp0n : ‖p0‖ = 1 - η := by
    rw [hp0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1 - η)]
  have hp0i : p0.im = 1 - η := by simp [hp0]
  have hp0c : p0 ∈ cap η := ⟨by rw [hp0n]; linarith, by rw [hp0i]; linarith⟩
  have hFD : ∀ q ∈ cap η, q ∈ cupF '' Ω := fun q hq => cap_sub he hcut hFrt hq
  have hp0D := hFD p0 hp0c
  have hFp0 : hF p0 ∈ Ω := by
    obtain ⟨z, hz, e⟩ := hp0D
    rwa [← e, hF_cupF (le_of_lt (hcut.subset hz).1)]
  set z1 := fwdMap Wr t (hF p0) with hz1d
  have hz1 : 0 < z1.im := QuantumZipper.FwdHolo.mapsTo_fwdMap hWc ht' hFp0
  have hgz1 : g z1 = hF p0 := QuantumZipper.RS.fwdMapInv_fwdMap hWc hW0 ht' hFp0
  set ψ : ℂ → ℂ := fun w => (cup (Φ (Ez z1 w))).elim 0 id with hψ
  have hψpt : ∀ w, pt (ψ w) = cup (Φ (Ez z1 w)) := fun w => (cup_val _).symm
  have hEzm : ∀ w : ℂ, ‖w‖ ≤ 1 → Ez z1 w ∈ closure half := fun w hw => Ez_mem hz1.le hw
  have hψc : ContinuousOn ψ (closedBall 0 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    have e : (pt ∘ ψ) = fun w => cup (Φ (Ez z1 w)) := funext hψpt
    change ContinuousOn (pt ∘ ψ) _
    rw [e]
    refine cup_cont.comp (hΦc.comp (Ez_cont hz1).continuousOn fun w hw => ?_) fun w hw => ?_
    · exact hEzm w (mem_closedBall_zero_iff.1 hw)
    · exact hΦm (hEzm w (mem_closedBall_zero_iff.1 hw))
  set m : ℂ → ℂ := fun w => (z1 - w * conj z1) / (1 - w) with hm
  have hm1 : ∀ w ∈ ball (0:ℂ) 1, w ≠ 1 := by
    rintro w hw rfl
    rw [mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have hmH : ∀ w ∈ ball (0:ℂ) 1, m w ∈ H := fun w hw =>
    cayley_im_pos hz1 (mem_ball_zero_iff.1 hw)
  have hEzb : ∀ w ∈ ball (0:ℂ) 1, Ez z1 w = pt (m w) := fun w hw => Ez_of_ne (hm1 w hw)
  have hψb : ∀ w ∈ ball (0:ℂ) 1, ψ w = cupF (g (m w)) := by
    intro w hw
    refine pt_inj ?_
    rw [hψpt, hEzb w hw, hΦg _ (hmH w hw), cup_pt]
  have hgH : ∀ z ∈ H, g z ∈ H := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hWc hW0 ht' hz
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := by
    refine DifferentiableOn.congr ?_ hψb
    have hmd : DifferentiableOn ℂ m (ball 0 1) := by
      refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
      exact sub_ne_zero.2 (Ne.symm (hm1 w hw))
    refine cupF_diff.comp ((QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0 ht').comp hmd
      fun w hw => hmH w hw) fun w hw => hgH _ (hmH w hw)
  have hmob : ∀ w ∈ ball (0:ℂ) 1, mob z1 (pt (m w)) = w := fun w hw => by
    rw [← hEzb w hw, mob_Ez hz1]
  have hψi : InjOn ψ (ball 0 1) := by
    intro x hx y hy e
    rw [hψb x hx, hψb y hy] at e
    have e1 := cupF_inj (le_of_lt (hgH _ (hmH x hx))) (le_of_lt (hgH _ (hmH y hy))) e
    have e2 := QuantumZipper.RS.injOn_fwdMapInv_H hWc hW0 ht' (hmH x hx) (hmH y hy) e1
    rw [← hmob x hx, ← hmob y hy, e2]
  have hψm : MapsTo ψ (ball 0 1) (ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff, hψb w hw]
    exact cupF_norm_lt (hgH _ (hmH w hw))
  have hψim : ψ '' ball 0 1 = cupF '' Ω := by
    have hgim : g '' H = Ω := QuantumZipper.RS.image_fwdMapInv_H hWc hW0 ht'
    have hmim : m '' ball 0 1 = H := by
      refine Subset.antisymm (image_subset_iff.2 hmH) fun z hz => ?_
      have hzc : pt z ∈ closure half := mem_closure_pt.2 (le_of_lt hz)
      have hw : mob z1 (pt z) ∈ ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff]
        refine lt_of_le_of_ne (mob_norm_le hz1 hzc) fun h => ?_
        have h3 := Ez_mob hz1 hzc
        rw [mob_pt] at h h3
        have h4 := sub_conj_ne hz1 (show 0 ≤ z.im from le_of_lt hz)
        rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h4)] at h
        have h5 := congrArg (fun x : ℝ => x ^ 2) h
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.conj_re, Complex.conj_im] at h5
        have h6 : 0 < z.im * z1.im := mul_pos hz hz1
        nlinarith
      refine ⟨_, hw, pt_inj ?_⟩
      rw [← hEzb _ hw, Ez_mob hz1 hzc]
    calc ψ '' ball 0 1 = (fun w => cupF (g (m w))) '' ball 0 1 := image_congr hψb
      _ = cupF '' (g '' (m '' ball 0 1)) := by rw [image_image, image_image]
      _ = cupF '' Ω := by rw [hmim, hgim]
  have hEz0 : Ez z1 0 = pt z1 := by
    rw [Ez_of_ne zero_ne_one]
    simp
  have hψ0 : ψ 0 = p0 := by
    refine pt_inj ?_
    rw [hψpt, hEz0, hΦg _ hz1, cup_pt, hgz1, cupF_hF (cap_sub_HD he hp0c)]
  have hψ1 : ψ 1 = I := by
    refine pt_inj ?_
    rw [hψpt, Ez_one, hZp, cup_pole]
  have hψball : ball (ψ 0) η ⊆ ψ '' ball 0 1 := by
    rw [hψim, hψ0]
    intro q hq
    rw [mem_ball, dist_eq_norm] at hq
    refine hFD q ⟨?_, ?_⟩
    · have := norm_le_norm_sub_add q p0
      linarith
    · have h3 := (Complex.abs_im_le_norm (q - p0)).trans_lt hq
      rw [Complex.sub_im, hp0i] at h3
      have := (abs_lt.1 h3).1
      linarith
  -- the trail from the tip to `i`
  set lam : ℝ → ℂ := fun u => ((1 - u : ℝ):ℂ) * cupF τ + (u:ℂ) * I with hlam
  have hlamc : Continuous lam := by
    rw [hlam]
    fun_prop
  have hlam0 : lam 0 = cupF τ := by simp [hlam]
  have hlam1 : lam 1 = I := by simp [hlam]
  have hlami : ∀ u, (lam u).im = 1 - 2 * η * (1 - u) := by
    intro u
    simp only [hlam, Complex.add_im, Complex.im_ofReal_mul, htim, Complex.I_im]
    ring
  have hlaminj : Function.Injective lam := by
    intro u v e
    have h3 := congrArg Complex.im e
    rw [hlami, hlami] at h3
    have h4 : (2 * η) * (u - v) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · linarith
  have hlamI : ∀ u ∈ Icc (0:ℝ) 1, ‖lam u - I‖ ≤ 9 / 4 * η := by
    intro u hu
    have e : lam u - I = ((1 - u : ℝ):ℂ) * (cupF τ - I) := by
      simp only [hlam]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])).trans htI'
  have hlamcap : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ cap η := by
    intro u hu
    refine ⟨?_, ?_⟩
    · have h3 : ‖lam u‖ ≤ (1 - u) * ‖cupF τ‖ + u := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hu.2]), Real.norm_of_nonneg hu.1.le]
      have h4 : (1 - u) * ‖cupF τ‖ < (1 - u) * 1 :=
        mul_lt_mul_of_pos_left htHD.1 (by linarith [hu.2])
      linarith
    · rw [hlami]
      have := mul_pos (mul_pos two_pos h1) hu.1
      linarith
  have hpt0 : (pt (0:ℂ)) ∈ closure half := mem_closure_pt.2 (by simp)
  set τ0 := mob z1 (pt 0) with hτ0d
  have hτ0E : Ez z1 τ0 = pt 0 := Ez_mob hz1 hpt0
  have hτ0n : ‖τ0‖ ≤ 1 := mob_norm_le hz1 hpt0
  have hψτ0 : ψ τ0 = cupF τ := by
    refine pt_inj ?_
    rw [hψpt, hτ0E, hZ0, cup_pt]
  have hex : ∀ u ∈ Icc (0:ℝ) 1, ∃ y ∈ closedBall (0:ℂ) 1, ψ y = lam u := by
    intro u hu
    rcases hu.1.lt_or_eq with h3 | h3
    · rcases hu.2.lt_or_eq with h4 | h4
      · have h5 := hFD _ (hlamcap u ⟨h3, h4⟩)
        rw [← hψim] at h5
        obtain ⟨y, hy, e⟩ := h5
        exact ⟨y, ball_subset_closedBall hy, e⟩
      · exact ⟨1, by simp, by rw [h4, hlam1, hψ1]⟩
    · exact ⟨τ0, mem_closedBall_zero_iff.2 hτ0n, by rw [← h3, hlam0, hψτ0]⟩
  have huniq : ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam u →
      ∀ y' ∈ closedBall (0:ℂ) 1, ψ y' = lam u → y = y' := by
    intro u hu
    have back : ∀ y y' : ℂ, Ez z1 y = Ez z1 y' → y = y' := fun y y' e => by
      rw [← mob_Ez hz1 y, ← mob_Ez hz1 y', e]
    have cupeq : ∀ y ∈ closedBall (0:ℂ) 1, ∀ y' ∈ closedBall (0:ℂ) 1, ψ y = ψ y' →
        Φ (Ez z1 y) = Φ (Ez z1 y') := by
      intro y hy y' hy' e
      have h3 := congrArg pt e
      rw [hψpt, hψpt] at h3
      exact cup_inj (hΦm (hEzm _ (mem_closedBall_zero_iff.1 hy)))
        (hΦm (hEzm _ (mem_closedBall_zero_iff.1 hy'))) h3
    intro y hy e y' hy' e'
    rcases hu.1.lt_or_eq with h3 | h3
    · rcases hu.2.lt_or_eq with h4 | h4
      · have h5 := hFD _ (hlamcap u ⟨h3, h4⟩)
        rw [← hψim] at h5
        obtain ⟨w, hw, ew⟩ := h5
        have hwH : Ez z1 w ∈ half := by
          rw [hEzb w hw]
          exact mem_half.2 (hmH w hw)
        have key : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam u → y = w := by
          intro y hy e
          refine back _ _ (hZ.uni _ (hEzm _ (mem_closedBall_zero_iff.1 hy)) _ hwH ?_)
          exact cupeq y hy w (ball_subset_closedBall hw) (e.trans ew.symm)
        rw [key y hy e, key y' hy' e']
      · have key : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam u → y = 1 := by
          intro y hy e
          have h5 := cupeq y hy 1 (by simp) (by rw [e, h4, hlam1, hψ1])
          rw [Ez_one, hZp] at h5
          have h6 := hZfib _ (hEzm _ (mem_closedBall_zero_iff.1 hy)) h5
          exact back _ _ (h6.trans Ez_one.symm)
        rw [key y hy e, key y' hy' e']
    · have key : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam u → y = τ0 := by
        intro y hy e
        have h5 := cupeq y hy τ0 (mem_closedBall_zero_iff.2 hτ0n)
          (by rw [e, ← h3, hlam0, hψτ0])
        rw [hτ0E, hZ0] at h5
        have h6 := hZtip (tip_new hb ht0 hbt hsimple) hτim _
          (hEzm _ (mem_closedBall_zero_iff.1 hy)) h5
        exact back _ _ (h6.trans hτ0E.symm)
      rw [key y hy e, key y' hy' e']
  choose! κ hκm hκe using hex
  have hκ0 : κ 0 = τ0 := huniq 0 (left_mem_Icc.2 zero_le_one) _
    (hκm 0 (left_mem_Icc.2 zero_le_one)) (hκe 0 (left_mem_Icc.2 zero_le_one)) _
    (mem_closedBall_zero_iff.2 hτ0n) (by rw [hlam0, hψτ0])
  have hκ1 : κ 1 = 1 := huniq 1 (right_mem_Icc.2 zero_le_one) _
    (hκm 1 (right_mem_Icc.2 zero_le_one)) (hκe 1 (right_mem_Icc.2 zero_le_one)) _
    (by simp) (by rw [hlam1, hψ1])
  have hκc : ContinuousOn κ (Icc 0 1) := by
    intro u hu
    refine (isCompact_closedBall (0:ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ fun y hy hcl => ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact hκm v hv
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hmemU : ∀ᶠ v in (U : Filter ℝ), v ∈ Icc (0:ℝ) 1 := hU self_mem_nhdsWithin
    have h3 : Tendsto (ψ ∘ κ) U (𝓝 (ψ y)) := by
      refine (hψc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUy, ?_⟩)
      filter_upwards [hmemU] with v hv
      exact hκm v hv
    have h4 : Tendsto (ψ ∘ κ) U (𝓝 (lam u)) := by
      refine (hlamc.tendsto u |>.mono_left (hU.trans nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [hmemU] with v hv
      exact (hκe v hv).symm
    exact huniq u hu y hy (tendsto_nhds_unique h3 h4) _ (hκm u hu) (hκe u hu)
  have hκb : ∀ u ∈ Ioo (0:ℝ) 1, κ u ∈ ball (0:ℂ) 1 := by
    intro u hu
    have h5 := hFD _ (hlamcap u hu)
    rw [← hψim] at h5
    obtain ⟨w, hw, ew⟩ := h5
    have hu' := Ioo_subset_Icc_self hu
    rwa [huniq u hu' _ (hκm u hu') (hκe u hu') w (ball_subset_closedBall hw) ew]
  have hMi : ∀ u ∈ Ioo (0:ℝ) 1, ∀ y ∈ ball (0:ℂ) 1, ‖κ u - y‖ < δ1 → ‖lam u - ψ y‖ ≤ η := by
    intro u hu y hy h3
    have hu' := Ioo_subset_Icc_self hu
    rw [← hκe u hu']
    refine hdisc ψ hψd hψc hψi hψm hψball (κ u) (hκb u hu) y hy
      ⟨segment ℝ p0 (lam u), (convex_segment _ _).isPreconnected, ?_, ?_, ?_, ?_⟩
      (h3.trans_le (min_le_left _ _))
    · rw [hψim]
      exact (cap_convex.segment_subset hp0c (hlamcap u hu)).trans fun q hq => hFD q hq
    · rw [hκe u hu']
      exact right_mem_segment _ _ _
    · rw [hψ0]
      exact left_mem_segment _ _ _
    · intro q hq
      rw [hψim]
      exact joined_cap he hcut hFrt hℓ hℓη hℓρ (hmod k hkK)
        (cap_convex.segment_subset hp0c (hlamcap u hu) hq)
  have hM : ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (0:ℂ) 1, ‖κ u - y‖ < δ1 →
      ‖lam u - ψ y‖ ≤ η := by
    intro u hu y hy h3
    set un : ℕ → ℝ := fun n => u + (1/2 - u) / (n + 2) with hun
    set yn : ℕ → ℂ := fun n => ((1 - 1 / (n + 2) : ℝ):ℂ) * y with hyn
    have hn2 : ∀ n : ℕ, (0:ℝ) < n + 2 := fun n => by positivity
    have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hq : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 2) ∧ 1 / ((n:ℝ) + 2) ≤ 1 / 2 := fun n => by
      refine ⟨by positivity, one_div_le_one_div_of_le two_pos ?_⟩
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hunm : ∀ n, un n ∈ Ioo (0:ℝ) 1 := by
      intro n
      have e : un n = u * (1 - 1 / ((n:ℝ) + 2)) + 1 / 2 * (1 / ((n:ℝ) + 2)) := by
        simp only [hun]
        ring
      obtain ⟨hq0, hq1⟩ := hq n
      have h4 : 0 ≤ u * (1 - 1 / ((n:ℝ) + 2)) := mul_nonneg hu.1 (by linarith)
      have h5 : u * (1 - 1 / ((n:ℝ) + 2)) ≤ 1 * (1 - 1 / ((n:ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hu.2 (by linarith)
      rw [e]
      constructor <;> linarith
    have hynm : ∀ n, yn n ∈ ball (0:ℂ) 1 := by
      intro n
      obtain ⟨hq0, hq1⟩ := hq n
      rw [mem_ball_zero_iff]
      simp only [hyn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (by linarith)
        (mem_closedBall_zero_iff.1 hy)) (by linarith)
    have hunt : Tendsto un atTop (𝓝 u) := by
      have h4 := (h0.const_mul (1/2 - u)).const_add u
      rw [mul_zero, add_zero] at h4
      refine h4.congr fun n => ?_
      simp only [hun]
      ring
    have hynt : Tendsto yn atTop (𝓝 y) := by
      have h4 := ((h0.const_sub 1).ofReal).mul_const y
      rw [sub_zero, Complex.ofReal_one, one_mul] at h4
      exact h4
    have hκt : Tendsto (fun n => κ (un n)) atTop (𝓝 (κ u)) :=
      (hκc u hu).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hunt, Eventually.of_forall fun n => Ioo_subset_Icc_self (hunm n)⟩)
    have hψt : Tendsto (fun n => ψ (yn n)) atTop (𝓝 (ψ y)) :=
      (hψc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hynt, Eventually.of_forall fun n => ball_subset_closedBall (hynm n)⟩)
    refine le_of_tendsto (((hlamc.tendsto u).comp hunt).sub hψt).norm ?_
    filter_upwards [(hκt.sub hynt).norm.eventually_lt_const h3] with n hn
    exact hMi _ (hunm n) _ (hynm n) hn
  -- the angle of the centre
  have hz10 : z1 ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hz1
    exact lt_irrefl _ hz1
  set b0 := ‖z1‖ with hb0d
  have hb0 : 0 < b0 := norm_pos_iff.2 hz10
  have hz1c : conj z1 ≠ 0 := by simpa using hz10
  have hsc : ‖z1 - conj z1‖ = 2 * z1.im := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hτ0f : τ0 = z1 / conj z1 := by
    rw [hτ0d, mob_pt, zero_sub, zero_sub, neg_div_neg_eq]
  have hang : δ1 * b0 ≤ 2 * z1.im := by
    have h3 : δ1 ≤ ‖τ0 - 1‖ := by
      by_contra h
      have h4 := hM 0 (left_mem_Icc.2 zero_le_one) 1 (by simp) (by rw [hκ0]; exact not_le.1 h)
      rw [hlam0, hψ1] at h4
      linarith
    have e : τ0 - 1 = (z1 - conj z1) / conj z1 := by
      rw [hτ0f]
      field_simp
    rw [e, norm_div, hsc, Complex.norm_conj, ← hb0d, le_div_iff₀ hb0] at h3
    exact h3
  set ζ : ℂ := z1 / (b0:ℂ) with hζd
  have hζ1 : ‖ζ‖ = 1 := by
    rw [hζd, norm_div, Complex.norm_real, Real.norm_of_nonneg hb0.le, ← hb0d, div_self hb0.ne']
  have hζim : δ1 / 2 ≤ ζ.im := by
    rw [hζd, Complex.div_ofReal_im, le_div_iff₀ hb0]
    linarith
  have hζ : 0 < ζ.im := lt_of_lt_of_le (by positivity) hζim
  have hb0c : (b0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
  have hz1ζ : z1 = (b0:ℂ) * ζ := by
    rw [hζd, mul_div_cancel₀ _ hb0c]
  have hscale : ∀ w : ℂ, 0 ≤ w.im → mob z1 (pt ((b0:ℂ) * w)) = mob ζ (pt w) := by
    intro w _
    rw [mob_pt, mob_pt]
    have e : conj z1 = (b0:ℂ) * conj ζ := by
      rw [hz1ζ, map_mul, Complex.conj_ofReal]
    rw [e, hz1ζ, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hb0c]
  have hτ0ζ : τ0 = mob ζ (pt 0) := by
    rw [hτ0d, ← hscale 0 (by simp), mul_zero]
  -- the marks
  have hsol : ∀ (x : ℝ) (v : ℝ → ℂ), IsForwardSol Wr (x:ℂ) t v → (v t).im = 0 →
      ‖mob z1 (pt (v t))‖ ≤ 1 ∧ ψ (mob z1 (pt (v t))) = cupF x := by
    intro x v hv hvim
    have hvcl : pt (v t) ∈ closure half := mem_closure_pt.2 hvim.ge
    have hne : (𝓝[H] (v t)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h3 : v t ∈ closure {z : ℂ | 0 < z.im} := by
        rw [Complex.closure_setOf_lt_im]
        exact hvim.ge
      exact h3
    have h3 := ExtYu.tendsto_fwdMapInv_alive hWc hW0 ht' hv
    have h4 : Tendsto (fun z => Φ (pt z)) (𝓝[H] (v t)) (𝓝 (Φ (pt (v t)))) := by
      refine (hΦc _ hvcl).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(pt_cont.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact mem_closure_pt.2 (le_of_lt hz)
    have h5 : Tendsto (fun z => Φ (pt z)) (𝓝[H] (v t)) (𝓝 (pt (x:ℂ))) := by
      refine ((pt_cont.tendsto _).comp (h3.mono_right nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hΦg z hz).symm
    have h6 := tendsto_nhds_unique h4 h5
    refine ⟨mob_norm_le hz1 hvcl, pt_inj ?_⟩
    rw [hψpt, Ez_mob hz1 hvcl, h6, cup_pt]
  have hfar0 : ∀ x : ℝ, η < ‖cupF τ - cupF x‖ := by
    intro x
    rcases cupF_real x with ⟨s, -, hs⟩ | ⟨hs, -⟩
    · have h3 := (le_abs_self _).trans (Complex.abs_im_le_norm (cupF τ - cupF x))
      rw [hs, Complex.sub_im, htim, Complex.ofReal_im] at h3
      rw [hs]
      linarith
    · have h3 := norm_sub_norm_le (cupF x) (cupF τ)
      rw [norm_sub_rev, hs] at h3
      linarith
  have hfar1 : ∀ x : ℝ, |x| = 2 → η < ‖I - cupF x‖ := by
    intro x hx
    rw [norm_sub_rev]
    rcases cupF_real x with ⟨s, -, hs⟩ | ⟨-, -⟩
    · have h3 := (le_abs_self _).trans (Complex.abs_im_le_norm (I - cupF x))
      rw [hs, Complex.sub_im, Complex.I_im, Complex.ofReal_im] at h3
      rw [norm_sub_rev, hs]
      linarith
    · have hxim : 0 ≤ ((x:ℂ)).im := by simp
      have h3 : 9 / 40 ≤ ‖cupF x - I‖ := by
        by_contra h
        have h4 := large_hF (one_add_cupF_sq_ne hxim) (not_le.1 h)
        rw [hF_cupF hxim, Complex.norm_real, Real.norm_eq_abs, hx] at h4
        linarith
      linarith
  have hlow : ∀ x : ℝ, x ≠ 0 → ∀ v, IsForwardSol Wr (x:ℂ) t v → (v t).im = 0 →
      δ1 * b0 / 4 ≤ ‖v t‖ := by
    intro x _ v hv hvim
    obtain ⟨hn, hψx⟩ := hsol x v hv hvim
    set x' := mob z1 (pt (v t)) with hx'
    have h3 : δ1 ≤ ‖τ0 - x'‖ := by
      by_contra h
      have h4 := hM 0 (left_mem_Icc.2 zero_le_one) x' (mem_closedBall_zero_iff.2 hn)
        (by rw [hκ0]; exact not_le.1 h)
      rw [hlam0, hψx] at h4
      exact absurd h4 (not_le.2 (hfar0 x))
    have hD := sub_conj_ne hz1 hvim.ge
    have e : τ0 - x' = v t * (z1 - conj z1) / ((v t - conj z1) * conj z1) := by
      rw [hτ0f, hx', mob_pt, div_sub_div _ _ hz1c hD, mul_comm (conj z1) (v t - conj z1)]
      congr 1
      ring
    have h4 : z1.im ≤ ‖v t - conj z1‖ := by
      have := (le_abs_self _).trans (Complex.abs_im_le_norm (v t - conj z1))
      rwa [Complex.sub_im, Complex.conj_im, hvim, zero_sub, neg_neg] at this
    have hDn : 0 < ‖v t - conj z1‖ := norm_pos_iff.2 hD
    rw [e, norm_div, norm_mul, norm_mul, hsc, Complex.norm_conj, ← hb0d,
      le_div_iff₀ (mul_pos hDn hb0)] at h3
    have h5 : ‖v t‖ * (2 * z1.im) ≤ ‖v t‖ * (2 * ‖v t - conj z1‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h6 : δ1 * b0 * ‖v t - conj z1‖ ≤ 2 * ‖v t‖ * ‖v t - conj z1‖ := by
      linear_combination h3 + h5
    have h7 := le_of_mul_le_mul_right h6 hDn
    have := norm_nonneg (v t)
    linarith
  have hup : ∀ x : ℝ, |x| = 2 → ∀ v, IsForwardSol Wr (x:ℂ) t v → (v t).im = 0 →
      ‖v t‖ ≤ 3 * b0 / δ1 := by
    intro x hx v hv hvim
    obtain ⟨hn, hψx⟩ := hsol x v hv hvim
    set x' := mob z1 (pt (v t)) with hx'
    have h3 : δ1 ≤ ‖1 - x'‖ := by
      by_contra h
      have h4 := hM 1 (right_mem_Icc.2 zero_le_one) x' (mem_closedBall_zero_iff.2 hn)
        (by rw [hκ1]; exact not_le.1 h)
      rw [hlam1, hψx] at h4
      exact absurd h4 (not_le.2 (hfar1 x hx))
    have hD := sub_conj_ne hz1 hvim.ge
    have e : 1 - x' = (z1 - conj z1) / (v t - conj z1) := by
      rw [hx', mob_pt]
      field_simp
      ring
    have hDn : 0 < ‖v t - conj z1‖ := norm_pos_iff.2 hD
    rw [e, norm_div, hsc, le_div_iff₀ hDn] at h3
    have h4 : z1.im ≤ b0 := (le_abs_self _).trans (Complex.abs_im_le_norm z1)
    have h5 : ‖v t - conj z1‖ ≤ 2 * b0 / δ1 := by
      rw [le_div_iff₀ hδ1]
      linear_combination h3 + 2 * h4
    have h6 := norm_sub_norm_le (v t) (conj z1)
    rw [Complex.norm_conj, ← hb0d] at h6
    have h7 : b0 ≤ b0 / δ1 := le_div_self hb0.le hδ1 hδ11
    have e2 : 3 * b0 / δ1 = 2 * b0 / δ1 + b0 / δ1 := by ring
    rw [e2]
    linarith
  have hhull : ∀ x : ℝ, 1 < |x| → (x:ℂ) ∉ closure (fwdHull Wr t) := fun x hx =>
    notMem_closure_hull he hcut hFrt (fun z hz => hz.1) rfl hx
  have hex2 : ∀ x : ℝ, |x| = 2 → ∃ v, IsForwardSol Wr (x:ℂ) t v := by
    intro x hx
    refine InteractingSLE.RLC.G8Det.alive_of_notMem_closure hWc ?_ ht'
      (hhull x (by rw [hx]; norm_num))
    rw [hW0]
    rintro rfl
    simp at hx
  -- the bounds for the two images on one side
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      δ1 * b0 / 4 ≤ rightImg (fun s => σ * Wr s) q t - σ * Wr t ∧
        rightImg (fun s => σ * Wr s) q t - σ * Wr t ≤ 3 * b0 / δ1 := by
    intro σ hσ q hq hq1
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have flip : ∀ (y : ℝ) (u : ℝ → ℂ), IsForwardSol (fun s => σ * Wr s) (y:ℂ) t u →
        ∃ v, IsForwardSol Wr ((σ * y : ℝ):ℂ) t v ∧ ‖v t‖ = ‖u t‖ ∧ (v t).im = σ * (u t).im := by
      intro y u hu
      rcases hσ with rfl | rfl
      · refine ⟨u, ?_, rfl, by rw [one_mul]⟩
        simpa only [one_mul] using hu
      · have h3 := isForwardSol_negate hu
        refine ⟨fun s => -u s, ?_, norm_neg _, by simp⟩
        have e1 : (fun s => -(-1 * Wr s)) = Wr := by
          funext s
          ring
        have e2 : -(y:ℂ) = ((-1 * y : ℝ):ℂ) := by
          push_cast
          ring
        rwa [e1, e2] at h3
    refine marks_bound (V := fun s => σ * Wr s) (continuous_const.mul hWc) (by simp [hW0]) ht'
      hq hq1 ?_ ?_ ?_
    · intro y hy u hu hui
      obtain ⟨v, hv, hn, hi⟩ := flip y u hu
      rw [← hn]
      exact hlow _ (mul_ne_zero hσ0 hy.ne') v hv (by rw [hi, hui, mul_zero])
    · obtain ⟨v, hv⟩ := hex2 (σ * 2) (by rw [abs_mul, hσa]; norm_num)
      rcases hσ with rfl | rfl
      · refine ⟨v, ?_⟩
        simpa only [one_mul, Complex.ofReal_ofNat] using hv
      · have h3 := isForwardSol_negate hv
        refine ⟨fun s => -v s, ?_⟩
        have e1 : (fun s => -Wr s) = fun s => -1 * Wr s := by
          funext s
          ring
        have e2 : -((-1 * 2 : ℝ):ℂ) = 2 := by
          push_cast
          ring
        rwa [e1, e2] at h3
    · intro u hu hui
      obtain ⟨v, hv, hn, hi⟩ := flip 2 u (by exact_mod_cast hu)
      rw [← hn]
      exact hup _ (by rw [abs_mul, hσa]; norm_num) v hv (by rw [hi, hui, mul_zero])
  have hmarks : ∀ (s : Side) (x : ℝ), 0 ≤ x →
      (x < δ * b0 → ((cutStage r).after a t).w.cum s x = 0) ∧
      (b0 < δ * x → ((cutStage r).after a t).w.cum s x = 0) := by
    intro s x hx
    set y : ℝ → ℝ := fun q => a.imageOf s (s.sign * q) t - a.W t with hy
    have ecum : ((cutStage r).after a t).w.cum s x =
        (if |y 0| ≤ x then r s else 0) + (if |y 1| ≤ x then -r s else 0) := by
      rw [cum_eq]
      cases s <;> simp [ChordData.after, cutStage, Word.atSide, Side.select, hy, Side.sign]
    have zero : (|y 0| ≤ x ↔ |y 1| ≤ x) → ((cutStage r).after a t).w.cum s x = 0 := by
      intro h
      rw [ecum]
      by_cases h3 : |y 0| ≤ x
      · rw [if_pos h3, if_pos (h.1 h3), add_neg_cancel]
      · rw [if_neg h3, if_neg (fun h4 => h3 (h.2 h4)), add_zero]
    by_cases hac : Continuous a.W
    · have e := hba hac
      have hW' : (fun s : ℝ => a.W s.toNNReal) = Wr := by
        rw [hWr, e]
        rfl
      have ha0 : a.W 0 = 0 := by
        rw [← e]
        exact hb.2.2
      have haW : a.W t = Wr t := by
        rw [← hW']
        simp
      have hy' : ∀ q ∈ Icc (0:ℝ) 1, δ1 * b0 / 4 ≤ |y q| ∧ |y q| ≤ 3 * b0 / δ1 := by
        intro q hq
        have hpos : (0:ℝ) < δ1 * b0 / 4 := by positivity
        cases s with
        | right =>
          have h3 := hside 1 (Or.inl rfl) q hq.1 hq.2
          simp only [one_mul] at h3
          have e3 : y q = rightImg Wr q t - Wr t := by
            simp only [hy, Side.sign, one_mul]
            rw [N10_6.imageOf_right hac ha0 hq.1, hW', haW]
          rw [e3, abs_of_nonneg (hpos.le.trans h3.1)]
          exact h3
        | left =>
          have h3 := hside (-1) (Or.inr rfl) q hq.1 hq.2
          simp only [neg_one_mul] at h3
          have e3 : y q = -(rightImg (fun s => -Wr s) q t - -Wr t) := by
            simp only [hy, Side.sign, neg_one_mul]
            rw [N10_6.imageOf_left hac ha0 hq.1, haW]
            have e4 : (fun s : ℝ => -a.W s.toNNReal) = fun s => -Wr s := by
              funext s
              rw [← hW']
            rw [e4]
            ring
          rw [e3, abs_neg, abs_of_nonneg (hpos.le.trans h3.1)]
          exact h3
      have k0 := hy' 0 (left_mem_Icc.2 zero_le_one)
      have k1 := hy' 1 (right_mem_Icc.2 zero_le_one)
      have hδ13 : δ1 ^ 3 ≤ δ1 := pow_le_of_le_one hδ1.le hδ11 three_ne_zero
      constructor
      · intro h
        refine zero ?_
        have h3 : δ * b0 ≤ δ1 / 40 * b0 := mul_le_mul_of_nonneg_right (by linarith) hb0.le
        have h4 : x < δ1 * b0 / 4 := by nlinarith [mul_pos hδ1 hb0]
        constructor
        · intro h5
          exact absurd (k0.1.trans h5) (not_le.2 h4)
        · intro h5
          exact absurd (k1.1.trans h5) (not_le.2 h4)
      · intro h
        have h3 : 3 * b0 / δ1 ≤ x := by
          rw [div_le_iff₀ hδ1]
          have h4 : δ * x ≤ δ1 / 40 * x := mul_le_mul_of_nonneg_right (by linarith) hx
          nlinarith [mul_nonneg hδ1.le hx]
        exact zero ⟨fun _ => k1.2.trans h3, fun _ => k0.2.trans h3⟩
    · have hjunk : ∀ (s : Side) (x : ℝ), s.select (IsLeftForceImage a.W x)
          (IsRightForceImage a.W x) = fun _ => False := by
        intro s x
        funext v
        cases s
        · exact propext ⟨fun h => hac h.1, False.elim⟩
        · exact propext ⟨fun h => hac h.1, False.elim⟩
      have e : y 0 = y 1 := by
        simp only [hy, Stage.imageOf, hjunk]
      have := zero (by rw [e])
      exact ⟨fun _ => this, fun _ => this⟩
  -- the trail in the half-plane
  set F : ℝ → Sph := fun u => Ez ζ (κ u) with hFd
  have hFc : ContinuousOn F unitInterval := (Ez_cont hζ).comp_continuousOn hκc
  have hκinj : InjOn F unitInterval := by
    intro u hu v hv e
    have e1 := congrArg (mob ζ) e
    simp only [hFd, mob_Ez hζ] at e1
    refine hlaminj ?_
    rw [← hκe u hu, ← hκe v hv, e1]
  set c'' := Curve.ofFun F with hc''
  have htrace : c''.trace = F '' unitInterval := N30_2Trace.trace_ofFun hFc
  have hFmem : ∀ u ∈ unitInterval, F u ∈ closure half := fun u hu =>
    Ez_mem hζ.le (mem_closedBall_zero_iff.1 (hκm u hu))
  have hF0 : F 0 = pt 0 := by
    show Ez ζ (κ 0) = pt 0
    rw [hκ0, hτ0ζ, Ez_mob hζ hpt0]
  have hF1 : F 1 = pole := by
    show Ez ζ (κ 1) = pole
    rw [hκ1, Ez_one]
  have hstart : c''.start = pt 0 := (N4_3Rep.start_ofFun hFc).trans hF0
  have hfinish : c''.finish = pole := by
    change (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact (N1_2.ofFun_spec hFc 1).trans hF1
  obtain ⟨φ, hφ, hrun⟩ := N29_7Fin.run_ofFun hFc hκinj
  have hφI : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
    intro u hu
    constructor
    · rw [← hφ.zero]
      exact hφ.mono.monotoneOn unitInterval.zero_mem hu hu.1
    · rw [← hφ.one]
      exact hφ.mono.monotoneOn hu unitInterval.one_mem hu.2
  have hmid : Middle c'' := by
    refine ⟨⟨hstart, hfinish, ?_⟩, ?_, ?_⟩
    · rw [htrace]
      exact image_subset_iff.2 hFmem
    · intro u hu v hv e
      rw [hrun u hu, hrun v hv] at e
      exact hφ.mono.injOn hu hv (hκinj (hφI u hu) (hφI v hv) e)
    · rintro _ ⟨u, hu, rfl⟩
      have hu' := Ioo_subset_Icc_self hu
      rw [hrun u hu']
      have h3 : φ u ∈ Ioo (0:ℝ) 1 := by
        constructor
        · rw [← hφ.zero]
          exact hφ.mono unitInterval.zero_mem hu' hu.1
        · rw [← hφ.one]
          exact hφ.mono hu' unitInterval.one_mem hu.2
      have h4 := hκb _ h3
      have h5 : κ (φ u) ≠ 1 := fun h => by
        rw [h, mem_ball_zero_iff, norm_one] at h4
        exact lt_irrefl _ h4
      show Ez ζ (κ (φ u)) ∈ half
      rw [Ez_of_ne h5]
      exact mem_half.2 (cayley_im_pos hζ (mem_ball_zero_iff.1 h4))
  refine ⟨b0, hb0, fun s x hx => hmarks s x hx, c'', fun i => (i:ℝ), hmid, ?_, ?_⟩
  · have hn : (cupData η K).small.n = 1 := rfl
    refine ⟨by simp, by simp [hn], fun i _ => by simp⟩
  intro i hi z hz p hp
  have hn : (cupData η K).small.n = 1 := rfl
  rw [hn, Nat.lt_one_iff] at hi
  subst hi
  have hz' : z ∈ c''.trace := by
    have h3 : (c''.part ((0:ℕ):ℝ) (((0+1:ℕ)):ℝ)).trace = c''.trace := by
      rw [Nat.cast_zero, Nat.zero_add, Nat.cast_one, Curve.part,
        N30_2Trace.trace_ofFun (by
          refine (N17_2Window.continuous_run c'').comp_continuousOn (by fun_prop))]
      refine image_congr fun s _ => ?_
      simp
    rwa [h3] at hz
  rw [htrace] at hz'
  obtain ⟨u, hu, rfl⟩ := hz'
  obtain ⟨hps, hpc⟩ := hp
  have hy := mob_mod hζ1 (show (0:ℝ) < δ1 / 2 by positivity) hζim (hFmem u hu) hpc
  have e1 : mob ζ (F u) = κ u := mob_Ez hζ _
  set y := mob ζ p with hyd
  have hyn : ‖y‖ ≤ 1 := mob_norm_le hζ hpc
  have hky : ‖κ u - y‖ < δ1 := by
    rw [← e1]
    refine hy.trans_lt ?_
    have h3 : sdist (F u) p < δ := hps
    have h4 : 9 / (δ1 / 2) ^ 2 * sdist (F u) p ≤ 9 / (δ1 / 2) ^ 2 * (δ1 ^ 3 / 40) :=
      mul_le_mul_of_nonneg_left (h3.le.trans hδ0) (by positivity)
    refine h4.trans_lt ?_
    have e5 : 9 / (δ1 / 2) ^ 2 * (δ1 ^ 3 / 40) = 9 / 10 * δ1 := by
      field_simp
      ring
    rw [e5]
    linarith
  have h5 := hM u hu y (mem_closedBall_zero_iff.2 hyn) hky
  have edil : dilation b0 p = Ez z1 y := by
    rcases closure_half_cases hpc with rfl | ⟨w, hw, rfl⟩
    · rw [hyd, mob_pole, Ez_one]
      rfl
    · have h6 : dilation b0 (pt w) = pt ((b0:ℂ) * w) := rfl
      have h7 : pt ((b0:ℂ) * w) ∈ closure half := by
        refine mem_closure_pt.2 ?_
        rw [Complex.im_ofReal_mul]
        exact mul_nonneg hb0.le hw
      rw [h6, hyd, ← hscale w hw, Ez_mob hz1 h7]
  have e6 : (((cutStage r).after a t).f ∘ dilation b0) p = pt (ψ y) := by
    show cup (a.zipChart t (dilation b0 p)) = pt (ψ y)
    rw [← hzc, edil, hψpt]
  rw [e6]
  refine ⟨ψ y, ?_, rfl⟩
  show ‖ψ y - I‖ < 7 / 2 * η
  have h8 := norm_sub_le_norm_sub_add_norm_sub (ψ y) (lam u) I
  linarith [hlamI u hu, norm_sub_rev (ψ y) (lam u)]

end IGBlueprint.Lib.N11_4
