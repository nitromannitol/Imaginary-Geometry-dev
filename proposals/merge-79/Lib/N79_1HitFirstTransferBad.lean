import IGBlueprint.Lib.N79_1HitFirstTransferRoot
import IGBlueprint.Lib.N80_5FinGrwVer
import IGBlueprint.Lib.N80_5FinJnExc8
import IGBlueprint.Lib.N79_1PullCode
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N79_1FedSndRdy
import IGBlueprint.Lib.N79_1SubarcKit
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.GaMarkov79
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N79_1LandsNull

/-! # Node 79.1, `FirstTransfer`: the bad event is null measurable

`BadNull` of `FirstTransferRoot`, from the null measurability of the event that line 1 lands. A bad field has a witness
`(n, a, b, γ, δ, φ)` in a Polish space: `γ` parametrizes the tail `C`, `δ = Ψ ∘ γ`, and `φ` are the values of the boundary
map `Ψ` on a dense sequence of the open strip. All conditions on `(h, witness)` are Borel, so the event is analytic. The landing of line 1 is `landsNull` of `LandsNull` (s4).
The import `HitRoot` of `FirstTransferRoot` is the module `IGBlueprint.Lib.N79_1HitHitRoot` in the tree of this check. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- Values on a dense sequence which are uniformly continuous on bounded sets extend to the closed strip. -/
theorem ext_dense {x : ℝ} {d φ : ℕ → ℂ}
    (hd : ∀ w ∈ closedStrip x, ∀ r > (0:ℝ), ∃ i, ‖d i - w‖ < r)
    (hU : ∀ k m : ℕ, ∃ l : ℕ, ∀ i j, ‖d i‖ ≤ k → ‖d j‖ ≤ k → ‖d i - d j‖ < 1/((l:ℝ)+1) → ‖φ i - φ j‖ ≤ 1/((m:ℝ)+1)) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ (closedStrip x) ∧ ∀ i, d i ∈ closedStrip x → Ψ (d i) = φ i := by
  have key : ∀ w : ℂ, ∃ L : ℂ, w ∈ closedStrip x → ∀ m : ℕ, ∃ r > (0:ℝ), ∀ i, ‖d i - w‖ < r → ‖φ i - L‖ ≤ 1/((m:ℝ)+1) := by
    intro w
    by_cases hw : w ∈ closedStrip x
    swap
    · exact ⟨0, fun h => (hw h).elim⟩
    have pos : ∀ n : ℕ, (0:ℝ) < 1/((n:ℝ)+1) := fun n => by positivity
    choose i hi using fun n => hd w hw _ (pos n)
    set k : ℕ := ⌈‖w‖⌉₊ + 1 with hk
    have hkw : ‖w‖ + 1 ≤ (k:ℝ) := by
      rw [hk]; push_cast; linarith [Nat.le_ceil ‖w‖]
    have near : ∀ j : ℕ, ‖d j - w‖ < 1 → ‖d j‖ ≤ k := by
      intro j hj
      have := norm_le_norm_add_norm_sub' (d j) w
      linarith
    have est : ∀ m : ℕ, ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ a b, ‖d a - w‖ < r → ‖d b - w‖ < r → ‖φ a - φ b‖ ≤ 1/((m:ℝ)+1) := by
      intro m
      obtain ⟨l, hl⟩ := hU k m
      refine ⟨min (1/((l:ℝ)+1)/2) 1, lt_min (by have := pos l; linarith) one_pos, min_le_right _ _, fun a b ha hb => ?_⟩
      have ha1 := ha.trans_le (min_le_right _ _)
      have hb1 := hb.trans_le (min_le_right _ _)
      have ha2 := ha.trans_le (min_le_left _ _)
      have hb2 := hb.trans_le (min_le_left _ _)
      refine hl a b (near a ha1) (near b hb1) ?_
      have := norm_sub_le_norm_sub_add_norm_sub (d a) w (d b)
      rw [norm_sub_rev w] at this
      linarith
    have small : ∀ r > (0:ℝ), ∀ᶠ n in atTop, ‖d (i n) - w‖ < r := by
      intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      filter_upwards [eventually_ge_atTop N] with n hn
      refine (hi n).trans (lt_of_le_of_lt ?_ hN)
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have cau : CauchySeq fun n => φ (i n) := by
      rw [Metric.cauchySeq_iff]
      intro e he
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
      obtain ⟨r, hr, -, H⟩ := est m
      obtain ⟨N, hN⟩ := eventually_atTop.1 (small r hr)
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [dist_eq_norm]
      exact (H _ _ (hN a ha) (hN b hb)).trans_lt hm
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cau
    refine ⟨L, fun _ m => ?_⟩
    obtain ⟨r, hr, -, H⟩ := est m
    refine ⟨r, hr, fun a ha => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub hL).norm) ?_
    filter_upwards [small r hr] with n hn
    exact H _ _ ha hn
  choose Ψ hΨ using key
  refine ⟨Ψ, ?_, fun j hj => ?_⟩
  · rw [Metric.continuousOn_iff]
    intro w₀ hw₀ e he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos he)
    obtain ⟨r, hr, H⟩ := hΨ w₀ hw₀ m
    refine ⟨r/2, half_pos hr, fun w hw hww => ?_⟩
    obtain ⟨r', hr', H'⟩ := hΨ w hw m
    obtain ⟨a, ha⟩ := hd w hw (min r' (r/2)) (lt_min hr' (half_pos hr))
    have h1 := H' a (ha.trans_le (min_le_left _ _))
    have h2 : ‖d a - w₀‖ < r := by
      have := norm_sub_le_norm_sub_add_norm_sub (d a) w w₀
      rw [dist_eq_norm] at hww
      linarith [ha.trans_le (min_le_right r' (r/2))]
    have h3 := H a h2
    have := norm_sub_le_norm_sub_add_norm_sub (Ψ w) (φ a) (Ψ w₀)
    rw [norm_sub_rev (Ψ w) (φ a)] at this
    rw [dist_eq_norm]
    linarith
  · by_contra hne
    have hpos : 0 < ‖φ j - Ψ (d j)‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    obtain ⟨r, hr, H⟩ := hΨ (d j) hj m
    have := H j (by simpa using hr)
    linarith

/-- The raw curve in the plane of a path in `ℂ`. -/
def ofC : C(ℂ, Sph) := ⟨pt, OnePoint.continuous_coe⟩

def rawC (γ : C(unitInterval, ℂ)) : RawCurve := ofC.comp γ

/-- `Curve.map` of the curve of a path does not depend on the representative. -/
theorem map_rawC (γ δ : C(unitInterval, ℂ)) (Ψ : ℂ → ℂ) {S : Set ℂ} (hΨ : ContinuousOn Ψ S) (hγ : ∀ t, γ t ∈ S)
    (hδ : ∀ t, δ t = Ψ (γ t)) :
    (Curve.ofRaw (rawC γ)).map (fun q => pt (Ψ (value q))) = Curve.ofRaw (rawC δ) := by
  set g : SphereMap := fun q => pt (Ψ (value q)) with hgdef
  have hK : IsCompact (range (rawC γ)) := isCompact_range (rawC γ).continuous
  have hval : ContinuousOn value (range (rawC γ)) := by
    rintro _ ⟨t, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  have hg : ContinuousOn g (range (rawC γ)) := by
    refine OnePoint.continuous_coe.comp_continuousOn (hΨ.comp hval ?_)
    rintro _ ⟨t, rfl⟩
    exact hγ t
  rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw (p := rawC γ) hK (fun u => ⟨u, rfl⟩) hg]
  congr 1
  refine DFunLike.ext _ _ fun u => ?_
  show pt (Ψ (γ u)) = pt (δ u)
  rw [hδ]

/-- The projection of a Borel set of a product of standard Borel spaces is null measurable. -/
theorem null_fst {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set (X × Y)} (hS : MeasurableSet S) :
    NullMeasurableSet (Prod.fst '' S) μ := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  exact IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ (hS.analyticSet.image_of_continuous continuous_fst)

/-- **`BadNull`**, from the null measurability of the landing of line 1. -/
theorem badNull_of (p : PairParameters) (hp : p.good)
    (hLands : ∀ I : AnnularCut, Good p I → NullMeasurableSet {h | Lands p I h false} (I.gaussian p)) : BadNull p := by
  intro I hI x hx X Rd hRd hX F hF hgrown G hG
  haveI : IsProbabilityMeasure (I.gaussian p) := IGBlueprint.QLines.gaussian_prob p I hI.1
  have hF'm := hF.measurable_mk
  set F' := hF.mk F with hF'def
  have hFF' : F =ᵐ[I.gaussian p] F' := hF.ae_eq_mk
  obtain ⟨A, hAm, hAae, hA⟩ : ∃ A : Set (Fld I.window), MeasurableSet A ∧ (∀ᵐ h ∂I.gaussian p, h ∈ A) ∧
      ∀ h ∈ A, F' h = F h ∧ (F h).outer = I.outer ∧ (F h).modulus = x ∧ (F h).marked ∧ (F h).window ≤ I.window := by
    have good : ∀ᵐ h ∂I.gaussian p,
        F' h = F h ∧ (F h).outer = I.outer ∧ (F h).modulus = x ∧ (F h).marked ∧ (F h).window ≤ I.window := by
      filter_upwards [hFF', hgrown] with h e g
      have gg := g
      obtain ⟨B, -, hc⟩ := g
      exact ⟨e.symm, hc.1, hc.2.2.1, hc.2.1, IGBlueprint.QMarkov.window_le gg⟩
    obtain ⟨t, ht, htm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 good)
    refine ⟨tᶜ, htm.compl, ?_, fun h hh => by_contra fun hc => hh (ht hc)⟩
    exact measure_eq_zero_iff_ae_notMem.1 h0
  set B : Set (Fld I.window) := A ∩ F' ⁻¹' X with hBdef
  have hBm : MeasurableSet B := hAm.inter (hF'm hRd.1)
  rcases B.eq_empty_or_nonempty with hB | ⟨h₀, hh₀⟩
  · refine NullMeasurableSet.of_null (measure_mono_null ?_ (ae_iff.1 hAae))
    rintro h ⟨-, hX', -⟩ hhA
    have : h ∈ B := ⟨hhA, by show F' h ∈ X; rw [(hA h hhA).1]; exact hX'⟩
    rw [hB] at this
    exact this
  set J' : Fld I.window → AnnularCut := fun h => if h ∈ B then F' h else F' h₀ with hJ'def
  have hJm : Measurable J' := Measurable.ite hBm hF'm measurable_const
  have hJ'B : ∀ h ∈ B, J' h = F h := fun h hh => by
    simp only [hJ'def, if_pos hh]; exact (hA h hh.1).1
  have hJ : ∀ h, Good p (J' h) ∧ (J' h).modulus = x ∧ (J' h).window ≤ I.window := by
    have one : ∀ h ∈ B, Good p (F' h) ∧ (F' h).modulus = x ∧ (F' h).window ≤ I.window := by
      intro h hh
      have a := hA h hh.1
      refine ⟨hX _ hh.2, ?_, ?_⟩
      · rw [a.1]; exact a.2.2.1
      · rw [a.1]; exact a.2.2.2.2
    intro h
    by_cases hh : h ∈ B
    · simp only [hJ'def, if_pos hh]; exact one h hh
    · simp only [hJ'def, if_neg hh]; exact one h₀ hh₀
  have hopen : ∀ h, (J' h).openStrip = {w : ℂ | w.re ∈ Ioo 0 x} := fun h => by
    unfold AnnularCut.openStrip; rw [(hJ h).2.1]
  -- the two maps of the strips
  obtain ⟨-, L, DL, TL, hLm, -, -, hL⟩ := IGBlueprint.QMeas.strip_maps p (IGBlueprint.QMeas.turnSpec p) J' hJm
    (fun h => (hJ h).1)
  obtain ⟨-, LI, DI, TI, hLIm, -, -, hLI⟩ := IGBlueprint.QMeas.strip_maps p (IGBlueprint.QMeas.turnSpec p)
    (fun _ : Fld I.window => I) measurable_const (fun _ => hI)
  have logc : ∀ K : AnnularCut, K.marked → ContinuousOn K.logPoint K.openStrip := by
    intro K hK
    have e := hK.2.2.2.2.1
    refine e.2.comp (OnePoint.continuous_coe.comp
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn ?_
    intro z hz
    refine subset_closure ⟨_, ?_, rfl⟩
    have hz' : z.re ∈ Ioo 0 K.modulus := hz
    show Complex.exp (z - (K.modulus:ℂ)) ∈ AnnularCut.ring K.modulus
    unfold AnnularCut.ring
    simp only [mem_setOf_eq, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    exact ⟨Real.exp_lt_exp.2 (by linarith [hz'.1]), by rw [Real.exp_lt_one_iff]; linarith [hz'.2]⟩
  -- the dense sequences
  have x0 : 0 < x := hx.1
  haveI : Nonempty {w : ℂ // w.re ∈ Ioo 0 x} := ⟨⟨((x/2 : ℝ) : ℂ), by
    simp only [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩⟩⟩
  set d : ℕ → ℂ := fun i => (TopologicalSpace.denseSeq {w : ℂ // w.re ∈ Ioo 0 x} i).1 with hddef
  have dmem : ∀ i, (d i).re ∈ Ioo 0 x := fun i => (TopologicalSpace.denseSeq {w : ℂ // w.re ∈ Ioo 0 x} i).2
  have dcl : ∀ i, d i ∈ closedStrip x := fun i => Ioo_subset_Icc_self (dmem i)
  have dd : ∀ w ∈ closedStrip x, ∀ r > (0:ℝ), ∃ i, ‖d i - w‖ < r := by
    intro w hw r hr
    have hsub : {w : ℂ | w.re ∈ Ioo 0 x} ⊆ closure (range d) := by
      intro z hz
      have := TopologicalSpace.denseRange_denseSeq {w : ℂ // w.re ∈ Ioo 0 x} ⟨z, hz⟩
      have h2 := (image_closure_subset_closure_image (s := range (TopologicalSpace.denseSeq {w : ℂ // w.re ∈ Ioo 0 x}))
        continuous_subtype_val) (mem_image_of_mem Subtype.val this)
      rw [← range_comp] at h2
      exact h2
    have hw' : w ∈ closure {w : ℂ | w.re ∈ Ioo 0 x} := by
      have e : closure {w : ℂ | w.re ∈ Ioo 0 x} = closedStrip x := by
        change closure (Complex.re ⁻¹' Ioo 0 x) = Complex.re ⁻¹' Icc 0 x
        rw [Complex.closure_preimage_re, closure_Ioo x0.ne]
      rw [e]; exact hw
    have := closure_minimal hsub isClosed_closure hw'
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 this r hr
    exact ⟨i, by rw [← dist_eq_norm, dist_comm]; exact hi⟩
  have dseq : ∀ w ∈ closedStrip x, ∃ i : ℕ → ℕ, Tendsto (fun n => d (i n)) atTop (𝓝 w) := by
    intro w hw
    choose i hi using fun n : ℕ => dd w hw (1/((n:ℝ)+1)) (by positivity)
    refine ⟨i, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hi n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  set τ : ℕ → unitInterval := TopologicalSpace.denseSeq unitInterval with hτ
  -- the reader and its code
  obtain ⟨hXm, R, hRm, hRr⟩ := hRd
  set cd : Fld I.window → Lib.N79_1Field.Code := fun h j =>
    if ((Lib.N79_1Field.block j.1 : Set ℂ) ⊆ points (J' h).window) then Lib.N79_1Field.code I.window h j else 0 with hcd
  have hcode : ∀ h, Lib.N79_1Field.code (J' h).window (restrictField (J' h).window h) = cd h := by
    intro h
    funext j
    have hw := (hJ h).2.2
    simp only [hcd]
    by_cases hj : (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ points (J' h).window
    · rw [if_pos hj]
      have hj1 : (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ ((J' h).window : Set ℂ) := hj
      have hj2 : (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ (I.window : Set ℂ) := hj1.trans hw
      unfold Lib.N79_1Field.code
      rw [dif_pos hj1, dif_pos hj2, IGBlueprint.Lib.N79_1PullCode.restrict_apply hw]
      congr 1
      refine DFunLike.ext _ _ fun z => ?_
      exact IGBlueprint.Lib.N79_1PullCode.asTest_apply (TestFunction.contDiff _) (TestFunction.hasCompactSupport _)
        ((TestFunction.tsupport_subset _).trans hw) z
    · rw [if_neg hj]
      have hj1 : ¬ (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ ((J' h).window : Set ℂ) := hj
      unfold Lib.N79_1Field.code
      rw [dif_neg hj1]
  have hcdm : Measurable cd := by
    refine measurable_pi_iff.2 fun j => ?_
    refine Measurable.ite ?_ ((measurable_pi_apply j).comp (IGBlueprint.Lib.N79_1Field.measurable_code I.window)) measurable_const
    have e : {h : Fld I.window | (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ points (J' h).window}
        = J' ⁻¹' IGBlueprint.Root80_5.CW.windowEvent (Lib.N79_1Field.block j.1 : Set ℂ) := by
      ext h
      exact (IGBlueprint.Root80_5.CW.mem_windowEvent (hJ h).1.1 (Lib.N79_1Field.block j.1).isCompact).symm
    rw [e]
    exact hJm (IGBlueprint.Root80_5.CW.measurableSet_windowEvent (Lib.N79_1Field.block j.1).isCompact)
  set Rm : ℚ × ℚ → Fld I.window → Curve := fun i h => R i (J' h, cd h) with hRmdef
  have mRm : ∀ i, Measurable (Rm i) := fun i => (hRm i).comp (hJm.prodMk hcdm)
  have hRdm : ∀ i h, Rd i (J' h) (restrictField (J' h).window h) = Rm i h := fun i h => by
    rw [hRr, hcode]
  -- measurable data of the cut
  have mforce : Measurable fun h => (J' h).force := by
    have m : Measurable fun J : AnnularCut => J.force :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (comap_measurable (fun J : AnnularCut => (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)))))))
    exact m.comp hJm
  letI : MeasurableSpace C(unitInterval, ℂ) := borel _
  haveI : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
  have mC : Measurable fun γ : C(unitInterval, ℂ) => Curve.ofRaw (rawC γ) :=
    IGBlueprint.Lib.N42_1Fin.measurable_ofRaw.comp (ContinuousMap.continuous_postcomp ofC).measurable
  -- the witness
  let W := ℕ × ℝ × ℝ × C(unitInterval, ℂ) × C(unitInterval, ℂ) × (ℕ → ℂ)
  set S : Set (Fld I.window × W) := {z | z.1 ∈ B ∧
    (1/((z.2.1:ℝ)+1) < I.modulus ∧ 0 ≤ z.2.2.1 ∧ z.2.2.1 < z.2.2.2.1 ∧ z.2.2.2.1 ≤ 1) ∧
    z.2.2.2.2.1 0 = ((J' z.1).force : ℂ) * Complex.I ∧
    (∃ k : ℕ, ∀ t, z.2.2.2.2.1 t ∈ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ x - 1/((k:ℝ)+1)}) ∧
    0 < (z.2.2.2.2.1 1).re ∧
    (Curve.ofRaw (rawC z.2.2.2.2.1)).Simple ∧
    (∀ i, (z.2.2.2.2.2.2 i).re ∈ Ioo 0 I.modulus ∧ LI (z.1, z.2.2.2.2.2.2 i) = L (z.1, d i)) ∧
    (∀ k m : ℕ, ∃ l : ℕ, ∀ i j, ‖d i‖ ≤ k → ‖d j‖ ≤ k → ‖d i - d j‖ < 1/((l:ℝ)+1) →
      ‖z.2.2.2.2.2.2 i - z.2.2.2.2.2.2 j‖ ≤ 1/((m:ℝ)+1)) ∧
    (∀ k : ℕ, ∃ M : ℕ, ∀ i, (d i).re ∈ Icc (1/((k:ℝ)+1)) (x - 1/((k:ℝ)+1)) → ‖d i‖ ≤ k →
      (z.2.2.2.2.2.2 i).re ∈ Icc (1/((M:ℝ)+1)) (I.modulus - 1/((M:ℝ)+1))) ∧
    (∀ m : ℕ, ∃ l : ℕ, ∀ i, ‖d i - (x:ℂ)‖ < 1/((l:ℝ)+1) → ‖z.2.2.2.2.2.2 i - (I.modulus:ℂ)‖ ≤ 1/((m:ℝ)+1)) ∧
    (∀ j m : ℕ, ∃ l : ℕ, ∀ i, ‖d i - z.2.2.2.2.1 (τ j)‖ < 1/((l:ℝ)+1) →
      ‖z.2.2.2.2.2.2 i - z.2.2.2.2.2.1 (τ j)‖ ≤ 1/((m:ℝ)+1)) ∧
    ((z.2.2.2.2.2.1 0).re = 0 ∧ (z.2.2.2.2.2.1 0).im ∈ Ioo I.driver (I.driver + fullTurn)) ∧
    (G z.2.1 z.1).part z.2.2.1 z.2.2.2.1 = Curve.ofRaw (rawC z.2.2.2.2.2.1) ∧
    (∀ c ε b : ℚ, (0:ℝ) < ε → 2*(ε:ℝ) < min π x → |(J' z.1).force - c| < ε → (0:ℝ) < b → (b:ℝ) ≤ 1 →
      ¬ ((Curve.ofRaw (rawC z.2.2.2.2.1)).part 0 b).subarc (Rm (c, ε) z.1))} with hSdef
  -- the witness is Borel
  have mS : MeasurableSet S := by
    have mh : Measurable fun z : Fld I.window × W => z.1 := measurable_fst
    have mn : Measurable fun z : Fld I.window × W => z.2.1 := measurable_fst.comp measurable_snd
    have ma : Measurable fun z : Fld I.window × W => z.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have mb : Measurable fun z : Fld I.window × W => z.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have mγ : Measurable fun z : Fld I.window × W => z.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have mδ : Measurable fun z : Fld I.window × W => z.2.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))
    have mφ : Measurable fun z : Fld I.window × W => z.2.2.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))
    have mφi : ∀ i, Measurable fun z : Fld I.window × W => z.2.2.2.2.2.2 i := fun i => (measurable_pi_apply i).comp mφ
    have ev : ∀ t : unitInterval, Measurable fun γ : C(unitInterval, ℂ) => γ t := fun t =>
      (continuous_eval_const t).measurable
    have mγt : ∀ t, Measurable fun z : Fld I.window × W => z.2.2.2.2.1 t := fun t => (ev t).comp mγ
    have mδt : ∀ t, Measurable fun z : Fld I.window × W => z.2.2.2.2.2.1 t := fun t => (ev t).comp mδ
    refine (hBm.preimage mh).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ ?_))))))))))))
    · have h1 : Measurable fun z : Fld I.window × W => 1/((z.2.1:ℝ)+1) :=
        (measurable_from_top (f := fun n : ℕ => 1/((n:ℝ)+1))).comp mn
      exact (measurableSet_lt h1 measurable_const).inter ((measurableSet_le measurable_const ma).inter
        ((measurableSet_lt ma mb).inter (measurableSet_le mb measurable_const)))
    · exact measurableSet_eq_fun (mγt 0) ((Complex.measurable_ofReal.comp (mforce.comp mh)).mul_const _)
    · have e : {z : Fld I.window × W | ∃ k : ℕ, ∀ t, z.2.2.2.2.1 t ∈ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ x - 1/((k:ℝ)+1)}}
          = ⋃ k : ℕ, (fun z : Fld I.window × W => z.2.2.2.2.1) ⁻¹'
              {γ : C(unitInterval, ℂ) | ∀ t, γ t ∈ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ x - 1/((k:ℝ)+1)}} := by
        ext z; simp
      show MeasurableSet {z : Fld I.window × W | ∃ k : ℕ, ∀ t, z.2.2.2.2.1 t ∈ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ x - 1/((k:ℝ)+1)}}
      rw [e]
      refine MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_ |>.preimage mγ
      rw [setOf_forall]
      refine isClosed_iInter fun t => IsClosed.preimage (continuous_eval_const t) ?_
      exact (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)
    · exact measurableSet_lt measurable_const (Complex.measurable_re.comp (mγt 1))
    · exact (mC.comp mγ) IGBlueprint.Lib.N15_6P.measurableSet_simple
    · refine measurableSet_setOf.2 (Measurable.forall fun i => Measurable.and ?_ ?_)
      · exact measurableSet_setOf.1 ((Complex.measurable_re.comp (mφi i)) measurableSet_Ioo)
      · exact measurableSet_setOf.1 (measurableSet_eq_fun (hLIm.comp (mh.prodMk (mφi i))) (hLm.comp (mh.prodMk measurable_const)))
    · refine measurableSet_setOf.2 (Measurable.forall fun k => Measurable.forall fun m => Measurable.exists fun l =>
        Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun _ => Measurable.forall fun _ =>
        Measurable.forall fun _ => ?_)
      exact measurableSet_setOf.1 (measurableSet_le ((mφi i).sub (mφi j)).norm measurable_const)
    · refine measurableSet_setOf.2 (Measurable.forall fun k => Measurable.exists fun M => Measurable.forall fun i =>
        Measurable.forall fun _ => Measurable.forall fun _ => ?_)
      exact measurableSet_setOf.1 ((Complex.measurable_re.comp (mφi i)) measurableSet_Icc)
    · refine measurableSet_setOf.2 (Measurable.forall fun m => Measurable.exists fun l => Measurable.forall fun i =>
        Measurable.forall fun _ => ?_)
      exact measurableSet_setOf.1 (measurableSet_le ((mφi i).sub measurable_const).norm measurable_const)
    · refine measurableSet_setOf.2 (Measurable.forall fun j => Measurable.forall fun m => Measurable.exists fun l =>
        Measurable.forall fun i => Measurable.imp ?_ ?_)
      · exact measurableSet_setOf.1 (measurableSet_lt ((measurable_const.sub (mγt (τ j))).norm) measurable_const)
      · exact measurableSet_setOf.1 (measurableSet_le ((mφi i).sub (mδt (τ j))).norm measurable_const)
    · exact (measurableSet_eq_fun (Complex.measurable_re.comp (mδt 0)) measurable_const).inter
        ((Complex.measurable_im.comp (mδt 0)) measurableSet_Ioo)
    · refine measurableSet_eq_fun ?_ (mC.comp mδ)
      have mG : Measurable fun z : Fld I.window × W => G z.2.1 z.1 := by
        have : Measurable fun q : ℕ × Fld I.window => G q.1 q.2 := measurable_from_prod_countable_right fun n => hG n
        exact this.comp (mn.prodMk mh)
      exact IGBlueprint.Lib.CurveMeas.measurable_part.comp (mG.prodMk (ma.prodMk mb))
    · refine measurableSet_setOf.2 (Measurable.forall fun c => Measurable.forall fun ε => Measurable.forall fun b =>
        Measurable.forall fun _ => Measurable.forall fun _ => Measurable.imp ?_
        (Measurable.forall fun _ => Measurable.forall fun _ => Measurable.not ?_))
      · exact measurableSet_setOf.1 (measurableSet_lt ((mforce.comp mh).sub measurable_const).norm measurable_const)
      have m1 : Measurable fun z : Fld I.window × W => (Curve.ofRaw (rawC z.2.2.2.2.1)).part 0 (b:ℝ) :=
        IGBlueprint.Lib.CurveMeas.measurable_part.comp ((mC.comp mγ).prodMk (measurable_const.prodMk measurable_const))
      exact measurableSet_setOf.1 ((m1.prodMk ((mRm (c, ε)).comp mh)) IGBlueprint.Lib.N79_1SubarcKit.measurableSet_subarc)
  -- the witnesses are the bad fields
  have eqS : {h | h ∈ B ∧ BadTail p I Rd G (J' h) h} = Prod.fst '' S := by
    ext h
    constructor
    · rintro ⟨hhB, Ψ, C, n, a, b, hcl, heasy, hn, ha, hab, hb, heq, hsimple, hstart, hfin, htr, hnot⟩
      obtain ⟨hg, hmod, -⟩ := hJ h
      obtain ⟨hΨc, hΨmap, hΨlim⟩ := hcl
      rw [hmod] at hΨc hΨlim
      rw [hopen h] at hΨmap hΨlim
      have hstrip : (J' h).strip = pt '' {w : ℂ | w.re ∈ Ioo 0 x} := by unfold AnnularCut.strip; rw [hmod]
      have hrep : ∀ t : unitInterval, ∃ w : ℂ, 0 ≤ w.re ∧ w.re < x ∧ C.rep t = pt w := by
        intro t
        have : C.rep t ∈ C.trace := ⟨t.1, t.2, by simp [Curve.run, t.2]⟩
        rcases htr this with h1 | h1
        · rw [hstrip] at h1
          obtain ⟨w, hw, e⟩ := h1
          exact ⟨w, hw.1.le, hw.2, e.symm⟩
        · obtain ⟨w, hw, e⟩ := h1
          exact ⟨w, le_of_eq (Eq.symm hw), by rw [hw]; exact x0, e.symm⟩
      choose g hg0 hgx hge using hrep
      have gc : Continuous g := by
        have : Continuous fun t => (pt (g t) : Sph) := by
          have e : (fun t => (pt (g t) : Sph)) = C.rep := funext fun t => (hge t).symm
          rw [e]; exact C.rep.continuous
        exact OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 this
      set γ : C(unitInterval, ℂ) := ⟨g, gc⟩ with hγdef
      have hraw : rawC γ = C.rep := DFunLike.ext _ _ fun t => (hge t).symm
      have hCγ : Curve.ofRaw (rawC γ) = C := by rw [hraw]; exact IGBlueprint.Lib.CurveMeas.ofRaw_rep C
      have γcl : ∀ t, γ t ∈ closedStrip x := fun t => ⟨hg0 t, (hgx t).le⟩
      set δ : C(unitInterval, ℂ) := ⟨fun t => Ψ (γ t), hΨc.comp_continuous γ.continuous γcl⟩ with hδdef
      set φ : ℕ → ℂ := fun i => Ψ (d i) with hφ
      have hrun : ∀ t : unitInterval, C.run t.1 = pt (γ t) := fun t => by
        rw [show C.run t.1 = C.rep t by simp [Curve.run, t.2]]; exact hge t
      have h0 : γ 0 = ((J' h).force : ℂ) * Complex.I := by
        have e : C.start = (J' h).start true := hstart
        have e0 : C.start = pt (γ 0) := by
          have := hrun 0
          simpa [Curve.start] using this
        rw [e0] at e
        exact OnePoint.coe_injective e
      refine ⟨(h, n, a, b, γ, δ, φ), ⟨hhB, ⟨hn, ha, hab, hb⟩, h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
          (Complex.continuous_re.comp γ.continuous).continuousOn
        have : 0 < x - (γ t₀).re := by have := hgx t₀; show 0 < x - (g t₀).re; linarith
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt this
        refine ⟨k, fun t => ⟨hg0 t, ?_⟩⟩
        have : (γ t).re ≤ (γ t₀).re := ht₀ (mem_univ t)
        show (γ t).re ≤ x - 1/((k:ℝ)+1)
        linarith
      · have e1 : C.finish = pt (γ 1) := by
          have := hrun 1
          simpa [Curve.finish] using this
        rw [e1, hstrip] at hfin
        obtain ⟨w, hw, e⟩ := hfin
        have := OnePoint.coe_injective e
        rw [this] at hw
        exact hw.1
      · show (Curve.ofRaw (rawC γ)).Simple
        rw [hCγ]; exact hsimple
      · intro i
        have m := hΨmap (d i) (dmem i)
        refine ⟨m.1, ?_⟩
        show LI (h, Ψ (d i)) = L (h, d i)
        rw [← (hLI h (Ψ (d i)) m.1).1, ← (hL h (d i) (by rw [hopen h]; exact dmem i)).1]
        exact m.2
      · intro k m
        have cpt : IsCompact (closedStrip x ∩ Metric.closedBall (0:ℂ) k) :=
          (isCompact_closedBall (0:ℂ) k).inter_left (isClosed_Icc.preimage Complex.continuous_re)
        have uc := cpt.uniformContinuousOn_of_continuous (hΨc.mono inter_subset_left)
        obtain ⟨r, hr, H⟩ := Metric.uniformContinuousOn_iff_le.1 uc (1/((m:ℝ)+1)) (by positivity)
        obtain ⟨l, hl⟩ := exists_nat_one_div_lt hr
        refine ⟨l, fun i j hi hj hij => ?_⟩
        have := H (d i) ⟨dcl i, by simpa using hi⟩ (d j) ⟨dcl j, by simpa using hj⟩
          (by rw [dist_eq_norm]; exact (hij.trans hl).le)
        rwa [dist_eq_norm] at this
      · intro k
        set Q : Set ℂ := {w : ℂ | w.re ∈ Icc (1/((k:ℝ)+1)) (x - 1/((k:ℝ)+1))} ∩ Metric.closedBall (0:ℂ) k with hQ
        have hQc : IsCompact Q := (isCompact_closedBall (0:ℂ) k).inter_left (isClosed_Icc.preimage Complex.continuous_re)
        have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
        have hQs : Q ⊆ {w : ℂ | w.re ∈ Ioo 0 x} := fun w hw => by
          have := hw.1
          exact ⟨lt_of_lt_of_le hk this.1, lt_of_le_of_lt this.2 (by linarith)⟩
        have img : IsCompact (Ψ '' Q) := hQc.image_of_continuousOn
          (hΨc.mono (hQs.trans fun w hw => Ioo_subset_Icc_self hw))
        have cov : Ψ '' Q ⊆ ⋃ M : ℕ, {w : ℂ | w.re ∈ Ioo (1/((M:ℝ)+1)) (I.modulus - 1/((M:ℝ)+1))} := by
          rintro _ ⟨w, hw, rfl⟩
          have m := (hΨmap w (hQs hw)).1
          have m' : (Ψ w).re ∈ Ioo 0 I.modulus := m
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt (lt_min m'.1 (sub_pos.2 m'.2))
          refine mem_iUnion.2 ⟨M, hM.trans_le (min_le_left _ _), ?_⟩
          have := hM.trans_le (min_le_right _ _)
          linarith
        have mono : Monotone fun M : ℕ => {w : ℂ | w.re ∈ Ioo (1/((M:ℝ)+1)) (I.modulus - 1/((M:ℝ)+1))} := by
          intro M N hMN w hw
          have : 1/((N:ℝ)+1) ≤ 1/((M:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by gcongr)
          exact ⟨lt_of_le_of_lt this hw.1, lt_of_lt_of_le hw.2 (by linarith)⟩
        obtain ⟨M, hM⟩ := img.elim_directed_cover _ (fun M => isOpen_Ioo.preimage Complex.continuous_re) cov
          mono.directed_le
        refine ⟨M, fun i hi hik => ?_⟩
        have := hM ⟨d i, ⟨hi, by simpa using hik⟩, rfl⟩
        exact Ioo_subset_Icc_self this
      · intro m
        have xcl : (x:ℂ) ∈ closedStrip x := by
          show (x:ℂ).re ∈ Icc 0 x
          simp [x0.le]
        have ne : NeBot (𝓝[{w : ℂ | w.re ∈ Ioo 0 x}] (x:ℂ)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot]
          change (x:ℂ) ∈ closure (Complex.re ⁻¹' Ioo 0 x)
          rw [Complex.closure_preimage_re, closure_Ioo x0.ne]
          exact xcl
        have hx1 : Ψ x = I.modulus := by
          have t1 : Tendsto Ψ (𝓝[{w : ℂ | w.re ∈ Ioo 0 x}] (x:ℂ)) (𝓝 (Ψ x)) :=
            (hΨc x xcl).mono_left (nhdsWithin_mono _ fun w hw => Ioo_subset_Icc_self hw)
          exact tendsto_nhds_unique t1 hΨlim
        obtain ⟨r, hr, H⟩ := Metric.continuousOn_iff.1 hΨc x xcl (1/((m:ℝ)+1)) (by positivity)
        obtain ⟨l, hl⟩ := exists_nat_one_div_lt hr
        refine ⟨l, fun i hi => ?_⟩
        have := H (d i) (dcl i) (by rw [dist_eq_norm]; exact hi.trans hl)
        rw [dist_eq_norm, hx1] at this
        exact this.le
      · intro j m
        obtain ⟨r, hr, H⟩ := Metric.continuousOn_iff.1 hΨc (γ (τ j)) (γcl _) (1/((m:ℝ)+1)) (by positivity)
        obtain ⟨l, hl⟩ := exists_nat_one_div_lt hr
        refine ⟨l, fun i hi => ?_⟩
        have := H (d i) (dcl i) (by rw [dist_eq_norm]; exact hi.trans hl)
        rw [dist_eq_norm] at this
        exact this.le
      · have e : Ψ (γ 0) = δ 0 := rfl
        have he : (Ψ (((J' h).force : ℂ) * Complex.I)).re = 0 ∧
            (Ψ (((J' h).force : ℂ) * Complex.I)).im ∈ Ioo I.driver (I.driver + fullTurn) := heasy
        rw [← h0, e] at he
        exact he
      · show (G n h).part a b = Curve.ofRaw (rawC δ)
        rw [heq, ← hCγ]
        exact map_rawC γ δ Ψ hΨc γcl fun _ => rfl
      · intro c ε b' hε h2 hc hb0 hb1 hsub
        apply hnot
        have hsep : (J' h).force - (J' h).driver ∈ Ioo 0 fullTurn := hg.2.1
        refine ⟨c, ε, b', ⟨by exact_mod_cast hε, by rw [hmod]; exact h2, hc, Or.inl rfl, ?_⟩, hb0, hb1, ?_⟩
        · exact IGBlueprint.Lib.N79_1FedSnd.ready_force hp ⟨by linarith [hsep.1], by linarith [hsep.2]⟩ hc
        · rw [hRdm, ← hCγ]; exact hsub
    · rintro ⟨⟨h', n, a, b, γ, δ, φ⟩, ⟨hhB, ⟨hn, ha, hab, hb⟩, h0, ⟨k0, hk0⟩, hfin, hsimple, hM, hU, hK, hLim, hδ,
        heasy, heq, hnot⟩, rfl⟩
      refine ⟨hhB, ?_⟩
      dsimp only at hhB hn ha hab hb h0 hk0 hfin hsimple hM hU hK hLim hδ heasy heq hnot ⊢
      obtain ⟨hg, hmod, -⟩ := hJ h'
      obtain ⟨Ψ, hΨc, hΨd'⟩ := ext_dense dd hU
      have hΨd : ∀ i, Ψ (d i) = φ i := fun i => hΨd' i (dcl i)
      have γcl : ∀ t, γ t ∈ closedStrip x := fun t => by
        have := hk0 t
        have hk : (0:ℝ) < 1/((k0:ℝ)+1) := by positivity
        exact ⟨this.1, this.2.trans (by linarith)⟩
      have lim : ∀ w ∈ closedStrip x, ∀ i : ℕ → ℕ, Tendsto (fun n => d (i n)) atTop (𝓝 w) →
          Tendsto (fun n => φ (i n)) atTop (𝓝 (Ψ w)) := by
        intro w hw i hi
        have : Tendsto (fun n => d (i n)) atTop (𝓝[closedStrip x] w) :=
          tendsto_nhdsWithin_iff.2 ⟨hi, Eventually.of_forall fun n => dcl _⟩
        exact ((hΨc w hw).tendsto.comp this).congr fun n => hΨd _
      have hΨmap : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 x}, Ψ w ∈ I.openStrip ∧ I.logPoint (Ψ w) = (J' h').logPoint w := by
        intro w hw
        have hw' : w.re ∈ Ioo 0 x := hw
        obtain ⟨i, hi⟩ := dseq w (Ioo_subset_Icc_self hw')
        have hφ := lim w (Ioo_subset_Icc_self hw') i hi
        have m0 : 0 < min w.re (x - w.re) := lt_min hw'.1 (sub_pos.2 hw'.2)
        obtain ⟨k1, hk1⟩ := exists_nat_one_div_lt (half_pos m0)
        set k : ℕ := max k1 (⌈‖w‖⌉₊ + 1) with hk
        have hkk : 1/((k:ℝ)+1) ≤ 1/((k1:ℝ)+1) :=
          one_div_le_one_div_of_le (by positivity) (by have : k1 ≤ k := le_max_left _ _; gcongr)
        have hkw : ‖w‖ + 1 ≤ (k:ℝ) := by
          have : ((⌈‖w‖⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast le_max_right _ _
          push_cast at this
          linarith [Nat.le_ceil ‖w‖]
        obtain ⟨M, hKM⟩ := hK k
        have ev : ∀ᶠ n in atTop, (φ (i n)).re ∈ Icc (1/((M:ℝ)+1)) (I.modulus - 1/((M:ℝ)+1)) := by
          have := Metric.tendsto_nhds.1 hi (min (min w.re (x - w.re) / 2) 1) (lt_min (half_pos m0) one_pos)
          filter_upwards [this] with n hn'
          rw [dist_eq_norm] at hn'
          have h1 := hn'.trans_le (min_le_left _ _)
          have h2 := hn'.trans_le (min_le_right _ _)
          have h3 := (Complex.abs_re_le_norm (d (i n) - w)).trans_lt h1
          rw [Complex.sub_re, abs_lt] at h3
          have m1 := min_le_left w.re (x - w.re)
          have m2 := min_le_right w.re (x - w.re)
          refine hKM (i n) ⟨by linarith [h3.1], by linarith [h3.2]⟩ ?_
          have := norm_le_norm_add_norm_sub' (d (i n)) w
          linarith
        have cl : (Ψ w).re ∈ Icc (1/((M:ℝ)+1)) (I.modulus - 1/((M:ℝ)+1)) :=
          (isClosed_Icc.preimage Complex.continuous_re).mem_of_tendsto hφ ev
        have hM0 : (0:ℝ) < 1/((M:ℝ)+1) := by positivity
        have inI : Ψ w ∈ I.openStrip := ⟨lt_of_lt_of_le hM0 cl.1, lt_of_le_of_lt cl.2 (by linarith)⟩
        refine ⟨inI, ?_⟩
        have oI : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
        have oJ : IsOpen (J' h').openStrip := isOpen_Ioo.preimage Complex.continuous_re
        have wJ : w ∈ (J' h').openStrip := by rw [hopen h']; exact hw
        have t1 : Tendsto (fun n => I.logPoint (φ (i n))) atTop (𝓝 (I.logPoint (Ψ w))) :=
          ((logc I hI.1).continuousAt (oI.mem_nhds inI)).tendsto.comp hφ
        have t2 : Tendsto (fun n => (J' h').logPoint (d (i n))) atTop (𝓝 ((J' h').logPoint w)) :=
          ((logc _ hg.1).continuousAt (oJ.mem_nhds wJ)).tendsto.comp hi
        refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
        rw [(hL h' (d (i n)) (by rw [hopen h']; exact dmem _)).1, (hLI h' (φ (i n)) (hM _).1).1]
        exact (hM _).2.symm
      have xcl : (x:ℂ) ∈ closedStrip x := by
        show (x:ℂ).re ∈ Icc 0 x
        simp [x0.le]
      have hx1 : Ψ x = I.modulus := by
        obtain ⟨i, hi⟩ := dseq x xcl
        refine tendsto_nhds_unique (lim x xcl i hi) (Metric.tendsto_nhds.2 fun e he => ?_)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
        obtain ⟨l, hl⟩ := hLim m
        filter_upwards [Metric.tendsto_nhds.1 hi (1/((l:ℝ)+1)) (by positivity)] with n hn'
        rw [dist_eq_norm] at hn' ⊢
        exact (hl _ hn').trans_lt hm
      have hΨlim : Tendsto Ψ (𝓝[{w : ℂ | w.re ∈ Ioo 0 x}] (x:ℂ)) (𝓝 (I.modulus : ℂ)) := by
        rw [← hx1]
        exact (hΨc x xcl).mono_left (nhdsWithin_mono _ fun w hw => Ioo_subset_Icc_self hw)
      have hδΨ : ∀ t, δ t = Ψ (γ t) := by
        have dτ : DenseRange τ := TopologicalSpace.denseRange_denseSeq unitInterval
        have : (fun t => δ t) = fun t => Ψ (γ t) := by
          refine dτ.equalizer δ.continuous (hΨc.comp_continuous γ.continuous γcl) (funext fun j => ?_)
          obtain ⟨i, hi⟩ := dseq (γ (τ j)) (γcl _)
          refine tendsto_nhds_unique (Metric.tendsto_nhds.2 fun e he => ?_) (lim _ (γcl _) i hi)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
          obtain ⟨l, hl⟩ := hδ j m
          filter_upwards [Metric.tendsto_nhds.1 hi (1/((l:ℝ)+1)) (by positivity)] with n hn'
          rw [dist_eq_norm] at hn' ⊢
          exact (hl _ hn').trans_lt hm
        exact fun t => congrFun this t
      set C : Curve := Curve.ofRaw (rawC γ) with hCdef
      have htrace : C.trace = range (rawC γ) := IGBlueprint.Lib.N4_1.trace_ofRaw _
      have hstrip : (J' h').strip = pt '' {w : ℂ | w.re ∈ Ioo 0 x} := by unfold AnnularCut.strip; rw [hmod]
      refine ⟨Ψ, C, n, a, b, ⟨?_, ?_, ?_⟩, ?_, hn, ha, hab, hb, ?_, hsimple, ?_, ?_, ?_, ?_⟩
      · rw [hmod]; exact hΨc
      · rw [hopen h']; exact hΨmap
      · rw [hmod, hopen h']; exact hΨlim
      · show (Ψ (((J' h').force : ℂ) * Complex.I)).re = 0 ∧
            (Ψ (((J' h').force : ℂ) * Complex.I)).im ∈ Ioo I.driver (I.driver + fullTurn)
        rw [← h0, ← hδΨ]
        exact heasy
      · rw [heq]
        exact (map_rawC γ δ Ψ hΨc γcl hδΨ).symm
      · have e : C.start = pt (γ 0) := IGBlueprint.Lib.N4_3Rep.start_ofRaw _
        rw [e, h0]; rfl
      · have e : C.finish = pt (γ 1) := IGBlueprint.Lib.N4_3Rep.finish_ofRaw _
        rw [e, hstrip]
        have hk : (0:ℝ) < 1/((k0:ℝ)+1) := by positivity
        exact ⟨γ 1, ⟨hfin, lt_of_le_of_lt (hk0 1).2 (by linarith)⟩, rfl⟩
      · rw [htrace]
        rintro _ ⟨t, rfl⟩
        have := hk0 t
        have hk : (0:ℝ) < 1/((k0:ℝ)+1) := by positivity
        rcases this.1.lt_or_eq with h1 | h1
        · left
          rw [hstrip]
          exact ⟨γ t, ⟨h1, lt_of_le_of_lt this.2 (by linarith)⟩, rfl⟩
        · right
          exact ⟨γ t, h1.symm, rfl⟩
      · rintro ⟨c, ε, β, hok, hβ0, hβ1, hsub⟩
        obtain ⟨hε, h2, hc, -, -⟩ := hok
        obtain ⟨b', hb0, hb1⟩ := exists_rat_btwn hβ0
        rw [hmod] at h2
        refine hnot c ε b' (by exact_mod_cast hε) h2 hc hb0 (hb1.le.trans hβ1) ?_
        rw [hRdm] at hsub
        refine IGBlueprint.Lib.N63_1Fin.subarc_trans ?_ hsub
        have hv : (b':ℝ)/β ∈ unitInterval := ⟨div_nonneg hb0.le hβ0.le, (div_le_one hβ0).2 hb1.le⟩
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, (b':ℝ)/β, ⟨hv.1, hv.2⟩, ?_⟩
        rw [IGBlueprint.Lib.N1_1.part_part C ⟨hβ0.le, hβ1⟩ hv, mul_div_cancel₀ _ hβ0.ne']
  have an : NullMeasurableSet {h | h ∈ B ∧ BadTail p I Rd G (J' h) h} (I.gaussian p) := by
    rw [eqS]
    haveI : PolishSpace C(unitInterval, ℂ) := { }
    haveI : StandardBorelSpace C(unitInterval, ℂ) := standardBorel_of_polish
    exact null_fst (Y := ℕ × ℝ × ℝ × C(unitInterval, ℂ) × C(unitInterval, ℂ) × (ℕ → ℂ)) (I.gaussian p) mS
  refine ((hLands I hI).inter an).congr ?_
  filter_upwards [hAae] with h hh
  refine propext ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · have hF : F h ∈ X := by rw [← (hA h hh).1]; exact h2.2
    rw [hJ'B h h2] at h3
    exact ⟨h1, hF, h3⟩
  · have hhB : h ∈ B := ⟨hh, by show F' h ∈ X; rw [(hA h hh).1]; exact h2⟩
    exact ⟨h1, hhB, by rw [hJ'B h hhB]; exact h3⟩

/-- **`BadNull`** holds: the landing of line 1 is `landsNull`. -/
theorem badNull (p : PairParameters) (hp : p.good) : BadNull p :=
  badNull_of p hp fun I hI => landsNull p hp I hI

#print axioms badNull

end IGBlueprint.Root79Line2
