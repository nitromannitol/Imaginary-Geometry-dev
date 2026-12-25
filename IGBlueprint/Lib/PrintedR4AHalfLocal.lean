import IGBlueprint.Lib.PrintedR4AHalfGerm
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N11_3FinStp
import InteractingSLE.Spec.Supplement.G7Measurable

/-!
# Locality of a line from a boundary point

The line from a real point, up to its first exit from a bounded open set `V`, is a function of the
field in any open `V'` containing the closure of `V`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.HalfDisc

open InteractingSLE LQGMetric LQGMetric.MarkovZB
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1Fin
open InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentCM
    InteractingSLE.Restart.FlowStopIdentCMI
open InteractingSLE.Restart.FlowLocalityGen InteractingSLE.RLC
open IGBlueprint.Lib.ExtMillerWu (HZ tl tilt oddCut hz_out oddCut_src meas_lap tl_eq tilt_spec
    tilt_gff tilt_ac)

/-- The half disc of radius `R` at `p`. -/
def halfWin (p R : ℝ) : Window := win (ball (p : ℂ) R ∩ points hWin)

/-- The line from `x`, up to its first exit from the ball of radius `r` about `p`. -/
def upTo (b : Steps) (k x θ p r : ℝ) (g : HField) : Curve :=
  (b.line k x θ g).through (pt '' ball (p : ℂ) r)ᶜ

/-! ### The line of a flow line from a real point -/

theorem line_ae_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k x θ :
    ℝ}
    {b : Steps} {h : Ω → HField} (hk : 0 < k) {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, IGBlueprint.completedTrace (η ω) (ζ ω) = b.line k x θ (h ω) := by
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk hF (A := fun ω => IGBlueprint.completedTrace (η ω)
      (ζ ω))
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [N6_3Fin.ae_graph hk (N5_2.word_ordered b k x θ) hP] with ω h1
  show _ = (graphPath k (b.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h
      ω))).map
    (translate x)
  have h3 : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω) = h' ω :=
      N27_4Fin.translate_eq (hT ω)
  rw [h3, h1, N6_3Fin.map_translate_back]

/-! ### Curves which agree up to the exit from an open set -/

theorem ofFun_congr {F G : ℝ → Sph} (h : EqOn F G unitInterval) : Curve.ofFun F = Curve.ofFun G :=
    by
  have e : (fun p : RawCurve => ∀ u, p u = F u) = fun p : RawCurve => ∀ u, p u = G u :=
    funext fun p => propext (forall_congr' fun u => by rw [h u.2])
  unfold Curve.ofFun
  rw [e]

/-- A path which stays in the open set up to its exit time does not leave before its end. -/
theorem exitTime_eq_of_forall {V : Set ℂ} (hV : IsOpen V) {γ : ℝ≥0 → ℂ} {T : ℝ≥0∞}
    (hc : ContinuousOn γ {t | (t : ℝ≥0∞) ≤ T})
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ RLC.exitTime V γ T → γ t ∈ V) : RLC.exitTime V γ T = T := by
  have hle : RLC.exitTime V γ T ≤ T := min_le_left _ _
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  set τ := RLC.exitTime V γ T with hτ
  have htop : τ ≠ ⊤ := ne_top_of_lt hlt
  set t0 : ℝ≥0 := τ.toNNReal with ht0
  have e0 : (t0 : ℝ≥0∞) = τ := ENNReal.coe_toNNReal htop
  have hmem : t0 ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} := by
    show (t0 : ℝ≥0∞) ≤ T
    rw [e0]; exact hle
  have hev : γ ⁻¹' V ∈ 𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}] t0 := (hc t0 hmem) (hV.mem_nhds (h t0 e0.le))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t1 : ℝ≥0 := t0 + (δ / 2).toNNReal with ht1
  have hd2 : (0 : ℝ≥0) < (δ / 2).toNNReal := Real.toNNReal_pos.2 (half_pos hδ)
  have hge : min T (t1 : ℝ≥0∞) ≤ τ := by
    rw [hτ]
    unfold RLC.exitTime
    refine le_min (min_le_left _ _) (le_iInf₂ fun s hs => ?_)
    rcases le_or_gt (s : ℝ≥0∞) T with hsT | hsT
    · refine (min_le_right _ _).trans (ENNReal.coe_le_coe.2 (not_lt.1 fun hst => hs ?_))
      rcases le_or_gt s t0 with h0 | h0
      · exact h s (by rw [← e0]; exact ENNReal.coe_le_coe.2 h0)
      · refine hsub ⟨?_, hsT⟩
        have h1 : (s : ℝ) < t0 + δ / 2 := by
          have := NNReal.coe_lt_coe.2 hst
          rwa [ht1, NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ).le] at this
        have h2 : (t0 : ℝ) < s := NNReal.coe_lt_coe.2 h0
        rw [mem_ball, NNReal.dist_eq, abs_of_pos (by linarith)]
        linarith
    · exact (min_le_left _ _).trans hsT.le
  have : τ < min T (t1 : ℝ≥0∞) := by
    refine lt_min hlt ?_
    rw [← e0]
    exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ hd2)
  exact absurd hge (not_le.2 this)

/-- Two regular flow paths which agree up to the exit from `V` have the same curve up to that exit.
    -/
theorem through_agree {V : Set ℂ} (hV : IsOpen V) {Γ α : ℝ≥0 → ℂ} {U ζ : ℝ≥0∞} (h1 : N5_2.Regular Γ
    U)
    (h2 : N5_2.Regular α ζ) (ha : RLC.StoppedAgree V Γ U α ζ) :
    (IGBlueprint.completedTrace Γ U).through (pt '' V)ᶜ = (IGBlueprint.completedTrace α ζ).through
        (pt '' V)ᶜ :=
        by
  obtain ⟨e, ha⟩ := ha
  set τ := RLC.exitTime V Γ U with hτ
  have hτU : τ ≤ U := min_le_left _ _
  have hτζ : τ ≤ ζ := e ▸ min_le_left _ _
  set C : Set Sph := (pt '' V)ᶜ with hC
  have hCc : IsClosed C := (OnePoint.isOpenEmbedding_coe.isOpenMap V hV).isClosed_compl
  have hmemC : ∀ z : ℂ, pt z ∈ C ↔ z ∉ V := fun z => by
    rw [hC, mem_compl_iff]
    refine not_congr ⟨?_, fun h => mem_image_of_mem _ h⟩
    rintro ⟨w, hw, e'⟩
    exact OnePoint.coe_injective e' ▸ hw
  set G := N5_2.ctFun Γ U with hG
  set G' := N5_2.ctFun α ζ with hG'
  have hGc : ContinuousOn G unitInterval := N5_2.continuousOn_ctFun h1
  have hGc' : ContinuousOn G' unitInterval := N5_2.continuousOn_ctFun h2
  show (Curve.ofFun G).through C = (Curve.ofFun G').through C
  by_cases hex : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ τ ∧ Γ t ∉ V
  · obtain ⟨t, htτ, htV⟩ := hex
    have ht1 : (0 : ℝ) < 1 + t := by positivity
    set s1 : ℝ := t / (1 + t) with hs1
    have hs1lt : s1 < 1 := by rw [hs1, div_lt_one ht1]; linarith
    have hs1nn : 0 ≤ s1 := by positivity
    have hs1t : s1 / (1 - s1) = t := by
      have h3 : 1 - s1 = 1 / (1 + t) := by rw [hs1]; field_simp; ring
      rw [h3, hs1]; field_simp
    have hmono : ∀ s : ℝ, s ≤ s1 → (s / (1 - s)).toNNReal ≤ t := fun s hs => by
      rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by linarith)]
      have : s * (1 + t) ≤ t := (le_div_iff₀ ht1).1 hs
      linarith
    have hGG : ∀ s : ℝ, s ≤ s1 → G s = G' s := fun s hs => by
      have hs' : s < 1 := hs.trans_lt hs1lt
      set u : ℝ≥0∞ := ((s / (1 - s)).toNNReal : ℝ≥0∞) with hu
      have huτ : u ≤ τ := (ENNReal.coe_le_coe.2 (hmono s hs)).trans htτ
      rw [hG, hG']
      unfold N5_2.ctFun
      rw [if_pos hs', if_pos hs', ← hu, min_eq_right (huτ.trans hτU), min_eq_right (huτ.trans hτζ)]
      refine congrArg pt (ha _ ?_)
      rw [hu, ENNReal.toNNReal_coe]
      exact hu ▸ huτ
    have hGs1 : G s1 ∈ C := by
      have : G s1 = pt (Γ t) := by
        rw [hG]
        unfold N5_2.ctFun
        rw [if_pos hs1lt, hs1t, Real.toNNReal_coe, min_eq_right (htτ.trans hτU),
            ENNReal.toNNReal_coe]
      rw [this, hmemC]; exact htV
    obtain ⟨σ, hσ, b1, b2, b3⟩ := Lib.N11_1FinFin.through_spec hGc hCc
    have hσs : σ ≤ s1 := not_lt.1 fun h => b1 s1 ⟨hs1nn, hs1lt.le⟩ h hGs1
    have hσC : G σ ∈ C := b2 (hσs.trans_lt hs1lt)
    have h3 := Lib.N11_3Fin.through_upTo (F := G') (u := 1) (τ := σ) (A := C) zero_le_one hGc' hCc
        hσ
      (fun s hs hsσ => by rw [← hGG s (hsσ.le.trans hσs)]; exact b1 s hs hsσ)
      (by rw [← hGG σ hσs]; exact hσC)
    have h4 : Lib.N11_1FinFin.upTo G' 1 = Curve.ofFun G' := by
      unfold Lib.N11_1FinFin.upTo
      simp only [one_mul]
    rw [h4] at h3
    rw [b3, h3]
    unfold Lib.N11_1FinFin.upTo
    exact ofFun_congr fun y hy => hGG _ ((mul_le_of_le_one_right hσ.1 hy.2).trans hσs)
  · push Not at hex
    have hU : τ = U := exitTime_eq_of_forall hV h1.1 hex
    have hζ : τ = ζ := e.trans (exitTime_eq_of_forall hV h2.1 fun t ht => by
      rw [← e] at ht
      rw [← ha t ht]; exact hex t ht)
    have hUζ : U = ζ := hU.symm.trans hζ
    refine congrArg (fun c : Curve => c.through C) (ofFun_congr fun s _ => ?_)
    rw [hG, hG']
    unfold N5_2.ctFun
    rw [← hUζ]
    by_cases hs : s < 1
    · rw [if_pos hs, if_pos hs]
      refine congrArg pt (ha _ ?_)
      rw [hU, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
      exact min_le_left _ _
    · rw [if_neg hs, if_neg hs]
      by_cases hT : U = ⊤
      · rw [if_pos hT, if_pos hT]
      · rw [if_neg hT, if_neg hT]
        refine congrArg pt (ha _ ?_)
        rw [ENNReal.coe_toNNReal hT, hU]

/-! ### Invariance under shifts which vanish near the set -/

/-- The reflection into the closed upper half-plane. -/
def fold (z : ℂ) : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I

theorem fold_of_nonneg {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := by
  rw [fold, abs_of_nonneg hz, Complex.re_add_im]

theorem norm_fold (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [fold, Complex.normSq_apply]

theorem continuous_fold : Continuous fold := by
  unfold fold
  fun_prop

theorem exitTime_fold (V : Set ℂ) {γ : ℝ≥0 → ℂ} {T : ℝ≥0∞} (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → 0 ≤ (γ
    t).im) :
    RLC.exitTime (fold ⁻¹' V) γ T = RLC.exitTime V γ T := by
  have key : ∀ A B : Set ℂ, (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → (γ t ∈ A ↔ γ t ∈ B)) →
      RLC.exitTime A γ T ≤ RLC.exitTime B γ T := fun A B hAB => by
    unfold RLC.exitTime
    refine le_min (min_le_left _ _) (le_iInf₂ fun s hs => ?_)
    rcases le_or_gt (s : ℝ≥0∞) T with hsT | hsT
    · exact (min_le_right _ _).trans (iInf₂_le s fun h' => hs ((hAB s hsT).1 h'))
    · exact (min_le_left _ _).trans hsT.le
  have e : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → (γ t ∈ fold ⁻¹' V ↔ γ t ∈ V) := fun t ht => by
    rw [mem_preimage, fold_of_nonneg (h t ht)]
  exact le_antisymm (key _ _ e) (key _ _ fun t ht => (e t ht).symm)

/-- The line up to its exit from `V` does not see a shift which vanishes on `V'`, for `V'` an open
neighbourhood of the closure of `V`. -/
theorem shift_inv (k θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x : ℝ) {V V' : Set ℂ} (hV :
    IsOpen V)
    (hVb : Bornology.IsBounded V) (hV' : IsOpen V') (hcl : closure V ⊆ V') (ϑ : HZ) (h0 : ∀ w ∈ V',
        ϑ.1 w = 0) :
    ∀ᵐ g ∂b.law, (b.line k x θ g).through (pt '' V)ᶜ = (b.line k x θ (g + tl ϑ)).through (pt '' V)ᶜ
        := by
  have := N42_1Fin.prob_law hk hb
  obtain ⟨hint, hE, hp⟩ := tilt_spec hk hb ϑ
  obtain ⟨Γ, U, hΓ⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨α, ζ, hα⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (tilt_gff hk hb ϑ)
  have h13 : Exist.Theorem13Statement.{0} := AuditFix.ContactInputs.theorem13
  have h12 : Exist.Theorem12Statement.{0} := AuditFix.ContactInputs.theorem12
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have hCM := flowLineStopIdentGStatement_of_pocketMeanIdent.{0} pocketMeanIdentStatement
  have hext : ∀ κ : ℝ, 0 < κ → κ < 4 → Restart.StoppedExtendWF.StoppedHullExtendGKStatement.{0} κ :=
    fun κ hκ _ => WFS.stoppedHullExtendGKStatement_of_through hκ (WFS.throughKernelStatement h12 h13
        hκ)
  have hsub : closure (fold ⁻¹' V) ⊆ fold ⁻¹' V' :=
    (continuous_fold.closure_preimage_subset V).trans (preimage_mono hcl)
  have hbd : Bornology.IsBounded (fold ⁻¹' V) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hVb
    exact isBounded_iff_forall_norm_le.2 ⟨M, fun z hz => norm_fold z ▸ hM _ hz⟩
  have hz0 : ∀ w : ℂ, fold w ∈ V' → ϑ.1 w = 0 := fun w hw => by
    rcases le_or_gt w.im 0 with h | h
    · exact hz_out ϑ h
    · exact h0 w (fold_of_nonneg h.le ▸ hw)
  have hf0 : ∀ z ∈ fold ⁻¹' V', (oddCut ϑ).f z = 0 := fun z hz => by
    have e : fold (conj z) = fold z := by simp [fold, abs_neg]
    show -(ϑ.1 z - ϑ.1 (conj z)) = 0
    rw [hz0 z hz, hz0 (conj z) (by rw [e]; exact hz)]
    simp
  have hag : ∀ᵐ g ∂b.law, RLC.StoppedAgree (fold ⁻¹' V) (Γ g) (U g) (α g) (ζ g) := by
    refine FlowLocalityGen.ae_stoppedAgree_of_G hCM hext h12p h13 hk.1 hk.2 hb hb isOpen_univ (fun _
        _ => rfl)
      (N := fold ⁻¹' V') (hV'.preimage continuous_fold) (fun _ _ _ => trivial) (hV.preimage
          continuous_fold)
      hbd hsub (F := oddCut ϑ) (q := fun _ => 0)
      (FlowLocalityGen.isBoundedHarmonicExtension_sub_self _ _) (fun z hz _ => hf0 z hz) (fun z hz
          => ?_) x θ
      (N27_4Fin.gff_law hb) (s := fun _ => lapU ϑ)
      (fun _ z => by rw [oddCut_src]) (fun z => by rw [oddCut_src]; exact tendsto_const_nhds)
      (meas_lap ϑ) (Eventually.of_forall fun g => tendsto_const_nhds) (inv_pos.2 hE) hp hΓ
      (by rw [tl_eq ϑ]; exact hα)
    have h1 : (oddCut ϑ).f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(hV'.preimage continuous_fold).mem_nhds hz] with y hy using hf0 y hy
    show -(2 * Real.pi)⁻¹ * Laplacian.laplacian (oddCut ϑ).f z = 0
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
    simp
  have ac := (tilt_ac hk hb ϑ).2
  have r1 : ∀ᵐ g ∂b.law, N5_2.Regular (Γ g) (U g) := by
    filter_upwards [N5_2.ae_continuousOn hΓ, N5_2.ae_transient hk.1 (N5_2.word_ordered b k x θ) hΓ]
      with g c t
    exact ⟨c, t⟩
  have r2 : ∀ᵐ g ∂tilt b ϑ, N5_2.Regular (α g) (ζ g) := by
    filter_upwards [N5_2.ae_continuousOn hα, N5_2.ae_transient hk.1 (N5_2.word_ordered b k x θ) hα]
      with g c t
    exact ⟨c, t⟩
  have l1 := line_ae_at hk.1 hΓ
  have l2 := line_ae_at hk.1 hα
  have i1 := InteractingSLE.Supp7.ae_im_nonneg_of_isFlowLine hΓ
  have i2 := InteractingSLE.Supp7.ae_im_nonneg_of_isFlowLine hα
  filter_upwards [hag, r1, ac.ae_le r2, l1, ac.ae_le l2, i1, ac.ae_le i2] with g a c1 c2 d1 d2 e1 e2
  have a' : RLC.StoppedAgree V (Γ g) (U g) (α g) (ζ g) := by
    unfold RLC.StoppedAgree at a ⊢
    rw [exitTime_fold V e1, exitTime_fold V e2] at a
    exact a
  change _ = b.line k x θ g at d1
  change _ = b.line k x θ (g + tl ϑ) at d2
  rw [← d1, ← d2]
  exact through_agree hV c1 c2 a'

/-! ### The function of the field in the window -/

/-- A function into a standard Borel space, whose events are events of `R`, is a function of `R`. -/
theorem recovers_of_events {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace
    Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} {R : Ω → X} (hR : Measurable R) {F : Ω → Y}
    (h : ∀ S : Set Y, MeasurableSet S → ∃ D : Set X, MeasurableSet D ∧ F ⁻¹' S =ᵐ[P] R ⁻¹' D) :
    Recovers P R F := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Y
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have hS : ∀ n, MeasurableSet (e ⁻¹' Iio (q n : ℝ)) := fun n => he.measurable measurableSet_Iio
  choose D hD hae using fun n => h _ (hS n)
  set ι : Y → ℕ → Bool := fun y n => decide (e y < q n) with hι
  set G : X → ℕ → Bool := fun x n => decide (x ∈ D n) with hG
  have hιm : Measurable ι := Measurable.of_eval fun n => measurable_to_bool (by
    have e1 : (fun y => ι y n) ⁻¹' {true} = e ⁻¹' Iio (q n : ℝ) := by ext y; simp [hι]
    rw [e1]; exact hS n)
  have hGm : Measurable G := Measurable.of_eval fun n => measurable_to_bool (by
    have e1 : (fun x => G x n) ⁻¹' {true} = D n := by ext x; simp [hG]
    rw [e1]; exact hD n)
  have hinj : Function.Injective ι := fun a b hab => by
    refine he.injective (by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨r, h1, h2⟩ := exists_rat_btwn hlt
        obtain ⟨n, rfl⟩ := hq r
        have := congrFun hab n
        simp only [hι, h1, decide_true] at this
        exact absurd (of_decide_eq_true this.symm) (not_lt.2 h2.le)
      · obtain ⟨r, h1, h2⟩ := exists_rat_btwn hlt
        obtain ⟨n, rfl⟩ := hq r
        have := congrFun hab n
        simp only [hι, h1, decide_true] at this
        exact absurd (of_decide_eq_true this) (not_lt.2 h2.le))
  have hιe : MeasurableEmbedding ι := hιm.measurableEmbedding hinj
  obtain ⟨g, hg, hgi⟩ := hιe.exists_measurable_extend (g := id) measurable_id fun _ => inferInstance
  refine ⟨hR.aemeasurable, g ∘ G, hg.comp hGm, ?_⟩
  have : ∀ᵐ ω ∂P, ∀ n, (e (F ω) < q n ↔ R ω ∈ D n) :=
    ae_all_iff.2 fun n => (hae n).mem_iff
  filter_upwards [this] with ω hω
  have e1 : G (R ω) = ι (F ω) := funext fun n => by
    simp only [hG, hι]
    exact decide_eq_decide.2 (hω n).symm
  show g (G (R ω)) = F ω
  rw [e1]
  exact congrFun hgi (F ω)

/-- **The line from a boundary point is local**: up to its exit from a bounded open `V` it is a
function of the field in any open `V'` which contains the closure of `V`. -/
theorem s2_open (k θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x : ℝ) {V V' : Set ℂ} (hV :
    IsOpen V)
    (hVb : Bornology.IsBounded V) (hV' : IsOpen V') (hcl : closure V ⊆ V') :
    Recovers b.law (fun g => restrictField (win (V' ∩ points hWin)) g)
      (fun g => (b.line k x θ g).through (pt '' V)ᶜ) := by
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pole⟩
  have hR : Measurable fun g : HField => restrictField (win (V' ∩ points hWin)) g := by
    have hle : win (V' ∩ points hWin) ≤ hWin := fun z hz => (interior_subset hz).2
    refine measurable_distOn_iff.2 fun φ => ?_
    simp only [Lib.N2_3R.restrictField_apply hle]
    exact measurable_distOn_apply _
  have hF : Measurable fun g : HField => (b.line k x θ g).through (pt '' V)ᶜ :=
    (Lib.N2_9.measurable_through (OnePoint.isOpenEmbedding_coe.isOpenMap V hV).isClosed_compl).comp
      (Lib.N27_3Fin.measurable_line hk b x θ)
  obtain ⟨V'', hV'', h1, h2, h3⟩ := exists_open_between_and_isCompact_closure hVb.isCompact_closure
      hV' hcl
  refine recovers_of_events hR fun S hS => ?_
  refine Lib.HalfGerm.ae_local hk hb h3 hV' h2 (hF hS) fun ϑ hϑ => ?_
  filter_upwards [shift_inv k θ hk b hb x hV hVb hV'' h1 ϑ fun w hw =>
    image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hϑ h (subset_closure hw)] with g hg
  rw [mem_preimage, mem_preimage, hg]

theorem s2_shift (k θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x p r R : ℝ) (hr : r < R)
    (hx : |x - p| < r) (hl : ∀ s : Side, -2 < (b.word k x θ).cum s 0) (ϑ : HZ)
    (h0 : ∀ w ∈ ball (p : ℂ) R, ϑ.1 w = 0) :
    ∀ᵐ g ∂b.law, upTo b k x θ p r g = upTo b k x θ p r (g + tl ϑ) := by
  have _ := hx
  have _ := hl
  exact shift_inv k θ hk b hb x isOpen_ball isBounded_ball isOpen_ball
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr)) ϑ h0

theorem s2 (k θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x p r R : ℝ) (hr : r < R)
    (hx : |x - p| < r) (hl : ∀ s : Side, -2 < (b.word k x θ).cum s 0) :
    Recovers b.law (fun g => restrictField (halfWin p R) g) (upTo b k x θ p r) := by
  have _ := hx
  have _ := hl
  exact s2_open k θ hk b hb x isOpen_ball isBounded_ball isOpen_ball
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr))

end IGBlueprint.PrintedIV.HalfDisc
