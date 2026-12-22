import IGBlueprint.Lib.ExtYuLines
import IGBlueprint.Lib.ExtYuFlipLaw
import IGBlueprint.Lib.N5_3FinPair
import IGBlueprint.Lib.N7_1All

/-!
# The two orders of sampling a pair of curves give the same measure of every rectangle
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (chiC)
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.YuWays IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N5_2Fin
open InteractingSLE InteractingSLE.Sec7.FlowReflect

/-- Reflected boundary data. -/
def flipSteps (b : Steps) : Steps := ⟨reflData b.value, reflJumps b.changes⟩

theorem outL_flip {b : Steps} (hb : b.valid) (s : Side) (y : ℝ) :
    outL (reflData b.value) s y = -outL b.value s.opp (-y) := by
  cases s
  · show limL (reflData b.value) y = -limR b.value (-y)
    refine limL_eq ?_
    have h := tendsto_neg_nhdsLT (a := y)
    filter_upwards [h.eventually (eventually_limR hb (-y))] with z hz
    show -b.value (-z) = _
    rw [hz.2]
  · show limR (reflData b.value) y = -limL b.value (-y)
    refine limR_eq ?_
    have h := tendsto_neg_nhdsGT (a := y)
    filter_upwards [h.eventually (eventually_limL hb (-y))] with z hz
    show -b.value (-z) = _
    rw [hz.2]

theorem cum_flip {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (θ : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((flipSteps b).word k 0 (-θ)).cum s r = (b.word k 0 θ).cum s.opp r := by
  have hb' : (flipSteps b).valid := isPiecewiseConstantBoundaryData_reflData hb
  have h1 := cum_out hk hb' 0 (-θ) s hr
  have h2 := cum_out hk hb 0 θ s.opp hr
  have e : outL (flipSteps b).value s (s.sign * r + 0) = -outL b.value s.opp (s.opp.sign * r + 0) := by
    have := outL_flip hb s (s.sign * r + 0)
    rw [show (flipSteps b).value = reflData b.value from rfl, this]
    congr 2
    cases s <;> simp [Side.sign, Side.opp]
  have h3 : s.sign * lam k * (1 + ((flipSteps b).word k 0 (-θ)).cum s r) =
      s.sign * lam k * (1 + (b.word k 0 θ).cum s.opp r) := by
    have hs : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]
    rw [h1, e]
    rw [hs] at h2 ⊢
    linarith
  have hne : s.sign * lam k ≠ 0 :=
    mul_ne_zero (by cases s <;> simp [Side.sign]) (Sec4.sleLambda_pos hk).ne'
  linarith [mul_left_cancel₀ hne h3]

theorem regular_of_proper {γ : ℝ≥0 → ℂ} (h : Supp9B.IsProperCurve γ) : N5_2.Regular γ ⊤ := by
  refine ⟨h.1.continuousOn, fun _ => ?_⟩
  have h1 : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact h1.comp (tendsto_norm_atTop_iff_cobounded.1 h.2.2.2)

theorem ct_flip {γ : ℝ≥0 → ℂ} (h : N5_2.Regular γ ⊤) :
    completedTrace (fun t => LP.reflectC (γ t)) ⊤ = mc (completedTrace γ ⊤) := by
  rw [N5_2.completedTrace_eq, N5_2.completedTrace_eq]
  show _ = cmap iso_mirror (Curve.ofFun _)
  rw [← ofFun_comp iso_mirror (N5_2.continuousOn_ctFun h)]
  refine N17_2Chart.ofFun_congr fun u => ?_
  simp only [N5_2.ctFun, Function.comp_apply, ↓reduceIte]
  split_ifs
  · rfl
  · rw [mirror_pole]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_ct_flip {κ θ : ℝ} {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hleg : (b.word κ 0 θ).legal)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hη : IsFlowLine κ b.value b.changes 0 θ P h η ζ) :
    ∀ᵐ ω ∂P, completedTrace (fun t => LP.reflectC (η ω t)) (ζ ω) = mc (completedTrace (η ω) (ζ ω)) := by
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨_, _, _, _, g, _⟩ := exists_arm hκ hκ4 hb hleg hh hη hu₀
  filter_upwards [g] with ω ⟨t1, _, k1, _, _⟩
  rw [t1]; exact ct_flip (regular_of_proper k1)

theorem legal_flip {w : Word} (hw : w.legal) : w.swap.legal :=
  ⟨N15_3.ordered_swap hw.1, fun s r hr => by rw [N5_4.cum_swap]; exact hw.2 _ r hr⟩

theorem holderDraw_flip {k b : ℝ} {w : Word} {s : Side} {y : Curve} (hk : ordinary k) (hy : N5_3Fin.Good y) (hw : w.legal)
    (hb : -2 < b) (h : HolderLaw k w s b y (holderDraw k w s b y)) :
    holderDraw k w.swap s.opp b (mc y) = (holderDraw k w s b y).map mc :=
  (holderDraw_spec hk ⟨mc_simple hy.1, mc_halfChord hy.2⟩ (legal_flip hw) hb (flip_holder hk.1 h)).2

/-- **The rectangle identity, for all legal words.** -/
theorem rectangle {k ρ : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (hρ : -2 < ρ) (ht : (tildeWord w ρ).legal)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ c in A, holderDraw k (tildeWord w ρ) .right ρ c B ∂chordal k w =
      ∫⁻ y in B, holderDraw k w .left ρ y A ∂chordal k (tildeWord w ρ) := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hχ : 0 < chiC k := Sec4.chiC_pos hk.1 hk.2
  set v := tildeWord w ρ with hv
  set b := N7_1H.stepsOf k v with hbdef
  have hb : b.valid := N7_1H.stepsOf_valid k v
  have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hh : IsGFFWithBoundaryData (v.field k) id b.value (b.changes : Set ℝ) := by
    show IsGFFWithBoundaryData (v.field k) id (v.heights k) (N7_1H.marksF v : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact N7_1F.gff_word k v
  set θ := lam k * (ρ + 2) / chiC k with hθdef
  have hθ : θ * chiC k = lam k * (ρ + 2) := div_mul_cancel₀ _ hχ.ne'
  have cR : ∀ s r, 0 ≤ r → (b.word k 0 0).cum s r = v.cum s r := fun s r _ => (N7_1N.norm_word hk.1 ht.1).2.1 s r
  have cL : ∀ s r, 0 ≤ r → (b.word k 0 θ).cum s r = w.cum s r := fun s r hr => by
    have h1 := cum_out hk.1 hb 0 0 s hr
    have h2 := cum_out hk.1 hb 0 θ s hr
    rw [cR s r hr, hv, cum_tilde _ _ _ hr, zero_mul, add_zero] at h1
    rw [← h1, show chi k = chiC k from rfl, hθ] at h2
    have hl := Sec4.sleLambda_pos hk.1
    have h3 : s.sign * lam k * (1 + (b.word k 0 θ).cum s r) = s.sign * lam k * (1 + w.cum s r) := by
      rw [h2]; cases s <;> simp [Side.sign, Side.select] <;> ring
    have hne : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
    linarith [mul_left_cancel₀ hne h3]
  obtain ⟨ηR, ζR, hR⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := 0) hh
  obtain ⟨ηL, ζL, hL⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ) hh
  have lL : (b.word k 0 θ).legal := ⟨N5_2.word_ordered b k 0 θ, fun s r hr => by rw [cL s r hr]; exact hw.2 s r hr⟩
  have lR : (b.word k 0 0).legal := ⟨N5_2.word_ordered b k 0 0, fun s r hr => by rw [cR s r hr]; exact ht.2 s r hr⟩
  have one := (lines_joint hk.1 hk.2 hb hρ (by rw [sub_zero]; exact hθ) hw ht cL cR hh hR hL hB).2 A hA
  -- the reflected picture
  have hb' : (flipSteps b).valid := isPiecewiseConstantBoundaryData_reflData hb
  have hh' := IsGFFWithBoundaryData.reflect hh
  have hR' := IsFlowLine.reflect hb hR
  have hL' := IsFlowLine.reflect hb hL
  rw [neg_zero] at hR' hL'
  have cT : ∀ s r, 0 ≤ r → (tildeWord v.swap ρ).cum s r = w.swap.cum s r := fun s r hr => by
    rw [cum_tilde _ _ _ hr, N5_4.cum_swap, N5_4.cum_swap, hv, cum_tilde _ _ _ hr]
    cases s <;> simp [Side.select, Side.opp] <;> ring
  have hvs : v.swap.legal := legal_flip ht
  have hws : w.swap.legal := legal_flip hw
  have hT : (tildeWord v.swap ρ).legal := ⟨ordered_tilde hvs.1 ρ, fun s r hr => by rw [cT s r hr]; exact hws.2 s r hr⟩
  have cL' : ∀ s r, 0 ≤ r → ((flipSteps b).word k 0 0).cum s r = v.swap.cum s r := fun s r hr => by
    have := cum_flip hk.1 hb 0 s hr
    rw [neg_zero] at this
    rw [this, cR _ r hr, N5_4.cum_swap]
  have cR' : ∀ s r, 0 ≤ r → ((flipSteps b).word k 0 (-θ)).cum s r = (tildeWord v.swap ρ).cum s r := fun s r hr => by
    rw [cum_flip hk.1 hb θ s hr, cL _ r hr, cT s r hr, N5_4.cum_swap]
  have hE := mcEquiv.measurableEmbedding
  have mm : Measurable mc := mcEquiv.measurable
  have two := (lines_joint (b := flipSteps b) hk.1 hk.2 hb' hρ (by rw [zero_sub, neg_neg]; exact hθ) hvs hT cL' cR' hh' hL' hR'
    (mm hA)).2 (mc ⁻¹' B) (mm hB)
  have e1 : (v.field k) {ω | completedTrace (ηL ω) (ζL ω) ∈ A ∧ completedTrace (ηR ω) (ζR ω) ∈ B} =
      (v.field k) {ω | completedTrace (fun t => LP.reflectC (ηR ω t)) (ζR ω) ∈ mc ⁻¹' B ∧
        completedTrace (fun t => LP.reflectC (ηL ω t)) (ζL ω) ∈ mc ⁻¹' A} := by
    refine measure_congr ?_
    filter_upwards [ae_ct_flip hk.1 hk.2 hb lR hh hR, ae_ct_flip hk.1 hk.2 hb lL hh hL] with ω h1 h2
    apply propext
    show completedTrace (ηL ω) (ζL ω) ∈ A ∧ completedTrace (ηR ω) (ζR ω) ∈ B ↔
      mc (completedTrace (fun t => LP.reflectC (ηR ω t)) (ζR ω)) ∈ B ∧
        mc (completedTrace (fun t => LP.reflectC (ηL ω t)) (ζL ω)) ∈ A
    rw [h1, h2, mc_mc, mc_mc]
    exact and_comm
  rw [← one, e1, two, N15_3.chordal_swap hk.1 ht.1]
  show ∫⁻ c in mc ⁻¹' B, _ ∂(chordal k v).map mcEquiv = _
  rw [hE.restrict_map, hE.lintegral_map]
  have e2 : mcEquiv ⁻¹' (mc ⁻¹' B) = B := by ext y; show mc (mc y) ∈ B ↔ _; rw [mc_mc]
  rw [e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [N5_3Fin.exists_holder ho ht hw hρ .left, N5_3Fin.legal_good ho ht] with y h1 h2
  show holderDraw k (tildeWord v.swap ρ) .right ρ (mc y) (mc ⁻¹' A) = _
  rw [holderDraw_congr cT]
  have h3 := holderDraw_flip ho h2 hw hρ h1
  rw [show Side.left.opp = Side.right from rfl] at h3
  rw [h3, Measure.map_apply mm (mm hA)]
  congr 1
  ext c
  show mc (mc c) ∈ A ↔ _
  rw [mc_mc]

end IGBlueprint.Lib.ExtYu
