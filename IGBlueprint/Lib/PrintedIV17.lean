import IGBlueprint.S29Three
import IGBlueprint.Lib.P4K4Rays
import IGBlueprint.Lib.PrintedP4Domain
import IGBlueprint.Lib.PrintedP4Join
import IGBlueprint.Lib.PrintedP4K5Rule
import IGBlueprint.Lib.N27_4FinGate
import IGBlueprint.Lib.N27_5_HelperRule
import IGBlueprint.Lib.PrintedP4CoverDefs

/-!
# IG IV (arXiv 1302.4738), Theorem 1.7: the interaction of two flow lines in the half-plane

`flow_line_interaction_halfPlane_of` proves `InteractionHalfPlane` from `CoverShared`, `MixedCrossOnce` and
`RayLineNoSeparate`; the three are discharged in `PrintedIV17Holds`. `ae_cover` of `P4K4Rays` and the two
rules on it are repeated with `CoverShared` as a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Assembly

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.P4K4
open IGBlueprint.PrintedIV.Domain
open IGBlueprint.Lib.N27_3 (startField)

/-- An interior line and a line from the real line cross at most once. -/
def MixedCrossOnce : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ), flowing k → ∀ (b : Steps), b.valid →
    ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (γ : Ω → Ray), RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
    ∀ (X : Ω → Curve), BoundaryLine k b x φ P h X →
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1

/-- An interior line and a line from the real line of one angle do not separate after a shared stretch. -/
def RayLineNoSeparate : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (z : ℂ), flowing k → ∀ (b : Steps), b.valid →
    ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (γ : Ω → Ray), RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
    ∀ (X : Ω → Curve), BoundaryLine k b x θ P h X →
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k θ (X ω)
      ∀ s₀ s₁ t₀ t₁ : ℝ, s₀ < s₁ → t₀ < t₁ → s₁ ∈ A.I → t₀ ∈ B.I → t₁ ∈ B.I →
        A.piece s₀ s₁ = B.piece t₀ t₁ →
        (∀ S ∈ A.I, s₁ < S → ∃ T ∈ B.I, t₁ < T ∧ A.piece s₀ S = B.piece t₀ T) ∧
        (∀ T ∈ B.I, t₁ < T → (∀ q ∈ Icc t₁ T, B.pos q ∈ H) →
          ∃ S ∈ A.I, s₁ < S ∧ A.piece s₀ S = B.piece t₀ T)

/-! ### The rules at fresh points, from the covering statement -/
/-- **Near a fresh point of the half-plane the boundary line is covered by a ray which is fresh there.** -/
theorem cover_of (hC : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) (d : ℕ → ℂ) (hd : denseList hWin d) :
    ∀ᵐ ω ∂P, let B := boundaryPassage k φ (X ω)
      IsPath B ∧ ∀ t, B.fresh t → B.pos t ∈ H → ∃ i τ,
        let C := Passage.ray hWin (d i) (halfRay k φ b (d i) (h ω)) k φ
        C.fresh τ ∧ Twin B C t τ := by
  have hprob : IsProbabilityMeasure b.law := isProb_law hlaw
  have hline : ∀ᵐ ω ∂P, X ω = b.line k x φ (h ω) := by
    obtain ⟨-, η, ζ, hF, hX'⟩ := hX
    filter_upwards [hX', IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hF] with ω h1 h2
    rw [h1, h2]
  have pull : ∀ p : HField → Prop, (∀ᵐ g ∂b.law, p g) → ∀ᵐ ω ∂P, p (h ω) := fun p hp =>
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hp)
  have h1 := pull _ (hC k x φ b d hk hb hr hd)
  have h2 := pull _ (ae_line_sample hk hb hr)
  have hγ : ∀ i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) φ h
      (fun ω => halfRay k φ b (d i) (h ω)) := fun i =>
    half_sample hk hb hlaw (hd.1 (mem_range_self i))
  have h3 : ∀ᵐ ω ∂P, ∀ i, Fine (around hWin (d i)) (halfRay k φ b (d i) (h ω)) := ae_all_iff.2 fun i =>
    ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
      (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) (hγ i)
  have h4 := ae_all_iff.2 fun i =>
    IGBlueprint.PrintedIV.cover_heights P k x φ φ (d i) hk b hb h hh hlaw _ (hγ i) X hX
  filter_upwards [hline, h1, h2, h3, h4] with ω e1 c1 ride fine heights
  intro B
  obtain ⟨τ, R⟩ := ride
  have hBe : boundaryPassage k φ (b.line k x φ (h ω)) = B := by rw [← e1]
  rw [hBe] at R
  set a := sampleStage (k, b.word k x φ, IGBlueprint.Lib.N27_3.startField k x φ (h ω)) with ha
  set Γ : ℝ≥0 → ℂ := fun t => a.η t + x with hΓ
  have pB : IsPath B := isPath_line R
  refine ⟨pB, fun t hfr hH => ?_⟩
  have htI : t ∈ Ioo (0 : ℝ) 1 := R.I ▸ hfr.2.1.1
  have htI' : t ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self htI
  set T := τ t with hTdef
  have hT0 : 0 < T := R.zero ▸ R.mono ⟨le_rfl, one_pos⟩ htI' htI.1
  have hBT : B.pos t = Γ T := R.pos t htI'
  have im_add : ∀ w : ℂ, (w + (x : ℂ)) ∈ H ↔ w ∈ H := fun w => by
    show 0 < (w + (x : ℂ)).im ↔ 0 < w.im; simp
  set S : Set ℝ≥0 := {r | (r : ℝ≥0∞) < a.life} ∩ Γ ⁻¹' H with hS
  have hSo : IsOpen S := R.path.isOpen_inter_preimage (isOpen_lt ENNReal.continuous_coe continuous_const)
    (isOpen_lt continuous_const Complex.continuous_im)
  have hTS : T ∈ S := ⟨R.lt t htI', show Γ T ∈ H by rw [← hBT]; exact hH⟩
  obtain ⟨l, u', hlT, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hT0⟩ (exists_gt T)).1 (hSo.mem_nhds hTS)
  obtain ⟨r, hlr, hrT⟩ := exists_between hlT.1
  obtain ⟨v, hTv, hvu⟩ := exists_between hlT.2
  obtain ⟨u, hru, huT⟩ := exists_between hrT
  have hrv : Icc r v ⊆ S := fun q hq => hsub ⟨hlr.trans_le hq.1, hq.2.trans_lt hvu⟩
  have hvS : v ∈ S := hrv (right_mem_Icc.2 (hrT.le.trans hTv.le))
  have hrS : r ∈ S := hrv (left_mem_Icc.2 (hrT.le.trans hTv.le))
  have hinj : ∀ q q' : ℝ≥0, q ≤ v → q' ≤ v → Γ q = Γ q' → q = q' := fun q q' hq hq' he =>
    R.inj ((ENNReal.coe_le_coe.2 hq).trans_lt hvS.1) ((ENNReal.coe_le_coe.2 hq').trans_lt hvS.1) he
  have hne : Γ r ≠ Γ T := fun he => hrT.ne (hinj r T (hrT.le.trans hTv.le) hTv.le he)
  set ρ := dist (Γ r) (Γ T) / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (dist_pos.2 hne)
  have hO : ball (Γ r) ρ ∈ 𝓝 (a.η r + (x : ℂ)) := ball_mem_nhds _ hρ0
  have himg : a.η '' Icc r v ⊆ H := by rintro _ ⟨q, hq, rfl⟩; exact (im_add _).1 (hrv hq).2
  obtain ⟨i, s, hs, clk, t₁, t₂, h12, hCI, hCO, hmono, hcont, k1, k2, hpos⟩ :=
    c1 r u v hru (huT.trans hTv) hvS.1 himg _ hO
  set C := Passage.ray hWin (d i) (halfRay k φ b (d i) (h ω)) k φ with hC
  have pC : IsPath C := (fine i).isPath
  have hsT : (clk t₁ : ℝ) < (T : ℝ) := by rw [k1]; exact_mod_cast hs.2.trans huT
  have hTv' : (T : ℝ) < clk t₂ := by rw [k2]; exact_mod_cast hTv
  obtain ⟨τ', hτ', hclk⟩ := intermediate_value_Ioo h12.le hcont ⟨hsT, hTv'⟩
  have hτ'12 : τ' ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hτ'
  have hsub12 : Icc t₁ t₂ ⊆ C.I := Icc_subset_Iic_self.trans hCI
  have hτ'I : τ' ∈ C.I := hsub12 hτ'12
  have hCT : C.pos τ' = Γ T := by
    rw [hpos τ' hτ'12, hclk, Real.toNNReal_coe]
  have hrange : ∀ m ∈ Icc t₁ t₂, (r : ℝ) < clk m ∧ clk m ≤ v := fun m hm => by
    have m1 := hmono.monotoneOn (left_mem_Icc.2 h12.le) hm hm.1
    have m2 := hmono.monotoneOn hm (right_mem_Icc.2 h12.le) hm.2
    rw [k1] at m1
    rw [k2] at m2
    exact ⟨lt_of_lt_of_le (by exact_mod_cast hs.1) m1, m2⟩
  have hfreshC : C.fresh τ' := by
    refine ⟨pC.arc τ' hτ'I, ⟨hτ'I, le_refl τ'⟩, fun N hN hmem => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    set K := Icc t₁ τ' \ ball τ' δ with hK
    have hKc : IsCompact K := isCompact_Icc.diff isOpen_ball
    have hK12 : K ⊆ Icc t₁ t₂ := sdiff_subset.trans (Icc_subset_Icc_right hτ'.2.le)
    have hKi : IsClosed (C.pos '' K) := (hKc.image_of_continuousOn (pC.cont.mono (hK12.trans hsub12))).isClosed
    have hsplit : C.pos '' ((C.I ∩ Iic τ') \ N) ⊆ closedBall (Γ r) ρ ∪ C.pos '' K := by
      rintro _ ⟨m, ⟨⟨-, hm⟩, hmN⟩, rfl⟩
      rcases le_total m t₁ with hm1 | hm1
      · exact Or.inl (ball_subset_closedBall (hCO m hm1))
      · exact Or.inr ⟨m, ⟨⟨hm1, hm⟩, fun hc => hmN (hball hc)⟩, rfl⟩
    rcases closure_minimal hsplit (isClosed_closedBall.union hKi) hmem with hc | ⟨m, hm, he⟩
    · rw [hCT, mem_closedBall, dist_comm] at hc
      have := dist_pos.2 hne
      rw [hρ] at hc
      linarith
    · have hm12 := hK12 hm
      rw [hCT, hpos m hm12] at he
      have hmv : (clk m).toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 (hrange m hm12).2
      have h5 : (clk m).toNNReal = T := hinj _ _ hmv hTv.le he
      have h6 : clk m = clk τ' := by
        rw [hclk, ← h5, Real.coe_toNNReal _ (le_trans r.2 (hrange m hm12).1.le)]
      have h7 : m = τ' := hmono.injOn hm12 hτ'12 h6
      exact hm.2 (h7 ▸ mem_ball_self hδ)
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_between hτ'.1
  obtain ⟨m₂, hm₂, hm₂'⟩ := exists_between hτ'.2
  have h1m : m₁ ∈ Icc t₁ t₂ := ⟨hm₁.le, (hm₁'.trans hτ'.2).le⟩
  have h2m : m₂ ∈ Icc t₁ t₂ := ⟨(hτ'.1.trans hm₂).le, hm₂'.le⟩
  have hm12 : m₁ < m₂ := hm₁'.trans hm₂
  have hsubm : Icc m₁ m₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc h1m.1 h2m.2
  have htime : ∀ m ∈ Icc t₁ t₂, ((clk m).toNNReal : ℝ≥0∞) < a.life ∧ ((clk m).toNNReal : ℝ) = clk m :=
    fun m hm => ⟨(ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (hrange m hm).2)).trans_lt hvS.1,
      Real.coe_toNNReal _ (le_trans r.2 (hrange m hm).1.le)⟩
  obtain ⟨d₁, hd₁, e₁⟩ := R.surj _ (htime m₁ h1m).1
  obtain ⟨d₂, hd₂, e₂⟩ := R.surj _ (htime m₂ h2m).1
  have hposd : ∀ (m : ℝ) (q : ℝ), m ∈ Icc t₁ t₂ → q ∈ Ico (0 : ℝ) 1 → τ q = (clk m).toNNReal → 0 < q := by
    intro m q hm hq he
    refine lt_of_le_of_ne hq.1 fun h0 => ?_
    rw [← h0, R.zero] at he
    have := (htime m hm).2
    rw [← he, NNReal.coe_zero] at this
    exact (lt_of_le_of_lt r.2 (hrange m hm).1).ne this
  have hd₁0 := hposd m₁ d₁ h1m hd₁ e₁
  have hd₂0 := hposd m₂ d₂ h2m hd₂ e₂
  have hlt_of : ∀ p q : ℝ, p ∈ Ico (0 : ℝ) 1 → q ∈ Ico (0 : ℝ) 1 → (τ p : ℝ) < τ q → p < q := fun p q hp hq hpq =>
    (R.mono.lt_iff_lt hp hq).1 (NNReal.coe_lt_coe.1 hpq)
  have hd₁t : d₁ < t := hlt_of _ _ hd₁ htI' (by
    rw [e₁, (htime m₁ h1m).2, ← hTdef, ← hclk]; exact hmono h1m hτ'12 hm₁')
  have htd₂ : t < d₂ := hlt_of _ _ htI' hd₂ (by
    rw [e₂, (htime m₂ h2m).2, ← hTdef, ← hclk]; exact hmono hτ'12 h2m hm₂)
  have hd12 : d₁ < d₂ := hd₁t.trans htd₂
  have hdI : Icc d₁ d₂ ⊆ Ico (0 : ℝ) 1 := fun q hq => ⟨hd₁.1.trans hq.1, hq.2.trans_lt hd₂.2⟩
  have hdI' : Icc d₁ d₂ ⊆ Ioo (0 : ℝ) 1 := fun q hq => ⟨hd₁0.trans_le hq.1, hq.2.trans_lt hd₂.2⟩
  let F : Icc d₁ d₂ → ℝ≥0 := fun q => τ q
  have hFc : Continuous F := (R.cont.mono hdI).domRestrict
  have hFi : Function.Injective F := fun p q hpq =>
    Subtype.ext (R.mono.injOn (hdI p.2) (hdI q.2) hpq)
  have hF := (hFc.isClosedEmbedding hFi).isEmbedding
  have hex : ∀ m : Icc m₁ m₂, ∃ q : Icc d₁ d₂, F q = (clk m).toNNReal := by
    intro m
    have hmem : (clk m).toNNReal ∈ Icc (τ d₁) (τ d₂) := by
      rw [e₁, e₂]
      exact ⟨Real.toNNReal_le_toNNReal (hmono.monotoneOn h1m (hsubm m.2) m.2.1),
        Real.toNNReal_le_toNNReal (hmono.monotoneOn (hsubm m.2) h2m m.2.2)⟩
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hd12.le (R.cont.mono hdI) hmem
    exact ⟨⟨q, hq⟩, he⟩
  choose G hG using hex
  have hGc : Continuous G := by
    refine hF.continuous_iff.2 ?_
    rw [show F ∘ G = fun m : Icc m₁ m₂ => (clk m).toNNReal from funext hG]
    exact continuous_real_toNNReal.comp (hcont.mono hsubm).domRestrict
  set ψ : ℝ → ℝ := IccExtend hm12.le (fun m => (G m : ℝ)) with hψ
  have hψm : ∀ m ∈ Icc m₁ m₂, ψ m ∈ Icc d₁ d₂ ∧ τ (ψ m) = (clk m).toNNReal := fun m hm => by
    have : ψ m = G ⟨m, hm⟩ := IccExtend_of_mem hm12.le _ hm
    rw [this]
    exact ⟨(G ⟨m, hm⟩).2, hG ⟨m, hm⟩⟩
  have hψr : ∀ m ∈ Icc m₁ m₂, (τ (ψ m) : ℝ) = clk m := fun m hm => by
    rw [(hψm m hm).2, (htime m (hsubm hm)).2]
  have hψmono : StrictMonoOn ψ (Icc m₁ m₂) := fun p hp q hq hpq =>
    hlt_of _ _ (hdI (hψm p hp).1) (hdI (hψm q hq).1) (by
      rw [hψr p hp, hψr q hq]; exact hmono (hsubm hp) (hsubm hq) hpq)
  have hψc : ContinuousOn ψ (Icc m₁ m₂) := ((continuous_subtype_val.comp hGc).Icc_extend').continuousOn
  have hψeq : ∀ m ∈ Icc m₁ m₂, ∀ q ∈ Icc d₁ d₂, τ q = (clk m).toNNReal → ψ m = q := fun m hm q hq he =>
    R.mono.injOn (hdI (hψm m hm).1) (hdI hq) ((hψm m hm).2.trans he.symm)
  have hψl : ψ m₁ = d₁ := hψeq m₁ (left_mem_Icc.2 hm12.le) d₁ (left_mem_Icc.2 hd12.le) e₁
  have hψr' : ψ m₂ = d₂ := hψeq m₂ (right_mem_Icc.2 hm12.le) d₂ (right_mem_Icc.2 hd12.le) e₂
  have hψp : ∀ m ∈ Icc m₁ m₂, B.pos (ψ m) = C.pos m := fun m hm => by
    rw [R.pos _ (hdI (hψm m hm).1), (hψm m hm).2, hpos m (hsubm hm)]
  have hcorr : IGBlueprint.Lib.N27_3.Corr C B m₁ m₂ d₁ d₂ ψ := by
    refine ⟨hψmono, hψc, hψl, hψr', ?_, fun m hm => (hψp m hm).symm⟩
    have := intermediate_value_Icc hm12.le hψc
    rwa [hψl, hψr'] at this
  have hCc : ContinuousOn C.pos (Icc m₁ m₂) := pC.cont.mono (hsubm.trans hsub12)
  have hBc : ContinuousOn B.pos (Icc d₁ d₂) := R.posCont.mono hdI
  have hpiece := IGBlueprint.Lib.N27_3.piece_eq_of_corr hm12 hd12 hcorr hCc hBc
  have hBI : Icc d₁ d₂ ⊆ B.I := by rw [R.I]; exact hdI'
  have hBH : ∀ q ∈ Icc d₁ d₂, B.pos q ∈ H := fun q hq => by
    rw [R.pos q (hdI hq)]
    have q1 := R.mono.monotoneOn hd₁ (hdI hq) hq.1
    have q2 := R.mono.monotoneOn (hdI hq) hd₂ hq.2
    refine (hrv ⟨?_, ?_⟩).2
    · rw [e₁] at q1
      exact le_trans (Real.le_toNNReal_iff_coe_le (le_trans r.2 (hrange m₁ h1m).1.le) |>.2 (hrange m₁ h1m).1.le) q1
    · rw [e₂] at q2
      exact q2.trans (Real.toNNReal_le_iff_le_coe.2 (hrange m₂ h2m).2)
  have hag := heights i m₁ m₂ d₁ d₂ hm12 hd12 (hsubm.trans hsub12) hBI hBH hpiece
  have htr := track_of_fol (k := k) hag (p := m₁) (q := m₂) (σ := ψ) ⟨hψc, hψmono, hψp⟩ Subset.rfl
    (fun m hm => (hψm m hm).1)
  have ho : C.offset = B.offset := by
    rw [← hBe]
    show -φ * chi k - ((0 : ℤ) : ℝ) * _ = -φ * chi k
    rw [Int.cast_zero, zero_mul, sub_zero]
  have hτ'm : τ' ∈ Ioo m₁ m₂ := ⟨hm₁', hm₂⟩
  have htwin := Twin.ofInterior (IGBlueprint.Lib.N27_1.Q025.Items.chi_ne_zero_of_flowing hk) htr ho hτ'm pC pB
    (hsubm.trans hsub12) (fun m hm => hBI (hψm m hm).1)
  have hψt : ψ τ' = t := by
    refine hψeq τ' (Ioo_subset_Icc_self hτ'm) t ⟨hd₁t.le, htd₂.le⟩ ?_
    rw [← hTdef, hclk, Real.toNNReal_coe]
  rw [hψt] at htwin
  exact ⟨i, τ', hfreshC, htwin.symm⟩

/-- The ray and the line of one field: the rule in both orders at every fresh common point of the half-plane. -/
theorem ruleAt_ray_line_of (hC : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      ∀ s t, A.freshAt B s t → A.pos s ∈ H → RuleAt k A B s t ∧ RuleAt k B A t s := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  have hγ' : ∀ i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) φ h
      (fun ω => halfRay k φ b (d i) (h ω)) := fun i =>
    half_sample hk hb hlaw (hd.1 (mem_range_self i))
  have h1 := ae_all_iff.2 fun i => rays_rule P k θ φ z (d i) hk b hb h hlaw γ _ hγ (hγ' i)
  have h2 := ae_all_iff.2 fun i => rays_rule P k φ θ (d i) z hk b hb h hlaw _ γ (hγ' i) hγ
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  filter_upwards [cover_of hC P k x φ hk b hb hr h hh hlaw X hX d hd, h1, h2, hF] with ω cov r1 r2 fa0
  intro A B s t hfr hH
  obtain ⟨pB, cov⟩ := cov
  have pA : IsPath A := (show Fine (around hWin z) (γ ω) from fa0).isPath
  obtain ⟨i, τ, hC, tw⟩ := cov t hfr.2.1 (hfr.2.2 ▸ hH)
  have hsI : s ∈ A.I := hfr.1.2.1.1
  have hCp := tw.pos
  have q1 := r1 i s τ ⟨hfr.1, hC, hfr.2.2.trans hCp.symm⟩ hH
  have q2 := r2 i τ s ⟨hC, hfr.1, hCp.trans hfr.2.2.symm⟩ (hCp.trans hfr.2.2.symm ▸ hH)
  exact ⟨RuleAt.tr (twin_refl pA hsI) tw q1, RuleAt.tr tw (twin_refl pA hsI) q2⟩

/-- Two boundary lines of one field: the rule at every fresh common point of the half-plane. -/
theorem ruleAt_line_line_of (hC : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, let A := boundaryPassage k θ (X ω)
      let B := boundaryPassage k φ (Y ω)
      ∀ s t, A.freshAt B s t → A.pos s ∈ H → RuleAt k A B s t := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  have hγ : ∀ (ψ : ℝ) i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) ψ h
      (fun ω => halfRay k ψ b (d i) (h ω)) := fun ψ i =>
    half_sample hk hb hlaw (hd.1 (mem_range_self i))
  have h1 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    rays_rule P k θ φ (d i) (d j) hk b hb h hlaw _ _ (hγ θ i) (hγ φ j)
  filter_upwards [cover_of hC P k x θ hk b hb hrx h hh hlaw X hX d hd,
    cover_of hC P k y φ hk b hb hry h hh hlaw Y hY d hd, h1] with ω covA covB r1
  intro A B s t hfr hH
  obtain ⟨-, covA⟩ := covA
  obtain ⟨-, covB⟩ := covB
  obtain ⟨i, σ, hC, tw⟩ := covA s hfr.1 hH
  obtain ⟨j, τ, hD, tw'⟩ := covB t hfr.2.1 (hfr.2.2 ▸ hH)
  have e : _ = _ := tw.pos.trans (hfr.2.2.trans tw'.pos.symm)
  have q1 := r1 i j σ τ ⟨hC, hD, e⟩ (tw.pos.symm ▸ hH)
  exact RuleAt.tr tw tw' q1

/-! ### Assembly -/

/-- At a first contact the second line has not come along the first one. -/
theorem not_sameIn_of_firstAt {a b : Passage} (pa : IsPath a) (pb : IsPath b) {T s t : ℝ}
    (h : a.firstAt b T s t) : ¬ a.sameIn b s t := by
  obtain ⟨-, hsT, hiso, hfr, -, hdis⟩ := h
  rintro ⟨u, hu, v, hv, hus, hvt, he⟩
  have hau : Icc u s ⊆ a.I := pa.ord.out hu hiso.2.1.1
  have hbv : Icc v t ⊆ b.I := pb.ord.out hv hfr.2.1.1
  have h1 := IGBlueprint.Lib.N27_4Fin.trace_piece hus (pa.cont.mono hau)
  have h2 := IGBlueprint.Lib.N27_4Fin.trace_piece hvt (pb.cont.mono hbv)
  rw [he, h2] at h1
  obtain ⟨r, hvr, hrt⟩ := exists_between hvt
  have hr : pt (b.pos r) ∈ pt '' (a.pos '' Icc u s) :=
    h1 ▸ mem_image_of_mem _ (mem_image_of_mem _ ⟨hvr.le, hrt.le⟩)
  obtain ⟨w, ⟨q, hq, rfl⟩, hw⟩ := hr
  exact Set.disjoint_left.1 hdis ⟨r, ⟨hbv ⟨hvr.le, hrt.le⟩, hrt⟩, rfl⟩
    ⟨q, ⟨hau hq, hq.2.trans hsT.le⟩, OnePoint.coe_injective hw⟩

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} {b : Steps}
  {h : Ω → HField} {s₁ s₂ : Start} {θ₁ θ₂ : ℝ} {A B : Ω → Passage}
  (hk : flowing k) (hb : b.valid) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
  (hlaw : HasLawOn P h b.law) (hA : IsLine k b P h s₁ θ₁ A) (hB : IsLine k b P h s₂ θ₂ B)
include hk hb hh hlaw hA hB

omit hB in
/-- Every line, from inside or from the real line, has a local arc at each of its times. -/
theorem ae_isPath_line (hC : CoverShared) : ∀ᵐ ω ∂P, IsPath (A ω) := by
  cases s₁ with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
      (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
      (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
    filter_upwards [hF] with ω h1
    exact (show Fine (around hWin z) (γ ω) from h1).isPath
  | bdry x =>
    obtain ⟨hr, X, hX, rfl⟩ := hA
    obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
    filter_upwards [cover_of hC P k x θ₁ hk b hb hr h hh hlaw X hX d hd] with ω h1
    exact h1.1

omit hh [IsProbabilityMeasure P] in
/-- Two interior lines: the rule at every common point. -/
theorem ae_paired :
    ∀ᵐ ω ∂P, s₁.isInner → s₂.isInner → ∀ s t, (A ω).pairedAt (B ω) s t → Meets k (A ω) (B ω) s t := by
  cases s₁ with
  | bdry x => exact Eventually.of_forall fun _ hi => hi.elim
  | inner z => ?_
  cases s₂ with
  | bdry y => exact Eventually.of_forall fun _ _ hi => hi.elim
  | inner w => ?_
  obtain ⟨⟨γ, hγ, rfl⟩, δ, hδ, rfl⟩ := And.intro hA hB
  have hs : ∀ i : Fin 2, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (![z, w] i)
      (![θ₁, θ₂] i) h fun ω => ![γ ω, δ ω] i := fun i => by
    fin_cases i
    exacts [hγ, hδ]
  have h1 := two_ray_rule (P := P) (k := k) (U := hWin) (m := b.mean) hk ![z, w] ![θ₁, θ₂]
    IGBlueprint.Lib.N6_4Fin.greenian_hWin IGBlueprint.Lib.N25_6Fin.hWin_ne_top
    IGBlueprint.Lib.N4_1.isConnected_H (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb).1
    (h := h) (γ := fun ω => ![γ ω, δ ω]) (by exact hlaw) hs
  filter_upwards [h1] with ω h2 _ _ s t hp
  have h3 := (h2 s t hp).1
  exact ⟨h3.1, h3.2.1⟩

/-- The rule at every fresh common point of the half-plane, for all four pairs of starts. -/
theorem ae_fresh (hC : CoverShared) :
    ∀ᵐ ω ∂P, ∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t := by
  cases s₁ with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [ae_paired (s₁ := .inner z) (s₂ := .inner w) hk hb hlaw ⟨γ, hγ, rfl⟩
        ⟨δ, hδ, rfl⟩] with ω h1 s t hf _
      exact h1 trivial trivial s t ⟨hf.1.1, hf.2.1.1, hf.2.2⟩
    | bdry y =>
      obtain ⟨hr, Y, hY, rfl⟩ := hB
      filter_upwards [ruleAt_ray_line_of hC P k y θ₁ θ₂ z hk b hb hr h hh hlaw γ hγ Y hY] with ω h1 s t hf hH
      exact (h1 s t hf hH).1
  | bdry x =>
    obtain ⟨hr, X, hX, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [ruleAt_ray_line_of hC P k x θ₂ θ₁ w hk b hb hr h hh hlaw δ hδ X hX] with ω h1 s t hf hH
      exact (h1 t s ⟨hf.2.1, hf.1, hf.2.2.symm⟩ (hf.2.2 ▸ hH)).2
    | bdry y =>
      obtain ⟨hr', Y, hY, rfl⟩ := hB
      filter_upwards [ruleAt_line_line_of hC P k x y θ₁ θ₂ hk b hb hr hr' h hh hlaw X hX Y hY]
        with ω h1 s t hf hH
      exact h1 s t hf hH

/-- At most one crossing if one of the two lines starts inside. -/
theorem ae_cross (hM : MixedCrossOnce) :
    ∀ᵐ ω ∂P, s₁.isInner ∨ s₂.isInner → ((A ω).crossPairs (B ω)).encard ≤ 1 := by
  cases s₁ with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      have hg : SameField (Background.proper hWin b.mean) k P ![z, w] ![θ₁, θ₂] h
          (fun ω => ![γ ω, δ ω]) := by
        refine ⟨hk, IGBlueprint.Lib.N43_1Fin.half_fits hb, inferInstance, by rw [proper_law]; exact hlaw,
          fun i => ?_⟩
        fin_cases i
        exacts [hγ, hδ]
      filter_upwards [n29_11 (Background.proper hWin b.mean) k P ![z, w] ![θ₁, θ₂] h _ hg] with ω h1 _
      exact h1
    | bdry y =>
      obtain ⟨-, Y, hY, rfl⟩ := hB
      filter_upwards [hM P k y θ₁ θ₂ z hk b hb h hh hlaw γ hγ Y hY] with ω h1 _
      exact h1.1
  | bdry x =>
    obtain ⟨-, X, hX, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [hM P k x θ₂ θ₁ w hk b hb h hh hlaw δ hδ X hX] with ω h1 _
      exact h1.2
    | bdry y => exact Eventually.of_forall fun _ hi => (hi.elim id id).elim

/-- One angle, one of the two lines from inside: a shared stretch is not left. -/
theorem ae_stays (hN : RayLineNoSeparate) :
    ∀ᵐ ω ∂P, θ₁ = θ₂ → s₁.isInner ∨ s₂.isInner →
      ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I → v₀ ∈ (B ω).I →
        v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
        ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
          ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V := by
  by_cases hθ : θ₁ = θ₂
  swap
  · exact Eventually.of_forall fun _ e => absurd e hθ
  subst hθ
  cases s₁ with
  | inner z =>
    obtain ⟨γ, hγ, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [rays_no_separate P k θ₁ z w hk b hb h hh hlaw γ δ hγ hδ]
        with ω h1 _ _ u₀ u₁ v₀ v₁ hu hv _ hu1 _ hv1 he U hU hlt _
      exact (h1 u₀ u₁ v₀ v₁ hu hv hu1 hv1 he).1 U hU hlt
    | bdry y =>
      obtain ⟨-, Y, hY, rfl⟩ := hB
      filter_upwards [hN P k y θ₁ z hk b hb h hh hlaw γ hγ Y hY]
        with ω h1 _ _ u₀ u₁ v₀ v₁ hu hv _ hu1 hv0 hv1 he U hU hlt _
      exact (h1 u₀ u₁ v₀ v₁ hu hv hu1 hv0 hv1 he).1 U hU hlt
  | bdry x =>
    obtain ⟨-, X, hX, rfl⟩ := hA
    cases s₂ with
    | inner w =>
      obtain ⟨δ, hδ, rfl⟩ := hB
      filter_upwards [hN P k x θ₁ w hk b hb h hh hlaw δ hδ X hX]
        with ω h1 _ _ u₀ u₁ v₀ v₁ hu hv hu0 hu1 _ hv1 he U hU hlt hH
      obtain ⟨V, hV, hVlt, e⟩ := (h1 v₀ v₁ u₀ u₁ hv hu hv1 hu0 hu1 he.symm).2 U hU hlt hH
      exact ⟨V, hV, hVlt, e.symm⟩
    | bdry y => exact Eventually.of_forall fun _ _ hi => (hi.elim id id).elim

end

/-- **Theorem 1.7, interaction, in the half-plane**, from the covering statement and the two statements on a
ray and a boundary line. -/
theorem flow_line_interaction_halfPlane_of (hC : CoverShared) (hM : MixedCrossOnce)
    (hN : RayLineNoSeparate) : InteractionHalfPlane := by
  intro Ω _ P _ k hk b hb h hh hlaw s₁ s₂ θ₁ θ₂ A B hA hB
  filter_upwards [ae_fresh hk hb hh hlaw hA hB hC, ae_isPath_line hk hb hh hlaw hA hC,
    ae_isPath_line hk hb hh hlaw hB hC, ae_cross hk hb hh hlaw hA hB hM, ae_stays hk hb hh hlaw hA hB hN,
    ae_paired hk hb hlaw hA hB] with ω f1 pa pb c1 s1 p1
  refine ⟨fun T s t h1 hH => ?_, f1, p1, c1, s1⟩
  have h2 := IGBlueprint.Lib.N27_5.freshAt_of_firstAt h1
  exact (f1 s t h2 hH).2 (not_sameIn_of_firstAt pa pb h1)

end IGBlueprint.PrintedIV.Assembly
