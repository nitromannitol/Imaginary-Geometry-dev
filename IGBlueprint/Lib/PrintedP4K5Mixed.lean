import IGBlueprint.Lib.P4K4Rays
import IGBlueprint.Lib.PrintedP4K5Germ
import IGBlueprint.Lib.PrintedP4K5Rule
import IGBlueprint.Lib.PrintedP4K5Line
import IGBlueprint.Lib.PrintedP4Still
import IGBlueprint.Lib.N7_4FinYCD

/-!
An interior ray and a boundary line cross at most once, given the covering of the line by rays.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
  IGBlueprint.Lib.P4K4
open IGBlueprint.Lib.N27_3 (startField)

/-- The covering of a boundary line by rays from a dense start, taken here as an assumption. -/
def CoverShared : Prop :=
  ∀ (k x θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k x θ).ready) (hz : denseList hWin z),
    ∀ᵐ h ∂b.law, let a := sampleStage (k, b.word k x θ, startField k x θ h)
      ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < a.life →
      a.η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 (a.η r + (x : ℂ)),
      ∃ i, ∃ s ∈ Ioo r u, ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        Iic t₂ ⊆ (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).I ∧
        (∀ t ≤ t₁, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t ∈ O) ∧
        StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
          = a.η (clk t).toNNReal + (x : ℂ)

/-- **Near a fresh point of the half-plane the boundary line is covered by a ray which is fresh there.** -/
theorem ae_cover_of (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X)
    (d : ℕ → ℂ) (hd : denseList hWin d) :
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
  have h1 := pull _ (hcov k x φ b d hk hb hr hd)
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
    show 0 < (w + (x : ℂ)).im ↔ 0 < w.im
    simp
  -- a stretch of the line about the point stays in the half-plane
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
  have himg : a.η '' Icc r v ⊆ H := by
    rintro _ ⟨q, hq, rfl⟩
    exact (im_add _).1 (hrv hq).2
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
  -- the times of the clock stay between the start and the end of the stretch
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
  -- the two clocks, on a stretch about the point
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
  -- the clock of the line, inverted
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

/-- The rule in both orders at every common point of the half-plane of an interior ray and a boundary
line, also at the later visits of the ray. -/
theorem rule_ray_line_all (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      ∀ s t, A.pairedAt B s t → A.pos s ∈ H → s ∈ A.I → t ∈ B.I →
        RuleAt k A B s t ∧ RuleAt k B A t s := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  have hγ' : ∀ i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) φ h
      (fun ω => halfRay k φ b (d i) (h ω)) := fun i =>
    half_sample hk hb hlaw (hd.1 (mem_range_self i))
  obtain ⟨hHG, hHt, hHc, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
  have hm : Harmonic (points hWin) b.mean := (IGBlueprint.Lib.N25_6Fin.mean_spec hb).1
  have hprob : IsProbabilityMeasure b.law := isProb_law hlaw
  have h1 := ae_all_iff.2 fun i => two_ray_rule (U := hWin) (m := b.mean) (P := P) (k := k) hk
    ![z, d i] ![θ, φ] hHG hHt hHc hm (h := h) (γ := fun ω => ![γ ω, halfRay k φ b (d i) (h ω)])
    hlaw
    (fun j => by fin_cases j; exacts [hγ, hγ' i])
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  have hline : ∀ᵐ ω ∂P, X ω = b.line k x φ (h ω) := by
    obtain ⟨-, η, ζ, hFl, hX'⟩ := hX
    filter_upwards [hX', IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hFl] with ω e1 e2
    rw [e1, e2]
  have h2 := ae_of_ae_map (μ := P) hlaw.1 (hlaw.2.symm ▸ ae_line_sample (x := x) (θ := φ) hk hb hr)
  filter_upwards [ae_cover_of hcov P k x φ hk b hb hr h hh hlaw X hX d hd, h1, hF, hline, h2]
    with ω cov r1 fa0 e1 ride
  intro A B s t hp hH hsI htI
  obtain ⟨pB, cov⟩ := cov
  have pA : IsPath A := (show Fine (around hWin z) (γ ω) from fa0).isPath
  have hfr : B.fresh t := by
    obtain ⟨τ, R⟩ := ride
    have hBe : boundaryPassage k φ (b.line k x φ (h ω)) = B := by rw [← e1]
    rw [hBe] at R
    refine ⟨hp.2.1, ⟨htI, mem_Iic.2 le_rfl⟩, fun N hN hmem => ?_⟩
    have ht1 : t < 1 := (R.I ▸ htI : t ∈ Ioo (0 : ℝ) 1).2
    have ht0 : t ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (R.I ▸ htI)
    have hsub : Icc 0 t \ interior N ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1.1, hu.1.2.trans_lt ht1⟩
    have hK : IsCompact (B.pos '' (Icc 0 t \ interior N)) :=
      (isCompact_Icc.diff isOpen_interior).image_of_continuousOn (R.posCont.mono hsub)
    have hmono : B.pos '' ((B.I ∩ Iic t) \ N) ⊆ B.pos '' (Icc 0 t \ interior N) := by
      refine image_mono fun u hu => ⟨⟨?_, hu.1.2⟩, fun h => hu.2 (interior_subset h)⟩
      exact (R.I ▸ hu.1.1 : u ∈ Ioo (0 : ℝ) 1).1.le
    obtain ⟨u, hu, hut⟩ := closure_minimal hmono hK.isClosed hmem
    have hu0 := hsub hu
    have hτ : τ u = τ t := R.inj (R.lt u hu0) (R.lt t ht0)
      (by rw [← R.pos u hu0, ← R.pos t ht0]; exact hut)
    have : u = t := R.mono.injOn hu0 ht0 hτ
    exact hu.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)
  obtain ⟨i, τ, hC, tw⟩ := cov t hfr (hp.2.2 ▸ hH)
  have hCp := tw.pos
  have q := r1 i s τ ⟨hp.1, hC.1, hp.2.2.trans hCp.symm⟩
  exact ⟨RuleAt.tr (twin_refl pA hsI) tw ⟨q.1.1, q.1.2.1⟩,
    RuleAt.tr tw (twin_refl pA hsI) ⟨q.2.1, q.2.2.1⟩⟩

/-- The path facts of a boundary line which moves, with injectivity up to and including its end. -/
theorem ae_simple_line {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x φ : ℝ)
    [IsProbabilityMeasure b.law] (hw : (b.word k x φ).ready) :
    ∀ᵐ g ∂b.law, ∃ f β, LogLineOf (boundaryPassage k φ (b.line k x φ g)) x f β ∧
      IsPath (boundaryPassage k φ (b.line k x φ g)) := by
  obtain ⟨Γ, ζ, hF⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := φ)
    (IGBlueprint.Lib.N27_4Fin.gff_law hb)
  obtain ⟨h', X, -, -, -, -, hlaw, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have hinj := IGBlueprint.Lib.N7_4Fin.ae_inj_ord (k := k) ⟨hk.1, hk.2.le⟩ hw
  rw [← hlaw.2] at hinj
  filter_upwards [ae_of_ae_map hlaw.1 hinj, hae, IGBlueprint.Lib.N28_2P7.ae_path hk hb hw hF]
    with g h1 ⟨_, _, h3, h4, _⟩ ⟨ρ, P⟩
  have hΓ : InjOn (Γ g) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ g} := by
    intro s (hs : (s : ℝ≥0∞) ≤ ζ g) t (ht : (t : ℝ≥0∞) ≤ ζ g) he
    refine h1 (show (s : ℝ≥0∞) ≤ (X g).life from h3.symm ▸ hs)
      (show (t : ℝ≥0∞) ≤ (X g).life from h3.symm ▸ ht) ?_
    rw [h4 s hs, h4 t ht]
    exact congrArg (· - (x : ℂ)) he
  obtain ⟨f, β, hf⟩ := logLine_of_path P hΓ
  exact ⟨f, β, hf, isPath_line P.ride⟩

/-- An interior ray stays in the half-plane. -/
theorem ray_in_H {z : ℂ} {γ : Ray} (fa : Fine (around hWin z) γ) (k θ : ℝ) :
    ∀ s ∈ (Passage.ray hWin z γ k θ).I, (Passage.ray hWin z γ k θ).pos s ∈ H := by
  intro s (hs : s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) γ)
  have h1 := fa.walks.exp_logPath hs (fa.ne_zero hs)
  have h2 := IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (fa.walks.pos_mem hs)
  have h3 : (Passage.ray hWin z γ k θ).pos s
      = Complex.exp (Ray.logPath (around hWin z) γ s) + z := by
    show Complex.exp (deck 0 (Ray.logPath (around hWin z) γ s)) + z = _
    simp [deck]
  rw [h3, h1]
  exact h2

/-- **An interior line and a line from the real line cross at most once** (statement 4d, 1.9), given
the covering of a boundary line by rays from a dense start. -/
theorem mixed_cross_once (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 := by
  have hprob : IsProbabilityMeasure b.law := isProb_law hlaw
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  have hline : ∀ᵐ ω ∂P, X ω = b.line k x φ (h ω) := by
    obtain ⟨-, η, ζ, hFl, hX'⟩ := hX
    filter_upwards [hX', IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hFl] with ω e1 e2
    rw [e1, e2]
  have pull : ∀ p : HField → Prop, (∀ᵐ g ∂b.law, p g) → ∀ᵐ ω ∂P, p (h ω) := fun p hp =>
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hp)
  by_cases hr : (b.word k x φ).ready
  · filter_upwards [rule_ray_line_all hcov P k x θ φ z hk b hb hr h hh hlaw γ hγ X hX, hF, hline,
      pull _ (ae_simple_line hk hb x φ hr)] with ω rule fa0 e1 simple
    intro A B
    have fa : Fine (around hWin z) (γ ω) := fa0
    have eB : boundaryPassage k φ (b.line k x φ (h ω)) = B := by rw [← e1]
    rw [eB] at simple
    obtain ⟨f, β, hf, pB⟩ := simple
    have pA : IsPath A := fa.isPath
    have hH : ∀ s ∈ A.I, A.pos s ∈ H := ray_in_H fa k θ
    have hr' : ∀ u ∈ B.I, ∀ s ∈ A.I, B.pos u = A.pos s → OutRule k B A u s := by
      intro u hu s hs he
      have R := (rule s u ⟨pA.arc s hs, pB.arc u hu, he.symm⟩ (hH s hs) hs hu).2
      exact ⟨fun c => (R.1 c).2, R.2⟩
    obtain ⟨h1, h2⟩ := crossPairs_subsingleton hk hf pB pA hH hr'
    exact ⟨encard_le_one_iff_subsingleton.2 h1, encard_le_one_iff_subsingleton.2 h2⟩
  · filter_upwards [hF, hline, pull _ (line_threshold_still k hk b hb x φ hr)] with ω fa0 e1 still
    intro A B
    have eB : boundaryPassage k φ (b.line k x φ (h ω)) = B := by rw [← e1]
    rw [eB] at still
    have hH : ∀ s ∈ A.I, A.pos s ∈ H := ray_in_H (show Fine (around hWin z) (γ ω) from fa0) k θ
    have mem : ∀ {a : Passage} {s : ℝ}, a.localArc s → s ∈ a.I := by
      rintro a s ⟨d, hd, hsub, -⟩
      exact hsub ⟨by linarith, by linarith⟩
    have no : ∀ s u, ¬ A.pairedAt B s u := fun s u hp =>
      still u (mem hp.2.1) (hp.2.2 ▸ hH s (mem hp.1))
    have h1 : A.crossPairs B = ∅ := eq_empty_of_forall_notMem fun q ⟨_, hp, _⟩ => no _ _ hp
    have h2 : B.crossPairs A = ∅ := eq_empty_of_forall_notMem fun q ⟨_, hp, _⟩ =>
      no q.2 q.1 ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    rw [h1, h2, encard_empty]
    exact ⟨zero_le_one, zero_le_one⟩

end IGBlueprint.PrintedIV
