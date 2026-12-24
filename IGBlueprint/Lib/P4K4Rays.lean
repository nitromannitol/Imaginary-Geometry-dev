import IGBlueprint.Lib.P4K3Cover
import IGBlueprint.Lib.PrintedP4Heights
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2FinRuleB
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N43_2FinNull
import IGBlueprint.Lib.N28_4Simple

/-!
# The rule against a boundary line, read on covering rays

Two interior rays of one field obey the local rule of 27.5 at every fresh common point of the half-plane.  Near a
fresh point of the half-plane a boundary line is covered by an interior ray which is fresh there.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P4K4

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- The rule of two passages at one pair of visits: those which have arrived together are matched on both
sides, the others obey the interaction rule. -/
def RuleAt (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧ (¬ a.sameIn b s t → a.rule b k s t)

theorem points_half : points hWin = H := rfl

theorem isProb_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Steps} {h : Ω → HField} (hlaw : HasLawOn P h b.law) : IsProbabilityMeasure b.law :=
  ⟨by rw [← hlaw.2, Measure.map_apply_of_aemeasurable hlaw.1 MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

theorem proper_law (b : Steps) : (Background.proper hWin b.mean).law = b.law := by
  obtain ⟨-, hHt, -, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
  exact ite_eq_right hHt

/-- The chosen interior ray, read from a field on another probability space. -/
theorem half_sample {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField} (hlaw : HasLawOn P h b.law)
    {z : ℂ} (hz : z ∈ points hWin) :
    RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h (fun ω => halfRay k θ b z (h ω)) := by
  obtain ⟨hFm, hF⟩ := IGBlueprint.Lib.N43_2Fin.version (θ := θ) hk hb (points_half ▸ hz : z ∈ H)
  have he : h =ᵐ[P] hlaw.1.mk h := hlaw.1.ae_eq_mk
  have hJ : P.map (hlaw.1.mk h) = b.law := by rw [← Measure.map_congr he]; exact hlaw.2
  have h1 := raySample_comp (J := P) hlaw.1.measurable_mk hJ hF
  obtain ⟨hzU, hm, hl⟩ := h1
  obtain ⟨-, hHt, -, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
  have hγ : (fun ω => halfRay k θ b z (hlaw.1.mk h ω)) =ᵐ[P] fun ω => halfRay k θ b z (h ω) :=
    he.mono fun ω hω => by dsimp only; rw [hω]
  refine ⟨hzU, hm.congr hγ, ?_⟩
  have hl' := (ite_eq_right hHt ▸ hl : HasLawOn P _ _)
  refine (ite_eq_right hHt).mpr ?_
  have hp : (fun ω => (halfRay k θ b z (hlaw.1.mk h ω),
        moveField (around hWin z) z (θ * (Seed.flow k 0 0).σ) (hlaw.1.mk h ω))) =ᵐ[P]
      fun ω => (halfRay k θ b z (h ω), moveField (around hWin z) z (θ * (Seed.flow k 0 0).σ) (h ω)) :=
    he.mono fun ω hω => by dsimp only; rw [hω]
  exact ⟨hl'.1.congr hp, (Measure.map_congr hp).symm.trans hl'.2⟩

/-- **Two interior rays of one field** obey the rule at every fresh common point of the half-plane. -/
theorem rays_rule {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ θ' : ℝ) (z z' : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (γ δ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (hδ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z' θ' h δ) :
    ∀ᵐ ω ∂P, ∀ s t, let A := Passage.ray hWin z (γ ω) k θ
      let C := Passage.ray hWin z' (δ ω) k θ'
      A.freshAt C s t → A.pos s ∈ H → RuleAt k A C s t := by
  have hfit := IGBlueprint.Lib.N43_1Fin.half_fits (k := k) hb
  have hgood := IGBlueprint.Lib.N28_4Fin.good hk
  have hlaw' : HasLawOn P h (Background.proper hWin b.mean).law := by rw [proper_law]; exact hlaw
  have hFa := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hgood hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) hfit hγ
  have hFc := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hgood hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) hfit hδ
  have key : ∀ᵐ ω ∂P, ∀ (q : ℚ × ℚ) (ρ : ℚ) (N M : ℤ), 0 < (ρ : ℝ) → ball (ratC q) ρ ⊆ H →
      z ∉ ball (ratC q) ρ → z' ∉ ball (ratC q) ρ →
      ∀ s t, let A := Passage.ray hWin z (γ ω) k θ
        let C := Passage.ray hWin z' (δ ω) k θ'
        A.freshAt C s t → A.pos s ∈ ball (ratC q) ρ → (discSheet z (ratC q) N).marked hWin (γ ω) s 0 →
          (discSheet z' (ratC q) M).marked hWin (δ ω) t 0 → RuleAt k A C s t := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun N => ae_all_iff.2 fun M => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ ball (ratC q) ρ ⊆ H ∧ z ∉ ball (ratC q) ρ ∧ z' ∉ ball (ratC q) ρ
    swap
    · exact ae_of_all _ fun ω a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hc
    obtain ⟨hρ, hH, hz, hz'⟩ := hc
    have hO : ballWin (ratC q) ρ ≤ (Background.proper hWin b.mean).U := by
      show points (ballWin (ratC q) ρ) ⊆ points hWin
      rw [IGBlueprint.Lib.N28_2Fin.points_ball, points_half]; exact hH
    have hT : Typical k (fun _ => univ) := fun g _ => ae_of_all _ fun _ => trivial
    have h5 := IGBlueprint.Lib.N27_5Closed.n27_5 P k (ballWin (ratC q) ρ) (Background.proper hWin b.mean)
      (Background.proper hWin b.mean) (.flow k 0 0) (.flow k 0 0) (discSheet z (ratC q) N)
      (discSheet z' (ratC q) M) θ θ' h h γ δ hk inferInstance
      ⟨hgood, rfl, hfit, hlaw', hγ, hO, discSheet_over hρ hz N⟩
      ⟨hgood, rfl, hfit, hlaw', hδ, hO, discSheet_over hρ hz' M⟩ (fun _ => univ) hT
    filter_upwards [h5] with ω h6 _ _ _ _ s t A C c1 c2 c3 c4
    have hA : (Seed.flow k 0 0).A = 0 := IGBlueprint.Lib.N28_4.flow_A hk
    have hins : (discSheet z (ratC q) N).insertion (.flow k 0 0)
        = (discSheet z' (ratC q) M).insertion (.flow k 0 0) := by
      funext w
      simp only [Sheet.insertion, hA, show (Seed.flow k 0 0).b = 0 from rfl]
      ring
    rw [← IGBlueprint.Lib.N28_2Fin.points_ball] at c2
    have h7 := h6 (by simp only [Sheet.field, hins]) 0 0 s t c1 c2 c3 c4
    exact ⟨h7.1, fun hs => (h7.2.1 hs).2⟩
  filter_upwards [hFa, hFc, key] with ω fa0 fc0 hkey s t A C hfr hsH
  have fa : Fine (around hWin z) (γ ω) := fa0
  have fc : Fine (around hWin z') (δ ω) := fc0
  have hsI : s ∈ N25_6Fin.Alive (around hWin z) (γ ω) := hfr.1.2.1.1
  have htI : t ∈ N25_6Fin.Alive (around hWin z') (δ ω) := hfr.2.1.2.1.1
  have hpz : A.pos s ≠ z := by
    change (Passage.fromRay hWin z (γ ω) (.flow k 0 0) θ 0).pos s ≠ z
    rw [fa.pos_eq hsI]
    intro h0
    exact fa.ne_zero hsI (by simpa using h0)
  have hpz' : A.pos s ≠ z' := by
    rw [hfr.2.2]
    change (Passage.fromRay hWin z' (δ ω) (.flow k 0 0) θ' 0).pos t ≠ z'
    rw [fc.pos_eq htI]
    intro h0
    exact fc.ne_zero htI (by simpa using h0)
  have hopen : IsOpen (H ∩ {z'}ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isClosed_singleton.isOpen_compl
  obtain ⟨q, ρ, hρ, hB, hzB, hx⟩ := exists_ratball (z := z) hopen ⟨hsH, hpz'⟩ hpz
  have hz'B : z' ∉ ball (ratC q) ρ := fun hc => (hB hc).2 rfl
  have hBH : ball (ratC q) ρ ⊆ H := hB.trans inter_subset_left
  obtain ⟨N, hN⟩ := exists_marked hρ hzB fa hsI (by
    rw [IGBlueprint.Lib.N28_2Fin.points_ball, fa.atPoint_eq (p := .flow k 0 0) (θ := θ) (j := 0) hsI]
    exact hx) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hz'B fc htI (by
    rw [IGBlueprint.Lib.N28_2Fin.points_ball, fc.atPoint_eq (p := .flow k 0 0) (θ := θ') (j := 0) htI]
    exact hfr.2.2 ▸ hx) 0
  exact hkey q ρ N M hρ hBH hzB hz'B s t hfr hx hN hM

/-- The line read from the field runs along the path of the stage sampled from the same field. -/
theorem ae_line_sample {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    (hw : (b.word k x θ).ready) : ∀ᵐ g ∂b.law, ∃ τ : ℝ → ℝ≥0,
      let a := sampleStage (k, b.word k x θ, IGBlueprint.Lib.N27_3.startField k x θ g)
      IGBlueprint.Lib.N27_4Fin.Rides (boundaryPassage k θ (b.line k x θ g)) (fun t => a.η t + x) a.life τ := by
  obtain ⟨Γ, ζ, hF⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ)
    (IGBlueprint.Lib.N27_4Fin.gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, -, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have hs := IGBlueprint.Lib.N42_1Fin.sampler.2 k ⟨hk.1, hk.2.le⟩ (b.word k x θ) hw
  rw [← hlaw.2] at hs
  filter_upwards [ae_of_ae_map hlaw.1 hs, hae, IGBlueprint.Lib.N27_4Fin.line_facts hk hb hw hF]
    with g h1 ⟨_, _, h3, h4, _⟩ ⟨⟨τ, R⟩, _, _⟩
  have he : IGBlueprint.Lib.N27_3.startField k x θ g = h' g := IGBlueprint.Lib.N27_4Fin.translate_eq (hT g)
  refine ⟨τ, ?_⟩
  intro a
  have ha : a = X g := by
    show sampleStage (k, b.word k x θ, IGBlueprint.Lib.N27_3.startField k x θ g) = X g
    rw [he]; exact h1
  rw [ha]
  have h5 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ g → (X g).η t + x = Γ g t := fun t ht => by rw [h4 t ht.le]; ring
  rw [h3]
  exact ⟨R.I, R.mono, R.cont, R.zero, R.lt, R.surj, fun u hu => (R.pos u hu).trans (h5 _ (R.lt u hu)).symm,
    R.path.congr fun t ht => h5 t ht, fun s hs t ht hst => R.inj hs ht (by
      have h6 : (X g).η s + x = (X g).η t + x := hst
      rwa [h5 s hs, h5 t ht] at h6), R.sec, R.start⟩

theorem isPath_line {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0}
    (R : IGBlueprint.Lib.N27_4Fin.Rides a Γ ζ τ) : IsPath a :=
  ⟨by rw [R.I]; exact ordConnected_Ioo, fun s hs => R.localArc (R.I ▸ hs)⟩

/-- A passage with a local arc at a time pushes itself there. -/
theorem twin_refl {a : Passage} (pa : IsPath a) {s : ℝ} (hs : s ∈ a.I) : Twin a a s s := by
  obtain ⟨d, hd, hsub, -⟩ := pa.arc s hs
  have h1 : Push a a s s := ⟨rfl, d, hd, id, rfl, hsub, fun r hr => hsub hr, continuousOn_id,
    strictMonoOn_id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  exact ⟨h1, h1, pa, pa, hs, hs⟩

/-- The rule passes from a pair of visits to a pair matched with it. -/
theorem RuleAt.tr {a b c d : Passage} {k s u t v : ℝ} (h : Twin a b s u) (h' : Twin c d t v)
    (hr : RuleAt k b d u v) : RuleAt k a c s t :=
  ⟨fun hs => by
      have h1 := hr.1 (sameIn_tr h h' hs)
      exact ⟨in_tr h.symm h'.symm h1.1, out_tr h.symm h'.symm h1.2⟩,
    fun hs => rule_tr h.symm h'.symm (hr.2 fun h2 => hs (sameIn_tr h.symm h'.symm h2))⟩

/-- **Near a fresh point of the half-plane the boundary line is covered by a ray which is fresh there.** -/
theorem ae_cover {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
  have h1 := pull _ (IGBlueprint.Lib.P4K3.cover_shared k x φ b d hk hb hr hd)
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

/-- The ray and the line of one field: the rule in both orders at every fresh common point of the half-plane. -/
theorem ruleAt_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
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
  filter_upwards [ae_cover P k x φ hk b hb hr h hh hlaw X hX d hd, h1, h2, hF] with ω cov r1 r2 fa0
  intro A B s t hfr hH
  obtain ⟨pB, cov⟩ := cov
  have pA : IsPath A := (show Fine (around hWin z) (γ ω) from fa0).isPath
  obtain ⟨i, τ, hC, tw⟩ := cov t hfr.2.1 (hfr.2.2 ▸ hH)
  have hsI : s ∈ A.I := hfr.1.2.1.1
  have hCp := tw.pos
  have q1 := r1 i s τ ⟨hfr.1, hC, hfr.2.2.trans hCp.symm⟩ hH
  have q2 := r2 i τ s ⟨hC, hfr.1, hCp.trans hfr.2.2.symm⟩ (hCp.trans hfr.2.2.symm ▸ hH)
  exact ⟨RuleAt.tr (twin_refl pA hsI) tw q1, RuleAt.tr tw (twin_refl pA hsI) q2⟩

/-- Two boundary lines of one field: the rule in both orders at every fresh common point of the half-plane. -/
theorem ruleAt_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, let A := boundaryPassage k θ (X ω)
      let B := boundaryPassage k φ (Y ω)
      ∀ s t, A.freshAt B s t → A.pos s ∈ H → RuleAt k A B s t ∧ RuleAt k B A t s := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  have hγ : ∀ (ψ : ℝ) i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) ψ h
      (fun ω => halfRay k ψ b (d i) (h ω)) := fun ψ i =>
    half_sample hk hb hlaw (hd.1 (mem_range_self i))
  have h1 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    rays_rule P k θ φ (d i) (d j) hk b hb h hlaw _ _ (hγ θ i) (hγ φ j)
  have h2 := ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
    rays_rule P k φ θ (d j) (d i) hk b hb h hlaw _ _ (hγ φ j) (hγ θ i)
  filter_upwards [ae_cover P k x θ hk b hb hrx h hh hlaw X hX d hd,
    ae_cover P k y φ hk b hb hry h hh hlaw Y hY d hd, h1, h2] with ω covA covB r1 r2
  intro A B s t hfr hH
  obtain ⟨-, covA⟩ := covA
  obtain ⟨-, covB⟩ := covB
  obtain ⟨i, σ, hC, tw⟩ := covA s hfr.1 hH
  obtain ⟨j, τ, hD, tw'⟩ := covB t hfr.2.1 (hfr.2.2 ▸ hH)
  have e : _ = _ := tw.pos.trans (hfr.2.2.trans tw'.pos.symm)
  have q1 := r1 i j σ τ ⟨hC, hD, e⟩ (tw.pos.symm ▸ hH)
  have q2 := r2 j i τ σ ⟨hD, hC, e.symm⟩ (e.symm ▸ tw.pos.symm ▸ hH)
  exact ⟨RuleAt.tr tw tw' q1, RuleAt.tr tw' tw q2⟩

end IGBlueprint.Lib.P4K4
