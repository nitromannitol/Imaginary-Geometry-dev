import IGBlueprint.Lib.N79_1TrwTsp
import IGBlueprint.Lib.N79_1TrwBas

/-!
# Second line of node 79.1: the rays along the line, in small discs of the collar

`follows_smallS`: `N79_1Fed.follows_small_of` for either line, from `DiskFollowAt j`. Same proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd

/-- The followed line in a disk, only for the word of the reference: all that is used of `DiskFollowAt j`. -/
def DiskRefAt (j : Bool) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I →
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} →
    ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) → ∀ᵐ y ∂L (refWordAt p I j), DiskFollowedAt j p ((refWord p I).strength p.q) Ω Z y.1 y.2

/-- `DiskFollowAt` at the word of the reference. -/
theorem disk_ref (j : Bool) (hDF : DiskFollowAt j) : DiskRefAt j := by
  intro p I hp hI hs ht L hL Ω hΩ hΩD Z hZ
  have h1 := refWordAt_ordered p I hp hI hs ht j
  have h2 := refWordAt_strength p I j
  cases j
  · exact hDF p hp L hL _ _ h1 Ω hΩ hΩD Z hZ
  · rw [← h2]; exact hDF p hp L hL _ _ h1 Ω hΩ hΩD Z hZ

/-- **The rays of the reference line, in small discs of the collar.** -/
theorem follows_smallR (j : Bool) (hDF : DiskRefAt j) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (x : ℝ)
    (hx : x ∈ Ioo 0 I.modulus) (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWordAt p I j), ∀ A : Curve, RefLineAt I x y.1 j A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip → ∀ O : Set ℂ, IsOpen O → A.run t ∈ pt '' O →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2 * (ε : ℝ) < π ∧ z ∈ Metric.ball c δ ∧
        Metric.closedBall c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} ∧ Metric.closedBall c ε ⊆ O ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.localRay p j (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h) := by
  set G : ℂ → ℂ := stubMap I with hGd
  have hS : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus} := rfl
  have hSo : IsOpen I.openStrip := hS ▸ (isOpen_Ioo.preimage Complex.continuous_re)
  obtain ⟨hd, h1, -, hinj, -, -, -, harg, hargOf⟩ := ref_read I hI ht
  have hmid : x < mid I x ∧ mid I x < I.modulus := by
    obtain ⟨-, hx2⟩ := hx
    unfold mid; constructor <;> linarith
  have hGi := small_inj hI ht
  let cc : ℚ × ℚ → ℂ := fun c => (c.1 : ℂ) + (c.2 : ℂ) * Complex.I
  have hrat : ∀ c, ratPoint (cc c) := fun c => ⟨c.1, c.2, rfl⟩
  let Good : ℚ × ℚ → ℚ → ℚ → ℚ → Prop := fun c δ η ε => 0 < δ ∧ δ < η ∧ η < ε ∧ (ε : ℝ) < π ∧
    Metric.closedBall (cc c) ε ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)}
  have hsub : ∀ c (ε : ℚ), Metric.closedBall (cc c) ε ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} →
      Metric.closedBall (cc c) ε ⊆ I.openStrip := fun c ε h u hu => ⟨(h hu).1, (h hu).2.trans hmid.2⟩
  have hq : ∀ (c : ℚ × ℚ) (δ : ℚ), 0 < δ → ∃ q : ℕ → ℂ, range q = Metric.ball (cc c) δ ∩ {z | ratPoint z} := by
    intro c δ hδ
    have hc : (Metric.ball (cc c) δ ∩ {z | ratPoint z}).Countable := by
      refine ((countable_range cc).mono fun z hz => ?_).mono inter_subset_right
      obtain ⟨a, b, e⟩ := hz
      exact ⟨(a, b), e.symm⟩
    have hne : (Metric.ball (cc c) δ ∩ {z | ratPoint z}).Nonempty :=
      ⟨cc c, Metric.mem_ball_self (by exact_mod_cast hδ), hrat c⟩
    obtain ⟨q, hq⟩ := hc.exists_eq_range hne
    exact ⟨q, hq.symm⟩
  choose! q hqr using hq
  have hopen : ∀ c (δ η ε : ℚ), Good c δ η ε → IsOpen (G '' Metric.ball (cc c) δ) := by
    intro c δ η ε hg
    obtain ⟨hδ, hδη, hηε, hεπ, hU⟩ := hg
    have hδε : (δ : ℝ) ≤ ε := by exact_mod_cast (hδη.trans hηε).le
    have hBS : Metric.ball (cc c) δ ⊆ I.openStrip := fun u hu =>
      hsub c ε hU (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε) hu)
    have han : AnalyticOnNhd ℂ G (Metric.ball (cc c) δ) := (hd.analyticOnNhd hSo).mono hBS
    rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
      have h0 : cc c ∈ Metric.ball (cc c) δ := Metric.mem_ball_self hδ'
      have h2 : cc c + ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (cc c) δ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have hsm : Metric.ball (cc c) δ ⊆ Metric.closedBall (cc c) ε :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε)
      have e := hGi (cc c) ε hεπ (hsub c ε hU) (hsm h2) (hsm h0) ((hw _ h2).trans (hw _ h0).symm)
      have e2 : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa using e
      have e3 : (δ : ℝ) / 2 = 0 := by exact_mod_cast e2
      linarith
    · exact ho _ Subset.rfl Metric.isOpen_ball
  set s : ℝ := (refWord p I).strength p.q with hs'
  have hcp : (L (refWordAt p I j)).map Prod.snd = refLaw p I :=
    snd_law p I hp hI hs ht hL j
  have hsnd : ∀ {P : DiskField → Prop}, (∀ᵐ φ ∂refLaw p I, P φ) → ∀ᵐ y ∂L (refWordAt p I j), P y.2 := by
    intro P h
    rw [← hcp] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hA : ∀ᵐ y ∂L (refWordAt p I j), ∀ c δ η ε, Good c δ η ε →
      DiskFollowedAt j p s (G '' Metric.ball (cc c) δ) (fun n => G (q c δ n)) y.1 y.2 ∧
      ∀ (n : ℕ) (c' : ℚ × ℚ) (δ' η' ε' β : ℚ), δ' < η' → η' < ε' → G (q c δ n) ∈ Metric.ball (cc c') δ' →
        Metric.ball (cc c') ε' ⊆ G '' Metric.ball (cc c) δ →
        (∀ u ∈ Metric.ball (cc c) ε, refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I))) →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
          ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
            MapsTo R unitInterval (Metric.closedBall (cc c) ε) ∧
            I.localRay p j (win (Metric.ball (cc c) δ)) (win (Metric.ball (cc c) η)) (win (Metric.ball (cc c) ε))
              (q c δ n) h = (Curve.ofFun fun u => pt (R u)) ∧
            ∃ σ ∈ Ioc (0 : ℝ) 1, diskRayAt j p s β (win (Metric.ball (cc c') δ')) (win (Metric.ball (cc c') η'))
              (win (Metric.ball (cc c') ε')) (G (q c δ n)) y.2 = Curve.ofFun fun u => pt (G (R (σ * u))) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε => ?_
    by_cases hg : Good c δ η ε
    swap
    · exact Eventually.of_forall fun y h => absurd h hg
    have hg' := hg
    obtain ⟨hδ, hδη, hηε, hεπ, hU⟩ := hg'
    have hδε : (δ : ℝ) ≤ ε := by exact_mod_cast (hδη.trans hηε).le
    have hBS : Metric.ball (cc c) δ ⊆ I.openStrip := fun u hu =>
      hsub c ε hU (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε) hu)
    have hqm : ∀ n, q c δ n ∈ Metric.ball (cc c) δ ∧ ratPoint (q c δ n) := fun n =>
      (hqr c δ hδ).subset (mem_range_self n)
    have hΩD : G '' Metric.ball (cc c) δ ⊆ D \ {0} := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [D] using h1 u (hBS hu)
      · simpa using (hargOf u (hBS hu)).1
    have hZ : G '' Metric.ball (cc c) δ ⊆ closure (range (fun n => G (q c δ n)) ∩ G '' Metric.ball (cc c) δ) := by
      have e : range (fun n => G (q c δ n)) = G '' (Metric.ball (cc c) δ ∩ {z | ratPoint z}) := by
        rw [← hqr c δ hδ, ← range_comp]; rfl
      rw [e, inter_eq_left.2 (image_mono inter_subset_left)]
      have hdense : Metric.ball (cc c) δ ⊆ closure (Metric.ball (cc c) δ ∩ {z | ratPoint z}) := by
        refine Dense.open_subset_closure_inter ?_ Metric.isOpen_ball
        have hD : DenseRange cc := by
          have h1 : DenseRange fun c : ℚ × ℚ => ((c.1 : ℝ), (c.2 : ℝ)) :=
            Rat.denseRange_cast.prodMap Rat.denseRange_cast
          have h2 := Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp h1
            Complex.equivRealProdCLM.symm.continuous
          refine h2.mono ?_
          rintro _ ⟨c, rfl⟩
          exact ⟨c, Complex.ext (by simp [cc]) (by simp [cc])⟩
        exact hD.mono fun z hz => by obtain ⟨c, rfl⟩ := hz; exact hrat c
      rintro _ ⟨u, hu, rfl⟩
      have hGc : ContinuousOn G (Metric.ball (cc c) δ) := hd.continuousOn.mono hBS
      exact ((hGc u hu).mono inter_subset_left).mem_closure_image (hdense hu)
    have hD := hDF p I hp hI hs ht L hL _ (hopen c δ η ε hg) hΩD _ hZ
    have hT : ∀ᵐ y ∂L (refWordAt p I j), ∀ (n : ℕ) (c' : ℚ × ℚ) (δ' η' ε' β : ℚ), δ' < η' → η' < ε' →
        G (q c δ n) ∈ Metric.ball (cc c') δ' → Metric.ball (cc c') ε' ⊆ G '' Metric.ball (cc c) δ →
        (∀ u ∈ Metric.ball (cc c) ε, refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I))) →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
          ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
            MapsTo R unitInterval (Metric.closedBall (cc c) ε) ∧
            I.localRay p j (win (Metric.ball (cc c) δ)) (win (Metric.ball (cc c) η)) (win (Metric.ball (cc c) ε))
              (q c δ n) h = (Curve.ofFun fun u => pt (R u)) ∧
            ∃ σ ∈ Ioc (0 : ℝ) 1, diskRayAt j p s β (win (Metric.ball (cc c') δ')) (win (Metric.ball (cc c') η'))
              (win (Metric.ball (cc c') ε')) (G (q c δ n)) y.2 = Curve.ofFun fun u => pt (G (R (σ * u))) := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun c' => ae_all_iff.2 fun δ' => ae_all_iff.2 fun η' =>
        ae_all_iff.2 fun ε' => ae_all_iff.2 fun β => ?_
      by_cases hc : δ' < η' ∧ η' < ε' ∧ G (q c δ n) ∈ Metric.ball (cc c') δ' ∧
          Metric.ball (cc c') ε' ⊆ G '' Metric.ball (cc c) δ ∧
          (∀ u ∈ Metric.ball (cc c) ε, refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)))
      swap
      · exact Eventually.of_forall fun y a1 a2 a3 a4 a5 => absurd ⟨a1, a2, a3, a4, a5⟩ hc
      obtain ⟨a1, a2, a3, a4, a5⟩ := hc
      have h := transportS j p I hp hI hs ht (mid I x) ⟨hx.1.trans hmid.1, hmid.2⟩ (cc c) (q c δ n) (cc c')
        δ η ε δ' η' ε' β hδη hηε hεπ (hqm n).1 hU a1 a2 a3 a4 a5
      exact (hsnd h).mono fun y hy _ _ _ _ _ => hy
    exact (hD.and hT).mono fun y hy _ => hy
  filter_upwards [hA] with y hy A hRL h hh t htt htA O hOo hAO
  obtain ⟨-, -, -, -, -, -, -, τ, hτ, Pt, hPc, hPi, hPu, -, hcov, hAe⟩ := hRL
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hmulτ : ∀ v ∈ unitInterval, v.toNNReal * τ ≤ τ := fun v hv =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)
  set P : ℝ → ℂ := fun v => Pt (v.toNNReal * τ) with hP
  have hPcI : ContinuousOn P unitInterval :=
    hPc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun v hv => ⟨zero_le, hmulτ v hv⟩
  have hPiI : InjOn P unitInterval := by
    intro v hv w hw e
    have h2 := mul_right_cancel₀ hτ.ne' (hPi ⟨zero_le, hmulτ v hv⟩ ⟨zero_le, hmulτ w hw⟩ e)
    have h3 := congrArg (fun u : ℝ≥0 => (u : ℝ)) h2
    simpa [Real.coe_toNNReal _ hv.1, Real.coe_toNNReal _ hw.1] using h3
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hPs : ContinuousOn (fun v => pt (P v)) unitInterval := hptc.comp_continuousOn hPcI
  have hPsi : InjOn (fun v => pt (P v)) unitInterval := fun v hv w hw e => hPiI hv hw (OnePoint.coe_injective e)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hPs hPsi
  have htI : t ∈ unitInterval := ⟨htt.1.le, htt.2.le⟩
  set s0 : ℝ := (φ ⟨t, htI⟩ : ℝ) with hs0
  have hφ0 : (φ 0 : ℝ) = 0 := IGBlueprint.Lib.N46_1.iso_zero φ
  have hφ1 : (φ 1 : ℝ) = 1 := IGBlueprint.Lib.N46_1.iso_one φ
  have hs00 : 0 < s0 := by
    have h2 : φ 0 < φ ⟨t, htI⟩ := φ.strictMono (show (0 : ℝ) < t from htt.1)
    have h3 : (φ 0 : ℝ) < s0 := h2
    rwa [hφ0] at h3
  have hs01 : s0 < 1 := by
    have h2 : φ ⟨t, htI⟩ < φ 1 := φ.strictMono (show t < (1 : ℝ) from htt.2)
    have h3 : s0 < (φ 1 : ℝ) := h2
    rwa [hφ1] at h3
  set u0 : ℝ := s0 * τ with hu0
  have hu00 : 0 < u0 := mul_pos hs00 hτ'
  have hu0τ : u0 < τ := by
    have := mul_lt_mul_of_pos_right hs01 hτ'
    simpa [hu0] using this
  have hu0n : u0.toNNReal = s0.toNNReal * τ := by
    rw [hu0, Real.toNNReal_mul hs00.le, Real.toNNReal_coe]
  set w0 : ℂ := Pt u0.toNNReal with hw0
  have hrun : A.run t = pt w0 := by
    rw [hAe, hw0, hu0n]
    exact hφ ⟨t, htI⟩
  have hu0le : u0.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 hu0τ.le
  have hw0S : w0 ∈ I.openStrip := by
    rw [hrun] at htA
    obtain ⟨z, hz, e⟩ := htA
    have e' : z = w0 := OnePoint.coe_injective e
    exact e' ▸ hz
  have hw0O : w0 ∈ O := by
    rw [hrun] at hAO
    obtain ⟨z, hz, e⟩ := hAO
    exact (OnePoint.coe_injective e : z = w0) ▸ hz
  obtain ⟨hw0re, hw0f⟩ := hPu _ hu0le
  obtain ⟨-, hw0G, hw0a⟩ := hw0f hw0S.1
  have hρ : ∃ ρ > 0, ρ ≤ π ∧ ∀ u : ℂ, ‖u - w0‖ < ρ →
      (u.re ∈ Ioo 0 (mid I x) ∧ u ∈ O) ∧ |refArg I u - refArg I w0| < π / 4 := by
    have hw0m : w0.re ∈ Ioo 0 (mid I x) := ⟨hw0S.1, hw0re.2.trans_lt hmid.1⟩
    have h2 : ∀ᶠ u in 𝓝 w0, u.re ∈ Ioo 0 (mid I x) ∧ u ∈ O :=
      (Complex.continuous_re.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hw0m)).and (hOo.mem_nhds hw0O)
    have h3 : ∀ᶠ u in 𝓝 w0, |refArg I u - refArg I w0| < π / 4 := by
      have := Metric.tendsto_nhds.1 (harg.continuousAt (hSo.mem_nhds hw0S)).tendsto (π / 4) (by positivity)
      simpa [Real.dist_eq] using this
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
    refine ⟨min ρ π, lt_min hρ Real.pi_pos, min_le_right _ _, fun u hu => ?_⟩
    exact hρs (by rw [dist_eq_norm]; exact hu.trans_le (min_le_left _ _))
  obtain ⟨ρ, hρ0, hρπ, hρs⟩ := hρ
  obtain ⟨c1, c1l, c1u⟩ := exists_rat_btwn (show w0.re - ρ / 16 < w0.re + ρ / 16 by linarith)
  obtain ⟨c2, c2l, c2u⟩ := exists_rat_btwn (show w0.im - ρ / 16 < w0.im + ρ / 16 by linarith)
  obtain ⟨δ, δl, δu⟩ := exists_rat_btwn (show ρ / 8 < 2 * ρ / 8 by linarith)
  obtain ⟨η, ηl, ηu⟩ := exists_rat_btwn (show 2 * ρ / 8 < 3 * ρ / 8 by linarith)
  obtain ⟨ε, εl, εu⟩ := exists_rat_btwn (show 3 * ρ / 8 < 4 * ρ / 8 by linarith)
  set c : ℚ × ℚ := (c1, c2) with hc
  have hcw : ‖cc c - w0‖ < ρ / 8 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have a1 : |(cc c - w0).re| < ρ / 16 := by
      rw [abs_lt]; simp [cc, hc]; constructor <;> linarith
    have a2 : |(cc c - w0).im| < ρ / 16 := by
      rw [abs_lt]; simp [cc, hc]; constructor <;> linarith
    linarith
  have hnear : ∀ u ∈ Metric.closedBall (cc c) ε, ‖u - w0‖ < ρ := by
    intro u hu
    have h2 := mem_closedBall_iff_norm.1 hu
    calc ‖u - w0‖ ≤ ‖u - cc c‖ + ‖cc c - w0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ := by linarith
  have hg : Good c δ η ε := by
    refine ⟨?_, ?_, ?_, ?_, fun u hu => (hρs u (hnear u hu)).1.1⟩
    · have : (0 : ℝ) < δ := by linarith
      exact_mod_cast this
    · have : (δ : ℝ) < η := by linarith
      exact_mod_cast this
    · have : (η : ℝ) < ε := by linarith
      exact_mod_cast this
    · linarith
  have hδε : (δ : ℝ) ≤ ε := by linarith
  have hw0δ : w0 ∈ Metric.ball (cc c) δ := by
    rw [mem_ball_iff_norm, norm_sub_rev]; linarith
  obtain ⟨hDF, hTR⟩ := hy c δ η ε hg
  have hδ0 : 0 < δ := hg.1
  have hεπ : (ε : ℝ) < π := hg.2.2.2.1
  have hUsub := hg.2.2.2.2
  have hUS := hsub c ε hUsub
  have hsm : Metric.ball (cc c) δ ⊆ Metric.closedBall (cc c) ε :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε)
  have htime : ∃ e > 0, e < u0 ∧ u0 + e < τ ∧ e ≤ π / 4 ∧ ∀ v : ℝ, |v - u0| < e →
      Pt v.toNNReal ∈ Metric.ball (cc c) δ ∧
      |(IGBlueprint.Lib.N23_1.radialCoverTip y.1.W v.toNNReal).re - refArg I w0| < π / 4 := by
    have hPat : ContinuousAt (fun v : ℝ => Pt v.toNNReal) u0 := by
      have h2 : ContinuousOn (fun v : ℝ => Pt v.toNNReal) (Ioo 0 (τ : ℝ)) :=
        hPc.comp continuous_real_toNNReal.continuousOn fun v hv =>
          ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hv.2.le⟩
      exact h2.continuousAt (isOpen_Ioo.mem_nhds ⟨hu00, hu0τ⟩)
    have hCat : ContinuousAt (fun v : ℝ => (IGBlueprint.Lib.N23_1.radialCoverTip y.1.W v.toNNReal).re) u0 :=
      (Complex.continuous_re.comp (hcov.comp continuous_real_toNNReal)).continuousAt
    have h3 : ∀ᶠ v in 𝓝 u0, Pt v.toNNReal ∈ Metric.ball (cc c) δ := hPat.eventually_mem (Metric.isOpen_ball.mem_nhds hw0δ)
    have h4 : ∀ᶠ v in 𝓝 u0, |(IGBlueprint.Lib.N23_1.radialCoverTip y.1.W v.toNNReal).re - refArg I w0| < π / 4 := by
      have := Metric.tendsto_nhds.1 hCat.tendsto (π / 4) (by positivity)
      rw [hw0a]; simpa [Real.dist_eq] using this
    obtain ⟨e, he, hes⟩ := Metric.eventually_nhds_iff.1 (h3.and h4)
    refine ⟨min (min e (π / 4)) (min (u0 / 2) ((τ - u0) / 2)), lt_min (lt_min he (by positivity))
      (lt_min (by linarith) (by linarith)), ?_, ?_, ?_, fun v hv => ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · have : min (min e (π / 4)) (min (u0 / 2) ((τ - u0) / 2)) ≤ (τ - u0) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact hes (by rw [Real.dist_eq]; exact hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨e, he0, heu, heτ, heπ, hes⟩ := htime
  have htipu : radialTip y.1.W u0.toNNReal = G w0 := hw0G.symm
  have hu0c : (u0.toNNReal : ℝ) = u0 := Real.coe_toNNReal _ hu00.le
  have hN : G '' Metric.ball (cc c) δ ∈ 𝓝 (radialTip y.1.W u0.toNNReal) := by
    rw [htipu]
    exact (hopen c δ η ε hg).mem_nhds (mem_image_of_mem G hw0δ)
  obtain ⟨n, c', δ', η', ε', β, a, b, hc', h1', h2', hball, hZn, ha0, hat, htb, hae, hbe, hβ, -, hsubarc⟩ :=
    hDF u0.toNNReal (Real.toNNReal_pos.2 hu00) (htipu ▸ mem_image_of_mem G hw0δ) _ hN e he0
  rw [hu0c] at hat htb hae hbe
  obtain ⟨d1, d2, hcc⟩ := hc'
  obtain rfl : c' = cc (d1, d2) := hcc
  have hav : |a - u0| < e := by rw [abs_lt]; constructor <;> linarith
  have hbeta : ∀ u ∈ Metric.ball (cc c) ε,
      refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)) := by
    intro u hu
    have hu' := Metric.ball_subset_closedBall hu
    have huS := hUS hu'
    have h2 := (hρs u (hnear u hu')).2
    have h3 := (hes a hav).2
    have h4 : |refArg I u - β| < π := by
      rw [abs_lt] at h2 h3 ⊢
      have h5 := abs_lt.1 hβ
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, Real.pi_pos]
    obtain ⟨hne, heq⟩ := hargOf u huS
    have h6 : G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I) =
        (‖G u‖ : ℂ) * (Complex.cos (refArg I u - β : ℝ) + Complex.sin (refArg I u - β : ℝ) * Complex.I) := by
      conv_lhs => rw [show G u = (‖G u‖ : ℂ) * cis (refArg I u) from heq]
      rw [← Complex.exp_mul_I]
      unfold cis
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [h6, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hne)
      ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2.le⟩]
    ring
  obtain ⟨R, hRc, hRm, hRe, σ, hσ, hRsub⟩ := hTR n (d1, d2) δ' η' ε' β h1' h2' hZn (hball.trans inter_subset_left) hbeta h hh
  have haff : ∀ v ∈ unitInterval, |a + (b - a) * v - u0| < e := by
    intro v hv
    have hab' : 0 ≤ b - a := sub_nonneg.2 (hat.trans htb).le
    have h2 : a ≤ a + (b - a) * v := le_add_of_nonneg_right (mul_nonneg hab' hv.1)
    have h3 : a + (b - a) * v ≤ b := by
      have h4 := mul_le_of_le_one_right hab' hv.2
      linarith only [h4]
    rw [abs_lt]; constructor <;> linarith only [h2, h3, hat, htb, hae, hbe]
  have haffτ : ∀ v ∈ unitInterval, (a + (b - a) * v).toNNReal ≤ τ := by
    intro v hv
    have h2 := (abs_lt.1 (haff v hv)).2
    exact Real.toNNReal_le_iff_le_coe.2 (by linarith)
  set F3 : ℝ → ℂ := fun v => Pt (a + (b - a) * v).toNNReal with hF3
  have h3c : ContinuousOn F3 unitInterval :=
    hPc.comp (continuous_real_toNNReal.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun v hv => ⟨zero_le, haffτ v hv⟩
  have hab : 0 < b - a := by linarith
  have h3i : InjOn F3 unitInterval := by
    intro v hv w hw ee
    have h2 := hPi ⟨zero_le, haffτ v hv⟩ ⟨zero_le, haffτ w hw⟩ ee
    have h3 := congrArg (fun u : ℝ≥0 => (u : ℝ)) h2
    have pos : ∀ z ∈ unitInterval, 0 ≤ a + (b - a) * z := fun z hz =>
      add_nonneg ha0.le (mul_nonneg hab.le hz.1)
    simp only [Real.coe_toNNReal _ (pos v hv), Real.coe_toNNReal _ (pos w hw)] at h3
    exact mul_left_cancel₀ hab.ne' (add_left_cancel h3)
  have h3m : MapsTo F3 unitInterval (Metric.closedBall (cc c) ε) := fun v hv => hsm (hes _ (haff v hv)).1
  have hGK : ContinuousOn G (Metric.closedBall (cc c) ε) := hd.continuousOn.mono hUS
  have hGiK := hGi (cc c) ε hεπ hUS
  have htip3 : (Curve.ofFun fun v => pt (radialTip y.1.W (a + (b - a) * v).toNNReal)) =
      Curve.ofFun fun v => pt (G (F3 v)) := by
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun v hv => ?_
    have h2 : F3 v ∈ I.openStrip := hUS (h3m hv)
    exact congrArg pt (((hPu _ (haffτ v hv)).2 h2.1).2.1).symm
  rw [htip3, hRsub] at hsubarc
  have haτ : a / τ ∈ unitInterval := ⟨div_nonneg ha0.le hτ'.le, (div_le_one hτ').2 (by linarith)⟩
  have hbτ : b / τ ∈ unitInterval := ⟨div_nonneg (by linarith) hτ'.le, (div_le_one hτ').2 (by linarith)⟩
  set a' : unitInterval := φ.symm ⟨a / τ, haτ⟩ with ha'
  set b' : unitInterval := φ.symm ⟨b / τ, hbτ⟩ with hb'
  have hφa : (φ a' : ℝ) = a / τ := by rw [ha', φ.apply_symm_apply]
  have hφb : (φ b' : ℝ) = b / τ := by rw [hb', φ.apply_symm_apply]
  have hlt : ∀ u v : unitInterval, (φ u : ℝ) < φ v → (u : ℝ) < v := fun u v huv =>
    φ.lt_iff_lt.1 (show φ u < φ v from huv)
  have e1 : (0 : ℝ) < a' := by
    have := hlt 0 a' (by rw [hφ0, hφa]; exact div_pos ha0 hτ')
    simpa using this
  have e2 : (a' : ℝ) < t := by
    refine hlt a' ⟨t, htI⟩ ?_
    rw [hφa, ← hs0, div_lt_iff₀ hτ']
    exact hat
  have e3 : t < (b' : ℝ) := by
    refine hlt ⟨t, htI⟩ b' ?_
    rw [hφb, ← hs0, lt_div_iff₀ hτ']
    exact htb
  have e4 : (b' : ℝ) < 1 := by
    have := hlt b' 1 (by rw [hφ1, hφb, div_lt_one hτ']; linarith)
    simpa using this
  have hApart : A.part a' b' = Curve.ofFun fun v => pt (F3 v) := by
    rw [hAe, part_rep hPs hPsi φ hφ (show a' < b' from e2.trans e3), hφa, hφb]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun v hv => ?_
    change pt (Pt ((a / τ + (b / τ - a / τ) * v).toNNReal * τ)) = pt (Pt (a + (b - a) * v).toNNReal)
    have h2 : 0 ≤ a / τ + (b / τ - a / τ) * v := (affine_mem haτ hbτ hv).1
    have h3 : (a / τ + (b / τ - a / τ) * v) * τ = a + (b - a) * v := by field_simp
    rw [← h3, Real.toNNReal_mul h2, Real.toNNReal_coe]
  have hfinal : (A.part a' b').subarc (I.localRay p j (win (Metric.ball (cc c) δ))
      (win (Metric.ball (cc c) η)) (win (Metric.ball (cc c) ε)) (q c δ n) h) := by
    rw [hRe, hApart]
    exact sub_lift (isCompact_closedBall _ _) hGK hGiK hRc hRm h3c h3i h3m hσ hsubarc
  have hqm := (hqr c δ hδ0).subset (mem_range_self n)
  refine ⟨cc c, q c δ n, δ, η, ε, a', b', hrat c, hqm.2, hg.2.1, hg.2.2.1, by linarith, hqm.1, hUsub, fun u hu => (hρs u (hnear u hu)).1.2, e1, e2, e3, e4, hfinal⟩

/-- The same from `DiskFollowAt j`. -/
theorem follows_smallS (j : Bool) (hDF : DiskFollowAt j) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (x : ℝ)
    (hx : x ∈ Ioo 0 I.modulus) (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWordAt p I j), ∀ A : Curve, RefLineAt I x y.1 j A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip → ∀ O : Set ℂ, IsOpen O → A.run t ∈ pt '' O →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2 * (ε : ℝ) < π ∧ z ∈ Metric.ball c δ ∧
        Metric.closedBall c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} ∧ Metric.closedBall c ε ⊆ O ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.localRay p j (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h) :=
  follows_smallR j (disk_ref j hDF) p I hp hI hs ht x hx L hL

end IGBlueprint.Lib.N79_1Trw
