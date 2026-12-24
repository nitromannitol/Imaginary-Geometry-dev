import IGBlueprint.Lib.PrintedP4Parts
import IGBlueprint.Lib.PrintedP4Join
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N28_2Copies

/-!
# The union of several stopped flow lines follows the dense lines after the stops

For an interior line `union_follows_ray_many` and for a boundary line `union_follows_line_many_of`,
the latter from the covering of a boundary line by interior lines (`CoverShared`).

The forms `…_closed` allow any closed set beside the stopped traces, in particular whole lines.

The interior case: after its last stop the line has a fresh interval off the other traces and off
its own past; a short dense line joins it there; two lines of one angle which share a stretch keep
together.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
  IGBlueprint.Lib.N62_8Fin

/-! ### A sampled ray is read from the field -/

private theorem measurable_stage (q : ℝ) :
    (Measurable fun e : PlaneRay => e.U q) ∧ (Measurable fun e : PlaneRay => e.X q) ∧
      Measurable fun e : PlaneRay => e.η q := by
  have h : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    comap_measurable _
  exact ⟨(measurable_pi_apply q).comp (measurable_fst.comp h),
    (measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp h)),
    (measurable_pi_apply q).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h)))⟩

/-- Every sample of an interior line over a field of the half plane is the fixed function of the
field. -/
private theorem ae_eq_halfRay {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k θ : ℝ} {z : ℂ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField}
    (hlaw : HasLawOn P h b.law) {γ : Ω → Ray}
    (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, γ ω = halfRay k θ b z (h ω) := by
  have hz : z ∈ QuantumZipper.H := hγ.1
  have hv : HalfVersion k θ b z (halfRay k θ b z) := IGBlueprint.Lib.N43_2Fin.version hk hb hz
  have : IsProbabilityMeasure b.law := IGBlueprint.Lib.N43_2Fin.isProb_law hk hb
  set F := halfRay k θ b z with hF
  have hU : (Background.proper hWin b.mean).U ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  have hl : (Background.proper hWin b.mean).law = b.law := ite_eq_right hU
  have hfam : OrdinaryFamily (.proper hWin b.mean) k b.law (fun _ : Fin 1 => z) (fun _ => θ) id
      (fun f _ => F f) :=
    ⟨hk, IGBlueprint.Lib.N43_1Fin.half_fits hb, inferInstance,
      ⟨aemeasurable_id, by rw [hl]; exact Measure.map_id⟩, fun _ => hv.2,
      indep_graph measurable_id (measurable_pi_iff.2 fun _ => hv.1)⟩
  have hcF : ∀ᵐ f ∂b.law, ∀ n, F f n ∈ IGBlueprint.Lib.N20_0.planeCont :=
    (IGBlueprint.Lib.N25_1.ordinaryFamily_ray_regularity hfam
      IGBlueprint.Lib.N22_1Fin.n22_1_of).1.mono fun f hf n => (hf 0 n).1
  obtain ⟨-, -, h3⟩ := hγ
  obtain ⟨-, -, h3'⟩ := hv.2
  replace h3 := (ite_eq_right hU ▸ h3 : HasLawOn P _ _)
  replace h3' := (ite_eq_right hU ▸ h3' : HasLawOn b.law _ _)
  set V : Window := around hWin z with hV
  set c : ℝ := θ * (Seed.flow k 0 0).σ with hc
  have hm1 : MapsTo (fun w : ℂ => w + z) (points V) (points hWin) := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 hw
  have hm2 : MapsTo (fun w : ℂ => w + -z) (points hWin) (points V) := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [neg_add_cancel_right]; exact hw)
  set M : HField → Fld V := moveField V z c with hM
  set G : Fld V → Ray := fun g => F (moveField hWin (-z) (-c) g) with hG
  have hGm : Measurable G :=
    hv.1.comp (IGBlueprint.Lib.N25_1.measurable_moveField (-z) (-c) hm2)
  have hinv : ∀ f : HField, G (M f) = F f := fun f => by
    show F (moveField hWin (-z) (-c) (moveField V z c f)) = F f
    rw [IGBlueprint.Lib.N25_1.moveField_inv z c hm1 hm2]
  set μ := (IGBlueprint.maximal (Seed.flow k 0 0) V
    fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ) with hμ
  have h4 : HasLawOn P (fun ω => (γ ω, M (h ω))) μ := h3
  have h4' : HasLawOn b.law (fun f => (F f, M f)) μ := h3'
  set S : Set (Ray × Fld V) := {p | ∀ (n : ℕ) (q : ℚ), (p.1 n).U q = (G p.2 n).U q ∧
    (p.1 n).X q = (G p.2 n).X q ∧ (p.1 n).η q = (G p.2 n).η q} with hS
  have hSm : MeasurableSet S := by
    simp only [hS, ofPred_forall, ofPred_and]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun q => ?_
    have h1 : Measurable fun p : Ray × Fld V => p.1 n := (measurable_pi_apply n).comp measurable_fst
    have h2 : Measurable fun p : Ray × Fld V => G p.2 n :=
      (measurable_pi_apply n).comp (hGm.comp measurable_snd)
    obtain ⟨mU, mX, mη⟩ := measurable_stage q
    exact (measurableSet_eq_fun (mU.comp h1) (mU.comp h2)).inter
      ((measurableSet_eq_fun (mX.comp h1) (mX.comp h2)).inter
        (measurableSet_eq_fun (mη.comp h1) (mη.comp h2)))
  have hSμ : ∀ᵐ p ∂μ, p ∈ S := by
    rw [← h4'.2]
    refine (ae_map_iff h4'.1 hSm).2 (ae_of_all _ fun f n q => ?_)
    simp only [hinv, and_self]
  have hCm : MeasurableSet {p : Ray × Fld V | ∀ n, p.1 n ∈ IGBlueprint.Lib.N20_0.planeCont} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => IGBlueprint.Lib.N20_0.measurableSet_planeCont.preimage
      ((measurable_pi_apply n).comp measurable_fst)
  have hCμ : ∀ᵐ p ∂μ, ∀ n, p.1 n ∈ IGBlueprint.Lib.N20_0.planeCont := by
    rw [← h4'.2]
    exact (ae_map_iff h4'.1 hCm).2 hcF
  have hcF' : ∀ᵐ ω ∂P, ∀ n, F (h ω) n ∈ IGBlueprint.Lib.N20_0.planeCont :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hcF)
  filter_upwards [ae_of_ae_map h4.1 (h4.2.symm ▸ hSμ), ae_of_ae_map h4.1 (h4.2.symm ▸ hCμ),
    hcF'] with ω e1 e2 e3
  funext n
  have key : ∀ {β : Type} [TopologicalSpace β] [T2Space β] {f g : ℝ → β}, Continuous f →
      Continuous g → (∀ q : ℚ, f q = g q) → f = g := fun hf hg e =>
    Rat.denseRange_cast.equalizer hf hg (funext e)
  have e4 : ∀ q : ℚ, (γ ω n).U q = (F (h ω) n).U q ∧ (γ ω n).X q = (F (h ω) n).X q ∧
      (γ ω n).η q = (F (h ω) n).η q := fun q => by
    have := e1 n q
    simpa only [hinv] using this
  have u := key (e2 n).1.1 (e3 n).1.1 fun q => (e4 q).1
  have x := key (e2 n).2 (e3 n).2 fun q => (e4 q).2.1
  have y := key (e2 n).1.2 (e3 n).1.2 fun q => (e4 q).2.2
  show γ ω n = F (h ω) n
  cases hA : γ ω n
  cases hB : F (h ω) n
  rw [hA, hB] at u x y
  simp only at u x y
  rw [u, x, y]

/-! ### What is used of one interior line -/

private structure Walk (A : Passage) (z : ℂ) : Prop where
  down : ∀ S ∈ A.I, ∀ r ≤ S, r ∈ A.I
  arc : ∀ r ∈ A.I, A.localArc r
  mem : ∀ r ∈ A.I, A.pos r ∈ H
  stage : ∀ t ∈ A.I, ∃ η : ℝ → ℂ, Continuous η ∧ Tendsto η atBot (𝓝 0) ∧
    (∀ s ≤ t, A.pos s = η s + z) ∧
    ∀ s u, s < u → u ≤ t → ¬∀ v ∈ Icc s u, η v ∈ insert (0 : ℂ) (η '' Iic s)

private theorem Walk.locArc {A : Passage} {z : ℂ} (hA : Walk A z) {r : ℝ} (hr : r ∈ A.I) :
    LocArc A.pos r := locArc_of (hA.arc r hr)

private theorem Walk.contAt {A : Passage} {z : ℂ} (hA : Walk A z) {r : ℝ} (hr : r ∈ A.I) :
    ContinuousAt A.pos r := (hA.locArc hr).contAt

private theorem Walk.cont {A : Passage} {z : ℂ} (hA : Walk A z) {u : ℝ} (hu : u ∈ A.I) (l : ℝ) :
    ContinuousOn A.pos (Icc l u) := fun r hr =>
  (hA.contAt (hA.down u hu r hr.2)).continuousWithinAt

private theorem ae_walk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k θ : ℝ} {z : ℂ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField} {γ : Ω → Ray}
    (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, Walk (Passage.ray hWin z (γ ω) k θ) z := by
  have hp : (Seed.flow k 0 0).good := good hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  have hfit : (Background.proper hWin b.mean).fits (.flow k 0 0) :=
    IGBlueprint.Lib.N43_1Fin.half_fits hb
  filter_upwards [IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
      IGBlueprint.Lib.N23_1Fin.n23_1 hp hq hfit hγ,
    IGBlueprint.Lib.N28_2.ae_line_facts hp hq hfit hγ,
    IGBlueprint.Lib.N28_2.ae_noCross hp hq hfit hγ] with ω h1 h2 h3
  have hpos : ∀ s, (Passage.ray hWin z (γ ω) k θ).pos s
      = Complex.exp (Ray.logPath (around hWin z) (γ ω) s) + z := fun s => by
    show Complex.exp (deck 0 (Ray.logPath (around hWin z) (γ ω) s)) + z = _
    simp [deck]
  refine ⟨fun S hS r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun t ht => ?_⟩
  · change S ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω) at hS
    exact low_alive hS hr
  · change r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω) at hr
    exact (h1.isPath (p := sd k) (θ := θ) (j := 0)).arc r hr
  · change r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω) at hr
    have h4 : (Passage.ray hWin z (γ ω) k θ).pos r
        = IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) (γ ω) r + z := h1.pos_eq hr
    rw [h4]
    exact IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (h1.walks.pos_mem hr)
  · change Ray.live (around hWin z) (γ ω) t at ht
    obtain ⟨n, hn⟩ := ht
    obtain ⟨c1, c2, c3⟩ := h2.2.2 n
    refine ⟨(γ ω n).η, c1, c2, fun s hs => ?_, fun s u hsu hu => h3 n s u hsu (hu.trans hn)⟩
    rw [hpos, ← c3 s (hs.trans hn)]
    rfl

/-! ### A fresh interval after a given time -/

/-- A line which stays off a closed set after `ρ` has a fresh interval between `ρ` and `t`, off that
set and off its own trace up to `ρ`. -/
private theorem fresh_interval {A : Passage} {z : ℂ} (hA : Walk A z) {C : Set ℂ} (hC : IsClosed C)
    {ρ t : ℝ} (hρt : ρ < t) (ht : t ∈ A.I) (hoff : ∀ v ∈ Ioc ρ t, A.pos v ∉ C) :
    ∃ r v : ℝ, ρ < r ∧ r < v ∧ v < t ∧ (∀ s ∈ Icc r v, A.fresh s) ∧
      ∀ s ∈ Icc r v, A.pos s ∈ H ∧ A.pos s ∉ C ∧ A.pos s ∉ A.earlier ρ := by
  obtain ⟨η, hc, h0, hpos, hnc⟩ := hA.stage t ht
  set a₀ : ℝ := (ρ + t) / 2 with ha₀
  have hρa : ρ < a₀ := by rw [ha₀]; linarith
  have hat : a₀ < t := by rw [ha₀]; linarith
  set E : Set ℂ := (fun w => w + z) '' insert (0 : ℂ) (η '' Iic a₀) with hE
  have hEc : IsClosed E := by
    have h1 : Tendsto (fun x : ℝ => η (a₀ - ‖x‖)) (cocompact ℝ) (𝓝 0) := by
      refine h0.comp ?_
      have := tendsto_neg_atTop_atBot.comp (tendsto_norm_cocompact_atTop (E := ℝ))
      exact tendsto_atBot_add_const_left _ a₀ this
    have h2 := h1.isCompact_insert_range_of_cocompact
      (hc.comp (continuous_const.sub continuous_norm))
    have h3 : range (fun x : ℝ => η (a₀ - ‖x‖)) = η '' Iic a₀ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, sub_le_self _ (norm_nonneg x), rfl⟩
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨a₀ - s, ?_⟩
        show η (a₀ - ‖a₀ - s‖) = η s
        rw [Real.norm_of_nonneg (sub_nonneg.2 hs), sub_sub_cancel]
    rw [h3] at h2
    exact (h2.image (continuous_id.add continuous_const)).isClosed
  have hpast : A.pos '' Iic a₀ ⊆ E := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hpos s (le_trans hs hat.le)]
    exact ⟨η s, Or.inr ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨u, hu, hnew⟩ : ∃ u ∈ Icc a₀ t, η u ∉ insert (0 : ℂ) (η '' Iic a₀) := by
    have := hnc a₀ t hat le_rfl
    push Not at this
    exact this
  have hua : a₀ < u := lt_of_le_of_ne hu.1 fun e =>
    hnew (Or.inr ⟨u, e ▸ self_mem_Iic, rfl⟩)
  have huI : u ∈ A.I := hA.down t ht u hu.2
  have huE : A.pos u ∉ E := by
    rw [hpos u hu.2]
    rintro ⟨w, hw, e⟩
    exact hnew (add_right_cancel e ▸ hw)
  have hopen : IsOpen (H ∩ (E ∪ C)ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (hEc.union hC).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hopen.mem_nhds (show A.pos u ∈ H ∩ (E ∪ C)ᶜ from
      ⟨hA.mem u huI, fun h => h.elim huE (hoff u ⟨hρa.trans hua, hu.2⟩)⟩))
  set S : Set ℝ := Icc a₀ u ∩ A.pos ⁻¹' Metric.closedBall (A.pos u) δ with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hA.cont huI a₀).preimage_isClosed_of_isClosed isClosed_Icc Metric.isClosed_closedBall)
    inter_subset_left
  have hSne : S.Nonempty := ⟨u, right_mem_Icc.2 hua.le, Metric.mem_closedBall_self hδ.le⟩
  have h1S : sInf S ∈ S := hSc.sInf_mem hSne
  set s₁ := sInf S with hs₁
  have h1I : s₁ ∈ A.I := hA.down u huI s₁ h1S.1.2
  have h1O : A.pos s₁ ∈ H ∩ (E ∪ C)ᶜ := hball h1S.2
  have h1a : a₀ < s₁ := by
    refine lt_of_le_of_ne h1S.1.1 fun e => h1O.2 (Or.inl (hpast ⟨s₁, ?_, rfl⟩))
    exact e ▸ self_mem_Iic
  obtain ⟨d, hd, hdI, -, hdi, -⟩ := hA.arc s₁ h1I
  set M : ℝ := s₁ + d with hM
  have hMI : M ∈ A.I := hdI (right_mem_Icc.2 (by linarith))
  set y : ℝ → ℂ := fun r => A.pos (min r M) with hy
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun r =>
    ContinuousAt.comp (g := A.pos) (hA.contAt (hA.down M hMI _ (min_le_right _ _)))
      (continuous_id.min continuous_const).continuousAt
  have hye : ∀ r ≤ M, y r = A.pos r := fun r hr => by rw [hy]; simp only [min_eq_left hr]
  have hyl : LocArc y s₁ := by
    obtain ⟨d', hd', hc', hi'⟩ := hA.locArc h1I
    have e : EqOn y A.pos (Icc (s₁ - min d d') (s₁ + min d d')) := fun r hr =>
      hye r (by
        have := min_le_left d d'
        rw [hM]; linarith [hr.2])
    have hsub : Icc (s₁ - min d d') (s₁ + min d d') ⊆ Icc (s₁ - d') (s₁ + d') := by
      have := min_le_right d d'
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact ⟨_, lt_min hd hd', (hc'.mono hsub).congr e, (hi'.mono hsub).congr e.symm⟩
  have himg : ∀ r ≤ M, ∀ N : Set ℝ, y '' (Iic r \ N) = A.pos '' (Iic r \ N) := fun r hr N =>
    image_congr fun q hq => hye q (le_trans hq.1 hr)
  have h1M : s₁ ≤ M := by rw [hM]; linarith
  have hfr : Fr y s₁ := by
    intro N hN hcl
    rw [hye s₁ h1M, himg s₁ h1M] at hcl
    have hsub : A.pos '' (Iic s₁ \ N) ⊆ E ∪ A.pos '' (Icc a₀ s₁ \ interior N) := by
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      rcases le_total q a₀ with h5 | h5
      · exact Or.inl (hpast ⟨q, h5, rfl⟩)
      · exact Or.inr ⟨q, ⟨⟨h5, hq1⟩, fun h6 => hq2 (interior_subset h6)⟩, rfl⟩
    have hK : IsClosed (A.pos '' (Icc a₀ s₁ \ interior N)) :=
      ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn
        ((hA.cont h1I a₀).mono sdiff_subset)).isClosed
    rcases closure_minimal hsub (hEc.union hK) hcl with h5 | ⟨q, ⟨hq1, hq2⟩, e⟩
    · exact h1O.2 (Or.inl h5)
    · have hqS : q ∈ S := ⟨⟨hq1.1, hq1.2.trans h1S.1.2⟩, by
        show A.pos q ∈ Metric.closedBall (A.pos u) δ
        rw [e]; exact h1S.2⟩
      have h6 : q = s₁ := le_antisymm hq1.2 (csInf_le hSc.bddBelow hqS)
      exact hq2 (h6 ▸ mem_interior_iff_mem_nhds.2 hN)
  obtain ⟨d₁, hd₁, hfr'⟩ := IGBlueprint.Lib.N29_12Fin.fr_near hyc hyl hfr
  obtain ⟨d₂, hd₂, hO⟩ := Metric.eventually_nhds_iff.1
    ((hA.contAt h1I).eventually (hopen.mem_nhds h1O))
  set e := min d₁ (min (d₂ / 2) (s₁ - a₀) / 2) with he
  have he0 : 0 < e := lt_min hd₁ (half_pos (lt_min (half_pos hd₂) (sub_pos.2 h1a)))
  have e1 : e ≤ d₁ := min_le_left _ _
  have e2 : e ≤ d₂ / 4 := (min_le_right _ _).trans
    (by linarith [min_le_left (d₂ / 2) (s₁ - a₀)])
  have e3 : e ≤ (s₁ - a₀) / 2 := (min_le_right _ _).trans
    (by linarith [min_le_right (d₂ / 2) (s₁ - a₀)])
  have h1t : s₁ ≤ t := h1S.1.2.trans hu.2
  have hin : ∀ s ∈ Icc (s₁ - e) (s₁ - e / 2), s ≤ s₁ ∧ a₀ < s := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgood : ∀ s ∈ Icc (s₁ - e) (s₁ - e / 2), A.pos s ∈ H ∩ (E ∪ C)ᶜ := fun s hs =>
    hO (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2])
  refine ⟨s₁ - e, s₁ - e / 2, by linarith, by linarith, by linarith, fun s hs => ?_,
    fun s hs => ?_⟩
  · have hsI : s ∈ A.I := hA.down s₁ h1I s (hin s hs).1
    have hsM : s ≤ M := (hin s hs).1.trans h1M
    have h7 := hfr' s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨hA.arc s hsI, ⟨hsI, self_mem_Iic⟩, fun N hN hcl => h7 N hN ?_⟩
    have hI : A.I ∩ Iic s = Iic s := inter_eq_right.2 fun q hq => hA.down s hsI q hq
    rw [hI] at hcl
    rw [hye s hsM, himg s hsM]
    exact hcl
  · refine ⟨(hgood s hs).1, fun h => (hgood s hs).2 (Or.inr h), fun h => (hgood s hs).2 (Or.inl ?_)⟩
    refine closure_minimal ?_ hEc h
    exact (image_mono fun q hq => le_trans hq.2 hρa.le).trans hpast

/-! ### The interior line -/

private theorem isClosed_stopTrace {Ω : Type} {p q N : ℕ} (η : Fin p → Ω → ℝ≥0 → ℂ)
    (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q)
    (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (l : Fin N) (ω : Ω) :
    IsClosed (stopTrace η z γ k θ ξ σ ρ l ω) := by
  unfold stopTrace
  rcases ξ l with i | i
  · exact isClosed_closure
  · exact isClosed_closure

/-- **An interior line after a time, off a closed set.** One null set serves every time `ρ` and every
closed set `F`: `F` may hold stopped traces and whole lines. -/
theorem union_follows_ray_closed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (b : Steps) (h : Ω → HField) (hk : flowing k) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (z : ℂ) (θ : ℝ) (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (zs : ℕ → ℂ) (C : ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) θ h (C n)) :
    ∀ᵐ ω ∂P, ∀ (ρ : ℝ) (F : Set ℂ), IsClosed F →
      let A := Passage.ray hWin z (γ ω) k θ
      ∀ t, ρ < t → (∀ v ∈ Ioc ρ t, v ∈ A.I ∧ A.pos v ∉ F) →
        ∃ n a c, ρ < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ F) ∧
          joinedBy (Passage.ray hWin (zs n) (C n ω) k θ)
            (H \ (F ∪ closure (A.pos '' (A.I ∩ Iic ρ)))) (A.piece a c) := by
  have hz : ∀ n, zs n ∈ points hWin := fun n => hzs.1 ⟨n, rfl⟩
  set ζz : ℕ → ℂ := fun n => Nat.casesOn n z zs with hζz
  have hζH : ∀ n, ζz n ∈ QuantumZipper.H := fun n => by
    cases n with
    | zero => exact hγ.1
    | succ n => exact hz n
  set Fm : ℕ → HField → Ray := fun n => halfRay k θ b (ζz n) with hFm
  have hv : ∀ n, HalfVersion k θ b (ζz n) (Fm n) := fun n =>
    IGBlueprint.Lib.N43_2Fin.version hk hb (hζH n)
  have : IsProbabilityMeasure b.law := IGBlueprint.Lib.N43_2Fin.isProb_law hk hb
  have hl : (Background.proper hWin b.mean).law = b.law :=
    ite_eq_right IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  have hfam : OrdinaryFamily (.proper hWin b.mean) k b.law ζz (fun _ => θ) id
      (fun f n => Fm n f) :=
    ⟨hk, IGBlueprint.Lib.N43_1Fin.half_fits hb, inferInstance,
      ⟨aemeasurable_id, by rw [hl]; exact Measure.map_id⟩, fun n => (hv n).2,
      indep_graph measurable_id (measurable_pi_iff.2 fun n => (hv n).1)⟩
  have hshort := (IGBlueprint.Lib.N29_12Fin.frozen27_3 k hk).1 (.proper hWin b.mean) b.law ζz θ
    id (fun f n => Fm n f) hfam hzs
  filter_upwards [ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hshort),
    ae_eq_halfRay hk hb hlaw hγ, ae_all_iff.2 fun n => ae_eq_halfRay hk hb hlaw (hC n),
    ae_walk hk hb hγ, ae_all_iff.2 fun n => ae_walk hk hb (hC n),
    ae_all_iff.2 fun n => rays_no_separate P k θ z (zs n) hk b hb h
      hgff hlaw γ (C n) hγ (hC n)] with ω hsh e0 eC hA hD hns
  intro ρ F hF A t hρt hoff
  have htI : t ∈ A.I := (hoff t ⟨hρt, le_rfl⟩).1
  obtain ⟨r, v, hρr, hrv, hvt, hfr, hgood⟩ :=
    fresh_interval hA hF hρt htI fun w hw => (hoff w hw).2
  set O : Set ℂ := H ∩ Fᶜ ∩ (A.earlier (ρ))ᶜ with hO
  have hOo : IsOpen O := ((isOpen_lt continuous_const Complex.continuous_im).inter
    hF.isOpen_compl).inter isClosed_closure.isOpen_compl
  have hOm : ∀ s ∈ Icc r v, A.pos s ∈ O := fun s hs =>
    ⟨⟨(hgood s hs).1, (hgood s hs).2.1⟩, (hgood s hs).2.2⟩
  have hvI : v ∈ A.I := hA.down t htI v hvt.le
  have e1 : Passage.ray (Background.proper hWin b.mean).U (ζz 0) (Fm 0 (h ω)) k θ = A := by
    show Passage.ray hWin z (halfRay k θ b z (h ω)) k θ = _
    rw [← e0]
  have eS : ∀ n,
      Passage.ray (Background.proper hWin b.mean).U (ζz (n + 1)) (Fm (n + 1) (h ω)) k θ
        = Passage.ray hWin (zs n) (C n ω) k θ := fun n => by
    show Passage.ray hWin (zs n) (halfRay k θ b (zs n) (h ω)) k θ = _
    rw [← eC n]
  have hsh' := hsh r ((r + v) / 2) v (by linarith) (by linarith)
  simp only at hsh'
  rw [e1] at hsh'
  obtain ⟨m, hm0, s, hs, t₁, ht₁, w, hw, htw, hear, hag, -, -⟩ :=
    hsh' ⟨hrv, fun s hs => hA.down v hvI s hs.2, hfr⟩ O
      (hOo.mem_nhds (hOm r (left_mem_Icc.2 hrv.le)))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [eS n] at ht₁ hw hear hag
  set D := Passage.ray hWin (zs n) (C n ω) k θ with hDd
  have hsv : s < v := hs.2.trans (by linarith)
  have hρs : ρ < s := hρr.trans hs.1
  -- a time after `t`
  obtain ⟨c, htc, hcI, hcT⟩ : ∃ c, t < c ∧ c ∈ A.I ∧ ∀ q ∈ Icc t c, A.pos q ∉ F := by
    obtain ⟨d, hd, hdI, -⟩ := hA.arc t htI
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 ((hA.contAt htI).eventually
      (hF.isOpen_compl.mem_nhds (hoff t ⟨hρt, le_rfl⟩).2))
    have m1 := min_le_left d (ε / 2)
    have m2 := min_le_right d (ε / 2)
    have m0 : 0 < min d (ε / 2) := lt_min hd (half_pos hε)
    refine ⟨t + min d (ε / 2), by linarith, hdI ⟨by linarith, by linarith⟩, fun q hq => h3 ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  obtain ⟨T', hT'I, hwT', heq⟩ :=
    (hns n s v t₁ w hsv htw hvI hw hag.1).1 c hcI (hvt.trans htc)
  have hsc : s < c := hsv.trans (hvt.trans htc)
  have htT : t₁ < T' := htw.trans hwT'
  obtain ⟨ς, k1, k2, hfol⟩ := fol_of_piece hsc htT
    (fun q hq => (hA.locArc (hA.down c hcI q hq.2)))
    (fun q hq => ((hD n).locArc ((hD n).down T' hT'I q hq.2))) heq
  have hvc : v < c := hvt.trans htc
  have h1 : ς s ≤ ς v := hfol.mono.monotoneOn (left_mem_Icc.2 hsc.le) ⟨hsv.le, hvc.le⟩ hsv.le
  have h2 : ς v < T' := by
    rw [← k2]
    exact hfol.mono ⟨hsv.le, hvc.le⟩ (right_mem_Icc.2 hsc.le) hvc
  have hvT : ς v ∈ D.I := (hD n).down T' hT'I _ h2.le
  have hpiece : D.piece (ς v) T' = A.piece v c := by
    have h3 := arc_of_fol (α := A.pos) (β := D.pos) (σ := ς) hvc (hA.cont hcI v)
      (by rw [k2]; exact (hD n).cont hT'I _) (hfol.mono' hsv.le le_rfl)
    rw [k2] at h3
    exact h3.symm
  refine ⟨n, v, c, hρs.trans hsv, hvt, htc, fun q hq => hA.down c hcI q hq.2, fun q hq => ?_,
    ς v, T', h2, fun q hq => (hD n).down T' hT'I q hq.2, fun q hqI hq => ?_, hpiece⟩
  · rcases le_or_gt q t with h3 | h3
    · exact (hoff q ⟨(hρs.trans hsv).trans_le hq.1, h3⟩).2
    · exact hcT q ⟨h3.le, hq.2⟩
  have hDO : D.pos q ∈ O := by
    rcases le_or_gt q t₁ with h3 | h3
    · exact hear (subset_closure ⟨q, ⟨hqI, h3⟩, rfl⟩)
    · obtain ⟨r', hr', -, h4⟩ := IGBlueprint.Lib.N29_12Fin.Fol.img
        (hfol.mono' le_rfl hvc.le) hsv.le (q := q) ⟨by rw [k1]; exact h3.le, hq⟩
      rw [h4]
      exact hOm r' ⟨hs.1.le.trans hr'.1, hr'.2⟩
  exact ⟨hDO.1.1, fun hU => hU.elim hDO.1.2 hDO.2⟩

/-- `UnionRunRayMany` with a closed set `G` added to what is given, and with monotone stops asked of
the continued line only. -/
theorem union_follows_ray_many_closed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (b : Steps) (h : Ω → HField) (hk : flowing k) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (p q N : ℕ) (z : Fin q → ℂ) (θ : Fin q → ℝ) (η : Fin p → Ω → ℝ≥0 → ℂ) (γ : Fin q → Ω → Ray)
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (j : Fin N) (i : Fin q) (hj : ξ j = .inr i) (hlast : ∀ l, j < l → ξ l ≠ .inr i)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (hmono : ∀ l, l < j → ξ l = .inr i → ∀ᵐ ω ∂P, ρ l ω ≤ ρ j ω)
    (zs : ℕ → ℂ) (C : ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (θ i) h (C n)) :
    ∀ᵐ ω ∂P, ∀ G : Set ℂ, IsClosed G →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      let T := (⋃ (l : Fin N) (_ : ξ l ≠ .inr i), stopTrace η z γ k θ ξ σ ρ l ω) ∪ G
      ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ T) →
        ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ T) ∧
          joinedBy (Passage.ray hWin (zs n) (C n ω) k (θ i)) (manyRest η z γ k θ ξ σ ρ ω \ G)
            (A.piece a c) := by
  have hmo : ∀ᵐ ω ∂P, ∀ l, l < j → ξ l = .inr i → ρ l ω ≤ ρ j ω := by
    refine ae_all_iff.2 fun l => ?_
    by_cases h1 : l < j ∧ ξ l = .inr i
    · exact (hmono l h1.1 h1.2).mono fun ω h2 _ _ => h2
    · exact ae_of_all _ fun ω a b => absurd ⟨a, b⟩ h1
  filter_upwards [union_follows_ray_closed P k b h hk hb hgff hlaw (z i) (θ i) (γ i) hγ zs C hzs hC,
    hmo] with ω hcore hm
  intro G hG A T t hρt hoff
  have hTc : IsClosed T := (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
    isClosed_stopTrace η z γ k θ ξ σ ρ l ω).union hG
  have hown : stopTrace η z γ k θ ξ σ ρ j ω = closure (A.pos '' (A.I ∩ Iic (ρ j ω))) := by
    unfold stopTrace
    rw [hj]
    rfl
  have hU : (⋃ l, stopTrace η z γ k θ ξ σ ρ l ω)
      = (⋃ (l : Fin N) (_ : ξ l ≠ .inr i), stopTrace η z γ k θ ξ σ ρ l ω)
        ∪ closure (A.pos '' (A.I ∩ Iic (ρ j ω))) := by
    refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset
      (iUnion₂_subset fun l _ => subset_iUnion (fun l => stopTrace η z γ k θ ξ σ ρ l ω) l)
      (hown ▸ subset_iUnion (fun l => stopTrace η z γ k θ ξ σ ρ l ω) j))
    by_cases hξ : ξ l = .inr i
    swap
    · exact subset_union_of_subset_left (fun x hx => mem_iUnion₂.2 ⟨l, hξ, hx⟩) _
    refine subset_union_of_subset_right ?_ _
    have hρl : ρ l ω ≤ ρ j ω := by
      rcases lt_trichotomy l j with h3 | h3 | h3
      · exact hm l h3 hξ
      · rw [h3]
      · exact absurd hξ (hlast l h3)
    unfold stopTrace
    rw [hξ]
    exact closure_mono (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hρl)))
  have hrest : manyRest η z γ k θ ξ σ ρ ω \ G = H \ (T ∪ closure (A.pos '' (A.I ∩ Iic (ρ j ω)))) := by
    rw [manyRest, hU, Set.sdiff_sdiff, union_right_comm]
  rw [hrest]
  exact hcore (ρ j ω) T hTc t hρt hoff

theorem union_follows_ray_many : UnionRunRayMany := by
  intro Ω _ P _ k b h hk hb hgff hlaw p q N x φ z θ η ζ γ _ hγ ξ σ ρ _ _ _ hmono j i hj hlast
    zs C hzs hC
  filter_upwards [union_follows_ray_many_closed P k b h hk hb hgff hlaw p q N z θ η γ ξ σ ρ j i hj
    hlast (hγ i) (fun l hl hξ => (hmono l j hl (hξ.trans hj.symm)).mono fun ω h2 => h2.2)
    zs C hzs hC] with ω hω
  have := hω ∅ isClosed_empty
  simpa only [union_empty, sdiff_empty] using this

/-! ### The boundary line -/

/-- The boundary line and the stage sampled from its field. -/
private theorem ae_line {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (hr : (b.word k x θ).ready) :
    ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} ∧ InjOn (η ω) {t | (t : ℝ≥0∞) < ζ ω} ∧
      (let a := sampleStage (k, b.word k x θ, IGBlueprint.Lib.N27_3.startField k x θ (h ω));
        a.life = ζ ω ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → a.η t = η ω t - x) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨h', Y, hT, -, -, hlaw, hlawY, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have hsam := ae_of_ae_map hlaw.1
    (hlaw.2.symm ▸ IGBlueprint.Lib.N42_1Fin.sampler.2 k hko (b.word k x θ) hr)
  have hsimple := ae_of_ae_map hlawY.1
    (hlawY.2.symm ▸ IGBlueprint.Lib.N7_2Fin.ae_facts hko hr)
  filter_upwards [hae, hsam, hsimple, IGBlueprint.Lib.N5_2.ae_continuousOn hF] with ω h2 h3 h4 h5
  obtain ⟨-, -, hl, hη, -⟩ := h2
  have hsf : h' ω = IGBlueprint.Lib.N27_3.startField k x θ (h ω) :=
    IGBlueprint.Lib.N5_2.translate_eq_pullAdd (hT ω)
  have hXY : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t = (Y ω).η t + x := fun t ht => by
    rw [hη t ht]; ring
  refine ⟨h5, fun s hs t ht hst => ?_, ?_⟩
  · have hs' : (s : ℝ≥0∞) < ζ ω := hs
    have ht' : (t : ℝ≥0∞) < ζ ω := ht
    rw [hXY s hs'.le, hXY t ht'.le] at hst
    exact h4.2.2.1.1 (show (s : ℝ≥0∞) < (Y ω).life from hl.symm ▸ hs')
      (show (t : ℝ≥0∞) < (Y ω).life from hl.symm ▸ ht') (add_right_cancel hst)
  · have h3' : sampleStage (k, b.word k x θ, h' ω) = Y ω := h3
    rw [hsf] at h3'
    intro a
    show a.life = ζ ω ∧ _
    rw [show a = Y ω from h3']
    exact ⟨hl, hη⟩

/-- From the continuation threshold the boundary line has no lifetime. -/
private theorem ae_dead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (hr : ¬(b.word k x θ).ready) : ∀ᵐ ω ∂P, ζ ω = 0 := by
  have hwo := IGBlueprint.Lib.N5_2.word_ordered b k x θ
  obtain ⟨h', Y, -, -, -, -, -, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  filter_upwards [hae] with ω h2
  obtain ⟨-, -, hl, -, β, hp⟩ := h2
  have hfp := hp.isForcePath
  have hl0 : (Y ω).life = 0 := by
    by_contra hne
    refine hr ⟨hwo, fun hthr => ?_⟩
    have h5 := hfp.not_threshold (t := 0) (by simpa using pos_iff_ne_zero.2 hne)
    refine h5 ?_
    have e0 : (Y ω).W 0 = 0 := hp.1
    have e1 : (fun i => (Y ω).toDrive.left (b.word k x θ) i 0) = (b.word k x θ).xL :=
      funext fun i => hfp.vL_zero i
    have e2 : (fun j => (Y ω).toDrive.right (b.word k x θ) j 0) = (b.word k x θ).xR :=
      funext fun j => hfp.vR_zero j
    rw [e0, e1, e2]
    exact hthr
  rw [← hl, hl0]

/-- **A boundary line after a time, off a closed set**, from the covering of a boundary line by
interior lines. One null set serves every time `σ` and every closed set `F`. -/
theorem union_follows_line_closed_of (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (b : Steps) (h : Ω → HField) (hk : flowing k)
    (hb : b.valid) (hlaw : HasLawOn P h b.law) (x φ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (zs : ℕ → ℂ) (C : ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) φ h (C n)) :
    ∀ᵐ ω ∂P, ∀ (σ : ℝ≥0∞) (F : Set ℂ), IsClosed F →
      ∀ t : ℝ≥0, σ < t → (t : ℝ≥0∞) < ζ ω →
        (∀ v : ℝ≥0, σ < v → v ≤ t → η ω v ∈ H ∧ η ω v ∉ F) →
        ∃ n, ∃ a c : ℝ≥0, σ < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ ω ∧
          (∀ v ∈ Icc a c, η ω v ∈ H ∧ η ω v ∉ F) ∧
          joinedBy (Passage.ray hWin (zs n) (C n ω) k φ)
            (H \ (F ∪ closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ}))) (linePiece (η ω) a c) := by
  by_cases hr : (b.word k x φ).ready
  swap
  · filter_upwards [ae_dead hk hη hr] with ω h0 σ F _ t _ ht
    rw [h0] at ht
    exact absurd ht not_lt_zero
  have hz : ∀ n, zs n ∈ QuantumZipper.H := fun n => hzs.1 ⟨n, rfl⟩
  have hc := ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hcov k x φ b zs hk hb hr hzs)
  filter_upwards [hc, ae_line hk hη hr, ae_all_iff.2 fun n => ae_eq_halfRay hk hb hlaw (hC n),
    ae_all_iff.2 fun n => ae_walk hk hb (hC n)] with ω hcω hline eC hD
  intro σ F hF t hσt htζ hoff
  obtain ⟨hcont, hinj, hlife, hη'⟩ := hline
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ≥0, σ = s₀ :=
    ⟨σ.toNNReal, (ENNReal.coe_toNNReal (hσt.trans ENNReal.coe_lt_top).ne).symm⟩
  rw [hs₀, ENNReal.coe_lt_coe] at hσt
  have hs₀ζ : (s₀ : ℝ≥0∞) < ζ ω := (ENNReal.coe_lt_coe.2 hσt).trans htζ
  have hbelow : ∀ w : ℝ≥0, (w : ℝ≥0∞) < ζ ω → Iic w ⊆ {v : ℝ≥0 | (v : ℝ≥0∞) ≤ ζ ω} :=
    fun w hw v hv => (ENNReal.coe_le_coe.2 hv).trans hw.le
  set K : Set ℂ := η ω '' Iic s₀ with hK
  have hKc : IsClosed K := by
    have h1 : IsCompact (Iic s₀) := by
      rw [show Iic s₀ = Icc 0 s₀ from (Icc_bot).symm]
      exact isCompact_Icc
    exact (h1.image_of_continuousOn (hcont.mono (hbelow s₀ hs₀ζ))).isClosed
  have hnK : ∀ w : ℝ≥0, s₀ < w → (w : ℝ≥0∞) < ζ ω → η ω w ∉ K := by
    rintro w h1 h2 ⟨a, ha, e⟩
    have := hinj (show (a : ℝ≥0∞) < ζ ω from (ENNReal.coe_le_coe.2 ha).trans_lt hs₀ζ) h2 e
    exact absurd (this ▸ ha : w ≤ s₀) (not_le.2 h1)
  have hHo : IsOpen (H ∩ Fᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter hF.isOpen_compl
  obtain ⟨r, hr1, hr2⟩ := exists_between hσt
  obtain ⟨u, hu1, hu2⟩ := exists_between hr2
  have hoffT : η ω t ∈ H ∩ Fᶜ :=
    hoff t (by rw [hs₀]; exact ENNReal.coe_lt_coe.2 hσt) le_rfl
  -- a time after `t`
  obtain ⟨v, htv, hvζ, hvO⟩ : ∃ v : ℝ≥0, t < v ∧ (v : ℝ≥0∞) < ζ ω ∧
      ∀ w ∈ Icc t v, η ω w ∈ H ∩ Fᶜ := by
    have h1 : {w : ℝ≥0 | (w : ℝ≥0∞) < ζ ω} ∈ 𝓝 t :=
      (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds htζ
    have h2 : ContinuousAt (η ω) t :=
      hcont.continuousAt (mem_of_superset h1 fun w (hw : (w : ℝ≥0∞) < ζ ω) => hw.le)
    have h3 : η ω ⁻¹' (H ∩ Fᶜ) ∈ 𝓝 t := h2.preimage_mem_nhds (hHo.mem_nhds hoffT)
    obtain ⟨b', hb', hsub⟩ := exists_Ico_subset_of_mem_nhds (inter_mem h3 h1) (exists_gt t)
    obtain ⟨v, hv1, hv2⟩ := exists_between hb'
    exact ⟨v, hv1, (hsub ⟨hv1.le, hv2⟩).2,
      fun w hw => (hsub ⟨hw.1, hw.2.trans_lt hv2⟩).1⟩
  have hgood : ∀ w ∈ Icc r v, (w : ℝ≥0∞) < ζ ω ∧ η ω w ∈ H ∩ Fᶜ ∩ Kᶜ := by
    intro w hw
    have h1 : (w : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 hw.2).trans_lt hvζ
    have h2 : s₀ < w := hr1.trans_le hw.1
    refine ⟨h1, ?_, hnK w h2 h1⟩
    rcases le_total w t with h3 | h3
    · exact hoff w (by rw [hs₀]; exact ENNReal.coe_lt_coe.2 h2) h3
    · exact hvO w ⟨h3, hw.2⟩
  have hOo : IsOpen (H ∩ Fᶜ ∩ Kᶜ) := hHo.inter hKc.isOpen_compl
  have him : ∀ w : ℂ, w - (x : ℂ) ∈ H ↔ w ∈ H := fun w => by
    show 0 < (w - (x : ℂ)).im ↔ 0 < w.im
    simp
  have hrv : r ≤ v := (hr2.trans htv).le
  have huv : u < v := hu2.trans htv
  have hrg := hgood r (left_mem_Icc.2 hrv)
  obtain ⟨n, s, hs, clk, e₁, e₂, he, hsub, hear, cm, cc, k1, k2, kp⟩ :=
    hcω r u v hu1 huv (hvζ.trans_eq hlife.symm) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [hη' w (hgood w hw).1.le, him]
      exact (hgood w hw).2.1.1) (H ∩ Fᶜ ∩ Kᶜ) (hOo.mem_nhds (by
        rw [hη' r hrg.1.le, sub_add_cancel]
        exact hrg.2))
  have eS : Passage.ray hWin (zs n) (halfRay k φ b (zs n) (h ω)) k φ
      = Passage.ray hWin (zs n) (C n ω) k φ := by rw [← eC n]
  rw [eS] at hsub hear kp
  set D := Passage.ray hWin (zs n) (C n ω) k φ with hDd
  set β : ℝ → ℂ := fun w => η ω w.toNNReal with hβ
  have hsv : s < v := hs.2.trans huv
  obtain ⟨a, ha, hau⟩ : ∃ a ∈ Icc e₁ e₂, clk a = u :=
    intermediate_value_Icc he.le cc ⟨by rw [k1]; exact_mod_cast hs.2.le,
      by rw [k2]; exact_mod_cast huv.le⟩
  have ha2 : a < e₂ := lt_of_le_of_ne ha.2 fun e => by
    rw [e, k2] at hau
    exact huv.ne (NNReal.coe_injective hau.symm)
  have hDI : e₂ ∈ D.I := hsub self_mem_Iic
  have hclk : ∀ w ∈ Icc e₁ e₂, (clk w).toNNReal ≤ v ∧ D.pos w = β (clk w) := by
    intro w hw
    have h1 : clk w ≤ v := by
      rw [← k2]
      exact cm.monotoneOn hw (right_mem_Icc.2 he.le) hw.2
    have h2 : (clk w).toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 h1
    refine ⟨h2, ?_⟩
    rw [kp w hw, hη' _ ((ENNReal.coe_le_coe.2 h2).trans hvζ.le), sub_add_cancel]
  have hβc : ContinuousOn β (Icc (u : ℝ) v) :=
    hcont.comp continuous_real_toNNReal.continuousOn fun w hw =>
      hbelow v hvζ (Real.toNNReal_le_iff_le_coe.2 hw.2)
  have hpiece : D.piece a e₂ = linePiece (η ω) u v := by
    have hsubI : Icc a e₂ ⊆ Icc e₁ e₂ := Icc_subset_Icc_left ha.1
    have h3 := arc_of_fol (α := D.pos) (β := β) (σ := clk) ha2 ((hD n).cont hDI a)
      (by rw [hau, k2]; exact hβc)
      ⟨cc.mono hsubI, cm.mono hsubI, fun w hw => ((hclk w (hsubI hw)).2).symm⟩
    rw [hau, k2] at h3
    exact h3
  have huI : ∀ w ∈ Icc u v, w ∈ Icc r v := fun w hw => ⟨hu1.le.trans hw.1, hw.2⟩
  refine ⟨n, u, v, by rw [hs₀]; exact ENNReal.coe_lt_coe.2 (hr1.trans hu1), hu2, htv, hvζ,
    fun w hw => ?_, a, e₂, ha2,
    fun w hw => (hD n).down e₂ hDI w hw.2, fun w _ hwa => ?_, hpiece⟩
  · exact (hgood w (huI w hw)).2.1
  have hDO : D.pos w ∈ H ∩ Fᶜ ∩ Kᶜ := by
    rcases le_or_gt w e₁ with h1 | h1
    · exact hear w h1
    · have hwm : w ∈ Icc e₁ e₂ := ⟨h1.le, hwa.trans ha.2⟩
      have h2 : s ≤ clk w := by
        rw [← k1]
        exact cm.monotoneOn (left_mem_Icc.2 he.le) hwm h1.le
      have h3 : clk w ≤ u := by
        rw [← hau]
        exact cm.monotoneOn hwm ha hwa
      rw [(hclk w hwm).2]
      refine (hgood _ ⟨?_, ?_⟩).2
      · exact (Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg s).trans h2)).2
          ((NNReal.coe_le_coe.2 hs.1.le).trans h2)
      · exact (Real.toNNReal_le_iff_le_coe.2 h3).trans huv.le
  refine ⟨hDO.1.1, fun hU => hU.elim hDO.1.2 fun h' => hDO.2 (closure_minimal ?_ hKc h')⟩
  rintro _ ⟨q', hq', rfl⟩
  exact ⟨q', ENNReal.coe_le_coe.1 (le_trans hq' hs₀.le), rfl⟩

/-- `UnionRunLineMany` with a closed set `G` added to what is given, and with monotone stops asked
of the continued line only. -/
theorem union_follows_line_many_closed_of (hcov : CoverShared) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (b : Steps) (h : Ω → HField) (hk : flowing k)
    (hb : b.valid) (hlaw : HasLawOn P h b.law) (p q N : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ)
    (θ : Fin q → ℝ) (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (j : Fin N) (i : Fin p) (hj : ξ j = .inl i) (hlast : ∀ l, j < l → ξ l ≠ .inl i)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hmono : ∀ l, l < j → ξ l = .inl i → ∀ᵐ ω ∂P, σ l ω ≤ σ j ω)
    (zs : ℕ → ℂ) (C : ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (φ i) h (C n)) :
    ∀ᵐ ω ∂P, ∀ G : Set ℂ, IsClosed G →
      let T := (⋃ (l : Fin N) (_ : ξ l ≠ .inl i), stopTrace η z γ k θ ξ σ ρ l ω) ∪ G
      ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
        (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ T) →
        ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
          (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ T) ∧
          joinedBy (Passage.ray hWin (zs n) (C n ω) k (φ i)) (manyRest η z γ k θ ξ σ ρ ω \ G)
            (linePiece (η i ω) a c) := by
  have hmo : ∀ᵐ ω ∂P, ∀ l, l < j → ξ l = .inl i → σ l ω ≤ σ j ω := by
    refine ae_all_iff.2 fun l => ?_
    by_cases h1 : l < j ∧ ξ l = .inl i
    · exact (hmono l h1.1 h1.2).mono fun ω h2 _ _ => h2
    · exact ae_of_all _ fun ω a b => absurd ⟨a, b⟩ h1
  filter_upwards [union_follows_line_closed_of hcov P k b h hk hb hlaw (x i) (φ i) (η i) (ζ i) hη
    zs C hzs hC, hmo] with ω hcore hm
  intro G hG T t hσt htζ hoff
  have hTc : IsClosed T := (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
    isClosed_stopTrace η z γ k θ ξ σ ρ l ω).union hG
  have hown : stopTrace η z γ k θ ξ σ ρ j ω
      = closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) := by
    unfold stopTrace
    rw [hj]
    rfl
  have hU : (⋃ l, stopTrace η z γ k θ ξ σ ρ l ω)
      = (⋃ (l : Fin N) (_ : ξ l ≠ .inl i), stopTrace η z γ k θ ξ σ ρ l ω)
        ∪ closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) := by
    refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset
      (iUnion₂_subset fun l _ => subset_iUnion (fun l => stopTrace η z γ k θ ξ σ ρ l ω) l)
      (hown ▸ subset_iUnion (fun l => stopTrace η z γ k θ ξ σ ρ l ω) j))
    by_cases hξ : ξ l = .inl i
    swap
    · exact subset_union_of_subset_left (fun x hx => mem_iUnion₂.2 ⟨l, hξ, hx⟩) _
    refine subset_union_of_subset_right ?_ _
    have hσl : σ l ω ≤ σ j ω := by
      rcases lt_trichotomy l j with h3 | h3 | h3
      · exact hm l h3 hξ
      · rw [h3]
      · exact absurd hξ (hlast l h3)
    unfold stopTrace
    rw [hξ]
    exact closure_mono (image_mono fun t ht => le_trans ht hσl)
  have hrest : manyRest η z γ k θ ξ σ ρ ω \ G
      = H \ (T ∪ closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω})) := by
    rw [manyRest, hU, Set.sdiff_sdiff, union_right_comm]
  rw [hrest]
  exact hcore (σ j ω) T hTc t hσt htζ hoff

/-- The line theorem, from the covering of a boundary line by interior lines. -/
theorem union_follows_line_many_of (hcov : CoverShared) : UnionRunLineMany := by
  intro Ω _ P _ k b h hk hb _ hlaw p q N x φ z θ η ζ γ hη _ ξ σ ρ _ _ _ hmono j i hj hlast
    zs C hzs hC
  filter_upwards [union_follows_line_many_closed_of hcov P k b h hk hb hlaw p q N x φ z θ η ζ γ ξ σ
    ρ j i hj hlast (hη i) (fun l hl hξ => (hmono l j hl (hξ.trans hj.symm)).mono fun ω h2 => h2.1)
    zs C hzs hC] with ω hω
  have := hω ∅ isClosed_empty
  simpa only [union_empty, sdiff_empty] using this

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.union_follows_ray_closed
#print axioms IGBlueprint.PrintedIV.union_follows_ray_many_closed
#print axioms IGBlueprint.PrintedIV.union_follows_ray_many
#print axioms IGBlueprint.PrintedIV.union_follows_line_closed_of
#print axioms IGBlueprint.PrintedIV.union_follows_line_many_closed_of
#print axioms IGBlueprint.PrintedIV.union_follows_line_many_of
