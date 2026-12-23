import IGBlueprint.Lib.ExtMillerWuReal
import IGBlueprint.Lib.ExtMillerWuFam
import IGBlueprint.Lib.N10_5Expo
import IGBlueprint.Lib.N5_2Ready

/-!
# Miller–Wu, intersection dimension: the pure system on the path space
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib

theorem toCPath_canon : toCPath canonBM continuous_canonBM = id := rfl

/-- There is one Wiener measure. -/
theorem wiener_unique {μ ν : Measure CPath} (hμ : IsBrownianReal canonBM μ)
    (hν : IsBrownianReal canonBM ν) : μ = ν := by
  have := ExtYuOne.bm_prob hμ
  have := ExtYuOne.bm_prob hν
  have h := QuantumZipper.RS.map_toCPath_eq hμ.toIsPreBrownianReal hν.toIsPreBrownianReal
    measurable_canonBM measurable_canonBM continuous_canonBM continuous_canonBM
  rwa [toCPath_canon, Measure.map_id, Measure.map_id] at h

/-- The driver in real time. -/
def cDr (κ ρ : ℝ) (f : CPath) (s : ℝ) : ℝ := cD κ ρ f s.toNNReal

/-- Drivers which never swallow a point on the left. -/
def SwL : Set (ℝ≥0 → ℝ) :=
  ⋂ n : ℕ, ⋂ m : ℕ, LP.LP3.aliveSet (-1) (1 / ((n : ℝ) + 1)) (by positivity) (m : ℝ≥0)

theorem measurableSet_SwL : MeasurableSet SwL :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => LP.LP3.measurableSet_aliveSet _ _ _ _

theorem mem_SwL_iff {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) :
    W ∈ SwL ↔ ∀ x : ℝ, 0 < x → ∀ t : ℝ≥0, Alive (fun s : ℝ => -W s.toNNReal) x t := by
  have hd : LP.LP3.pathDrive (-1) W = fun s : ℝ => -W s.toNNReal := funext fun s => neg_one_mul _
  have hc : Continuous fun s : ℝ => -W s.toNNReal := (hW.comp continuous_real_toNNReal).neg
  simp only [SwL, mem_iInter, LP.LP3.mem_aliveSet_iff hW hW0, hd]
  have hcv : ∀ (x : ℝ) (t : ℝ≥0), 0 < x → (LP.LP3.Alive (fun s : ℝ => -W s.toNNReal) x t ↔
      Alive (fun s : ℝ => -W s.toNNReal) x t) := fun x t hx =>
    ⟨fun ⟨v, hv⟩ => N2_6.alive_of_isForwardSol t.coe_nonneg
      (by simpa [hW0] using hx) hv, N2_6.isForwardSol_of_alive⟩
  constructor
  · intro h x hx t
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    obtain ⟨m, hm⟩ := exists_nat_ge t
    exact (((hcv _ _ (by positivity)).1 (h n m)).of_le hc hn.le (NNReal.coe_nonneg _)).mono
      (NNReal.coe_le_coe.2 hm)
  · intro h n m
    exact (hcv _ _ (by positivity)).2 (h _ (by positivity) _)

/-- **The pure driver never swallows the left side and swallows the right side.** -/
theorem ae_wiener {k ρ : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₃ : ρ < k / 2 - 2)
    {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, cD k ρ f ∈ SwS ∧ cD k ρ f ∈ SwL := by
  obtain ⟨ν, hν, h1⟩ := exists_wiener hk hρ hρ₃
  rw [wiener_unique hν hμ] at h1
  refine h1.and ?_
  have hleg := legal_right hρ
  obtain ⟨e, X, hR, -, hlaw⟩ : IsStageLaw k (wl [] ρ) (stageLaw k (wl [] ρ)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hleg.1)
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hk hleg
    rw [← hlaw] at this
    exact ae_of_ae_map hR.1.aemeasurable this
  have hex := N10_5.expoLeft (k := k) (l := []) (r := [ρ]) hk (wl [] ρ) ⟨rfl, rfl⟩
    (N5_2.ready_of_legal hleg) (fun z _ => by
      have : (wl [] ρ).cum .left z = 0 := Finset.sum_eq_zero fun i _ => i.elim0
      rw [this, avoid]; linarith)
  obtain ⟨F, B, hP, hE⟩ := hR.2.1
  have hpath : ∀ᵐ ω ∂e.law, Gap k ρ (fun t => (X ω).W t)
      (fun t => (X ω).toDrive.right (wl [] ρ) (0 : Fin 1) t - (X ω).W t) (fun t => B t ω) := by
    filter_upwards [hgood, hE.2.2.2.2] with ω h1 h2
    have h4 : (Drive.life ∘ Stage.toDrive ∘ X) ω = ⊤ := h1.2.1
    rw [h4] at h2
    exact bessel_of_path hρ rfl (fun i => i.elim0) rfl h2
  obtain ⟨b, hbm, hbc, -, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hE.1.1
  have hμ' : e.law.map (toCPath b hbc) = μ := wiener_unique
    (QuantumZipper.RS.isBrownianReal_canonBM hbB.toIsPreBrownianReal hbm hbc) hμ
  rw [← hμ', ae_map_iff (measurable_toCPath hbm hbc).aemeasurable
    (measurableSet_SwL.preimage (measurable_cD hk hρ))]
  have hD := ae_eq_cD (W := fun t ω => (X ω).W t) hk hρ hbm hbc hbB.toIsPreBrownianReal hbe
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  have hrat : ∀ᵐ ω ∂e.law, ∀ n : ℕ, ∀ T : ℝ, 0 ≤ T → ((T.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life →
      ∃ u : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) (-(1 / ((n : ℝ) + 1))) T u :=
    ae_all_iff.2 fun n => hex (1 / ((n : ℝ) + 1)) (by positivity) (fun x hx => by
      obtain ⟨b, hb⟩ := hx
      have hb' : (x, b) ∈ [((0 : ℝ), ρ)] := hb
      have : x = 0 := by simpa using (Prod.ext_iff.1 (List.mem_singleton.1 hb')).1
      rw [this]; positivity) e X hR
  filter_upwards [hD, hpath, hrat, hgood] with ω h1 h2 h3 h4
  rw [← h1]
  have hc : Continuous fun s : ℝ => -(X ω).W s.toNNReal := (h2.1.comp continuous_real_toNNReal).neg
  refine (mem_SwL_iff h2.1 h2.2.1).2 fun x hx t => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  obtain ⟨u, hu, hu2⟩ := h3 n t t.coe_nonneg (by rw [h4.2.1]; exact ENNReal.coe_lt_top)
  have hneg : ∀ s ∈ Icc (0 : ℝ) t, u s < 0 := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have h0 : u 0 < 0 := by
      have := (hu2 0 ⟨le_rfl, t.coe_nonneg⟩).2
      rw [this]
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simpa [h2.2.1] using hp
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs.1 (hu.mono (Icc_subset_Icc_right hs.2)) ⟨h0.le, hcon⟩
    exact (hu2 r ⟨hr.1, hr.2.trans hs.2⟩).1 hr0
  refine Alive.of_le hc ⟨fun s => -u s, hu.neg, fun s hs => ⟨neg_pos.2 (hneg s hs), ?_⟩⟩ hn.le
    t.coe_nonneg
  have h5 := (hu2 s hs).2
  have h6 : ∫ r in (0 : ℝ)..s, 2 / -u r = -∫ r in (0 : ℝ)..s, 2 / u r := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ => div_neg _
  beta_reduce
  rw [h6, h5]
  ring

/-- The pure driver hits between `x` and `y`. -/
def HD (κ ρ x y : ℝ) : Set CPath :=
  {f | ∃ s : ℝ≥0, Alive (cDr κ ρ f) y s ∧ ¬ Alive (cDr κ ρ f) x s}

/-- **The one-force system on the good paths.** -/
theorem exists_sys {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) :
    ∃ G : Set CPath, (∀ E : Set CPath, (μ.comap (Subtype.val : G → CPath) : Measure G) {g : G | (g : CPath) ∈ E} = μ E) ∧
      (∀ p : CPath → Prop, (∀ᵐ f ∂μ, p f) →
        ∀ᵐ g ∂(μ.comap (Subtype.val : G → CPath) : Measure G), p (Subtype.val g)) ∧
      (∀ E : Set CPath, MeasurableSet {g : G | (g : CPath) ∈ E} → NullMeasurableSet E μ) ∧
      ∃ (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace G)) (B T V : ℝ≥0 → G → ℝ),
        Sys κ ρ (μ.comap ((↑) : G → CPath)) 𝓕 B T V ∧ ∀ g : G, dr T V g = cDr κ ρ g := by
  have := ExtYuOne.bm_prob hμ
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hc : 0 < (ρ + 2) / κ := div_pos h2 hκ
  have h0 : ∀ᵐ f ∂μ, canonBM 0 f = 0 := hμ.toIsPreBrownianReal.eval_zero_ae_eq_zero
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 ((ae_BesG (κ := κ) (ρ := ρ) hκ hρ hμ).and h0))
  set G : Set CPath := Nᶜ
  have hGm : MeasurableSet G := hNm.compl
  have hGae : ∀ᵐ f ∂μ, f ∈ G := measure_eq_zero_iff_ae_notMem.1 hN0
  have hGg : ∀ f ∈ G, f ∈ BesG κ ρ ∧ canonBM 0 f = 0 := fun f hf => by
    by_contra h
    exact hf (hN h)
  have hmp := Sec2.T24Bridge.measurePreserving_conull_subtype hGm hGae
  set 𝓕 := Bessel.natFilt measurable_canonBM
  have hF := OneForce.isFilteredBrownianReal_natFilt hμ measurable_canonBM
  have hTa : ∀ t, Measurable[𝓕 t] fun f => cT κ ρ f t := fun t =>
    (Bessel.besselProc_measurable 𝓕 (fun t => (Bessel.natFilt_adapted measurable_canonBM t).neg)
      (fun ω => (continuous_canonBM ω).neg) hc t).const_mul _
  refine ⟨G, fun E => ?_, fun p hp => hmp.quasiMeasurePreserving.ae hp,
    fun E hE => ?_,
    Sec2.T24Bridge.pullbackFiltration 𝓕 ((↑) : G → CPath) measurable_subtype_coe,
    fun t g => canonBM t g, fun t g => cT κ ρ g t,
    fun t g => 2 / (ρ + 2) * (cT κ ρ g t + √κ * canonBM t g),
    ⟨hκ, hρ, ?_, fun g => continuous_canonBM g, fun t => ?_, fun g => ?_, fun t g => ?_⟩, fun g => rfl⟩
  · show (μ.comap (Subtype.val : G → CPath) : Measure G) ((Subtype.val : G → CPath) ⁻¹' E) = μ E
    rw [(MeasurableEmbedding.subtype_coe hGm).comap_apply, Subtype.image_preimage_coe, inter_comm]
    exact measure_congr (by
      filter_upwards [hGae] with f hf
      exact propext ⟨fun h => h.1, fun h => ⟨h, hf⟩⟩)
  · have h1 : MeasurableSet (Subtype.val '' {g : G | (g : CPath) ∈ E}) :=
      (MeasurableEmbedding.subtype_coe hGm).measurableSet_image.2 hE
    refine h1.nullMeasurableSet.congr ?_
    filter_upwards [hGae] with f hf
    refine propext ⟨?_, fun h => ⟨⟨f, hf⟩, h, rfl⟩⟩
    rintro ⟨g, hg, rfl⟩
    exact hg
  · exact ZhanGT4.A1Dual.isFilteredBrownianReal_comap measurable_subtype_coe hmp.map_eq hF
  · exact @Measurable.comp _ _ _ ((𝓕 t).comap _) (𝓕 t) _ _ _ (hTa t) (comap_measurable _)
  · exact pth_of_bessel hρ (continuous_canonBM g) (hGg g g.2).2 (hGg g g.2).1
  · field_simp
    ring

theorem HD_le {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) (hn : 0 < ρ + 4 - κ / 2) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    μ (HD κ ρ x y) ≤ ENNReal.ofReal ((y - x) ^ al κ ρ * y ^ (-al κ ρ)) := by
  obtain ⟨G, hG, -, -, 𝓕, B, T, V, hS, hdr⟩ := exists_sys hκ hρ hμ
  rw [← hG]
  refine le_trans (le_of_eq ?_) (hS.prob_le hn hx hxy)
  congr 1
  ext g
  simp only [HD, Hv, mem_ofPred_eq, hdr]

theorem HD_null {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    NullMeasurableSet (HD κ ρ x y) μ := by
  obtain ⟨G, -, -, hG, 𝓕, B, T, V, hS, hdr⟩ := exists_sys hκ hρ hμ
  refine hG _ ?_
  have : {g : G | (g : CPath) ∈ HD κ ρ x y} = Hv T V x y := by
    ext g
    simp only [HD, Hv, mem_ofPred_eq, hdr]
  rw [this]
  exact hS.meas_Hv hx hy

theorem aem_ii {μ : Measure CPath} {H : Set CPath} (hH : NullMeasurableSet H μ) :
    AEMeasurable (ii H) μ := by
  have : ii H = H.indicator fun _ => (1 : ℝ) := by ext ω; simp [ii, indicator]
  rw [this]
  exact aemeasurable_const.indicator₀ hH

theorem FamEv_null {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) {α c L ε : ℝ} {S : Finset ℕ} {l r w : ℕ → ℝ} {e : ℕ → ℕ → ℝ}
    (hl : ∀ i ∈ S, 0 < l i) (hr : ∀ i ∈ S, 0 < r i) :
    NullMeasurableSet (FamEv α c L ε S l r w e (HD κ ρ)) μ := by
  have hH : ∀ i ∈ S, NullMeasurableSet (HD κ ρ (l i) (r i)) μ := fun i hi =>
    HD_null hκ hρ hμ (hl i hi) (hr i hi)
  have m1 : AEMeasurable (yS S (fun i => HD κ ρ (l i) (r i)) (vv α l r w)) μ :=
    Finset.aemeasurable_fun_sum _ fun i hi => (aem_ii (hH i hi)).const_mul _
  have m2 : AEMeasurable (eS S (fun i => HD κ ρ (l i) (r i)) (vv α l r w) e) μ :=
    Finset.aemeasurable_fun_sum _ fun i hi => Finset.aemeasurable_fun_sum _ fun j hj =>
      (aem_ii ((hH i hi).inter (hH j hj))).const_mul _
  have m3 : AEMeasurable (dS S (fun i => HD κ ρ (l i) (r i)) (vv α l r w)) μ :=
    Finset.aemeasurable_fun_sum _ fun i hi => (aem_ii (hH i hi)).const_mul _
  exact (nullMeasurableSet_le aemeasurable_const m1).inter
    ((nullMeasurableSet_le m2 aemeasurable_const).inter (nullMeasurableSet_le m3 aemeasurable_const))

theorem fam_wiener {κ ρ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hρ : -2 < ρ) (hn : 0 < ρ + 4 - κ / 2)
    (hn2 : ρ + 4 - κ / 2 < 2) {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ)
    {η x₀ x₁ c₀ L₀ : ℝ} (hη : 0 < η) (hη1 : η < al κ ρ) (hx0 : 0 < x₀) (hc0 : 0 < c₀) (hL0 : 0 < L₀) :
    ∃ p c L : ℝ, 0 < p ∧ 0 < c ∧ 0 < L ∧ ∀ (ε : ℝ) (S : Finset ℕ) (l r w : ℕ → ℝ) (e : ℕ → ℕ → ℝ),
      0 < ε → ε ≤ 1 → Fam (al κ ρ) η x₀ x₁ c₀ L₀ ε S l r w e →
      ENNReal.ofReal p ≤ μ (FamEv (al κ ρ) c L ε S l r w e (HD κ ρ)) := by
  have := ExtYuOne.bm_prob hμ
  obtain ⟨G, hG, hGa, -, 𝓕, B, T, V, hS, hdr⟩ := exists_sys hκ hρ hμ
  have hSw := hGa _ (ae_wiener hκ hκ4 hρ (by linarith) hμ)
  have h0 : ∀ᵐ g ∂μ.comap ((↑) : G → CPath), ∀ x : ℝ, 0 < x →
      ∃ t : ℝ≥0, ¬ Alive (dr T V g) x t := by
    filter_upwards [hSw] with g hg x hx
    have hw := (hS.pth g).wc
    rw [hdr] at hw ⊢
    have hc : Continuous (cD κ ρ g) := by
      have := hw.comp NNReal.continuous_coe
      convert this using 1
      funext t
      simp [cDr]
    have h00 : cD κ ρ g 0 = 0 := by
      have := (hS.pth g).w0
      rw [hdr] at this
      simpa [cDr] using this
    exact ((mem_SwS_iff hc h00).1 hg.1).1 x hx
  obtain ⟨p, c, L, hp, hc, hL, H⟩ := hS.fam_prob hn hn2 hκ4 h0 hη hη1 hx0 hc0 hL0
  refine ⟨p, c, L, hp, hc, hL, fun ε S l r w e h1 h2 h3 => ?_⟩
  have h4 := H ε S l r w e h1 h2 h3
  rw [← hG]
  have hE : {g : G | (g : CPath) ∈ FamEv (al κ ρ) c L ε S l r w e (HD κ ρ)} =
      FamEv (al κ ρ) c L ε S l r w e (Hv T V) := by
    ext g
    have hH : ∀ x y, ((g : CPath) ∈ HD κ ρ x y) = (g ∈ Hv T V x y) := fun x y => by
      simp only [HD, Hv, mem_ofPred_eq, hdr]
    have h1 : ∀ x y, ii (HD κ ρ x y) (g : CPath) = ii (Hv T V x y) g := fun x y => by
      by_cases h : g ∈ Hv T V x y
      · rw [ii, ii, ite_eq_left h, ite_eq_left ((hH x y).mpr h)]
      · rw [ii, ii, ite_eq_right h, ite_eq_right (fun h' => h ((hH x y).mp h'))]
    simp only [FamEv, yS, eS, dS, ← ii_inter, mem_ofPred_eq, h1]
  rw [hE]
  exact ENNReal.ofReal_le_of_le_toReal h4

end IGBlueprint.Lib.ExtMillerWu
