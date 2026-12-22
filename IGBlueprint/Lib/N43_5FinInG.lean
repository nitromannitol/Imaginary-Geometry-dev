import IGBlueprint.Lib.N43_5FinInF

/-!
# Node 43.5: the mean given the second stage is a Poisson word in every component

`early_of`: at an earlier time `q` the mean is one word in the live domain. `pieces_of`: hence, by `limit_word` and `chord_chart`, the
mean at the end is a Poisson word in every component, also in the closed ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N42_1Fin (RC)

variable {K : ℝ} {w : Word} {z : ℂ} {h : HField}

/-- The removed set, from the code and the record. -/
def remP (w : Word) (z : ℂ) (p : N28_2Fin.RayStd × RC) : Set ℂ := remS (p, crv w z p)

theorem rem_eq {t : ℝ≥0∞} {ρ : RC} {σ : ℝ≥0} (f : Facts K w z h) (hE : cod K w z h ∈ ES w z) (s : Stop K w z t ρ h σ) :
    H \ remP w z (cod K w z h, ρ) = US z (cod K w z h) '' (H \ (stS K w z h).η '' Icc 0 σ) := by
  have e1 : (crv w z (cod K w z h, ρ)).1 = (inp K w z h).first := by unfold crv; rw [f.dec]; rfl
  rw [← trace_second f hE s]
  show H \ (_ ∪ _) = (H \ _) \ _
  rw [sdiff_sdiff, ← e1]

/-- What is known of the mean at the time `q`. -/
structure At (K : ℝ) (w : Word) (z : ℂ) (h : HField) (B : Set ℂ) (M : HField) (q : ℚ) (ρ : RC) (σ : ℝ≥0) (T : HField) : Prop where
  stop : Stop K w z (ENNReal.ofReal q) ρ h σ
  harm : HarmonicDist T (H \ remP w z (cod K w z h, ρ))
  odd : inheritsOn (H \ remP w z (cod K w z h, ρ)) B T M
  word : pullAdd hWin (chR (US z) (cod K w z h, ρ)) (suR (dual K) (mS K z) (cod K w z h, ρ)) T =
    regular hWin (((stS K w z h).reword (vS K w z (cod K w z h)) σ).mean (dual K))

/-- **The mean at an earlier time** as an early mean. -/
theorem early_of (f : Facts K w z h) (hE : cod K w z h ∈ ES w z) {V : Set ℂ} {σ' : ℝ≥0} {M : HField} {q : ℚ} {ρ : RC} {σ : ℝ≥0} {T : HField}
    (hσ : σ ≤ σ') (a : At K w z h (US z (cod K w z h) '' (H \ (stS K w z h).η '' Icc 0 σ')) M q ρ σ T)
    (hV : V ⊆ US z (cod K w z h) '' ahead (stS K w z h) σ)
    (hah0 : ahead (stS K w z h) σ ⊆ H \ (stS K w z h).η '' Icc 0 σ) :
    ∃ G αG b, Early (chi (dual K)) ((vS K w z (cod K w z h)).left.length + (vS K w z (cod K w z h)).right.length + 1)
      (US z (cod K w z h) '' (H \ (stS K w z h).η '' Icc 0 σ)) (US z (cod K w z h) '' (H \ (stS K w z h).η '' Icc 0 σ')) V M
      (US z (cod K w z h) '' ahead (stS K w z h) σ) G αG b T := by
  obtain ⟨hU, hUi⟩ := f.conf hE
  have hA := f.arc hE
  have hl := (f.sec hE).valid
  have e := rem_eq f hE a.stop
  have hreg := a.stop.reg
  set c := cod K w z h with hc
  set b := (N42_1Fin.decR ρ).1 with hb
  have hbs : b = RootData.stopped (stS K w z h) σ := a.stop.cut
  have hlife : b.life.toNNReal = σ := by rw [hbs]; exact ENNReal.toNNReal_coe σ
  have hW : Continuous b.toDrive.realDriver := by
    rw [hbs]; exact (hreg.fr.1.comp (continuous_const.min continuous_id)).comp continuous_real_toNNReal
  have hW0 : b.toDrive.realDriver 0 = 0 := by
    rw [hbs]
    show (stS K w z h).W (min σ (0 : ℝ).toNNReal) = 0
    rw [Real.toNNReal_zero, min_eq_right (show (0 : ℝ≥0) ≤ σ from bot_le)]; exact hreg.zero
  have e1 : EqOn (b.unzip σ) ((stS K w z h).unzip σ) H := by rw [hbs]; exact N42_1Fin.unzip_stopped hreg σ
  have hu0 := dom_conf hreg σ
  have hu : IsConformalBijection (b.unzip σ) H (ahead (stS K w z h) σ) := ⟨hu0.1.congr e1, hu0.2.congr e1.symm⟩
  have hah : ahead (stS K w z h) σ ⊆ H := sdiff_subset
  have hGe : chR (US z) (c, ρ) = US z c ∘ b.unzip σ := by funext v; show US z c (b.unzip b.life.toNNReal v) = _; rw [hlife]; rfl
  have hGc : IsConformalBijection (US z c ∘ b.unzip σ) H (US z c '' ahead (stS K w z h) σ) :=
    ⟨hU.hol.comp hu.1 fun v hv => hah (hu.2.mapsTo hv), ((hU.inj.mono hah).bijOn_image).comp hu.2⟩
  have hUl : Lift H (US z c) (N43_4Fin.tau (inp K w z h).slit) := by
    have h1 := N43_4Fin.chart_lift hA hl
    refine N43_4Fin.lift_congr h1 fun v hv => ?_
    unfold US; rw [f.slit]; exact (N43_4Fin.chart_coord hl hv).symm
  have hul : Lift H (b.unzip σ) fun v => -N37_3.logTerm b.toDrive.realDriver σ v := lift_unzip hW hW0 σ.coe_nonneg
  have hGl := N14_1.lift_comp_on N1_2.isOpen_H N1_2.isOpen_H hU.hol hu.1 (fun v hv => hah (hu.2.mapsTo hv)) hUl hul
  set αG : ℂ → ℝ := fun v => N43_4Fin.tau (inp K w z h).slit (b.unzip σ v) + -N37_3.logTerm b.toDrive.realDriver σ v with hαG
  set w' := (stS K w z h).reword (vS K w z c) σ with hw'
  set b' : Steps := (N7_1H.stepsOf (dual K) w').withHeight (-(π / 2 * chi (dual K))) with hb'
  have hv0 := N7_1H.stepsOf_valid (dual K) w'
  have hmean : (N7_1H.stepsOf (dual K) w').mean = w'.mean (dual K) := by
    show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w'.heights (dual K)) (N7_1H.marksF w' : Set ℝ)) = _
    rw [N7_1H.coe_marksF]; rfl
  have hopen : IsOpen (US z c '' (H \ (stS K w z h).η '' Icc 0 σ)) :=
    hU.isOpen (QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hreg.cont).isClosed) sdiff_subset
  have hsub : US z c '' (H \ (stS K w z h).η '' Icc 0 σ) ⊆ H := image_subset_iff.2 fun v hv => hU.maps hv.1
  have hpart : US z c '' ahead (stS K w z h) σ ⊆ US z c '' (H \ (stS K w z h).η '' Icc 0 σ) := image_mono hah0
  have harm : HarmonicDist T (US z c '' (H \ (stS K w z h).η '' Icc 0 σ)) := e ▸ a.harm
  refine ⟨_, αG, b', hopen, hsub, image_mono (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hσ))), harm, hpart, hV, hGc, hGl,
    N43_3Fin.valid_height hv0 _, N43_5Fin.card_reword (dual K) _ _ _, ?_, e ▸ a.odd⟩
  -- the values
  have hwm := N37_3.mean_spec (dual K) w'
  have h1 : Represents (U := hWin) (coordField hWin (US z c ∘ b.unzip σ) αG (chi (dual K)) T) H
      (word (US z c ∘ b.unzip σ) αG (chi (dual K)) T) := fun φ _ => coord_apply hopen hsub harm hpart hGc hGl φ
  have hGC : N42_1Fin.Conf (US z c ∘ b.unzip σ) := ⟨hGc.1, hGc.2.injOn, fun v hv => hsub (hpart (hGc.2.mapsTo hv))⟩
  have hsu : ∀ v ∈ H, suR (dual K) (mS K z) (c, ρ) v = π / 2 * chi (dual K) + -chi (dual K) * αG v := fun v hv => by
    show mS K z c (b.unzip b.life.toNNReal v) + chi (dual K) * N37_3.logTerm b.toDrive.realDriver b.life.toNNReal v = _
    rw [hlife]
    unfold mS; rw [f.slit]
    show Rst.add _ _ _ + _ = _
    rw [hαG]; unfold Rst.add N43_4Fin.tau; ring
  have hαc : ContinuousOn (fun v => -chi (dual K) * αG v) H := continuousOn_const.mul hGl.1
  have hsc : ContinuousOn (suR (dual K) (mS K z) (c, ρ)) H := (continuousOn_const.add hαc).congr hsu
  have h2 : Represents (U := hWin) (coordField hWin (US z c ∘ b.unzip σ) αG (chi (dual K)) T) H
      fun v => w'.mean (dual K) v - π / 2 * chi (dual K) := fun φ _ => by
    have h3 : pullAdd hWin (chR (US z) (c, ρ)) (suR (dual K) (mS K z) (c, ρ)) T φ = regular hWin (w'.mean (dual K)) φ :=
      congrArg (fun g : HField => g φ) a.word
    rw [hGe] at h3
    rw [hGC.pull hsc, N25_2.regular_apply (N37_3.locInt_mean _ _)] at h3
    show pullAdd hWin _ (fun v => -chi (dual K) * αG v) T φ = _
    rw [hGC.pull hαc]
    have i1 : Integrable fun v => (π / 2 * chi (dual K)) * φ v := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    have i2 : Integrable fun v => (-chi (dual K) * αG v) * φ v := N4_6FieldCompose.integrable_mul_test (U := hWin) hαc φ
    have i3 : Integrable fun v => w'.mean (dual K) v * φ v := N4_6FieldCompose.integrable_mul_test (U := hWin)
      (fun v hv => (hwm.1 v hv).1.continuousAt.continuousWithinAt) φ
    have h4 : ∫ v, suR (dual K) (mS K z) (c, ρ) v * φ v = (∫ v, (π / 2 * chi (dual K)) * φ v) + ∫ v, (-chi (dual K) * αG v) * φ v := by
      rw [← integral_add i1 i2, N37_3K0.integral_eq_of_eqOn hsu]
      exact integral_congr_ae (ae_of_all _ fun v => by ring)
    have h5 : ∫ v, (w'.mean (dual K) v - π / 2 * chi (dual K)) * φ v = (∫ v, w'.mean (dual K) v * φ v) - ∫ v, (π / 2 * chi (dual K)) * φ v := by
      rw [← integral_sub i3 i1]
      exact integral_congr_ae (ae_of_all _ fun v => by ring)
    rw [h5, ← h3, h4]; ring
  intro v hv
  have h6 := (N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl (word_harm hopen hsub harm hpart hGc hGl) h1 hv).symm.trans
    (N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl (fun v hv => (hwm.1 v hv).sub (InnerProductSpace.harmonicAt_const _)) h2 hv)
  refine h6.trans ?_
  rw [hb', N43_3Fin.mean_height hv0 _ hv]
  show w'.mean (dual K) v - π / 2 * chi (dual K) = (N7_1H.stepsOf (dual K) w').mean v + _
  rw [hmean]; ring

/-- **The mean at the end** is a Poisson word in every component. -/
theorem pieces_of (f : Facts K w z h) (hE : cod K w z h ∈ ES w z) {ρ : RC} {σ : ℝ≥0} {M : HField} (s : Stop K w z ⊤ ρ h σ)
    (hM : HarmonicDist M (H \ remP w z (cod K w z h, ρ))) (hg : Grows (remP w z (cod K w z h, ρ)) M)
    (ha : ∀ q : ℚ, ∃ ρ₁ σ₁ T, At K w z h (H \ remP w z (cod K w z h, ρ)) M q ρ₁ σ₁ T) :
    poissonPieces (dual K) (H \ remP w z (cod K w z h, ρ)) M := by
  refine ⟨hM, fun V hV => ?_⟩
  obtain ⟨hU, hUi⟩ := f.conf hE
  have hA := f.arc hE
  have hl := (f.sec hE).valid
  have hreg := s.reg
  have hc := hreg.cont
  have e := rem_eq f hE s
  have hσ : σ = (inp K w z h).slit.hit (inp K w z h) := ENNReal.coe_injective (by rw [s.time, min_eq_right le_top])
  obtain ⟨S, hS⟩ := s.reach
  rw [← hσ] at hS
  have him : ((stS K w z h).η σ).im = 0 := by
    obtain ⟨x, -, hx⟩ := hS.least.1.2
    rw [← hx]; simp
  have hchd := chd_of hreg hS.pos s.le_life him
  have hBo : IsOpen (H \ (stS K w z h).η '' Icc 0 σ) := QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hc).isClosed
  have hBH : H \ (stS K w z h).η '' Icc 0 σ ⊆ H := sdiff_subset
  have hopen : IsOpen (H \ remP w z (cod K w z h, ρ)) := by rw [e]; exact hU.isOpen hBo hBH
  have hV0 := hV
  rw [e] at hV0
  obtain ⟨V', hV', hVe, hVB⟩ := comp_image hU hBo hBH hV0
  have hV'o : IsOpen V' := by
    obtain ⟨v, -, rfl⟩ := hV'
    exact hBo.connectedComponentIn
  obtain ⟨f', hf', hJ⟩ := hchd.chord_chart hV'
  have hch : ∀ v ∈ H, (inp K w z h).slit.chart (pt v) = pt (US z (cod K w z h) v) := fun v hv => by
    unfold US; rw [f.slit]; exact N43_4Fin.chart_pt' hl hv
  have hext := ext_chart hU hch (N43_4Fin.chart_cont hl) hf' (hVB.trans hBH) hV'o
  have hco := coord_comp hch hf' (hVB.trans hBH)
  rw [← hVe] at hext
  have hF := conf_of_ext hext
  obtain ⟨α, hα⟩ := N31_5Fin.Com.exists_lift_H hF.1 hF.2.injOn
  obtain ⟨b, hb, hbe⟩ := limit_word (χ := chi (dual K)) (N := (vS K w z (cod K w z h)).left.length + (vS K w z (cod K w z h)).right.length + 1)
    hopen hM hg hV hF hα (X := ∅) finite_empty fun J _ => by
      obtain ⟨q, hq0, hq1, hq2, hq3⟩ := hJ J
      obtain ⟨ρ', σ', T, a⟩ := ha q
      have hσ' : σ' = (q : ℝ).toNNReal := ENNReal.coe_injective (by
        rw [a.stop.time, ← hσ]
        exact min_eq_left (ENNReal.coe_le_coe.2 hq1.le))
      rw [← hσ'] at hq1 hq2 hq3
      have hah0 : ahead (stS K w z h) σ' ⊆ H \ (stS K w z h).η '' Icc 0 σ' := by
        rcases (show (0 : ℝ≥0) ≤ σ' from bot_le).eq_or_lt with h0 | h0
        · rintro v ⟨hv, -⟩
          refine ⟨hv, ?_⟩
          rintro ⟨x, hx, rfl⟩
          have : x = 0 := le_antisymm (hx.2.trans h0.symm.le) bot_le
          rw [this, hS.zero] at hv
          exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from hv))
        · exact SphereTopology.isComp_subset (hchd.comp σ' h0 hq1.le)
      rw [e] at a
      obtain ⟨G, αG, b, hEa⟩ := early_of (V := V) f hE hq1.le a (hVe ▸ image_mono hq2) hah0
      refine ⟨_, _, G, αG, b, T, by rw [e]; exact hEa, fun x hx => ?_⟩
      exact bank_image hU (QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hc).isClosed) sdiff_subset (hq3 x hx) hco
  exact ⟨_, α, b, hext, hα, hb, hbe⟩

end IGBlueprint.Lib.N43_5Fin
