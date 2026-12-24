import IGBlueprint.Lib.N78_MliRep
import IGBlueprint.Lib.N78_MliWgt
import IGBlueprint.Lib.N78_MliWk

/-!
# Node 78.1, limit step: the limit is local

`lim_loc`: beside a local record, a curve which is the limit of parts that are local is local, when its finite trace is
almost surely thin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N78_Mct (SetRec Loc)
open IGBlueprint.Lib.N78_Mco (ThinIn)

variable {m : ℂ → ℝ} {K : Type} [MeasurableSpace K] {L : HField → K} {S : K → Set Sph} {Y : HField → Curve}

/-- The conditional mean as a measurable function of the record. -/
theorem mean_fac (hm : Harmonic H m) {R : HField → K} {A : HField → Set ℂ} (h : Chars (gffLaw hWin m) R A) :
    ∃ N : K → HField, Measurable N ∧ (∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed R] =ᵐ[gffLaw hWin m] fun h => N (R h) φ) ∧
      ∀ᵐ h ∂gffLaw hWin m, InteractingSLE.IsHarmonicDistOn (N (R h)) (A h) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hmh : InteractingSLE.IsHarmonicDistOn (regular hWin m) H := ⟨m, hm, fun φ _ => N25_2.regular_apply (loc_int hm) φ⟩
  obtain ⟨M, hM, h1, h2⟩ := exists_mean (loc_int hm) hmh h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨N, hN, e⟩ := hM.exists_eq_measurable_comp
  refine ⟨N, hN, fun φ => (h1 φ).symm.trans (Eventually.of_forall fun h => ?_), h2.mono fun h h3 => ?_⟩
  · show M h φ = _; rw [e]; rfl
  · rw [e] at h3; exact h3

theorem sub_meas {X : Type} [MeasurableSpace X] {N N' : X → HField} (h : Measurable N) (h' : Measurable N') : Measurable fun x => N x - N' x := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  exact ((LQGMetric.measurable_distOn_apply φ).comp h).sub ((LQGMetric.measurable_distOn_apply φ).comp h')

/-- The constant of `var_wt`. -/
def VarC (c : ℝ) : Prop := ∀ {S : Set ℂ}, IsClosed S → ∀ {y : Curve} {p : ℂ} {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
    ∀ h : Metric.closedBall p ε ⊆ H, 0 < ds y p →
      gc (H \ S) (bt ε p hε h) (bt ε p hε h) - gc (H \ (S ∪ y.finiteTrace)) (bt ε p hε h) (bt ε p hε h) ≤ wt c y p

/-- The increment of the mean at one test. -/
def inc (N₁ : K → HField) (N₂ : K × Curve → HField) (k : K × Curve) : HField := N₂ k - N₁ k.1

/-- The weighted second moment at a point which is almost surely off the trace. -/
theorem incr_bd (hm : Harmonic H m) (hL : Measurable L) (hS : SetRec S) (hY : Measurable Y)
    (h1 : Chars (gffLaw hWin m) L (fun h => H \ pt ⁻¹' S (L h)))
    (h2 : Chars (gffLaw hWin m) (fun h => (L h, Y h)) (fun h => H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)))
    {N₁ : K → HField} {N₂ : K × Curve → HField}
    (e1 : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => N₁ (L h) φ)
    (e2 : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed fun h => (L h, Y h)] =ᵐ[gffLaw hWin m] fun h => N₂ (L h, Y h) φ) {c : ℝ} (hc : 0 < c) (hV : VarC c) (n : ℕ) {z : ℂ}
    (hz : ∀ᵐ h ∂gffLaw hWin m, 0 < ds (Y h) z) :
    ∫⁻ h, ENNReal.ofReal (inc N₁ N₂ (L h, Y h) (ft n z) ^ 2 / wt c (Y h) z ^ 4) ∂gffLaw hWin m ≤ c0 := by
  have := gff_prob hm
  have hRm : Measurable fun h => (L h, Y h) := hL.prodMk hY
  have hS2 := setRec_beside hS
  by_cases hz0 : cf n z = 0
  · rw [ft_zero hz0]; simp
  set b := bt (es n) z (es_pos n) ((cf_ball hz0).trans (KK_sub n)) with hb
  have hle : observed L ≤ observed fun h => (L h, Y h) := (measurable_fst.comp (comap_measurable fun h => (L h, Y h))).comap_le
  have a1 : Measurable[observed L] fun h => gc (H \ pt ⁻¹' S (L h)) b b := (cov_meas hS b).comp (comap_measurable L)
  have a2 : AEMeasurable (fun h => gc (H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)) b b) (gffLaw hWin m) := ((cov_meas hS2 b).comp hRm).aemeasurable
  have a3 : ∀ᵐ h ∂gffLaw hWin m, gc (H \ pt ⁻¹' S (L h)) b b - gc (H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)) b b ≤ wt c (Y h) z :=
    hz.mono fun h h5 => hV (pre_closed hS (L h)) (es_pos n) (es_le n) _ h5
  have h4 := second_weight h1 h2 hle b (gff_exp hm b) a1 EventuallyEq.rfl a2 (Eventually.of_forall fun h => wt_one hc.le (Y h) z) a3
  refine le_trans (lintegral_mono_ae ?_) h4
  filter_upwards [e1 b, e2 b] with h a1 a2
  rw [a1, a2]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  have h6 : inc N₁ N₂ (L h, Y h) (ft n z) = cf n z * (N₂ (L h, Y h) b - N₁ (L h) b) := by
    rw [ft_smul hz0, map_smul, smul_eq_mul]; rfl
  rw [h6, mul_pow]
  have h7 := cf_mem n z
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h7.1 h7.2)

/-- The curve and the point. -/
def cz (p : (K × Curve) × ℂ) : Curve × ℂ := (p.1.2, p.2)

theorem cz_meas : Measurable (cz (K := K)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd

attribute [local irreducible] wt in
theorem wt_meas3 (c : ℝ) : Measurable fun p : (K × Curve) × ℂ => wt c p.1.2 p.2 := by
  have h : Measurable ((fun p : Curve × ℂ => wt c p.1 p.2) ∘ cz (K := K)) := (wt_meas c).comp cz_meas
  exact h

theorem meas4 {X : Type} [MeasurableSpace X] {w : X × ℂ → ℝ} (hw : Measurable w) (A : Set ℂ) :
    Measurable fun k : X => ∫⁻ z in A, ENNReal.ofReal (w (k, z) ^ 4) := (hw.pow_const 4).ennreal_ofReal.lintegral_prod_right'

theorem wt_meas4 (c : ℝ) (n : ℕ) : Measurable fun k : K × Curve => ∫⁻ z in KK n, ENNReal.ofReal (wt c k.2 z ^ 4) :=
  meas4 (wt_meas3 c) (KK n)

theorem meas5 {X : Type} [MeasurableSpace X] {w : X × ℂ → ℝ} (hw : Measurable w) {D : X → HField} (hD : Measurable D) (z : ℂ) (φ : HTest) :
    Measurable fun k : X => ENNReal.ofReal (D k φ ^ 2 / w (k, z) ^ 4) := by
  have a1 : Measurable fun k : X => D k φ := (LQGMetric.measurable_distOn_apply φ).comp hD
  have a2 : Measurable fun k : X => w (k, z) := hw.comp (measurable_id.prodMk measurable_const)
  exact ((a1.pow_const 2).div (a2.pow_const 4)).ennreal_ofReal

theorem wt_meas5 {D : K × Curve → HField} (hD : Measurable D) (c : ℝ) (z : ℂ) (φ : HTest) :
    Measurable fun k : K × Curve => ENNReal.ofReal (D k φ ^ 2 / wt c k.2 z ^ 4) := meas5 (wt_meas3 c) hD z φ

/-- **The increment of the mean is a function.** -/
theorem incr_fn (hm : Harmonic H m) (hL : Measurable L) (hS : SetRec S) (hY : Measurable Y)
    (h1 : Chars (gffLaw hWin m) L (fun h => H \ pt ⁻¹' S (L h)))
    (h2 : Chars (gffLaw hWin m) (fun h => (L h, Y h)) (fun h => H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)))
    (hthin : ∀ᵐ h ∂gffLaw hWin m, ThinIn (Y h).finiteTrace) {N₁ : K → HField} {N₂ : K × Curve → HField} (hN₁ : Measurable N₁) (hN₂ : Measurable N₂)
    (e1 : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => N₁ (L h) φ)
    (e2 : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed fun h => (L h, Y h)] =ᵐ[gffLaw hWin m] fun h => N₂ (L h, Y h) φ) :
    ∀ᵐ h ∂gffLaw hWin m, Fn (N₂ (L h, Y h) - N₁ (L h)) := by
  have := gff_prob hm
  obtain ⟨c, hc, hV⟩ : ∃ c, 0 < c ∧ VarC c := var_wt
  have hRm : Measurable fun h => (L h, Y h) := hL.prodMk hY
  have hD : Measurable (inc N₁ N₂) := sub_meas hN₂ (hN₁.comp measurable_fst)
  have b1 : ∀ n, ∀ᵐ k ∂(gffLaw hWin m).map (fun h => (L h, Y h)), ∫⁻ z in KK n, ENNReal.ofReal (wt c k.2 z ^ 4) < ⊤ := fun n => by
    refine (ae_map_iff hRm.aemeasurable (measurableSet_lt (wt_meas4 c n) measurable_const)).2 ?_
    exact hthin.mono fun h h4 => wt_int hc.le h4 (KK n).isCompact (KK_sub n)
  have b2 : ∀ n, ∀ᵐ z ∂volume.restrict H, ∫⁻ k, ENNReal.ofReal (inc N₁ N₂ k (ft n z) ^ 2 / wt c k.2 z ^ 4) ∂(gffLaw hWin m).map (fun h => (L h, Y h)) ≤ c0 :=
    fun n => by
      filter_upwards [thin_ae hY hthin] with z hz
      rw [lintegral_map (wt_meas5 hD c z _) hRm]
      exact incr_bd hm hL hS hY h1 h2 e1 e2 hc hV n hz
  obtain ⟨d, -, hd⟩ := weak_fun ((gffLaw hWin m).map fun h => (L h, Y h)) hD (wt_meas3 c) (fun p => wt_one hc.le _ _) b1 c0_lt b2
  filter_upwards [ae_of_ae_map hRm.aemeasurable hd] with h h3
  exact ⟨d (L h, Y h), h3.1, h3.2⟩

/-- **The limit is local.** -/
theorem lim_loc (hm : Harmonic H m) (hS : SetRec S) {ρ : ℕ → K × Curve → Curve} (hR : Lim (gffLaw hWin m) L Y ρ) (hLoc : Loc m L S)
    (hthin : ∀ᵐ h ∂gffLaw hWin m, ThinIn (Y h).finiteTrace)
    (hn : ∀ n, Loc m (rc L Y ρ n) (fun k : K × Curve => S k.1 ∪ k.2.trace)) :
    Loc m (fun h => (L h, Y h)) (fun k : K × Curve => S k.1 ∪ k.2.trace) := by
  classical
  have := gff_prob hm
  have hS2 := setRec_beside hS
  obtain ⟨g, hg⟩ := hLoc
  obtain ⟨h1, hgm⟩ := chars_of_loc hm hR.mL hS hg
  have h2 := chars_lim hm hS hR hn
  obtain ⟨N₁, hN₁, e1, -⟩ := mean_fac hm h1
  obtain ⟨N₂, hN₂, e2, hh⟩ := mean_fac hm h2
  have hi := incr_fn hm hR.mL hS hR.mY h1 h2 hthin hN₁ hN₂ e1 e2
  have h3 : ∀ᵐ h ∂gffLaw hWin m, N₁ (L h) = regular hWin (g (L h)) := by
    filter_upwards [ae_all_iff.2 fun j => (e1 (LQGMetric.distGen hWin j)).symm.trans (hgm _)] with h h4
    exact ext_gen h4
  have h4 : ∀ᵐ h ∂gffLaw hWin m, Fn (N₁ (L h)) := by
    rcases def_fn hm hR.mL e1 with h5 | h5
    · filter_upwards [h3] with h h6
      rcases reg_cases (g (L h)) with h7 | h7
      · rw [h6]; exact h7
      · rw [h6, h7]; exact h5
    · filter_upwards [h3, h5] with h h6 h8
      rcases reg_cases (g (L h)) with h7 | h7
      · rw [h6]; exact h7
      · exact absurd (h6.trans h7) h8
  have h5 : ∀ᵐ h ∂gffLaw hWin m, ∃ f, Harmonic (H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)) f ∧ regular hWin f = N₂ (L h, Y h) := by
    filter_upwards [hi, h4, hh] with h ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ h6
    refine harm_rep ⟨fun z => a z + b z, ha.add hb, fun φ => ?_⟩ (off_open hS2 (L h, Y h)) sdiff_subset h6
    simp only [add_mul]
    rw [integral_add (tst_int ha φ) (tst_int hb φ), ← ha', ← hb']
    show N₂ (L h, Y h) φ = N₂ (L h, Y h) φ - N₁ (L h) φ + N₁ (L h) φ
    ring
  set G : K × Curve → ℂ → ℝ := fun k =>
    if h : ∃ f, Harmonic (H \ pt ⁻¹' (S k.1 ∪ k.2.trace)) f ∧ regular hWin f = N₂ k then h.choose else 0 with hG
  have h6 : ∀ᵐ h ∂gffLaw hWin m, Harmonic (H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)) (G (L h, Y h)) ∧ regular hWin (G (L h, Y h)) = N₂ (L h, Y h) := by
    filter_upwards [h5] with h h7
    have e : G (L h, Y h) = h7.choose := dite_eq_left h7
    rw [e]; exact h7.choose_spec
  have hRm : Measurable fun h => (L h, Y h) := hR.mL.prodMk hR.mY
  refine ⟨G, h6.mono fun h h7 => h7.1, fun h => (L h, Y h), hRm, EventuallyEq.rfl,
    (hN₂.comp hRm).aemeasurable.congr (h6.mono fun _ h => h.2.symm), fun B hB => ?_, fun φ => ?_⟩
  · refine ⟨(fun h => (L h, Y h)) ⁻¹' (N₂ ⁻¹' B), ⟨_, hN₂ hB, rfl⟩, h6.mono fun h h7 => ?_⟩
    show regular hWin (G (L h, Y h)) ∈ B ↔ N₂ (L h, Y h) ∈ B
    rw [h7.2]
  · refine (h2.2.2.2 φ).trans ?_
    filter_upwards [h6, e2 φ] with h h7 h8
    rw [h8, h7.2]

end IGBlueprint.Lib.N78_Mli
