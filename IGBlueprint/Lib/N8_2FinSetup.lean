import IGBlueprint.Lib.N8_2FinThru

/-!
# Node 8.2: total variation bound for a general stopping set

`tv_stopA_le`: for `Cmp q A w v e`, the laws of the chords of `w` and `v` stopped on reaching `A`
are within `√(exp e - 1)`. This is item 1 of node 6.1 with the boxes replaced by the closed set
`A`; the proof is the one of `N6_1.girsanovSetup`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Cmp

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1
  IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N6_1

/-- **A radius for the stop.** -/
theorem exists_radius {A : Set Sph} (hA : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, pt z ∈ A → ρ < ‖z‖)
    (w v : Word) :
    ∃ r : ℝ, LocalExt.IsSeedRadius w.xL w.xR r ∧ LocalExt.IsSeedRadius v.xL v.xR r ∧
      ∀ z : ℂ, pt z ∈ A → 5 * r / 8 < ‖z‖ := by
  obtain ⟨d, hd, hdp⟩ := hA
  set r := min (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR)) (d / 2)
  have hr : 0 < r := lt_min (lt_min (LocalExt.seedRadius_pos _ _) (LocalExt.seedRadius_pos _ _))
    (by linarith)
  refine ⟨r, isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr
      ((min_le_left _ _).trans (min_le_left _ _)),
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr
      ((min_le_left _ _).trans (min_le_right _ _)), fun z hz => ?_⟩
  have h1 : r ≤ d / 2 := min_le_right _ _
  have h2 := hdp z hz
  linarith

/-- **Up to the stop, the trace does not meet `A`.** -/
theorem notMem_of_le {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {A : Set Sph} {r : ℝ} (hr : 0 < r)
    (hfar : ∀ z : ℂ, pt z ∈ A → 5 * r / 8 < ‖z‖) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ LocalExt.localStopPath r a.life a.W) (hsl : (s : ℝ≥0∞) < a.life) :
    pt (a.η s) ∉ A := by
  intro hU
  have hK := LocalExt.fwdHull_subset_closedBall_of_le_localStopPath hW.continuousOn hW0 hr hs hsl
  exact eta_ne_of_far hg hW hW0 hsl (by positivity) hK (hg.2.1 s hsl.le) (hfar _ hU) rfl

/-- **The stopped law from any evolution.** -/
theorem stopA_eq_map {q : ℝ} {u : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ} (hq : 0 < q) (hu : u.ordered)
    (h : Evolves q u P F X B) {A : Set Sph} (hA : IsClosed A) :
    stopA A q u = P.map fun ω => (pathOf ((X ω).killed u)).through A := by
  have hk := N2_1.aemeasurable_killed hq h
  have hth := N6_1C.measurable_through hA
  unfold stopA
  rw [chordal_eq_of_evolves hq hu h,
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable hk,
    AEMeasurable.map_map_of_aemeasurable hth.aemeasurable (measurable_pathOf.comp_aemeasurable hk)]
  rfl

/-- The Girsanov setup of node 6.1 with a general stopping set. -/
def Setup (q : ℝ) (A : Set Sph) (w v : Word) (e : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : MeasureTheory.Filtration NNReal mΩ) (B θ : NNReal → Ω → ℝ) (f : Ω → Curve),
    IsFilteredBrownianReal 𝓕 B P ∧ (∀ᵐ ω ∂P, Continuous fun t => B t ω) ∧
    IsStronglyProgressive 𝓕 θ ∧ IsRiemannRegular P θ ∧
    (∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t) ∧
    (∀ ω t, quadInt θ t ω ≤ e) ∧ Measurable f ∧ stopA A q w = P.map f ∧
    ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → ∫ ω, Z ω ∂P = 1 → (∀ᵐ ω ∂P, 0 < Z ω) →
      IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) (weight P Z) →
      stopA A q v = (weight P Z).map f

section Along

variable {q : ℝ} {A : Set Sph} {w v : Word} {e : ℝ} {a : Stage} {b : ℝ≥0 → ℝ}

/-- **Before `A` is met, `θ` integrates to the drift difference.** -/
theorem drift_eq {Ω : Type} {X : Ω → Drive} (hq : 0 < q)
    (h : Cmp q A w v e) (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω}
    (ha : a.toDrive = X ω) (hg : a.generated) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hU : ∀ s ≤ t, pt (a.η s) ∉ A) :
    drift (thDrift q w v X e) t ω = ∫ s in (0 : ℝ)..t, thetaRaw q w v a.realDriver s := by
  have hr : a.realDriver = (X ω).realDriver := by
    show a.toDrive.realDriver = _; rw [ha]
  have hWc : Continuous a.W := by
    show Continuous a.toDrive.W; rw [ha]; exact hXc ω
  have hlife : a.life = (X ω).life := by
    show a.toDrive.life = _; rw [ha]
  have hae := ae_gridLim_eq (q := q) (w := w) (v := v) hXc ω (hlife ▸ ht)
  rw [← hr] at hae
  have hE : eAcc (gridLim (thInt q w v X)) t ω ≤ ENNReal.ofReal e := by
    have hen := h.energy a hg hWc hW0 t ht hU
    unfold eAcc
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc (hae.mono fun u hu hu' => by rw [hu hu'])]
    have e1 : ∀ u, ENNReal.ofReal (thetaRaw q w v a.realDriver u ^ 2) =
        ENNReal.ofReal ((wdrift w a.realDriver u - wdrift v a.realDriver u) ^ 2) *
          (ENNReal.ofReal q)⁻¹ := fun u => by
      rw [thetaRaw, div_pow, Real.sq_sqrt hq.le, ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv]
    simp only [e1]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hq).ne')]
    calc _ ≤ ENNReal.ofReal (e * q) * (ENNReal.ofReal q)⁻¹ := mul_le_mul_left hen _
      _ = ENNReal.ofReal e := by
          rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hq, mul_div_cancel_right₀ _ hq.ne']
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [hae] with u hu hut
  have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut.2
  rw [thDrift, eCut_eq (mem_univ ω) hE hle, hu hut]

/-- **The local path of `v` beyond `T`.** -/
theorem vpath_beyond (hq : 0 < q) (h : Cmp q A w v e) (hg : a.generated)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hη : Continuous a.η)
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    {T : ℝ≥0} (hTl : (T : ℝ≥0∞) < a.life) (hTU : ∀ s ≤ T, pt (a.η s) ∉ A) :
    ∃ σ : ℝ≥0∞, (T : ℝ≥0∞) < σ ∧ σ ≤ a.life ∧
      (∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ A) ∧
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
        (btil q w v a.realDriver b) σ := by
  obtain ⟨σe, hTσe, hσU⟩ := exists_entry h.closed hη hTU
  set σ := min a.life σe
  have hσl : σ ≤ a.life := min_le_left _ _
  have hTσ : (T : ℝ≥0∞) < σ := lt_min hTl hTσe
  have hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) < σ → pt (a.η s) ∉ A := fun s hs =>
    hσU s (hs.trans_le (min_le_right _ _))
  have hσ0 : 0 < σ := lt_of_le_of_lt bot_le hTσ
  have hgeo := geom_path (hpw.isSLEPathUpTo hσl) hW hσ0
  exact ⟨σ, hTσ, hσl, hU, vpath hq h hg hW hW0 hσl hU hgeo
    (fun s hs => hsR s (hs.trans_le hσl)) (fun s hs => hsL s (hs.trans_le hσl))⟩

/-- **The word seen from the driver at `T` is good.** -/
theorem goodWord_in (h : Cmp q A w v e) (hW : Continuous a.W) {σ : ℝ≥0∞} {T : ℝ≥0}
    (hT0 : 0 < T) (hTσ : (T : ℝ≥0∞) < σ)
    (hv : IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR a.W (imgL v a.realDriver) (imgR v a.realDriver)
      (btil q w v a.realDriver b) σ) {r : ℝ} (hr : LocalExt.IsSeedRadius v.xL v.xR r)
    (hWT : |a.W T| ≤ r / 4) :
    Assembly2.GoodWord v.ρL v.ρR
      ((fun i => imgL v a.realDriver i T - a.W T), (fun j => imgR v a.realDriver j T - a.W T)) :=
  goodWord_of_path hv h.vr.1 h.vr.2 hr hTσ hWT fun i j =>
    imgL_lt_imgR (continuous_realDriver hW) h.vr.1 hT0 i j

end Along

/-! ### One sample of `w` up to the stop -/

section Sample

variable {q : ℝ} {A : Set Sph} {w v : Word} {e : ℝ} {a : Stage} {b b' : ℝ≥0 → ℝ} {r : ℝ}
  {T : ℝ≥0}

/-- **One sample up to the stop**: no entry, the local path of `v`, the good word at `T`. -/
theorem sample_v (hq : 0 < q) (h : Cmp q A w v e) (hg : a.generated)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hη : Continuous a.η)
    (hpw : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b
      a.life)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => a.realDriver t)
      (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    (hr : LocalExt.IsSeedRadius v.xL v.xR r) (hfar : ∀ z : ℂ, pt z ∈ A → 5 * r / 8 < ‖z‖)
    (hT0 : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hTs : (T : WithTop ℝ≥0) ≤ LocalExt.localStopPath r a.life a.W)
    (hb' : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (∀ s ≤ t, pt (a.η s) ∉ A) →
      b' t = btil q w v a.realDriver b t) :
    (∀ s ≤ T, pt (a.η s) ∉ A) ∧
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => a.W (min t T))
        (fun i t => imgL v a.realDriver i (min t T)) (fun j t => imgR v a.realDriver j (min t T))
        b' T ∧
      Assembly2.GoodWord v.ρL v.ρR
        ((fun i => imgL v a.realDriver i T - a.W T), (fun j => imgR v a.realDriver j T - a.W T)) := by
  have hTU : ∀ s ≤ T, pt (a.η s) ∉ A := fun s hs =>
    notMem_of_le hg hW hW0 hr.1 hfar ((WithTop.coe_le_coe.2 hs).trans hTs)
      (lt_of_le_of_lt (by exact_mod_cast hs) hTl)
  obtain ⟨σ, hTσ, -, -, hv⟩ := vpath_beyond hq h hg hW hW0 hη hpw hsR hsL hTl hTU
  have hWT : |a.W T| ≤ r / 4 :=
    LocalExt.abs_le_of_le_localStopPath hW.continuousOn hW0 hr.1.le hTs hTl
  refine ⟨hTU, path_in hTσ hv fun t ht => hb' t ?_ fun s hs => hTU s (hs.trans ht.le),
    goodWord_in h hW hT0 hTσ hv hr hWT⟩
  exact lt_trans (by exact_mod_cast ht) hTl

end Sample

/-! ### The setup -/

variable {q : ℝ} {A : Set Sph} {w v : Word} {e : ℝ}

/-- **Item 1 of node 6.1: the stopped Girsanov setup**, under the energy bound. -/
theorem girsanovSetup (hq : 0 < q) (h : Cmp q A w v e) : Setup q A w v e := by
  have hwo : w.ordered := h.wr.1
  have hwr := h.wr.2
  have hvo : v.ordered := h.vr.1
  have he : 0 ≤ e := h.e0
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hq w.xL w.xR w.ρL w.ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hq hE
  set X := driveOf w W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  obtain ⟨η, -, hηc, hgen⟩ := traceStep hq hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  obtain ⟨hθp, hθr, hθi, hθq⟩ := thDrift_props (P := P) (q := q) (w := w) (v := v) hXa hXc he
  have hfm : Measurable fun ω => (pathOf ((X ω).killed w)).through A :=
    (N6_1C.measurable_through (h.closed)).comp
      (measurable_pathOf.comp (N2_1.measurable_killed w hXm fun ω => continuous_driveOf ω))
  refine ⟨Ω, mΩ, P, hP, 𝓗, B, thDrift q w v X e,
    fun ω => (pathOf ((X ω).killed w)).through A, hEv.2.1, ae_of_all _ hBc, hθp, hθr, hθi,
    hθq, hfm, stopA_eq_map hq hwo hEv h.closed, ?_⟩
  intro Z _ _ _ _ hZB
  set θ := thDrift q w v X e with hθdef
  set Q := weight P Z with hQdef
  have hQ : IsProbabilityMeasure Q :=
    hZB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- the good event and the stop
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hEv.2 hq
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓖) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  obtain ⟨r, hrw, hrv, hfar⟩ := exists_radius h.far w v
  set Tn : Ω → ℝ≥0 := fun ω =>
    (LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop
      LocalExt.localStop_ne_top with hTndef
  have hTn : ∀ ω, (Tn ω : WithTop ℝ≥0) =
      LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω := fun ω =>
    WithTop.coe_untop _ _
  have hTst : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0) := by
    simp only [hTn]
    exact LocalExt.isStoppingTime_localStop hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hG𝓗 hGg r
  have hT0 : ∀ ω, 0 < Tn ω := fun ω => by
    have := LocalExt.localStop_pos hGg hwr hrw.1 ω
    rw [← hTn] at this
    exact_mod_cast this
  have hTl : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := fun ω hω => by
    have := LocalExt.localStop_lt hGg hwo hrw hwr hω
    rw [← hTn] at this
    exact this
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r (X ω).life (X ω).W :=
    fun ω hω => by rw [hTn, LocalExt.localStop_of_mem hω]; rfl
  -- the good samples of `w`
  have hgoodP : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧
      IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W ((X ω).left w) ((X ω).right w) (B · ω)
        (X ω).life ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => (X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (X ω).realDriver 0 t) t = 0) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0 := by
    filter_upwards [hgen, hEv.2.2.2.2.2, ae_seedR hq hwo hEv.2, ae_seedL hq hwo hEv.2]
      with ω hg hp hsR hsL
    have hgc : Continuous (X ω).realDriver :=
      continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    exact ⟨hg, hp.1, hp, hsR _ hgc (fun t _ => realDriver_coe _ t),
      hsL _ hgc (fun t _ => realDriver_coe _ t)⟩
  have hbt : ∀ ω, Stage.generated ⟨X ω, η ω⟩ → (X ω).W 0 = 0 → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < (X ω).life → (∀ s ≤ t, pt (η ω s) ∉ A) →
      girsanovProcess B θ t ω = btil q w v (X ω).realDriver (B · ω) t := fun ω hg hW0 t ht hU => by
    show B t ω + drift θ t ω = B t ω + _
    rw [drift_eq (a := ⟨X ω, η ω⟩) hq h hXc rfl hg hW0 ht hU]
  have hsample : ∀ᵐ ω ∂P, (∀ s ≤ Tn ω, pt (η ω s) ∉ A) ∧
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => Win X Tn G t ω)
        (fun i t => VLin v X Tn G i t ω) (fun j t => VRin v X Tn G j t ω)
        (fun t => girsanovProcess B θ t ω) (Tn ω) ∧
      Assembly2.GoodWord v.ρL v.ρR (Assembly2.contWord (Win X Tn G) (VLin v X Tn G)
        (VRin v X Tn G) Tn ω) := by
    filter_upwards [hgoodP, hGae] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω
    obtain ⟨hTU, hpv, hgw⟩ := sample_v (a := ⟨X ω, η ω⟩) hq h hg (hXc ω) hW0 (hηc ω) hp hsR hsL
      hrv hfar (hT0 ω) (hTl ω hω) (hTs ω hω) (hbt ω hg hW0)
    have eW : (fun t => Win X Tn G t ω) = fun t => (X ω).W (min t (Tn ω)) :=
      funext fun t => by simp only [Win, hω, ↓reduceIte]
    have eL : (fun i t => VLin v X Tn G i t ω) =
        fun i t => imgL v (X ω).realDriver i (min t (Tn ω)) :=
      funext fun i => funext fun t => by simp only [VLin, hω, ↓reduceIte]
    have eR : (fun j t => VRin v X Tn G j t ω) =
        fun j t => imgR v (X ω).realDriver j (min t (Tn ω)) :=
      funext fun j => funext fun t => by simp only [VRin, hω, ↓reduceIte]
    refine ⟨hTU, ?_, ?_⟩
    · rw [eW, eL, eR]; exact hpv
    · have ec : Assembly2.contWord (Win X Tn G) (VLin v X Tn G) (VRin v X Tn G) Tn ω =
          ((fun i => imgL v (X ω).realDriver i (Tn ω) - (X ω).W (Tn ω)),
            (fun j => imgR v (X ω).realDriver j (Tn ω) - (X ω).W (Tn ω))) := by
        simp only [Assembly2.contWord, Win, VLin, VRin, hω, ↓reduceIte, min_self]
      rw [ec]; exact hgw
  have hGT : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := hTl
  -- the evolution of `v` under `Q`
  have hBtc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθp hθi ω)
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := v.xL) (xR := v.xR) (ρL := v.ρL) (ρR := v.ρR) hq hZB hBtc
    (measurable_Win hXa hXc hTst hG𝓗 hGT) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hGT i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hGT j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun ω hω => hω.2.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hq hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, -, hηvc, hgenv⟩ := traceStep hq hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  rw [stopA_eq_map hq hvo hEvV h.closed]
  refine Measure.map_congr ?_
  filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hQP.ae_le hsample, hgenv,
    hEvV.2.2.2.2.2, ae_driveOf_eq hq hEvv] with ω hgP hω hsm hg'
    hp' hag
  obtain ⟨hg, hW0, hp, hsR, hsL⟩ := hgP
  have hTU := hsm.1
  set Xv := driveOf v _ _ _ _ with hXvdef
  have hPair : Pair q A w v ⟨X ω, η ω⟩ ⟨Xv ω, ηv ω⟩ (B · ω) (girsanovProcess B θ · ω) (Tn ω) :=
    { hg := hg
      hg' := hg'
      hW := hXc ω
      hW0 := hW0
      hW' := (continuous_driveOf ω).1
      hη := hηc ω
      hη' := hηvc ω
      pw := hp
      pv := hp'
      T0 := hT0 ω
      Tl := hTl ω hω
      TU := hTU
      ag := fun t htT ht => by
        obtain ⟨e1, e2, e3⟩ := hag t ht
        refine ⟨?_, fun i => ?_, fun j => ?_⟩
        · show (Xv ω).W t = (X ω).W t
          rw [e1]
          show concatAt (Tn ω) (fun t => Win X Tn G t ω) _ _ t = _
          rw [concatAt_of_lt htT]
          simp only [Win, hω, ↓reduceIte, min_eq_left htT.le]
        · show (Xv ω).left v i t = _
          rw [e2 i]
          show concatAt (Tn ω) (fun t => VLin v X Tn G i t ω) _ _ t = _
          rw [concatAt_of_lt htT]
          simp only [VLin, hω, ↓reduceIte, min_eq_left htT.le]
        · show (Xv ω).right v j t = _
          rw [e3 j]
          show concatAt (Tn ω) (fun t => VRin v X Tn G j t ω) _ _ t = _
          rw [concatAt_of_lt htT]
          simp only [VRin, hω, ↓reduceIte, min_eq_left htT.le]
      hb := hbt ω hg hW0
      sR := hsR
      sL := hsL }
  show (pathOf ((Xv ω).killed v)).through A = (pathOf ((X ω).killed w)).through A
  rw [pathOf_killed (a := ⟨Xv ω, ηv ω⟩) v hg' (continuous_driveOf ω).1 hp'.1,
    pathOf_killed (a := ⟨X ω, η ω⟩) w hg (hXc ω) hW0]
  exact hPair.through_eq hq h

/-- **The total variation bound** for two words compared through a general stopping set. -/
theorem tv_stopA_le (hq : 0 < q) (h : Cmp q A w v e) :
    tv (stopA A q w) (stopA A q v) ≤ √(Real.exp e - 1) := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, B, θ, f, hBF, hBc, hθ, hreg, hint, hE, hf, hw, hv⟩ :=
    girsanovSetup hq h
  obtain ⟨Z, hZm, hZ0, -, hZ1, hZ2, hZb, hZpos, hZB⟩ :=
    girsanov_energy hBF hBc hθ hreg hint hE
  obtain ⟨ρ, -, hρ0, hρi, hρ2, hρ1, -, hρeq, hρb⟩ := map_density P hZm hZ0 hZ1 hZ2 hZpos hf
  rw [hw, hv Z hZm hZ0 hZ1 hZpos hZB, hρeq]
  exact (N6_1.tv_weight_le _ hρ0 hρi hρ2 hρ1).trans
    (Real.sqrt_le_sqrt (by linarith [hρb.trans hZb]))

end IGBlueprint.Lib.N8_2Cmp
