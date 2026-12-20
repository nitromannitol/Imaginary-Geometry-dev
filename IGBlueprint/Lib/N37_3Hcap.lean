import IGBlueprint.Lib.N37_3Resid

/-!
# Node 37.3: the cap kernels from the reference kernel (IG.tex 16975-17008)

The input `hcap` of `kernel_glue` asks, for each cap `j`, for the kernel of the cap graph
`capG G w · j = G ∘ capShift` under the mean `v`. Two steps:
* **the tilt** (`given_cap_tilt`): under the law of mean `u₀ + w`, which is the reference law with
  the Cameron–Martin density `D`, the active field given the stopped stage has the tilted
  reference kernel, as soon as `D` is read through the stopped stage and the active field
  (`given_tilt_obs`). Record stops pass from the shifted law to the reference law
  (`recordStop_of_withDensity`).
* **the move** (`given_cap_move`): the cap graph is `G` read on the shifted field `capShift h`,
  whose law is the law of mean `u₀ + w_j` (`map_capShift`), and the active field of `h` is the
  active field of `capShift h` moved by the transported correction. So the cap kernel is the
  kernel of `G` translated by that correction.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Hc

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kr IGBlueprint.Lib.N37_3K0

section Gen

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **The tilt by an observed density.** If the density is a function of the conditioning
variable and the observation, the observation has the tilted kernel under the tilted law. -/
theorem given_tilt_obs {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y}
    {K : X → Measure Y} (hZ : Measurable Z) (hF : Measurable F) (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given Q Z F K) {D : Ω → ℝ≥0∞}
    {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hD : D =ᵐ[Q] fun ω => g (Z ω) (F ω))
    (hN0 : ∀ x, ∫⁻ y, g x y ∂K x ≠ 0) (hNt : ∀ x, ∫⁻ y, g x y ∂K x ≠ ∞) :
    Given (Q.withDensity D) Z F
      (fun x => (K x).withDensity fun y => g x y / ∫⁻ y', g x y' ∂K x) := by
  rw [withDensity_congr_ae hD]
  have h1 := given_tilt hZ hF hK h hg hN0 hNt (R := fun _ => 1) measurable_const
    (c := fun _ => 1) measurable_const fun φ _ => rfl
  simpa only [mul_one] using h1

/-- A law is absolutely continuous with respect to its tilt by a positive density. -/
theorem ac_withDensity_of_pos {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ x, f x ≠ 0) : μ ≪ μ.withDensity f := by
  refine Measure.AbsolutelyContinuous.mk fun s hsm hs => ?_
  rw [withDensity_apply _ hsm, lintegral_eq_zero_iff hf] at hs
  have h0 : μ.restrict s {x | ¬f x = 0} = 0 := ae_iff.1 hs
  have e : {x : Ω | ¬f x = 0} = univ := eq_univ_of_forall fun x => hpos x
  rwa [e, Measure.restrict_apply_univ] at h0

/-- **The tilt on an event**: `Given` on `L` passes from `P₀` to `P₀.withDensity D` when `D` is
read through `(Z, F)` on `L`, with the tilted kernel identified as `M`. -/
theorem given_cap_tilt {P₀ : Measure Ω} [IsFiniteMeasure P₀] {L : Set Ω} (hL : MeasurableSet L)
    {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y} (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given (P₀.restrict L) Z F K) {D : Ω → ℝ≥0∞}
    {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hD : ∀ᵐ ω ∂P₀.restrict L, D ω = g (Z ω) (F ω))
    (hN0 : ∀ x, ∫⁻ y, g x y ∂K x ≠ 0) (hNt : ∀ x, ∫⁻ y, g x y ∂K x ≠ ∞)
    {M : X → Measure Y} (hM : ∀ x, (K x).withDensity (fun y => g x y / ∫⁻ y', g x y' ∂K x) = M x) :
    Given ((P₀.withDensity D).restrict L) Z F M := by
  rw [restrict_withDensity hL]
  have hZ := h.1
  have hF := h.2.1
  have hZe := hZ.ae_eq_mk
  have hFe := hF.ae_eq_mk
  have h' : Given (P₀.restrict L) (hZ.mk Z) (hF.mk F) K := given_congrK0 hZe.symm hFe.symm h
  have hD' : D =ᵐ[P₀.restrict L] fun ω => g (hZ.mk Z ω) (hF.mk F ω) := by
    filter_upwards [hD, hZe, hFe] with ω h1 h2 h3
    rw [h1, h2, h3]
  have h2 := given_tilt_obs hZ.measurable_mk hF.measurable_mk hK h' hg hD' hN0 hNt
  have hac := withDensity_absolutelyContinuous (P₀.restrict L) D
  have h3 := given_congrK0 (hac.ae_le hZe) (hac.ae_le hFe) h2
  have e : (fun x => (K x).withDensity fun y => g x y / ∫⁻ y', g x y' ∂K x) = M := funext hM
  rwa [e] at h3

/-- **The move along a measurable map.** `Given` for `(Z, F)` under the image law on `L`
gives `Given` for `(Z ∘ T, F')` on `T⁻¹ L`, when `F'` is `F ∘ T` moved by a measurable
translation depending on the conditioning variable. -/
theorem given_cap_move {P : Measure HField} [IsFiniteMeasure P] {T : HField → HField}
    (hT : Measurable T) {L : Set HField} (hL : MeasurableSet L) {Z : HField → X}
    {F : HField → HField} {K : X → Measure HField} (hK : Measurable K)
    [∀ x, IsProbabilityMeasure (K x)] (h : Given ((P.map T).restrict L) Z F K)
    {R : X → HField} (hR : Measurable R) {F' : HField → HField}
    (hF' : ∀ᵐ x ∂P.restrict (T ⁻¹' L), F' x = F (T x) + R (Z (T x))) :
    Given (P.restrict (T ⁻¹' L)) (Z ∘ T) F' (fun a => (K a).map (· + R a)) := by
  rw [Measure.restrict_map hT hL] at h
  have hZ := h.1
  have hF := h.2.1
  have h' := given_congrK0 hZ.ae_eq_mk.symm hF.ae_eq_mk.symm h
  have h2 := given_compKr hT hZ.measurable_mk hF.measurable_mk hK h'
  have hf : Measurable (Function.uncurry fun (a : X) (y : HField) => y + R a) := by
    rw [N25_2.measurable_fld_iff]
    intro φ
    have e : (fun p : X × HField => (Function.uncurry (fun (a : X) (y : HField) => y + R a) p) φ) =
        fun p => p.2 φ + R p.1 φ := rfl
    rw [e]
    exact ((N25_2.measurable_eval φ).comp measurable_snd).add
      (((N25_2.measurable_fld_iff.1 hR) φ).comp measurable_fst)
  have h3 := given_move (hZ.measurable_mk.comp hT) (hF.measurable_mk.comp hT) hK h2 hf
  have hZT : Z ∘ T =ᵐ[P.restrict (T ⁻¹' L)] hZ.mk Z ∘ T := ae_of_ae_map hT.aemeasurable hZ.ae_eq_mk
  have hFT : F ∘ T =ᵐ[P.restrict (T ⁻¹' L)] hF.mk F ∘ T := ae_of_ae_map hT.aemeasurable hF.ae_eq_mk
  refine given_congrK0 hZT ?_ h3
  filter_upwards [hF', hZT, hFT] with x h1 h2 h4
  simp only [Function.comp_apply] at h2 h4 ⊢
  rw [h1, h2, h4]

end Gen

/-! ### Record stops under a positive density -/

theorem recordStop_of_withDensity {H ι Ω : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace ι] [LE ι] {Z : Type} [MeasurableSpace Z] {P₀ : Measure Ω} {D : Ω → ℝ≥0∞}
    (hD : Measurable D) (hpos : ∀ x, D x ≠ 0) {G : Ω → Z} (hG : Measurable G) {past : Z → ι → H}
    {S : Z → ι} (h : RecordStop ((P₀.withDensity D).map G) past S) :
    RecordStop (P₀.map G) past S :=
  recordStop_of_ac ((ac_withDensity_of_pos hD hpos).map hG) h

theorem measurable_sub_hfld (c : HField) : Measurable fun h : HField => h - c := by
  rw [N25_2.measurable_fld_iff]
  intro φ
  exact (N25_2.measurable_eval φ).sub_const _

/-! ### The active field of the stopped stage and its shift -/

section Shift

open InteractingSLE (Chart)

/-- **The hull at `t` depends only on the driver on `[0, t]`**, both drivers continuous. -/
theorem fwdHull_eq_loc {V V' : ℝ → ℝ} (hV : Continuous V) (hV' : Continuous V') {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r ∈ Icc (0 : ℝ) t, V r = V' r) :
    QuantumZipper.fwdHull V t = QuantumZipper.fwdHull V' t := by
  ext z
  by_cases hz : z ∈ QuantumZipper.H
  · have h' : ∀ r ∈ Icc (0 : ℝ) t, V' r = V r := fun r hr => (h r hr).symm
    have e : z ∉ QuantumZipper.fwdHull V t ↔ z ∉ QuantumZipper.fwdHull V' t := by
      rw [InteractingSLE.YuanCorollary13.not_mem_fwdHull_iff hV ht hz,
        InteractingSLE.YuanCorollary13.not_mem_fwdHull_iff hV' ht hz]
      exact ⟨fun ⟨u, hu⟩ => ⟨u, QuantumZipper.isForwardSol_congr_drive h hu⟩,
        fun ⟨u, hu⟩ => ⟨u, QuantumZipper.isForwardSol_congr_drive h' hu⟩⟩
    exact not_iff_not.1 e
  · exact ⟨fun h' => absurd h'.1 hz, fun h' => absurd h'.1 hz⟩

open Classical in
theorem fwdMapInv_eq_loc {V V' : ℝ → ℝ} (hV : Continuous V) (hV' : Continuous V') {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r ∈ Icc (0 : ℝ) t, V r = V' r) :
    QuantumZipper.fwdMapInv V t = QuantumZipper.fwdMapInv V' t := by
  have hK := fwdHull_eq_loc hV hV' ht h
  have hM : QuantumZipper.fwdMap V t = QuantumZipper.fwdMap V' t :=
    QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn h
  have key : ∀ P Q : ℂ → Prop, P = Q →
      (if h : ∃! z', P z' then h.choose else (0 : ℂ)) =
        (if h : ∃! z', Q z' then h.choose else (0 : ℂ)) := by
    rintro P Q rfl
    rfl
  funext w
  exact key _ _ (funext fun z' => by rw [hK, hM])

theorem realDriver_stopped (a : Stage) (s : ℝ≥0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) s) :
    (RootData.stopped a s).toDrive.realDriver r = a.toDrive.realDriver r := by
  have hle : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
  show a.W (min s r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right hle]

/-- **The active field at `s` is the one of the stage stopped at `s`.** -/
theorem active_stopped {a : Stage} (hW : Continuous a.W) (s : ℝ≥0) (q : ℝ) (g : HField) :
    a.active q g s = (RootData.stopped a s).active q g s := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hc' : Continuous (RootData.stopped a s).toDrive.realDriver :=
    (hW.comp (continuous_const.min continuous_id)).comp continuous_real_toNNReal
  have h : ∀ r ∈ Icc (0 : ℝ) s, a.toDrive.realDriver r =
      (RootData.stopped a s).toDrive.realDriver r := fun r hr => (realDriver_stopped a s hr).symm
  have e1 : QuantumZipper.fwdMapInv a.toDrive.realDriver s =
      QuantumZipper.fwdMapInv (RootData.stopped a s).toDrive.realDriver s :=
    fwdMapInv_eq_loc hc hc' s.2 h
  have e2 : QuantumZipper.logDerivFwd a.toDrive.realDriver s =
      QuantumZipper.logDerivFwd (RootData.stopped a s).toDrive.realDriver s :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.2 h
  simp only [Stage.active, Stage.unzip, e1, e2]

/-- The active field is affine in the field. -/
theorem active_add (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (q : ℝ) (h F : HField) (s : ℝ≥0) :
    a.active q (h + F) s = a.active q h s + (a.active q F s - a.active q 0 s) := by
  refine N25_2.fld_ext fun φ => ?_
  have e : (a.active q h s + (a.active q F s - a.active q 0 s)) φ =
      a.active q h s φ + (a.active q F s φ - a.active q 0 s φ) := rfl
  rw [e, N37_3.active_apply a hW hW0, N37_3.active_apply a hW hW0, N37_3.active_apply a hW hW0,
    N37_3.active_apply a hW hW0]
  have e2 : (h + F) (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) =
      h (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) +
        F (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) := rfl
  have e3 : (0 : HField) (Chart.pushTest (N37_3.isConformal_lchart hW hW0 s.2) φ) = 0 := rfl
  rw [e2, e3]
  ring

/-- A stage with continuous drivers started at `0`. -/
def zeroStage : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, 0⟩, fun _ => 0⟩

open Classical in
/-- The stage itself when its drivers are continuous and start at `0`, else `zeroStage`. -/
def cleanStage (b : Stage) : Stage := if N37_3Stage.DriveCont b ∧ b.W 0 = 0 then b else zeroStage

theorem measurable_clean : Measurable cleanStage := by
  have hs : MeasurableSet {a : Stage | N37_3Stage.DriveCont a ∧ a.W 0 = 0} :=
    N37_3Stage.measurableSet_driveCont.inter
      ((N37_3Stage.measurable_W_at 0) (measurableSet_singleton 0))
  classical
  exact Measurable.ite hs measurable_id measurable_const

theorem clean_good (b : Stage) : Continuous (cleanStage b).W ∧ (cleanStage b).W 0 = 0 := by
  classical
  unfold cleanStage
  split_ifs with hb
  · exact ⟨hb.1.1, hb.2⟩
  · exact ⟨continuous_const, rfl⟩

theorem clean_of {b : Stage} (hb : N37_3Stage.DriveCont b) (hb0 : b.W 0 = 0) : cleanStage b = b := by
  classical
  unfold cleanStage
  rw [if_pos ⟨hb, hb0⟩]

theorem measurable_W_min' {Ω : Type} [MeasurableSpace Ω] {G : Ω → Stage} (hGm : Measurable G)
    (hW : ∀ g, Continuous (G g).W) {s : Ω → ℝ≥0} (hs : Measurable s) (t : ℝ≥0) :
    Measurable fun g => (G g).W (min t (s g)) := by
  have hu : Measurable (Function.uncurry fun (r : ℝ≥0) (g : Ω) => (G g).W r) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => hW g)
      (fun r => (N37_3Stage.measurable_W_at r).comp hGm)
  exact hu.comp ((measurable_const.min hs).prodMk measurable_id)

/-- **The active field of a random field at a measurable stop**, for any measurable family of
stages with continuous drivers started at `0`. -/
theorem measurable_active' {Ω : Type} [MeasurableSpace Ω] {G : Ω → Stage} (hGm : Measurable G)
    (hW : ∀ g, Continuous (G g).W) (hW0 : ∀ g, (G g).W 0 = 0) {s : Ω → ℝ≥0}
    (hs : Measurable s) {F : Ω → HField} (hF : Measurable F) (q : ℝ) :
    Measurable fun g => (G g).active q (F g) (s g) := by
  have hWr : ∀ g, Continuous (G g).toDrive.realDriver := fun g =>
    (hW g).comp continuous_real_toNNReal
  have hW0' : ∀ g, (G g).toDrive.realDriver 0 = 0 := fun g => by
    simp [Drive.realDriver, hW0]
  have hWs' : ∀ t, Measurable (Chart.stoppedDrv (fun t g => (G g).W t) s t) :=
    measurable_W_min' hGm hW hs
  have hdom : ∀ z, MeasurableSet {g | z ∈ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom} :=
    Chart.measurableSet_mem_dom_loewnerChartAtTime (W := fun t g => (G g).W t) le_rfl hW hW0 hs
      hWs'
  have hfwd : ∀ z, Measurable ({g | z ∈ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom}.indicator
      fun g => (N37_3.lchart (G g).toDrive.realDriver (s g)).1 z) :=
    Chart.measurable_indicator_fwd_loewnerChartAtTime (W := fun t g => (G g).W t) le_rfl hW hW0 hs
      hWs'
  have hlift : ∀ z, Measurable ({g | z ∈ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom}.indicator
      fun g => (N37_3.lchart (G g).toDrive.realDriver (s g)).2.2 z) :=
    Chart.measurable_indicator_lift_loewnerChartAtTime (W := fun t g => (G g).W t) le_rfl hW hW0 hs
      hWs'
  have hc := fun g => N37_3.isConformal_lchart (hWr g) (hW0' g) (s g).2
  have hT := @Chart.measurable_chartTransport_random' Ω _
    (fun g => N37_3.lchart (G g).toDrive.realDriver (s g)) hc hdom hfwd hlift
    (fun g => Chart.continuousOn_lift_loewner (hWr g) (hW0' g) (s g).2)
    F hF 1 0 (chi q)
  have e : (fun g => (G g).active q (F g) (s g)) =
      fun g => Chart.chartTransport (hc g) 1 0 (chi q) (F g) :=
    funext fun g => N37_3.active_eq (G g) (hWr g) (hW0' g) q (F g) (s g)
  rw [e]
  exact hT

/-- **The shift of the active field**, read on the stopped stage. -/
def rsh (q : ℝ) (F : HField) (b : Stage) : HField :=
  (cleanStage b).active q F (N37_3K0.lifeT b) - (cleanStage b).active q 0 (N37_3K0.lifeT b)

theorem measurable_rsh (q : ℝ) (F : HField) : Measurable (rsh q F) := by
  have h1 := measurable_active' measurable_clean (fun b => (clean_good b).1)
    (fun b => (clean_good b).2) N37_3K0.measurable_lifeT (measurable_const (a := F)) q
  have h2 := measurable_active' measurable_clean (fun b => (clean_good b).1)
    (fun b => (clean_good b).2) N37_3K0.measurable_lifeT (measurable_const (a := (0 : HField))) q
  rw [N25_2.measurable_fld_iff]
  intro φ
  exact ((N25_2.measurable_fld_iff.1 h1) φ).sub ((N25_2.measurable_fld_iff.1 h2) φ)

/-- **The move of the active field.** -/
theorem active_add_rsh {a : Stage} (ha : N37_3Stage.DriveCont a) (ha0 : a.W 0 = 0) (q : ℝ)
    (h F : HField) (s : ℝ≥0) :
    a.active q (h + F) s = a.active q h s + rsh q F (RootData.stopped a s) := by
  have hc : Continuous a.toDrive.realDriver := ha.1.comp continuous_real_toNNReal
  have hc0 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, ha0]
  have hb : N37_3Stage.DriveCont (RootData.stopped a s) :=
    ⟨N37_3K0.continuous_stopped_W ha.1 s, N37_3K0.continuous_stopped_V ha.2 s⟩
  have hb0 : (RootData.stopped a s).W 0 = 0 := by
    show a.W (min s 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ s from bot_le), ha0]
  rw [rsh, clean_of hb hb0, N37_3K0.lifeT_stopped, ← active_stopped ha.1, ← active_stopped ha.1]
  exact active_add a hc hc0 q h F s

end Shift

/-- `Given` at a stop, on the event that the stopped stage lies in a set `A₀`, passes to a stop
equal to it almost surely. -/
theorem given_stop_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {Gs : Ω → Stage} (hG : Measurable Gs)
    {S S' : Stage → ℝ≥0} (hSS : S =ᵐ[P.map Gs] S') {A : Ω → ℝ≥0 → X} {B : Ω → ℝ≥0 → Y}
    {K : X → Measure Y} {A₀ : Set X}
    (h : Given ((P.restrict {ω | (S' (Gs ω) : ℝ≥0∞) < (Gs ω).life}).restrict
        {ω | A ω (S' (Gs ω)) ∈ A₀}) (fun ω => A ω (S' (Gs ω))) (fun ω => B ω (S' (Gs ω))) K) :
    Given ((P.restrict {ω | (S (Gs ω) : ℝ≥0∞) < (Gs ω).life}).restrict
        {ω | A ω (S (Gs ω)) ∈ A₀}) (fun ω => A ω (S (Gs ω))) (fun ω => B ω (S (Gs ω))) K := by
  have hω : ∀ᵐ ω ∂P, S (Gs ω) = S' (Gs ω) := ae_of_ae_map hG.aemeasurable hSS
  have hset : {ω | (S (Gs ω) : ℝ≥0∞) < (Gs ω).life} =ᵐ[P]
      {ω | (S' (Gs ω) : ℝ≥0∞) < (Gs ω).life} := by
    filter_upwards [hω] with ω h1
    simp only [eq_iff_iff]
    show (S (Gs ω) : ℝ≥0∞) < (Gs ω).life ↔ (S' (Gs ω) : ℝ≥0∞) < (Gs ω).life
    rw [h1]
  have hset2 : {ω | A ω (S (Gs ω)) ∈ A₀} =ᵐ[P.restrict {ω | (S' (Gs ω) : ℝ≥0∞) < (Gs ω).life}]
      {ω | A ω (S' (Gs ω)) ∈ A₀} := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hω] with ω h1
    simp only [eq_iff_iff]
    show A ω (S (Gs ω)) ∈ A₀ ↔ A ω (S' (Gs ω)) ∈ A₀
    rw [h1]
  rw [Measure.restrict_congr_set hset, Measure.restrict_congr_set hset2]
  refine given_congrK0 (ae_restrict_of_ae (ae_restrict_of_ae ?_))
    (ae_restrict_of_ae (ae_restrict_of_ae ?_)) h
  · filter_upwards [hω] with ω h1
    rw [h1]
  · filter_upwards [hω] with ω h1
    rw [h1]

/-! ### The cap kernels -/

open IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Rs

/-- **The cap kernels of `kernel_glue` from the reference kernel.** For each cap `j`, write
`f_j = v − u₀ − w_j`, so that `h = capShift h + f_j`. Inputs:
* `hgiv₀`: the reference kernel `K₀` of `G` under `P₀ = gffLaw u₀` at every record stop;
* `hobs`: for every Cameron–Martin density `D = exp(Y(· − u₀) − c/2)` of the mean `u₀ + w_j`
  and every record stop `S` of that law, `D` is read through the stopped stage and the active
  field on `{S < life}` by some `g`, and the tilted reference kernel is `N j`;
* `hM`: `N j` translated by the shift `rsh` of the active field (read on the stopped stage) is
  the law of mean `M`, for every `j`.
Then every cap graph has the kernel `gffLaw ∘ M` at every record stop, as `kernel_glue` asks. -/
theorem hcap_of_obs_meas {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
    (hGm : Measurable G) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
    {A : ℕ → Set Stage} (hA : ∀ j, MeasurableSet (A j))
    {K₀ : Stage → Measure HField} (hK₀ : Measurable K₀) [∀ a, IsProbabilityMeasure (K₀ a)]
    (hgiv₀ : ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
        (fun h => stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h))) K₀)
    {N : ℕ → Stage → Measure HField} (hNm : ∀ j, Measurable (N j))
    (hNp : ∀ j a, IsProbabilityMeasure (N j a))
    (hobs : ∀ j (Y : HField → ℝ) (c : ℝ), Measurable Y →
      gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
      ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k + w j)).map G) history S →
      ∃ g : Stage → HField → ℝ≥0∞, Measurable (Function.uncurry g) ∧
        (∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
            ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            g (stopped (G h) (S (G h))) ((G h).active d.k h (S (G h)))) ∧
        (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ 0) ∧ (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ ∞) ∧
        ∀ a, (K₀ a).withDensity (fun y => g a y / ∫⁻ y', g a y' ∂K₀ a) = N j a)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    {M : Stage → ℂ → ℝ}
    (hM : ∀ j a, (N j a).map (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) =
      gffLaw hWin (M a)) :
    ∀ j Sj, Measurable Sj →
      RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) < (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈ A j})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (M a)) := by
  intro j Sj hSm hSj
  set u₀ := d.word.mean d.k with hu₀
  set P₀ := gffLaw hWin u₀ with hP₀
  set Pv := gffLaw hWin v with hPv
  have : IsProbabilityMeasure P₀ :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3.locInt_mean d.k d.word)
  have : IsProbabilityMeasure Pv :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_of_harmonic hd.2.2.2.2.2.2.1)
  set T := capShift d v (w j) with hTdef
  have hT : Measurable T := measurable_sub_hfld _
  have hmapT : Pv.map T = gffLaw hWin (u₀ + w j) := map_capShift hd hw (hw j)
  -- the record stop for the law of mean `u₀ + w_j`
  have hSj' : RecordStop ((gffLaw hWin (u₀ + w j)).map G) history Sj := by
    rw [← hmapT, Measure.map_map hGm hT]
    exact hSj
  obtain ⟨Y, c, hYm, hY⟩ := gffLaw_add_eq_withDensity (N37_3.locInt_mean d.k d.word) (hw j).1
    (hw j).2.1 (hw j).2.2
  set D : HField → ℝ≥0∞ := fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin u₀) - c / 2))
    with hDdef
  have hDm : Measurable D :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hYm.comp (measurable_sub_hfld _)).sub_const _))
  have hDpos : ∀ T, D T ≠ 0 := fun T => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hS₀ : RecordStop (P₀.map G) history Sj :=
    recordStop_of_withDensity hDm hDpos hGm (by rw [← hY]; exact hSj')
  have hL1 : MeasurableSet {h | (Sj (G h) : ℝ≥0∞) < (G h).life} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hSm.comp hGm))
      (N37_3Kl.measurable_lifeK.comp hGm)
  have hZm : Measurable fun h => stopped (G h) (Sj (G h)) :=
    N37_3Kl.measurable_stopped_at hGm hc (hSm.comp hGm)
  have hL2 : MeasurableSet {h | stopped (G h) (Sj (G h)) ∈ A j} := hZm (hA j)
  have hL := hL2.inter hL1
  obtain ⟨g, hg, hgD, hN0, hNt, hgN⟩ := hobs j Y c hYm hY Sj hSj'
  -- the reference kernel on the event
  have hg0 := N37_3Kl.given_restrictK (hgiv₀ Sj hS₀) (hA j) hL2.nullMeasurableSet
    (Eventually.of_forall fun h => Iff.rfl)
  rw [Measure.restrict_restrict hL2] at hg0
  -- the tilt
  have htilt := given_cap_tilt hL hK₀ hg0 hg hgD hN0 hNt hgN
  rw [← hY, ← hmapT] at htilt
  -- the move
  have := hNp j
  set f := regular hWin (v - d.word.mean d.k - w j) with hf
  -- the drivers start at `0` almost surely under the shifted law
  have htr' : ∀ᵐ y ∂gffLaw hWin (u₀ + w j), (G y).W 0 = 0 := by
    rw [hY]
    exact (withDensity_absolutelyContinuous _ _).ae_le (htr.mono fun y hy => hy.2.2.1)
  rw [← hmapT] at htr'
  have htrP : ∀ᵐ x ∂Pv, (G (T x)).W 0 = 0 := ae_of_ae_map hT.aemeasurable htr'
  have hmv := given_cap_move hT hL (hNm j) htilt (measurable_rsh d.k f) (F' := fun h =>
    (capG (d := d) (v := v) G w h j).active d.k h (Sj (capG (d := d) (v := v) G w h j)))
    (ae_restrict_of_ae (htrP.mono fun h hh => ?_))
  · have e : (fun a => (N j a).map (· + rsh d.k f a)) = fun a => gffLaw hWin (M a) :=
      funext (hM j)
    rw [e] at hmv
    rw [Measure.restrict_restrict (s := {h | stopped (capG (d := d) (v := v) G w h j)
      (Sj (capG (d := d) (v := v) G w h j)) ∈ A j}) (hT hL2)]
    exact hmv
  · show (G (T h)).active d.k h (Sj (G (T h))) = _
    have e : h = T h + f := by
      rw [hTdef, capShift, sub_add_cancel]
    have h1 := active_add_rsh (hc (T h)).1 hh d.k (T h) f (Sj (G (T h)))
    rw [← e] at h1
    exact h1

/-- **The cap kernels of `kernel_glue`**: `hcap_of_obs_meas` at any record stop, through a
measurable version of the stop. -/
theorem hcap_of_obs {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
    (hGm : Measurable G) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
    {A : ℕ → Set Stage} (hA : ∀ j, MeasurableSet (A j))
    {K₀ : Stage → Measure HField} (hK₀ : Measurable K₀) [∀ a, IsProbabilityMeasure (K₀ a)]
    (hgiv₀ : ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k)).map G) history S →
      Given ((gffLaw hWin (d.word.mean d.k)).restrict {h | (S (G h) : ℝ≥0∞) < (G h).life})
        (fun h => stopped (G h) (S (G h))) (fun h => (G h).active d.k h (S (G h))) K₀)
    {N : ℕ → Stage → Measure HField} (hNm : ∀ j, Measurable (N j))
    (hNp : ∀ j a, IsProbabilityMeasure (N j a))
    (hobs : ∀ j (Y : HField → ℝ) (c : ℝ), Measurable Y →
      gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
      ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k + w j)).map G) history S →
      ∃ g : Stage → HField → ℝ≥0∞, Measurable (Function.uncurry g) ∧
        (∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
            ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            g (stopped (G h) (S (G h))) ((G h).active d.k h (S (G h)))) ∧
        (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ 0) ∧ (∀ a, ∫⁻ y, g a y ∂K₀ a ≠ ∞) ∧
        ∀ a, (K₀ a).withDensity (fun y => g a y / ∫⁻ y', g a y' ∂K₀ a) = N j a)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    {M : Stage → ℂ → ℝ}
    (hM : ∀ j a, (N j a).map (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) =
      gffLaw hWin (M a)) :
    ∀ j Sj, RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) < (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈ A j})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (M a)) := by
  intro j Sj hSj
  obtain ⟨S', hS'm, hSS'⟩ := hSj.1
  have hSj' := N37_3K0.recordStop_congr hSj hS'm.aemeasurable hSS'
  have hG : Measurable fun h => capG (d := d) (v := v) G w h j :=
    hGm.comp (measurable_sub_hfld _)
  exact given_stop_congr (A := fun h t => stopped (capG (d := d) (v := v) G w h j) t)
    (B := fun h t => (capG (d := d) (v := v) G w h j).active d.k h t) hG hSS'
    (hcap_of_obs_meas hd hGm hw hA hK₀ hgiv₀ hNm hNp hobs hc htr hM j S' hS'm hSj')

/-- **The cap kernels from IG I's reference kernel** (`given_u0`): the only input left is the
observation of the Cameron–Martin density (`hobs`) with the tilted kernels `N j`, and their
translates by the active shift are the laws of mean `M`. -/
theorem hcap_u0 {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) (hk : 0 < d.k) (hwr : d.word.ready)
    {G : HField → Stage} (hGm : Measurable G) (hW0 : ∀ g, (G g).W 0 = 0)
    (hGX : ∀ᵐ a ∂coupled d.k d.word, G a.2 = a.1)
    {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
    {A : ℕ → Set Stage} (hA : ∀ j, MeasurableSet (A j))
    {N : ℕ → Stage → Measure HField} (hNm : ∀ j, Measurable (N j))
    (hNp : ∀ j a, IsProbabilityMeasure (N j a))
    (hobs : ∀ j (Y : HField → ℝ) (c : ℝ), Measurable Y →
      gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))) →
      ∀ S, RecordStop ((gffLaw hWin (d.word.mean d.k + w j)).map G) history S →
      ∃ g : Stage → HField → ℝ≥0∞, Measurable (Function.uncurry g) ∧
        (∀ᵐ h ∂(gffLaw hWin (d.word.mean d.k)).restrict
            ({h | stopped (G h) (S (G h)) ∈ A j} ∩ {h | (S (G h) : ℝ≥0∞) < (G h).life}),
          ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
            g (stopped (G h) (S (G h))) ((G h).active d.k h (S (G h)))) ∧
        (∀ a, ∫⁻ y, g a y ∂gffLaw hWin (N37_3K0.meanK d.k d.word a) ≠ 0) ∧
        (∀ a, ∫⁻ y, g a y ∂gffLaw hWin (N37_3K0.meanK d.k d.word a) ≠ ∞) ∧
        ∀ a, (gffLaw hWin (N37_3K0.meanK d.k d.word a)).withDensity
          (fun y => g a y / ∫⁻ y', g a y' ∂gffLaw hWin (N37_3K0.meanK d.k d.word a)) = N j a)
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    {M : Stage → ℂ → ℝ}
    (hM : ∀ j a, (N j a).map (· + rsh d.k (regular hWin (v - d.word.mean d.k - w j)) a) =
      gffLaw hWin (M a)) :
    ∀ j Sj, RecordStop ((gffLaw hWin v).map fun h => capG (d := d) (v := v) G w h j) history Sj →
      Given (((gffLaw hWin v).restrict
          {h | (Sj (capG (d := d) (v := v) G w h j) : ℝ≥0∞) < (capG (d := d) (v := v) G w h j).life}).restrict
          {h | stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)) ∈ A j})
        (fun h => stopped (capG (d := d) (v := v) G w h j) (Sj (capG (d := d) (v := v) G w h j)))
        (fun h => (capG (d := d) (v := v) G w h j).active d.k h
          (Sj (capG (d := d) (v := v) G w h j)))
        (fun a => gffLaw hWin (M a)) := by
  have : ∀ a, IsProbabilityMeasure (gffLaw hWin (N37_3K0.meanK d.k d.word a)) := fun a =>
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3K0.locInt_meanK _ _ a)
  exact hcap_of_obs hd hGm hw hA (N37_3K0.measurable_kernel d.k d.word)
    (fun S hS => N37_3K0.given_u0 hk hwr hGm (fun g => (hc g).1.1) (fun g => (hc g).1.2) hW0 hGX
      htr hS) hNm hNp hobs hc htr hM

end IGBlueprint.Lib.N37_3Hc
