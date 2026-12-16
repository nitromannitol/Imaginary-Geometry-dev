import IGBlueprint.Lib.N6_1Prog
import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N2_5Every

/-!
# Node 6.1: the progressive drift `θ`

For a family of drives `X` (continuous driver for every sample, adapted before the lifetime), the
drift difference `θ = (D_w − D_v)/√q` read off the driver:

* `thInt`: `thetaRaw` of the driver before the lifetime, `0` after; adapted (`measurable_thInt`),
  through the driver frozen at the current time (`N2_5.frzP`);
* `thDrift e = eCut e univ (gridLim thInt)`: progressive, left-continuous almost everywhere, of
  energy at most `e` on every path (`thDrift_props`); before the entry into the boxes its integral
  is that of `thetaRaw` (`drift_thDrift_eq`), the energy bound being the one of `energy_le`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Girsanov MartChar MartChar.RealFlow

/-! ### `thetaRaw` reads the driver up to the current time -/

theorem limg_congr {g g' : ℝ → ℝ} (hg' : Continuous g') {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ r ∈ Icc (0 : ℝ) s, g r = g' r) (x : ℝ) : limg g x s = limg g' x s := by
  unfold limg
  rw [Supp8.GB6.rightImg_congr (w' := fun s => -g' s) hg'.neg hs fun r hr => by rw [h r hr]]

theorem wdrift_congr {u : Word} {g g' : ℝ → ℝ} (hg' : Continuous g') {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ r ∈ Icc (0 : ℝ) s, g r = g' r) : wdrift u g s = wdrift u g' s := by
  have hgs : g s = g' s := h s ⟨hs, le_rfl⟩
  have hR : ∀ x, rightImg g x s = rightImg g' x s := fun x =>
    Supp8.GB6.rightImg_congr hg' hs h
  unfold wdrift gapInv
  simp only [hgs, hR, limg_congr hg' hs h]

theorem thetaRaw_congr {q : ℝ} {w v : Word} {g g' : ℝ → ℝ} (hg' : Continuous g') {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ r ∈ Icc (0 : ℝ) s, g r = g' r) :
    thetaRaw q w v g s = thetaRaw q w v g' s := by
  unfold thetaRaw
  rw [wdrift_congr hg' hs h, wdrift_congr hg' hs h]

/-! ### Measurability -/

section Meas

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

theorem measurable_wdrift_path {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y : ℝ≥0 → Ω → ℝ}
    (hYa : ∀ s, Measurable[m] (Y s)) (hYc : ∀ ω, Continuous (Y · ω)) (u : Word) (t : ℝ≥0) :
    Measurable[m] fun ω => wdrift u (Bessel.realPath Y ω) t := by
  set F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 m hm
  have hR : ∀ x, Measurable[m] fun ω => rightImg (Bessel.realPath Y ω) x t := fun x =>
    MartChar.measurable_rightImg_realPath (𝓕 := F) (W := Y) hYa hYc x t
  have hL : ∀ x, Measurable[m] fun ω => limg (Bessel.realPath Y ω) x t := fun x => by
    have := MartChar.measurable_rightImg_realPath (𝓕 := F) (W := fun s ω => -Y s ω)
      (fun s => (hYa s).neg) (fun ω => (hYc ω).neg) (-x) t
    unfold limg
    exact this.neg
  have hg : Measurable[m] fun ω => Bessel.realPath Y ω t := by
    simp only [Bessel.realPath, Real.toNNReal_coe]; exact hYa t
  unfold wdrift msum gapInv
  refine Measurable.add (Finset.measurable_sum _ fun i _ => ?_)
    (Finset.measurable_sum _ fun i _ => ?_)
  · exact measurable_const.mul ((hg.sub (hL _)).inv)
  · exact measurable_const.mul ((hg.sub (hR _)).inv)

theorem measurable_thetaRaw_path {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y : ℝ≥0 → Ω → ℝ}
    (hYa : ∀ s, Measurable[m] (Y s)) (hYc : ∀ ω, Continuous (Y · ω)) (q : ℝ) (w v : Word)
    (t : ℝ≥0) : Measurable[m] fun ω => thetaRaw q w v (Bessel.realPath Y ω) t :=
  ((measurable_wdrift_path hm hYa hYc w t).sub (measurable_wdrift_path hm hYa hYc v t)).div_const _

variable {𝓗 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

theorem measurable_frzP (hW : AdaptedBefore 𝓗 ζ W) (t s : ℝ≥0) :
    Measurable[𝓗 t] (N2_5.frzP W ζ t s) := by
  have hE : MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    simpa using hW t univ MeasurableSet.univ
  intro B hB
  have e : N2_5.frzP W ζ t s ⁻¹' B = {ω | (t : ℝ≥0∞) < ζ ω}.ite
      {ω | ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (min s t) ω ∈ B} {ω | (0 : ℝ) ∈ B} := by
    ext ω
    show N2_5.frzP W ζ t s ω ∈ B ↔
      ((((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (min s t) ω ∈ B) ∧ (t : ℝ≥0∞) < ζ ω) ∨
        ((0 : ℝ) ∈ B ∧ ¬ (t : ℝ≥0∞) < ζ ω)
    by_cases h : (t : ℝ≥0∞) < ζ ω
    · have hu : ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) h
      have hf : N2_5.frzP W ζ t s ω = W (min s t) ω := by simp only [N2_5.frzP, h, ↓reduceIte]
      rw [hf]
      constructor
      · intro hx
        exact Or.inl ⟨⟨hu, hx⟩, h⟩
      · rintro (⟨⟨_, hx⟩, _⟩ | ⟨_, hn⟩)
        · exact hx
        · exact absurd h hn
    · have hf : N2_5.frzP W ζ t s ω = 0 := by simp only [N2_5.frzP, h, ↓reduceIte]
      rw [hf]
      constructor
      · intro hx
        exact Or.inr ⟨hx, h⟩
      · rintro (⟨_, hn⟩ | ⟨hx, _⟩)
        · exact absurd hn h
        · exact hx
  rw [e]
  exact hE.ite (𝓗.mono (min_le_right s t) _ (hW (min s t) B hB)) (MeasurableSet.const _)

theorem continuous_frzP (hc : ∀ ω, Continuous (W · ω)) (t : ℝ≥0) (ω : Ω) :
    Continuous (N2_5.frzP W ζ t · ω) := by
  by_cases h : (t : ℝ≥0∞) < ζ ω
  · have e : (N2_5.frzP W ζ t · ω) = fun s => W (min s t) ω := funext fun s => by
      simp only [N2_5.frzP, h, ↓reduceIte]
    rw [e]
    exact (hc ω).comp (continuous_id.min continuous_const)
  · have e : (N2_5.frzP W ζ t · ω) = fun _ => 0 := funext fun s => by
      simp only [N2_5.frzP, h, ↓reduceIte]
    rw [e]
    exact continuous_const

end Meas

/-! ### The integrand -/

section Integrand

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {X : Ω → Drive}
  {q : ℝ} {w v : Word}

/-- `thetaRaw` of the driver before the lifetime, `0` after. -/
def thInt (q : ℝ) (w v : Word) (X : Ω → Drive) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : ℝ≥0∞) < (X ω).life then thetaRaw q w v (X ω).realDriver t else 0

theorem measurable_thInt
    (hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t))
    (hXc : ∀ ω, Continuous (X ω).W) (t : ℝ≥0) : Measurable[𝓗 t] (thInt q w v X t) := by
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
  set ζ : Ω → ℝ≥0∞ := fun ω => (X ω).life
  have hE : MeasurableSet[𝓗 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    simpa using hXa t univ MeasurableSet.univ
  have hYc := continuous_frzP (W := W) (ζ := ζ) hXc t
  have hm := measurable_thetaRaw_path (𝓗.le t) (measurable_frzP hXa t) hYc q w v t
  have e : thInt q w v X t = fun ω => if (t : ℝ≥0∞) < ζ ω then
      thetaRaw q w v (Bessel.realPath (N2_5.frzP W ζ t) ω) t else 0 := by
    funext ω
    unfold thInt
    split_ifs with h
    · refine thetaRaw_congr ((hYc ω).comp continuous_real_toNNReal) t.coe_nonneg fun r hr => ?_
      have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      show (X ω).W r.toNNReal = N2_5.frzP W ζ t r.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζ ω from h, ↓reduceIte, min_eq_left h1, W]
    · rfl
  rw [e]
  exact Measurable.ite hE hm measurable_const

/-- The times where no mark of `u` is at the driver. -/
def noColl (u : Word) (g : ℝ → ℝ) : Set ℝ≥0 :=
  (⋂ i, {s : ℝ≥0 | g s ≠ limg g (u.xL i) s}) ∩ ⋂ j, {s : ℝ≥0 | g s ≠ rightImg g (u.xR j) s}

theorem continuous_rightImg_nn {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Continuous fun s : ℝ≥0 => rightImg g x s :=
  (continuousOn_rightImg hg x).comp_continuous NNReal.continuous_coe fun t => t.2

theorem continuous_limg_nn {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Continuous fun s : ℝ≥0 => limg g x s :=
  (continuous_rightImg_nn hg.neg (-x)).neg

theorem isOpen_noColl {g : ℝ → ℝ} (hg : Continuous g) (u : Word) : IsOpen (noColl u g) := by
  have hgc : Continuous fun s : ℝ≥0 => g s := hg.comp NNReal.continuous_coe
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun j => ?_)
  · exact (isClosed_eq hgc (continuous_limg_nn hg _)).isOpen_compl
  · exact (isClosed_eq hgc (continuous_rightImg_nn hg _)).isOpen_compl

theorem continuousAt_wdrift {g : ℝ → ℝ} (hg : Continuous g) {u : Word} {s : ℝ≥0}
    (hs : s ∈ noColl u g) : ContinuousAt (fun s : ℝ≥0 => wdrift u g s) s := by
  have hgc : Continuous fun s : ℝ≥0 => g s := hg.comp NNReal.continuous_coe
  unfold wdrift msum gapInv
  refine ContinuousAt.add (tendsto_finsetSum _ fun i _ => ?_) (tendsto_finsetSum _ fun j _ => ?_)
  · refine (continuousAt_const.mul (ContinuousAt.inv₀ (hgc.sub (continuous_limg_nn hg _)).continuousAt
      ?_)).tendsto
    exact sub_ne_zero.2 (mem_iInter.1 hs.1 i)
  · refine (continuousAt_const.mul (ContinuousAt.inv₀
      (hgc.sub (continuous_rightImg_nn hg _)).continuousAt ?_)).tendsto
    exact sub_ne_zero.2 (mem_iInter.1 hs.2 j)

/-- The open set of times where the integrand is continuous. -/
def goodTimes (q : ℝ) (w v : Word) (X : Ω → Drive) (ω : Ω) : Set ℝ≥0 :=
  ({s : ℝ≥0 | (s : ℝ≥0∞) < (X ω).life} ∩ noColl w (X ω).realDriver ∩
      noColl v (X ω).realDriver) ∪ {s : ℝ≥0 | (X ω).life < s}

theorem isOpen_goodTimes (hXc : ∀ ω, Continuous (X ω).W) (ω : Ω) :
    IsOpen (goodTimes q w v X ω) := by
  have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
  exact (((isOpen_lt ENNReal.continuous_coe continuous_const).inter (isOpen_noColl hg w)).inter
    (isOpen_noColl hg v)).union (isOpen_lt continuous_const ENNReal.continuous_coe)

theorem continuousAt_thInt (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω} {s : ℝ≥0}
    (hs : s ∈ goodTimes q w v X ω) : ContinuousAt (fun s => thInt q w v X s ω) s := by
  have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
  rcases hs with ⟨⟨h1, h2⟩, h3⟩ | h4
  · have hc : ContinuousAt (fun s : ℝ≥0 => thetaRaw q w v (X ω).realDriver s) s := by
      unfold thetaRaw
      exact ((continuousAt_wdrift hg h2).sub (continuousAt_wdrift hg h3)).div_const _
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds h1] with r hr
    simp only [thInt, show (r : ℝ≥0∞) < (X ω).life from hr, ↓reduceIte]
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) s).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const ENNReal.continuous_coe).mem_nhds h4] with r hr
    simp only [thInt, not_lt.2 (le_of_lt (show (X ω).life < r from hr)), ↓reduceIte]

theorem continuousAt_gridLim_thInt (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω} {s : ℝ≥0}
    (hs : s ∈ goodTimes q w v X ω) :
    ContinuousAt (fun s => gridLim (thInt q w v X) s ω) s := by
  have hO := isOpen_goodTimes (q := q) (w := w) (v := v) hXc ω
  refine (continuousAt_thInt hXc hs).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hs] with r hr
  exact gridLim_eq (continuousAt_thInt hXc hr)

/-- Almost every time is good. -/
theorem ae_goodTimes (hXc : ∀ ω, Continuous (X ω).W) (ω : Ω) :
    ∀ᵐ u : ℝ, 0 < u → u.toNNReal ∈ goodTimes q w v X ω := by
  have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
  set g := (X ω).realDriver
  have hR : ∀ x : ℝ, ∀ᵐ u : ℝ, 0 ≤ u → g u ≠ rightImg g x u := by
    intro x
    have h0 := (isForcePath_rightImg hg x).2.2.2
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) h0
    simp only [mem_ofPred_eq, not_imp, not_not] at hu
    refine ⟨hu.1, ?_⟩
    show rightImg g x ((u.toNNReal : ℝ≥0) : ℝ) = g ((u.toNNReal : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ hu.1, hu.2]
  have hL : ∀ x : ℝ, ∀ᵐ u : ℝ, 0 ≤ u → g u ≠ limg g x u := by
    intro x
    have h0 := (isForcePath_rightImg hg.neg (-x)).2.2.2
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) h0
    simp only [mem_ofPred_eq, not_imp, not_not] at hu
    refine ⟨hu.1, ?_⟩
    have h2 := hu.2
    unfold limg at h2
    show rightImg (fun s => -g s) (-x) ((u.toNNReal : ℝ≥0) : ℝ) = -g ((u.toNNReal : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ hu.1]
    linarith
  have hall : ∀ᵐ u : ℝ, (∀ i, 0 ≤ u → g u ≠ limg g (w.xL i) u) ∧
      (∀ j, 0 ≤ u → g u ≠ rightImg g (w.xR j) u) ∧ (∀ i, 0 ≤ u → g u ≠ limg g (v.xL i) u) ∧
      (∀ j, 0 ≤ u → g u ≠ rightImg g (v.xR j) u) ∧ u ≠ ((X ω).life).toReal :=
    (ae_all_iff.2 fun i => hL _).and ((ae_all_iff.2 fun j => hR _).and
      ((ae_all_iff.2 fun i => hL _).and ((ae_all_iff.2 fun j => hR _).and (ae_ne_real _))))
  filter_upwards [hall] with u ⟨h1, h2, h3, h4, h5⟩ hu
  have hs : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu.le
  have hnc : ∀ y : Word, (∀ i, 0 ≤ u → g u ≠ limg g (y.xL i) u) →
      (∀ j, 0 ≤ u → g u ≠ rightImg g (y.xR j) u) → u.toNNReal ∈ noColl y g := by
    intro y hy1 hy2
    refine ⟨mem_iInter.2 fun i => ?_, mem_iInter.2 fun j => ?_⟩
    · show g ((u.toNNReal : ℝ≥0) : ℝ) ≠ limg g (y.xL i) ((u.toNNReal : ℝ≥0) : ℝ)
      rw [hs]; exact hy1 i hu.le
    · show g ((u.toNNReal : ℝ≥0) : ℝ) ≠ rightImg g (y.xR j) ((u.toNNReal : ℝ≥0) : ℝ)
      rw [hs]; exact hy2 j hu.le
  rcases lt_or_gt_of_ne (show ((u.toNNReal : ℝ≥0) : ℝ≥0∞) ≠ (X ω).life from fun he => h5 (by
    rw [← he, ENNReal.coe_toReal, hs])) with hlt | hgt
  · exact Or.inl ⟨⟨hlt, hnc w h1 h2⟩, hnc v h3 h4⟩
  · exact Or.inr hgt

end Integrand

/-! ### The drift -/

section Drift

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {X : Ω → Drive} {q : ℝ} {w v : Word}

/-- **The drift `θ`**, cut at energy `e`. -/
def thDrift (q : ℝ) (w v : Word) (X : Ω → Drive) (e : ℝ) : ℝ≥0 → Ω → ℝ :=
  eCut e univ (gridLim (thInt q w v X))

theorem measurable_gridLim_time (I : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Measurable fun u : ℝ => gridLim I u.toNNReal ω := by
  unfold gridLim
  refine Measurable.limsup fun n => ?_
  have hk : Measurable fun u : ℝ => stepIdx n ((u.toNNReal : ℝ≥0) : ℝ) :=
    (measurable_stepIdx n).comp (measurable_coe_nnreal_real.comp measurable_real_toNNReal)
  exact (measurable_from_nat (f := fun k => I (grid n k) ω)).comp hk

/-- **The properties of `θ` required by Girsanov's theorem.** -/
theorem thDrift_props
    (hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t))
    (hXc : ∀ ω, Continuous (X ω).W) {e : ℝ} (he : 0 ≤ e) :
    IsStronglyProgressive 𝓗 (thDrift q w v X e) ∧ IsRiemannRegular P (thDrift q w v X e) ∧
      (∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => thDrift q w v X e u.toNNReal ω ^ 2)
        volume 0 t) ∧ ∀ ω t, quadInt (thDrift q w v X e) t ω ≤ e := by
  have hprog : IsStronglyProgressive 𝓗 (gridLim (thInt q w v X)) :=
    isStronglyProgressive_gridLim (measurable_thInt hXa hXc)
  refine ⟨isStronglyProgressive_eCut e MeasurableSet.univ hprog, ?_,
    fun ω t => intervalIntegrable_eCut (fun ω => measurable_gridLim_time _ ω) ω t,
    fun ω t => quadInt_eCut_le (fun ω => measurable_gridLim_time _ ω) he ω t⟩
  refine isRiemannRegular_eCut (Eventually.of_forall fun ω => ?_)
  filter_upwards [ae_goodTimes (q := q) (w := w) (v := v) hXc ω] with u hu h0
  exact continuousAt_gridLim_thInt hXc (hu h0)

/-- Before the lifetime, the dyadic limit of the integrand is `thetaRaw` at almost every time. -/
theorem ae_gridLim_eq (hXc : ∀ ω, Continuous (X ω).W) (ω : Ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (X ω).life) :
    ∀ᵐ u : ℝ, u ∈ Ioc (0 : ℝ) t →
      gridLim (thInt q w v X) u.toNNReal ω = thetaRaw q w v (X ω).realDriver u := by
  filter_upwards [ae_goodTimes (q := q) (w := w) (v := v) hXc ω] with u hu hut
  rw [gridLim_eq (continuousAt_thInt hXc (hu hut.1))]
  have hlt : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life :=
    lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hut.2) ht
  simp only [thInt, hlt, ↓reduceIte, Real.coe_toNNReal _ hut.1.le]

/-- **Before the entry, `θ` integrates to the drift difference.** -/
theorem drift_thDrift_eq {K δ : ℝ} (hq : 0 < q) (hK : Distortion K) (hK0 : 0 ≤ K) {L : Boxes}
    (h : L.comparison w v δ) (hXc : ∀ ω, Continuous (X ω).W) {ω : Ω} {a : Stage}
    (ha : a.toDrive = X ω) (hg : a.generated) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hU : ∀ s ≤ t, pt (a.η s) ∉ L.union) :
    drift (thDrift q w v X (4 * K * massTot w v ^ 2 * δ ^ 2 / q)) t ω =
      ∫ s in (0 : ℝ)..t, thetaRaw q w v a.realDriver s := by
  have hr : a.realDriver = (X ω).realDriver := by
    show a.toDrive.realDriver = _; rw [ha]
  have hWc : Continuous a.W := by
    show Continuous a.toDrive.W; rw [ha]; exact hXc ω
  have hlife : a.life = (X ω).life := by
    show a.toDrive.life = _; rw [ha]
  set e := 4 * K * massTot w v ^ 2 * δ ^ 2 / q
  have hae := ae_gridLim_eq (q := q) (w := w) (v := v) hXc ω (hlife ▸ ht)
  rw [← hr] at hae
  -- the energy before `t` is at most `e`
  have hE : eAcc (gridLim (thInt q w v X)) t ω ≤ ENNReal.ofReal e := by
    have hen := energy_le hK hK0 h hg hWc hW0 ht hU
    unfold eAcc
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc (hae.mono fun u hu hu' => by rw [hu hu'])]
    have e1 : ∀ u, ENNReal.ofReal (thetaRaw q w v a.realDriver u ^ 2) =
        ENNReal.ofReal ((wdrift w a.realDriver u - wdrift v a.realDriver u) ^ 2) *
          (ENNReal.ofReal q)⁻¹ := fun u => by
      rw [thetaRaw, div_pow, Real.sq_sqrt hq.le, ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv]
    simp only [e1]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hq).ne')]
    calc _ ≤ ENNReal.ofReal (4 * K * massTot w v ^ 2 * δ ^ 2) * (ENNReal.ofReal q)⁻¹ :=
          mul_le_mul_left hen _
      _ = ENNReal.ofReal e := by rw [ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv]
  unfold drift
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [hae] with u hu hut
  have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut.2
  rw [thDrift, eCut_eq (mem_univ ω) hE hle, hu hut]

end Drift

end IGBlueprint.Lib.N6_1
