import IGBlueprint.Lib.N30_4FinBanBk

/-!
# IG IV, Theorem 1.7: the event "right at the banks" is measurable

A property of the mean at the banks of the stopped ray is shown for the rays of a small
disc, and has to be carried to the field of the whole domain. For this it has to be an event of the field. The property
as typed speaks of all conformal half discs. Here it is replaced by the oddness across the diameter in the countably many
cell charts (`BankOdd`):

* `bankOdd_of_appr`: it holds for a function which tends to `0` through every half disc which approaches the wall;
* `tendsto_of_bankOdd`: it gives the limit `0` in every conformal half disc;
* `measurableSet_bankOdd`: on the fields for which the function is harmonic off the wall it is a measurable event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace InnerProductSpace
open InteractingSLE

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N30_4Fin

/-- A conformal half disc in `O` off `K` whose diameter approaches `K`. Nothing is asked of the map on the diameter. -/
structure Appr (O K : Set ℂ) (f : ℂ → ℂ) (R : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (halfDisk R)
  inj : InjOn f (halfDisk R)
  maps : MapsTo f (halfDisk R) (O \ K)
  near : ∀ V : Set ℂ, IsOpen V → K ⊆ V → ∀ y ∈ Ioo (-R) R, ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), f w ∈ V

/-- Odd across the diameter in all admissible cell charts. -/
def BankOdd (O K : Set ℂ) (Gs : ℕ → ℕ → ℂ → ℂ) (g : ℂ → ℝ) : Prop :=
  ∀ j : ChartIdx, j.ok O K Gs → ∀ u ∈ Ioo (0 : ℝ) j.radius, oddAcross u (g ∘ j.map Gs)

theorem isOpen_hd (r : ℝ) : IsOpen (halfDisk r) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

/-- An admissible cell chart is such a half disc. -/
theorem appr_cell {O K : Set ℂ} (hO : IsOpen O) (hK : IsClosed K) {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps K Gs)
    {j : ChartIdx} (hj : j.ok O K Gs) : Appr O K (j.map Gs) j.radius := by
  obtain ⟨-, hd, hi, hm, hL⟩ := bankChart_of_ok hK (rfl : O \ K = O \ K) hGs hj
  obtain ⟨-, hsmall, -, -, -, hmaps⟩ := hj
  refine ⟨hd, hi, hm, fun V hV hKV y hy => ?_⟩
  set L := closedBall (ratDiscCenter j.small) (ratDiscRadius j.small) \ V with hLdef
  have hLc : IsCompact L := (isCompact_closedBall _ _).diff hV
  have hLA : L ⊆ O \ K := fun z hz => ⟨hsmall hz.1, fun h => hz.2 (hKV h)⟩
  have h1 := (hL y hy L hLA hLc).filter_mono
    (nhdsWithin_le_iff.2 (halfDisk_mem_nhdsWithin hy) : 𝓝[IGBlueprint.H] (y : ℂ) ≤ 𝓝[halfDisk j.radius] (y : ℂ))
  filter_upwards [h1, halfDisk_mem_nhdsWithin hy] with w hw hw'
  by_contra h
  exact hw ⟨hmaps hw', h⟩

theorem harmonic_cell {O K : Set ℂ} {f : ℂ → ℂ} {R : ℝ} (hf : Appr O K f R) {g : ℂ → ℝ}
    (hg : HarmonicOnNhd g (O \ K)) : Harmonic (halfDisk R) (g ∘ f) := fun w hw =>
  N4_1.harmonicAt_comp (hg _ (hf.maps hw)) (hf.diff.analyticAt ((isOpen_hd R).mem_nhds hw))

theorem bankOdd_of_appr {O K : Set ℂ} (hO : IsOpen O) (hK : IsClosed K) {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps K Gs)
    {g : ℂ → ℝ} (hg : HarmonicOnNhd g (O \ K))
    (h : ∀ (f : ℂ → ℂ) (R : ℝ), Appr O K f R → ∀ y ∈ Ioo (-R) R,
      Tendsto (fun w => g (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) : BankOdd O K Gs g := fun j hj u hu =>
  have hf := appr_cell hO hK hGs hj
  N30_4Fin.odd_of_tendsto (harmonic_cell hf hg) (h _ _ hf) hu

theorem tendsto_of_bankOdd {O K B : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps K Gs)
    {g : ℂ → ℝ} (h : BankOdd O K Gs g) {f : ℂ → ℂ} {R : ℝ} (hf : N30_4Fin.Chart f R)
    (hbank : ∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K) (hT : MapsTo f (halfDisk R) B) (hB : Disjoint B K) {y : ℝ}
    (hy : y ∈ Ioo (-R) R) : Tendsto (fun w => g (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) :=
  N30_4Fin.tendsto_of_conf hO hKO hGs hf hbank hT hB (fun j hj _ u hu => h j hj u hu) hy

/-- Zero limits on the diameter, read at countably many points. -/
theorem odd_iff_small {v : ℂ → ℝ} {r : ℝ} (hv : Harmonic (halfDisk r) v) :
    (∀ u ∈ Ioo (0 : ℝ) r, oddAcross u v) ↔ ∀ u : ℚ, 0 < (u : ℝ) → (u : ℝ) < r → ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
      ∀ n : ℕ, denseSeq ℂ n ∈ halfDisk (u : ℝ) → (denseSeq ℂ n).im < (δ : ℝ) → |v (denseSeq ℂ n)| ≤ (ε : ℝ) := by
  constructor
  · intro h u hu0 hur ε hε
    obtain ⟨u', h1, h2⟩ := exists_between hur
    obtain ⟨V, hV, hEq, hodd⟩ := h u' ⟨hu0.trans h1, h2⟩
    have hsub : closedBall (0 : ℂ) u ⊆ ball (0 : ℂ) u' := closedBall_subset_ball h1
    have hcont : ContinuousOn V (closedBall (0 : ℂ) u) := fun z hz =>
      (hV z (hsub hz)).1.continuousAt.continuousWithinAt
    have huc := (isCompact_closedBall (0 : ℂ) (u : ℝ)).uniformContinuousOn_of_continuous hcont
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc ε (by exact_mod_cast hε)
    obtain ⟨δ', hδ0, hδ'⟩ := exists_rat_btwn hδ
    refine ⟨δ', by exact_mod_cast hδ0, fun n hn him => ?_⟩
    set w := denseSeq ℂ n with hw
    have hwn : ‖w‖ < u := by simpa using hn.2
    have hre : ‖(w.re : ℂ)‖ ≤ u := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm w).trans hwn.le
    have hwc : w ∈ closedBall (0 : ℂ) u := by simpa using hwn.le
    have hrc : (w.re : ℂ) ∈ closedBall (0 : ℂ) u := by simpa using hre
    have h0 : V (w.re : ℂ) = 0 := by
      have e := hodd _ (hsub hrc)
      have hs : star (w.re : ℂ) = (w.re : ℂ) := Complex.conj_ofReal _
      rw [hs] at e
      linarith
    have hdist : dist w (w.re : ℂ) < δ := by
      have e : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < w.im from hn.1)]
      exact him.trans hδ'
    have h3 := hd w hwc _ hrc hdist
    rw [h0, Real.dist_eq, sub_zero, hEq ⟨hn.1, hsub hwc⟩] at h3
    exact h3.le
  · intro h u hu
    refine N30_4Fin.odd_of_tendsto hv (fun y hy => ?_) hu
    have hyr : |y| < r := abs_lt.2 ⟨hy.1, hy.2⟩
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn hyr
    have hs0 : (0 : ℝ) < s := (abs_nonneg y).trans_lt h1
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨e, he0, he⟩ := exists_rat_btwn hε
    obtain ⟨δ, hδ, hd⟩ := h s hs0 h2 e (by exact_mod_cast he0)
    set W : Set ℂ := halfDisk (s : ℝ) ∩ {w | w.im < (δ : ℝ)} with hW
    have hWo : IsOpen W := (isOpen_hd _).inter (isOpen_lt Complex.continuous_im continuous_const)
    have hsr : W ⊆ halfDisk r := fun w hw => ⟨hw.1.1, ball_subset_ball h2.le hw.1.2⟩
    have hbound : ∀ w ∈ W, |v w| ≤ (e : ℝ) := by
      intro w hw
      have hcl : w ∈ closure (W ∩ range (denseSeq ℂ)) := (denseRange_denseSeq ℂ).open_subset_closure_inter hWo hw
      have := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hc : Tendsto (fun z => |v z|) (𝓝[W ∩ range (denseSeq ℂ)] w) (𝓝 |v w|) :=
        ((hv w (hsr hw)).1.continuousAt.tendsto.abs).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨hzW, n, rfl⟩ := hz
      exact hd n hzW.1 hzW.2
    have hnear : ∀ᶠ w in 𝓝 (y : ℂ), w ∈ ball (0 : ℂ) s ∧ w.im < (δ : ℝ) := by
      refine (isOpen_ball.eventually_mem ?_).and
        ((isOpen_lt Complex.continuous_im continuous_const).eventually_mem ?_)
      · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact h1
      · show (y : ℂ).im < (δ : ℝ)
        rw [Complex.ofReal_im]
        exact_mod_cast hδ
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with w hw hwH
    rw [Real.dist_eq, sub_zero]
    exact (hbound w ⟨⟨hwH, hw.1⟩, hw.2⟩).trans_lt he

/-- **The bank event is measurable.** -/
theorem measurableSet_bankOdd {X : Type*} [MeasurableSpace X] {O : Set ℂ} (hO : IsOpen O) {K : X → Set ℂ}
    (hKcl : ∀ x, IsClosed (K x)) (hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    {Gs : X → ℕ → ℕ → ℂ → ℂ} (hGm : ∀ k c, ∀ z ∈ ball (0 : ℂ) 1, Measurable fun x => Gs x k c z)
    (hGs : ∀ x, CellMaps (K x) (Gs x)) {g : X → ℂ → ℝ} (hg : Measurable fun p : X × ℂ => g p.1 p.2) :
    ∃ S : Set X, MeasurableSet S ∧ ∀ x, HarmonicOnNhd (g x) (O \ K x) → (x ∈ S ↔ BankOdd O (K x) (Gs x) (g x)) := by
  refine ⟨⋂ j : ChartIdx, {x | j.ok O (K x) (Gs x) → ∀ u : ℚ, 0 < (u : ℝ) → (u : ℝ) < j.radius → ∀ ε : ℚ, 0 < ε →
      ∃ δ : ℚ, 0 < δ ∧ ∀ n : ℕ, denseSeq ℂ n ∈ halfDisk (u : ℝ) → (denseSeq ℂ n).im < (δ : ℝ) →
        |g x (cutChart (Gs x) j (denseSeq ℂ n))| ≤ (ε : ℝ)}, ?_, fun x hx => ?_⟩
  · refine MeasurableSet.iInter fun j => ?_
    have h1 := measurableSet_ok (O := O) hKcl hKm hGm hGs j
    have h2 : ∀ (n : ℕ) (e : ℝ), MeasurableSet {x | |g x (cutChart (Gs x) j (denseSeq ℂ n))| ≤ e} := fun n e =>
      measurableSet_le (hg.comp (measurable_id.prodMk (measurable_cutChart hGm j _))).norm measurable_const
    have h3 : MeasurableSet {x | ∀ u : ℚ, 0 < (u : ℝ) → (u : ℝ) < j.radius → ∀ ε : ℚ, 0 < ε →
        ∃ δ : ℚ, 0 < δ ∧ ∀ n : ℕ, denseSeq ℂ n ∈ halfDisk (u : ℝ) → (denseSeq ℂ n).im < (δ : ℝ) →
          |g x (cutChart (Gs x) j (denseSeq ℂ n))| ≤ (ε : ℝ)} := by
      simp only [setOf_forall, setOf_exists, setOf_and]
      refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun ε => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun δ =>
          (MeasurableSet.const _).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
            MeasurableSet.iInter fun _ => h2 n ε)
    exact h1.imp h3
  · rw [mem_iInter]
    refine forall_congr' fun j => ?_
    rw [mem_ofPred_eq]
    refine imp_congr_right fun hj => ?_
    have hf := appr_cell hO (hKcl x) (hGs x) hj
    rw [odd_iff_small (harmonic_cell hf hx)]
    refine forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun hur => forall_congr' fun ε =>
      imp_congr_right fun _ => exists_congr fun δ => and_congr_right fun _ => forall_congr' fun n =>
        imp_congr_right fun hn => ?_
    have e : cutChart (Gs x) j (denseSeq ℂ n) = j.map (Gs x) (denseSeq ℂ n) :=
      cutChart_eqOn _ j ⟨hn.1, ball_subset_ball hur.le hn.2⟩
    rw [e]; rfl

end IGBlueprint.PrintedP5
