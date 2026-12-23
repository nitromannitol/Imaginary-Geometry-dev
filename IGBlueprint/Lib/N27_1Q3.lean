import IGBlueprint.S25Bank
import IGBlueprint.S04Local
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N5_2FinC

/-!
# Node 27.1, piece Q3: the field near a bank

`bank_ac`: near a bank with boundary value `c` the field read in a bank chart is absolutely continuous
with respect to the half-plane field with mean `c`. The half-disc is a corridor from `0` to `r' / 2`, and the
constant `c` is the mean of the word of the constant step data; so this is the corridor clause of node 4.1, for
the variance `q` with `chi q = σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q3

open IGBlueprint IGBlueprint.Lib

/-- Every real number is the coordinate constant of some variance. -/
theorem exists_chi (σ : ℝ) : ∃ q : ℝ, 0 < q ∧ chi q = σ := by
  have h1 : |σ| < √(σ ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h2 : 0 < √(σ ^ 2 + 4) - σ := by linarith [le_abs_self σ]
  have h3 : √(σ ^ 2 + 4) ^ 2 = σ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  refine ⟨(√(σ ^ 2 + 4) - σ) ^ 2, by positivity, ?_⟩
  unfold chi QuantumZipper.chiC
  rw [Real.sqrt_sq h2.le]
  field_simp
  nlinarith

/-! ### The word with a constant mean -/

/-- The constant step data. -/
def flat (c : ℝ) : Steps := ⟨fun _ => c, ∅⟩

theorem flat_valid (c : ℝ) : (flat c).valid := fun _ _ => Eventually.of_forall fun _ => rfl

theorem flat_mean {q : ℝ} (hq : 0 < q) (c : ℝ) : EqOn (((flat c).word q 0 0).mean q) (fun _ => c) H := by
  have h : InteractingSLE.IsBoundedHarmonicExtension (fun _ : ℝ => c) (∅ : Set ℝ) fun _ => c :=
    ⟨fun _ _ => InnerProductSpace.harmonicAt_const _, ⟨|c|, fun _ _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩
  refine N5_3Fin.ext_unique (N5_3.marks_finite _) finite_empty (N37_3.mean_spec q _) h
    (N5_3.marks_finite ((flat c).word q 0 0)) fun x hx => ?_
  rw [N5_2Fin.word_heights hq (flat_valid c) 0 0 hx, zero_mul, add_zero,
    (N5_2Fin.lim_eq_of_notMem (flat_valid c) (by simp [flat])).2]
  rfl

theorem flat_field {q : ℝ} (hq : 0 < q) (c : ℝ) : ((flat c).word q 0 0).field q = gffLaw hWin fun _ => c :=
  N15_6.gffLaw_congr fun _ hx => flat_mean hq c hx

/-! ### The half-disc as a corridor -/

theorem isOpen_hd (r : ℝ) : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem points_hCap (r : ℝ) : points (hCap r) = halfDisk r := (isOpen_hd r).interior_eq

theorem region_hd {r : ℝ} (hr : 0 < r) : IsRegion (halfDisk r) := by
  refine ⟨isOpen_hd r, ⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩,
    ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected⟩
  · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
    simpa using hr
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith

/-- Near an inner point of the base the half-disc is the half-plane. -/
theorem nhds_base {r x : ℝ} (hx : |x| < r) : 𝓝[halfDisk r] (x : ℂ) = 𝓝[H] (x : ℂ) :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])))

def corr (r r' : ℝ) (φ : ℂ → ℂ) (τ : ℂ → ℝ) : Corridor := ⟨hCap r, hCap r', 0, r' / 2, φ, τ⟩

theorem contacts_iff {r r' : ℝ} {φ : ℂ → ℂ} {τ : ℂ → ℝ} {x : ℝ} :
    (x ∈ (corr r r' φ τ).contacts → |x| ≤ r') ∧ (|x| < r' → x ∈ (corr r r' φ τ).contacts) := by
  have e : x ∈ (corr r r' φ τ).contacts ↔ (x : ℂ) ∈ closure (halfDisk r') := by
    show (x : ℂ) ∈ closure (points (hCap r')) ↔ _
    rw [points_hCap]
  rw [e]
  constructor
  · intro h
    have h1 := closure_ball_subset_closedBall (closure_mono inter_subset_right h)
    rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h1
  · intro h
    have h1 : (x : ℂ) ∈ closure H := by
      rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
      simp
    unfold halfDisk
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs], h1⟩

theorem corr_fits {W : Window} (hW : LQGMetric.ZBAdmissible W) {r r' : ℝ} (h0 : 0 < r') (hr : r' < r)
    {φ : ℂ → ℂ} (hφ : bankChart (points W) r φ) {τ : ℂ → ℝ} (hτ : Lift (halfDisk r) φ τ) :
    (corr r r' φ τ).fits W := by
  obtain ⟨hr0, hd, hi, hm, hl⟩ := hφ
  have hsub : ∀ x : ℝ, |x| < r' → x ∈ interior (corr r r' φ τ).contacts := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact contacts_iff.2 hy
  unfold Corridor.fits
  simp only [show points (corr r r' φ τ).outer = halfDisk r from points_hCap r,
    show points (corr r r' φ τ).obs = halfDisk r' from points_hCap r']
  refine ⟨⟨(region_hd hr0).2.1.image φ |>.mono hm.image_subset, hW⟩, region_hd hr0, inter_subset_left,
    region_hd h0, (isBounded_ball.subset inter_subset_right).isCompact_closure, ?_,
    inter_subset_inter_right _ (ball_subset_ball hr.le), ?_, hsub 0 (by simpa using h0),
    hsub (r' / 2) (by rw [abs_of_pos (by linarith)]; linarith), hd, hi, hm, hτ, fun x hx => ?_⟩
  · rintro z ⟨h1, h2⟩
    have h3 := closure_ball_subset_closedBall (closure_mono inter_subset_right h1)
    exact ⟨h2, closedBall_subset_ball hr h3⟩
  · show (0 : ℝ) ≠ r' / 2
    linarith
  · have h1 := contacts_iff.1 hx
    refine ⟨r - r', by linarith, ?_, fun t ht K hK hKc => ?_⟩
    · rintro z ⟨h2, h3⟩
      refine ⟨h3, ?_⟩
      rw [mem_ball_zero_iff]
      have h4 : ‖z - x‖ < r - r' := by rwa [mem_ball, dist_eq_norm] at h2
      have h5 : ‖z‖ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := by simpa using norm_add_le (z - x) (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h5
      linarith
    · have h2 := abs_le.1 h1
      have h3 : t ∈ Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← nhds_base (abs_lt.2 h3)]
      exact hl t h3 K hK hKc

/-- **The field near a bank.** -/
theorem bank_ac {W : Window} (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ} (hm : Harmonic (points W) m) {r : ℝ}
    {φ : ℂ → ℂ} (hφ : bankChart (points W) r φ) {τ : ℂ → ℝ} (hτ : Lift (halfDisk r) φ τ) {σ c : ℝ}
    (hb : ∀ x ∈ Ioo (-r) r, Tendsto (fun w => m (φ w) - σ * τ w) (𝓝[halfDisk r] (x : ℂ)) (𝓝 c)) {r' : ℝ}
    (h0 : 0 < r') (hr : r' < r) :
    (gffLaw W m).map (coordField (hCap r') φ τ σ) ≪ (gffLaw hWin fun _ => c).map (restrictField (hCap r')) := by
  obtain ⟨q, hq, rfl⟩ := exists_chi σ
  rw [← flat_field hq c]
  refine ((IGBlueprint.n4_1 q hq).2 (corr r r' φ τ) W ((flat c).word q 0 0) m (corr_fits hW h0 hr hφ hτ)
    (N5_2.word_ordered _ q 0 0) hm fun x hx => ⟨r - r', by linarith, fun t ht => ?_⟩).1
  have h1 := abs_le.1 (contacts_iff.1 hx)
  have h2 : t ∈ Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := (hb t h2).sub_const c
  rw [sub_self, nhds_base (abs_lt.2 h2)] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [flat_mean hq c hu]
  rfl

end IGBlueprint.Lib.N27_1Q3
