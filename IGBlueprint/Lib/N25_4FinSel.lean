import IGBlueprint.Lib.N25_3FinMeas
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N25_4FinExp

/-!
# Node 25.4: selecting a smooth approximation from the window

`fam n` is a countable family of test functions; those supported in a window `V` are dense in the
Dirichlet space of `V` (`exists_fam`). For a test `φ` and a fixed disk window `B`, `Rs φ B η n` is
the Borel set of windows `V` for which `fam n` is supported in `V ∩ B` and approximates the Riesz
vector of `φ` in `V ∩ B` up to `√η`. `one_side`: for a conditionally Gaussian residual the
exponential of the pairing with `φ - (-Δ fam n / 2π)`, with `n` the first index that works, has a
bounded mean where the conditional variance is bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3 N25_1Fin N25_3Fin N22_1Fin N2_3

/-! ### The countable family -/

theorem separable_rg (W : Opens ℂ) : IsSeparable (rg W : Set HH) := by
  have h : (rg W : Set HH) = range (cmIso hgm.1 W) := by
    ext v; exact Iff.rfl
  rw [h]
  exact isSeparable_range (cmIso hgm.1 W).continuous

theorem exists_dense_seq (W : Opens ℂ) : ∃ g : ℕ → zsSub (W : Set ℂ),
    ∀ f : zsSub (W : Set ℂ), ∀ ε > 0, ∃ j, ‖gd (up (g j)) - gd (up f)‖ < ε := by
  let S : Set HH := range fun f : zsSub (W : Set ℂ) => gd (up f)
  have hS : IsSeparable S := (separable_rg W).mono (by rintro _ ⟨f, rfl⟩; exact gd_mem f)
  have : SeparableSpace S := hS.separableSpace
  have : Nonempty S := ⟨⟨_, 0, rfl⟩⟩
  choose g hg using fun j => (denseSeq S j).2
  refine ⟨g, fun f ε hε => ?_⟩
  obtain ⟨j, hj⟩ := (denseRange_denseSeq S).exists_dist_lt (⟨_, f, rfl⟩ : S) hε
  refine ⟨j, ?_⟩
  have h1 : gd (up (g j)) = (denseSeq S j : HH) := hg j
  rw [h1, ← dist_eq_norm, dist_comm]
  exact hj

def ix (n : ℕ) : Finset ℕ × ℕ := Denumerable.ofNat (Finset ℕ × ℕ) n

/-- The family. -/
def fam (n : ℕ) : zsSub (oWin (ix n).1 : Set ℂ) := (exists_dense_seq (oWin (ix n).1)).choose (ix n).2

theorem fam_dense (s : Finset ℕ) (f : zsSub (oWin s : Set ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, (ix n).1 = s ∧ ‖gd (up (fam n)) - gd (up f)‖ < ε := by
  obtain ⟨j, hj⟩ := (exists_dense_seq (oWin s)).choose_spec f ε hε
  have he : ix (@Encodable.encode _ Denumerable.toEncodable (s, j)) = (s, j) :=
    Denumerable.ofNat_encode (s, j)
  refine ⟨@Encodable.encode _ Denumerable.toEncodable (s, j), by rw [he], ?_⟩
  have h1 : ∀ p : Finset ℕ × ℕ, p = (s, j) →
      gd (up ((exists_dense_seq (oWin p.1)).choose p.2)) =
        gd (up ((exists_dense_seq (oWin s)).choose j)) := by rintro _ rfl; rfl
  have h2 := h1 _ he
  show ‖gd (up ((exists_dense_seq (oWin (ix _).1)).choose (ix _).2)) - _‖ < ε
  rw [h2]; exact hj

theorem fam_subset {n : ℕ} {V : Window} (h : kSet (ix n).1 ⊆ points V) :
    tsupport (fam n).1 ⊆ (V : Set ℂ) :=
  ((fam n).2.2.2.trans (oSet_subset_kSet _)).trans h

/-- The Laplacian test of a member of the family. -/
def lapT (n : ℕ) : TestC := cmTest (zsTest (fam n).2)

/-- The test with the member removed. -/
def rem (φ : TestC) (n : ℕ) : TestC := φ - lapT n

theorem rv_rem {W : Window} (hW : ZBAdmissible W) (φ : TestC) {n : ℕ}
    (h : kSet (ix n).1 ⊆ points W) : rv W (rem φ n) = rv W φ - gd (up (fam n)) := by
  have h1 := rv_lap hW ⟨(fam n).1, (fam n).2.1, (fam n).2.2.1, fam_subset h⟩
  have h2 : rem φ n = φ + (-1 : ℝ) • lapT n := by
    unfold rem; rw [neg_smul, one_smul, sub_eq_add_neg]
  rw [h2, rv_add hW, rv_smul hW, neg_smul, one_smul, ← sub_eq_add_neg]
  exact congrArg (rv W φ - ·) h1

theorem gc_rem {W : Window} (hW : ZBAdmissible W) (φ : TestC) {n : ℕ}
    (h : kSet (ix n).1 ⊆ points W) :
    greenCov (points W) (rem φ n) (rem φ n) = ‖rv W φ - gd (up (fam n))‖ ^ 2 := by
  rw [← rv_rem hW φ h, norm_rv_sq hW]; rfl

/-! ### The selection sets -/

def Rs (φ : TestC) (B : Window) (η : ℝ) (n : ℕ) : Set Window :=
  {V | kSet (ix n).1 ⊆ points (V ⊓ B) ∧ greenCov (points (V ⊓ B)) (rem φ n) (rem φ n) ≤ η}

theorem measurableSet_sub_inf {K : Set ℂ} (hK : IsCompact K) (B : Window) :
    MeasurableSet {V : Window | K ⊆ points (V ⊓ B)} := by
  by_cases h : K ⊆ points B
  · have e : {V : Window | K ⊆ points (V ⊓ B)} = {V | K ⊆ points V} := by
      ext V; exact ⟨fun h' => h'.trans inter_subset_left, fun h' => subset_inter h' h⟩
    rw [e]; exact measurableSet_subset_window hK
  · have e : {V : Window | K ⊆ points (V ⊓ B)} = ∅ :=
      eq_empty_of_forall_notMem fun V hV => h (hV.trans inter_subset_right)
    rw [e]; exact MeasurableSet.empty

theorem measurable_gc (f : ℂ → ℝ) : Measurable fun V : Window => greenCov (points V) f f :=
  N21_2Fin.measurable_greenCov_open (fun V => V.isOpen) (fun _ hK => measurableSet_subset_window hK) f f

theorem measurableSet_Rs (φ : TestC) (B : Window) (η : ℝ) (n : ℕ) : MeasurableSet (Rs φ B η n) := by
  have h2 : Measurable fun V : Window => greenCov (points (V ⊓ B)) (rem φ n) (rem φ n) :=
    N21_2Fin.measurable_greenCov_open (fun V => (V ⊓ B).isOpen)
      (fun _ hK => measurableSet_sub_inf hK B) _ _
  exact (measurableSet_sub_inf (isCompact_kSet _) B).inter (measurableSet_le h2 measurable_const)

/-- Some member of the family is selected. -/
theorem exists_Rs (φ : TestC) (B : Window) {η : ℝ} (hη : 0 < η) {V : Window}
    (hV : ZBAdmissible (V ⊓ B)) : ∃ n, V ∈ Rs φ B η n := by
  have hs : 0 < √η / 2 := by positivity
  obtain ⟨f, hf⟩ := exists_seq_rg (rv_mem (V ⊓ B) φ)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hf (√η / 2) hs)
  have hk' := hk k le_rfl
  rw [dist_eq_norm] at hk'
  obtain ⟨m, hm⟩ := exists_sn (V := V ⊓ B) (f k).2.2.1.isCompact (f k).2.2.2
  obtain ⟨n, hn, hnf⟩ := fam_dense (sn (V ⊓ B) m) ⟨(f k).1, (f k).2.1, (f k).2.2.1, hm⟩ hs
  have hsub : kSet (ix n).1 ⊆ points (V ⊓ B) := by rw [hn]; exact kSet_sn_subset _ _
  refine ⟨n, hsub, ?_⟩
  rw [gc_rem hV φ hsub]
  have h1 : ‖rv (V ⊓ B) φ - gd (up (fam n))‖ ≤ √η := by
    have h2 : ‖gd (up (fam n)) - gd (up (f k))‖ < √η / 2 := hnf
    have h3 := norm_sub_le (gd (up (f k)) - rv (V ⊓ B) φ) (gd (up (f k)) - gd (up (fam n)))
    rw [sub_sub_sub_cancel_left] at h3
    rw [← norm_neg, neg_sub]
    rw [norm_sub_rev (gd (up (f k))) (gd (up (fam n)))] at h3
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq (Real.sq_sqrt hη.le))

/-! ### One residual -/

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The selected pairing has a bounded exponential moment.** -/
theorem one_side (hG : G ≤ mΩ) {A : Ω → Window}
    (hA : ∀ B, MeasurableSet B → Known P G (A ⁻¹' B)) {X : Ω → Fld ⊤}
    (hX : ∀ ψ : TestC, CG P G (fun x => X x ψ) fun x => greenCov (points (A x)) ψ ψ)
    (φ : TestC) (B : Window) (η s c : ℝ) :
    ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
      ∫⁻ x, Y x ∂P ≤ 2 * ENNReal.ofReal (Real.exp (c ^ 2 * s / 2)) ∧
      ∀ᵐ x ∂P, ∀ n, A x ∈ disjointed (Rs φ B η) n →
        greenCov (points (A x)) (rem φ n) (rem φ n) ≤ s →
          ENNReal.ofReal (Real.exp |c * X x (rem φ n)|) ≤ Y x := by
  let D : ℕ → Set Window := fun n => disjointed (Rs φ B η) n ∩
    {V | greenCov (points V) (rem φ n) (rem φ n) ≤ s}
  have hD : ∀ n, MeasurableSet (D n) := fun n =>
    (MeasurableSet.disjointed (measurableSet_Rs φ B η) n).inter
      (measurableSet_le (measurable_gc _) measurable_const)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    (disjoint_disjointed (Rs φ B η) hij).mono inter_subset_left inter_subset_left
  choose S hS hSA using fun n => hA (D n) (hD n)
  let E : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal (Real.exp |c * X x (rem φ n)|)
  have hE : ∀ n, AEMeasurable (E n) P := fun n =>
    (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp |c * y|)).comp_aemeasurable
      (hX (rem φ n)).meas
  have hSE : ∀ n, AEMeasurable ((S n).indicator (E n)) P := fun n => (hE n).indicator (hG _ (hS n))
  refine ⟨fun x => ∑' n, (S n).indicator (E n) x, AEMeasurable.tsum hSE, ?_, ?_⟩
  · rw [lintegral_tsum hSE]
    have h1 : ∀ n, ∫⁻ x, (S n).indicator (E n) x ∂P ≤
        2 * ENNReal.ofReal (Real.exp (c ^ 2 * s / 2)) * P (S n) := fun n => by
      rw [lintegral_indicator (hG _ (hS n))]
      refine exp_on hG (hX (rem φ n)) (hS n) ?_ c
      filter_upwards [hSA n] with x hx hxS
      exact (hx.2 hxS).2
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_of_le_one_right zero_le ?_
    have h2 : Pairwise (Function.onFun (AEDisjoint P) S) := fun i j hij => by
      have : ∀ᵐ x ∂P, ¬ (x ∈ S i ∧ x ∈ S j) := by
        filter_upwards [hSA i, hSA j] with x h1 h2 h3
        exact disjoint_left.1 (hDd hij) (h1.2 h3.1) (h2.2 h3.2)
      exact measure_eq_zero_iff_ae_notMem.2 this
    rw [← measure_iUnion₀ h2 fun n => (hG _ (hS n)).nullMeasurableSet]
    exact prob_le_one
  · filter_upwards [ae_all_iff.2 hSA] with x hx n h1 h2
    have h3 : x ∈ S n := (hx n).1 ⟨h1, h2⟩
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
    rw [indicator_of_mem h3]

end IGBlueprint.Lib.N25_4Fin
