import IGBlueprint.Lib.N42_2_Centered
import InteractingSLE.Spec.Supplement.FlowDilateCov

/-! Node 42.2, the moved word: the law conjunct of the move statement. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

def M422 (K : ℝ) (w : Word) (e : Sph) (x : ℝ) :=
  ((Base422 K w e).outerSteps K).moved x

def H422 (K : ℝ) (e : Sph) (x : ℝ) (h : HField) :=
  moveField hWin x 0
    (centeredOut (dual K) (if e = pole then h else targetField K (value e).re h))

/-- Translating wall data keeps it piecewise constant. -/
theorem moved_valid422 (b : Steps) (x : ℝ) (hb : b.valid) : (b.moved x).valid := by
  intro y hy
  have hy' : y ∉ b.changes.image (fun t => t - x) := hy
  have hm : y + x ∉ b.changes := fun h =>
    hy' (Finset.mem_image.2 ⟨y + x, h, add_sub_cancel_right y x⟩)
  have hc : Tendsto (fun z : ℝ => z + x) (𝓝 y) (𝓝 (y + x)) :=
    (continuous_id.add continuous_const).tendsto y
  filter_upwards [hc.eventually (hb _ hm)] with z hz
  exact hz

/-- Translating the field gives the law of the translated wall data. -/
theorem steps_translate422 (b : Steps) (x : ℝ) (hb : b.valid) :
    HasLawOn b.law (moveField hWin x 0) (b.moved x).law := by
  let f : ℂ → ℂ := fun z => z + (x : ℂ)
  let fInv : ℂ → ℂ := fun z => z - (x : ℂ)
  have hf_mem : ∀ z ∈ QuantumZipper.H, f z ∈ QuantumZipper.H := fun z hz => by
    show 0 < (z + (x : ℂ)).im
    simpa using (show (0 : ℝ) < z.im from hz)
  have hInv_mem : ∀ z ∈ QuantumZipper.H, fInv z ∈ QuantumZipper.H := fun z hz => by
    show 0 < (z - (x : ℂ)).im
    simpa using (show (0 : ℝ) < z.im from hz)
  have hf_diff : ∀ z ∈ QuantumZipper.H, DifferentiableAt ℂ f z := fun z _ =>
    differentiableAt_id.add (differentiableAt_const _)
  have hInv_diff : ∀ z ∈ QuantumZipper.H, DifferentiableAt ℂ fInv z := fun z _ =>
    differentiableAt_id.sub (differentiableAt_const _)
  have hf_conf : IsConformalBijection f (hWin : Set ℂ) (hWin : Set ℂ) :=
    ⟨fun z hz => (hf_diff z hz).differentiableWithinAt, hf_mem,
      fun a _ b _ h => add_right_cancel h,
      fun z hz => ⟨fInv z, hInv_mem z hz, sub_add_cancel z _⟩⟩
  have hcrit : ∀ z ∈ points hWin, deriv f z ≠ 0 := fun z _ => by
    have : deriv f z = 1 := ((hasDerivAt_id z).add_const (x : ℂ)).deriv
    rw [this]
    exact one_ne_zero
  have hu := N42_1WordField.steps_mean_spec hb
  have hmcont : ContinuousOn b.mean (points hWin) := fun z hz =>
    (hu.1 z hz).1.continuousAt.continuousWithinAt
  have hlaw := N7_3Base.hasLawOn_pullAdd_H (g := fun _ => (0 : ℝ)) (m := b.mean) hf_conf hcrit
    hInv_mem (fun z _ => add_sub_cancel_right z _) (fun z _ => sub_add_cancel z _)
    hf_diff hInv_diff hmcont continuousOn_const
  have hmean_eq : ∀ z ∈ points hWin, b.mean (f z) + 0 = (b.moved x).mean z := by
    intro z hz
    rw [add_zero]
    have hv := N42_1WordField.steps_mean_spec (moved_valid422 b x hb)
    have hcomp : IsBoundedHarmonicExtension (b.moved x).value ((b.moved x).changes : Set ℝ)
        (fun z => b.mean (InteractingSLE.FlowDilate.aff 1 x z)) := by
      refine InteractingSLE.IsBoundedHarmonicExtension.comp_aff one_pos hu fun t ht => ?_
      have ht' : t ∉ b.changes.image (fun s => s - x) := fun h => ht (Finset.mem_coe.2 h)
      rw [one_mul]
      exact ⟨fun h => ht' (Finset.mem_image.2
        ⟨t + x, Finset.mem_coe.1 h, add_sub_cancel_right t x⟩), rfl⟩
    have h := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
      (b.moved x).changes.finite_toSet hv hcomp hz
    rw [← h]
    show b.mean (z + (x : ℂ)) = b.mean (InteractingSLE.FlowDilate.aff 1 x z)
    rw [InteractingSLE.FlowDilate.aff, one_smul]
  unfold Steps.law
  rwa [N7_3Pocket.gffLaw_congr hmean_eq] at hlaw

/-- The law conjunct of the move statement. -/
theorem move422_law (K : ℝ) (w : Word) (e : Sph) (x : ℝ) (hK : 4 < K) (hw : w.legal)
    (he : e ∈ frontier half) (hne : e ≠ pt 0) (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) :
    HasLawOn (w.field K) (H422 K e x) (M422 K w e x).law := by
  have hbase := move422_base K w e x hK he hne hr
  have hlegal : (Base422 K w e).legal := by
    by_cases hp : e = pole
    · rw [show Base422 K w e = w from if_pos hp]
      exact hw
    have hb : w.branching K := hr (Or.inl hp)
    obtain h | ⟨r, rfl⟩ := N17_2Far.frontier_half_cases he
    · exact absurd h hp
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hne (by norm_num)
    rw [show Base422 K w (pt (r : ℂ)) = w.retarget K r from (if_neg hp).trans rfl]
    exact legal_retarget422 K w hK hb r hr0
  have hc := move422_centered K (Base422 K w e) hK hlegal
  have hv : ((Base422 K w e).outerSteps K).valid :=
    exchange_valid422 _ _ (wallData_valid422 K _)
  have ht := steps_translate422 ((Base422 K w e).outerSteps K) x hv
  have h1 : HasLawOn (w.field K)
      (centeredOut (dual K) ∘ fun h => if e = pole then h else targetField K (value e).re h)
      ((Base422 K w e).outerSteps K).law := by
    refine ⟨(measurable_centeredOut (dual K)).comp_aemeasurable hbase.1, ?_⟩
    rw [← hc.2, ← hbase.2, AEMeasurable.map_map_of_aemeasurable
      (measurable_centeredOut (dual K)).aemeasurable hbase.1]
  have htm : AEMeasurable (moveField hWin x 0) ((Base422 K w e).outerSteps K).law := ht.1
  refine ⟨?_, ?_⟩
  · exact (h1.2 ▸ htm).comp_aemeasurable h1.1
  · show (w.field K).map (moveField hWin x 0 ∘
      (centeredOut (dual K) ∘ fun h => if e = pole then h else targetField K (value e).re h))
      = (((Base422 K w e).outerSteps K).moved x).law
    rw [← ht.2, ← h1.2, AEMeasurable.map_map_of_aemeasurable (h1.2 ▸ htm) h1.1]

end IGBlueprint.Lib.N42_2
