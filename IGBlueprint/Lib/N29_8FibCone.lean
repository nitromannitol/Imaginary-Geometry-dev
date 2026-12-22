import IGBlueprint.Lib.N29_8FinSamp
import IGBlueprint.Lib.N29_7FinLaw
import IGBlueprint.Lib.N42_1FinField
import IGBlueprint.Lib.N7_1

/-!
# Node 29.8, one fibre: the word of the cone

The cone word is legal, and it has the same boundary heights as `coneHeights`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

variable {p : Seed} {d : ℝ}

theorem lam_pos (hp : p.good) : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)

theorem cone_legal (hp : p.good) (hd : d ∈ Ioo 0 p.r) : (coneWord p d).legal := by
  have hl := lam_pos hp
  have h1 : 0 < (p.r - d) / lam p.q := div_pos (sub_pos.2 hd.2) hl
  have h2 : 0 < d / lam p.q := div_pos hd.1 hl
  exact N7_1.legal_adj (by linarith) (by linarith)

/-- The height next to the right of the start. -/
theorem cone_b (hp : p.good) : bR p.q (coneWord p d) = -lam p.q + d := by
  have hl := lam_pos hp
  have h1 : ∑ i, (coneWord p d).ρR i = d / lam p.q - 2 := Fin.sum_univ_one (fun _ : Fin 1 => d / lam p.q - 2)
  unfold bR
  rw [h1]
  have h2 : ∀ x : ℝ, π * (1 + x) / √p.q = lam p.q * (1 + x) := fun x => by
    show _ = π / √p.q * _
    ring
  rw [h2]; field_simp; ring

/-- The heights of the word are the heights of the cone. -/
theorem cone_heights (hp : p.good) {x : ℝ} (hx : x ≠ 0) : (coneWord p d).heights p.q x = (coneHeights p d).value x := by
  have hl := lam_pos hp
  show InteractingSLE.forceBoundaryData p.q (coneWord p d).ρL (coneWord p d).ρR (coneWord p d).xL (coneWord p d).xR x =
    if x < 0 then lam p.q - p.r + d else -lam p.q + d
  unfold InteractingSLE.forceBoundaryData
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : ∑ i ∈ Finset.univ.filter (fun i => x < (coneWord p d).xL i), (coneWord p d).ρL i = (p.r - d) / lam p.q - 2 := by
      rw [Finset.sum_filter]
      refine (Fin.sum_univ_one (fun _ : Fin 1 => if x < 0 then (p.r - d) / lam p.q - 2 else 0)).trans (ite_eq_left h)
    rw [ite_eq_left h, ite_eq_left h, h1]
    show -lam p.q * _ = _
    field_simp; ring
  · have h1 : ∑ i ∈ Finset.univ.filter (fun i => (coneWord p d).xR i ≤ x), (coneWord p d).ρR i = d / lam p.q - 2 := by
      rw [Finset.sum_filter]
      refine (Fin.sum_univ_one (fun _ : Fin 1 => if 0 ≤ x then d / lam p.q - 2 else 0)).trans (ite_eq_left h.le)
    rw [ite_eq_right h.not_gt, ite_eq_right h.not_gt, h1]
    show lam p.q * _ = _
    field_simp; ring

theorem cone_word_mean (hp : p.good) : EqOn ((coneWord p d).mean p.q) (coneHeights p d).mean H :=
  N42_1Fin.mean_eq (Finset.finite_toSet _) (N25_6Fin.mean_spec (cone_valid p d)) fun _ hx _ =>
    cone_heights hp fun h => hx (by rw [h]; exact Finset.mem_coe.2 (Finset.mem_singleton_self _))

/-- The boundary limits and the bound of the mean. -/
theorem cone_lim {x : ℝ} (hx : x ≠ 0) : Tendsto (coneHeights p d).mean (𝓝[H] (x : ℂ))
    (𝓝 (if x < 0 then lam p.q - p.r + d else -lam p.q + d)) :=
  (N25_6Fin.mean_spec (cone_valid p d)).2.2 x fun h => hx (Finset.mem_singleton.1 (Finset.mem_coe.1 h))

theorem cone_harm : Harmonic (points hWin) (coneHeights p d).mean := (N25_6Fin.mean_spec (cone_valid p d)).1

theorem cone_bound : ∃ B, ∀ z ∈ H, |(coneHeights p d).mean z| ≤ B := (N25_6Fin.mean_spec (cone_valid p d)).2.1

theorem cone_locInt : LocallyIntegrableOn (coneHeights p d).mean (points hWin) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (cone_harm z hz).1.continuousAt.continuousWithinAt)
    hWin.isOpen.measurableSet

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {f : Ω → HField}

/-- **The field in the lens is a free field.** -/
theorem cone_gff (hf : Measurable f) (h : HasLawOn κ f (coneHeights p d).law) : GFF κ f (coneHeights p d).mean := by
  have hZ : GFF (gffLaw hWin (coneHeights p d).mean) id (coneHeights p d).mean :=
    N25_2.gff_gffLaw N4_1.hWin_adm' cone_locInt
  have hκ : IsProbabilityMeasure κ := by
    have h1 := hZ.1
    have h2 : κ.map f univ = 1 := by rw [h.2]; exact h1.measure_univ
    rw [Measure.map_apply_of_aemeasurable h.1 MeasurableSet.univ, preimage_univ] at h2
    exact ⟨h2⟩
  refine N26_1Fin.gff_of_char N4_1.hWin_adm' cone_locInt hf fun ψ => ?_
  rw [← N26_1Fin.gff_char N4_1.hWin_adm' hZ ψ, show gffLaw hWin (coneHeights p d).mean = κ.map f from h.2.symm]
  exact (integral_map h.1 (N21_2.continuous_cis.measurable.comp
    (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable).symm

theorem cone_gff_word (hp : p.good) (h : GFF κ f (coneHeights p d).mean) : GFF κ f ((coneWord p d).mean p.q) := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : (fun (φ : Test hWin) ω => f ω φ - ∫ z, (coneWord p d).mean p.q z * φ z) =
      fun φ ω => f ω φ - ∫ z, (coneHeights p d).mean z * φ z := by
    funext φ ω
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : φ z = 0
    · simp only [hz, mul_zero]
    · beta_reduce
      rw [cone_word_mean hp (φ.tsupport_subset (subset_closure hz))]
  rw [h1]; exact h.2.2

/-- The centered field. -/
theorem cone_center (h : GFF κ f (coneHeights p d).mean) :
    GreenGiven κ ⊥ (fun x => f x - regular hWin (coneHeights p d).mean) (fun _ => 0) (points ∘ fun _ => hWin) := by
  have h1 : GFF κ (fun x => f x - regular hWin (coneHeights p d).mean) (fun _ => 0) := by
    refine ⟨h.1, N25_2.measurable_fld_iff.2 fun ψ =>
      ((LQGMetric.measurable_distOn_apply ψ).comp h.2.1).sub measurable_const, ?_⟩
    have h2 : (fun (φ : Test hWin) ω => (f ω - regular hWin (coneHeights p d).mean) φ - ∫ z, (0 : ℝ) * φ z) =
        fun φ ω => f ω φ - ∫ z, (coneHeights p d).mean z * φ z := by
      funext φ ω
      simp only [zero_mul, integral_zero, sub_zero]
      show f ω φ - regular hWin _ φ = _
      rw [N25_2.regular_apply cone_locInt]
    rw [h2]; exact h.2.2
  have h3 := N26_1Fin.gff_green N4_1.hWin_adm' (locallyIntegrableOn_const (0 : ℝ)) h1
  rw [N25_2.regular_zero] at h3
  exact h3

end IGBlueprint.Lib.N29_8Fib
