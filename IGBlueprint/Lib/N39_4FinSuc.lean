import IGBlueprint.Lib.N39_4FinCnf
import IGBlueprint.Lib.N39_4FinBlk

/-!
# Node 39.4: the chance of success in one ring

`sucW`: the test in the ring of radius `r` around `x`, for some number of periods. `Fs`: its chance over the seed, given the field.
`fs_meas`, `fs_inv`, `fs_low` (by 39.3), `fs_zero` (no success if the ray comes to the disc).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (cw sd)
open IGBlueprint.Lib.N39_2Fin (tst buf_le measurable_tst)
open IGBlueprint.Lib.N39_3Fin (Dual adm_bdd win_sdiff)

variable {U : Window} {x z : ℂ} {r θ : ℝ} {d : AnnularTrial}

theorem tst_res (ob : ℂ × Patch → Option Fork) {W B : Window} (hW : W ≤ B) (s : ℂ) (h : Fld B) :
    tst ob W s (restrictField W h) = tst ob W s h := by
  unfold tst
  congr 1
  funext n
  rw [N21_2.restrictField_trans (buf_le W n) hW]

/-- The law of the seed. -/
def sg (d : AnnularTrial) : Measure ℂ := normalize (volume.restrict d.seeds)

theorem sg_prob (hd : d.setup θ) : IsProbabilityMeasure (sg d) := N39_2Fin.sig_prob d.center hd.2.2.2.1

/-- The successful seeds and fields on the smaller ring. -/
def sucW (d : AnnularTrial) (x : ℂ) (r : ℝ) (W : Window) : Set (ℂ × Fld W) :=
  {p | ∃ n : ℤ, (p.1, tst d.observe (zoom x r W) p.1 (pw W x r (n * (sd 2).r) p.2)) ∈ d.geometric}

theorem sucW_meas (hd : d.setup θ) (hr : 0 < r) (W : Window) : MeasurableSet (sucW d x r W) := by
  have e : sucW d x r W = ⋃ n : ℤ, (fun p : ℂ × Fld W => (p.1, tst d.observe (zoom x r W) p.1 (pw W x r (n * (sd 2).r) p.2))) ⁻¹' d.geometric := by
    ext p; simp [sucW]
  rw [e]
  refine MeasurableSet.iUnion fun n => (measurable_fst.prodMk ?_) hd.2.2.2.2.2.2.2.2.1
  exact (measurable_tst hd.2.2.2.2.2.2.1 le_rfl).comp (measurable_fst.prodMk ((pw_meas hr _).comp measurable_snd))

/-- The chance of success. -/
def Fs (d : AnnularTrial) (x : ℂ) (r : ℝ) (W B : Window) (k : Fld B) : ℝ≥0∞ := sg d {s | (s, restrictField W k) ∈ sucW d x r W}

variable {W B : Window}

theorem fs_meas (hd : d.setup θ) (hr : 0 < r) (hW : W ≤ B) : Measurable (Fs d x r W B) := by
  have := sg_prob hd
  have h1 : MeasurableSet {p : Fld B × ℂ | (p.2, restrictField W p.1) ∈ sucW d x r W} :=
    (measurable_snd.prodMk ((N25_2.measurable_restrictField hW).comp measurable_fst)) (sucW_meas hd hr W)
  exact measurable_measure_prodMk_left h1

theorem fs_one (hd : d.setup θ) (k : Fld B) : Fs d x r W B k ≤ 1 := by
  have := sg_prob hd
  exact prob_le_one

theorem fs_inv (hr : 0 < r) (h h' : Fld B) (n : ℤ) (e : restrictField W h' = shift (restrictField W h) (n * (sd 2).r)) :
    Fs d x r W B h' = Fs d x r W B h := by
  unfold Fs
  congr 1
  ext s
  show (∃ m : ℤ, _) ↔ ∃ m : ℤ, _
  have key : ∀ m : ℤ, pw W x r (m * (sd 2).r) (restrictField W h') = pw W x r ((m + n : ℤ) * (sd 2).r) (restrictField W h) := fun m => by
    rw [e, pull_shift hr, ← pull_const hr]; push_cast; rw [add_mul]
  simp only [key]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m + n, hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m - n, by rw [sub_add_cancel]; exact hm⟩

theorem mem_scale {A : RingDomain} {v : ℂ} : v ∈ points (A.atScale x r) ↔ r * A.lo < ‖v - x‖ ∧ ‖v - x‖ < r * A.hi := by
  have ho : IsOpen {v : ℂ | ‖v - x‖ ∈ Ioo (r * A.lo) (r * A.hi)} := isOpen_Ioo.preimage (by fun_prop)
  show v ∈ points (win _) ↔ _
  rw [show points (win _) = _ from ho.interior_eq]; rfl

theorem zoom_ring (hr : 0 < r) (A : RingDomain) : zoom x r (A.atScale x r) = A.base := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points _ ↔ w ∈ points _
  rw [mem_zoom, mem_scale, N39_2Fin.mem_base]
  unfold aff
  rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]

theorem zoom_inf (V W : Window) : zoom x r (V ⊓ W) = zoom x r V ⊓ zoom x r W := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points _ ↔ w ∈ points _ ∧ w ∈ points _
  rw [mem_zoom, mem_zoom, mem_zoom]; rfl

theorem hole_compact (A : RingDomain) : IsCompact (hole A x r U) := by
  have h1 : IsClosed {w : ℂ | (r : ℂ) * w + x ∉ points U} := (U.isOpen.preimage (by fun_prop : Continuous fun w : ℂ => (r : ℂ) * w + x)).isClosed_compl
  exact (N39_3Fin.bdd_base A).isCompact_closure.inter_left h1

/-- The window of the trial. -/
theorem win_hole (hr : 0 < r) {A V : RingDomain} (hV : V.base ≤ A.base) :
    win (points V.base \ hole A x r U) = zoom x r (V.atScale x r ⊓ U) := by
  rw [zoom_inf, zoom_ring hr]
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points (win _) ↔ w ∈ points _ ∧ w ∈ points _
  rw [win_sdiff _ (hole_compact A).isClosed, mem_zoom]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, not_not.1 fun h3 => h2 ⟨h3, subset_closure (hV h1)⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h3.1 h2⟩

end IGBlueprint.Lib.N39_4Fin
