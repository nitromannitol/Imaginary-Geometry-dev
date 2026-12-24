import IGBlueprint.Lib.N61_2FinDrp
import IGBlueprint.Lib.N36_2FinRadRd
import IGBlueprint.Lib.N49_1FinRst

/-!
# Node 61.3: two rules for the disk kernels

`ker_turn`: the kernel at a turned word is the turned kernel. `ker_sub`: marks of weight zero may be left out. Both are cases of
`N36_2Fin.Rad.kernel_image`; the maps of the radial paths are those of `N40_2RepTurnA` and `N61_2FinDrp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (Turns kernel_image rot chi_eq mk poisson_mk cis_add)
open IGBlueprint.Lib.N40_2Rep (tw turnA measurable_turnA radial_tw innovation_turnA ordered_tw killed_tw sum_tw v_tw ρ_tw)
open IGBlueprint.Lib.N61_2Fin (sub Drop measurable_sub_decode sub_cont adapted_sub measurable_sub)
open IGBlueprint.Lib.N21_1Pair (decodeRadial encodeRadial decodeRadial_encode measurable_encodeRadial decodeRadial_continuous)

variable {a b : CircleWord} {q β μ C c : ℝ}

/-! ### Turns -/

theorem turns_turnA (hq : 0 < q) (ha : a.ordered) (c : ℝ) : Turns q β c a (tw c a) (turnA a.data.length c) :=
  ⟨measurable_turnA _ _, radial_tw hq ha c, fun r _ t => innovation_turnA r q β t, fun r _ t w => poisson_mk (r := r) (θ := c) t w,
    fun _ _ => rfl⟩

theorem harm_turnA (hq : 0 < q) (ht : a.total = q - 6) (C c : ℝ) (z : ℂ) :
    (tw c a).harmonic q C z = a.harmonic q C (cis (-c) * z) + chi q * c := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have e : ∀ x, z * cis (-(x + c)) = cis (-c) * z * cis (-x) := fun x => by rw [neg_add, cis_add]; ring
  unfold CircleWord.harmonic
  rw [sum_tw _ (fun i => a.ρ i * a.v i + a.ρ i * c) fun i => by rw [v_tw, ρ_tw]; ring,
    sum_tw _ (fun i => a.ρ i / Real.sqrt q * (1 - cis (-c) * z * cis (-a.v i)).arg) fun i => by rw [v_tw, ρ_tw, e], Finset.sum_add_distrib,
    ← Finset.sum_mul]
  show C - (a.w + c + _) / _ - 2 / _ * (1 - z * cis (-(a.w + c))).arg - _ = _
  rw [e, show ∑ i, a.ρ i = q - 6 from ht, chi_eq hq]
  field_simp
  ring

/-- **The kernel at a turned word.** -/
theorem ker_turn (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (ht : a.total = q - 6) (C c : ℝ) :
    diskK q β C (tw c a) = (diskK q β C a).map fun x => (turnA a.data.length c x.1, rot (-c) (chi q * c) x.2) :=
  kernel_image hq ha hk (ordered_tw.2 ha) (fun h => hk (killed_tw.1 h)) (turns_turnA hq ha c) fun z _ => harm_turnA hq ht C c z

/-! ### Marks of weight zero -/

variable {e : b.Idx → a.Idx}

/-- `sub` as a measurable map. -/
def sub' (e : b.Idx → a.Idx) (r : Radial) : Radial := sub e (decodeRadial (encodeRadial r))

theorem sub'_eq {r : Radial} (h : r ∈ Cset) : sub' e r = sub e r := by unfold sub'; rw [decodeRadial_encode h]

theorem measurable_sub' (e : b.Idx → a.Idx) : Measurable (sub' e) := (measurable_sub_decode e).comp measurable_encodeRadial

theorem sum_drop (h : Drop e) (F : a.Idx → ℝ) : ∑ i, b.ρ i * F (e i) = ∑ j, a.ρ j * F j := by
  rw [← h.sum (fun j => a.ρ j * F j) fun j hj => by simp [hj]]
  exact Finset.sum_congr rfl fun i _ => by rw [h.ρ]

theorem radial_sub (hq : 0 < q) (h : Drop e) (ha : a.ordered) (hk : ¬ a.killed) : radial q μ b = (radial q μ a).map (sub' e) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := μ) hq ha hk
  have hm := measurable_sub e hX hXc
  have hl : radial q μ b = P.map fun ω => sub e (X ω) :=
    N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (h.ordered0 ha)) ⟨⟨_, _, P⟩, F, fun ω => sub e (X ω), _,
      ⟨hP, hm, hB, adapted_sub e hA, hs.mono fun ω hω => h.solves hω⟩, hm.aemeasurable, rfl⟩
  rw [hl, ← hL, Measure.map_map (measurable_sub' e) hX]
  congr 1
  funext ω
  exact (sub'_eq (hXc ω)).symm

theorem turns_sub (hq : 0 < q) (h : Drop e) (ha : a.ordered) (hk : ¬ a.killed) : Turns q β 0 a b (sub' e) := by
  refine ⟨measurable_sub' e, radial_sub hq h ha hk, fun r hr t => ?_, fun r hr t w => ?_, fun r hr => by rw [sub'_eq hr]; rfl⟩
  · rw [sub'_eq hr]
    unfold Radial.innovation
    rw [show ∑ i, b.ρ i * cotInt ((sub e r).gap b i) t = ∑ j, a.ρ j * cotInt (r.gap a j) t from by
      rw [← sum_drop h fun j => cotInt (r.gap a j) t]; exact Finset.sum_congr rfl fun i _ => by rw [h.gap], h.w]
    rfl
  · rw [sub'_eq hr, neg_zero, N36_2Fin.Rad.cis_zero, one_mul]; rfl

theorem harm_sub (h : Drop e) (C : ℝ) (z : ℂ) : b.harmonic q C z = a.harmonic q C z := by
  unfold CircleWord.harmonic
  have e1 : ∑ i, b.ρ i * b.v i = ∑ j, a.ρ j * a.v j := by
    rw [← sum_drop h a.v]; exact Finset.sum_congr rfl fun i _ => by rw [h.v]
  have e2 : ∑ i, b.ρ i / Real.sqrt q * (1 - z * cis (-b.v i)).arg = ∑ j, a.ρ j / Real.sqrt q * (1 - z * cis (-a.v j)).arg := by
    simp only [div_mul_eq_mul_div, mul_div_assoc]
    rw [← sum_drop h fun j => (1 - z * cis (-a.v j)).arg / Real.sqrt q]
    exact Finset.sum_congr rfl fun i _ => by rw [h.v]
  rw [e1, e2, h.w]

/-- **The kernel without marks of weight zero.** -/
theorem ker_sub (hq : 0 < q) (h : Drop e) (ha : a.ordered) (hk : ¬ a.killed) (C : ℝ) :
    diskK q β C b = (diskK q β C a).map fun x => (sub' e x.1, x.2) := by
  rw [kernel_image (C := C) (C' := C) (d := 0) hq ha hk (h.ordered0 ha) (fun hc => hk (h.killed0.1 hc)) (turns_sub hq h ha hk) fun z _ => by
    rw [neg_zero, N36_2Fin.Rad.cis_zero, one_mul, add_zero, harm_sub h]]
  congr 1
  funext x
  rw [N49_1Fin.rot_zero x.2 neg_zero rfl]

end IGBlueprint.Lib.N61_3Fin
