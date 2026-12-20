import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N2_3Restrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint LQGMetric

variable {U V : Window}

theorem mass_asTest (hVU : V≤U) (φ : Test V) : mass (asTest U φ)=mass φ := by
  rw [N2_3R.asTest_eq hVU]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by simp [N2_3R.incl,TestFunction.monoCLM_apply,hVU]

theorem restrict_shift (hVU : V≤U) (g : Fld U) (c : ℝ) :
    restrictField V (shift g c)=shift (restrictField V g) c := by
  apply DFunLike.ext
  intro φ
  rw [N2_3R.restrictField_apply hVU,shift_apply_window,shift_apply_window,N2_3R.restrictField_apply hVU,mass_asTest hVU]

theorem anchorField_restrict (hVU : V≤U) (r : ℝ) (φ : Test V) (g : Fld U) :
    restrictField V (anchorField r (asTest U φ) g)=anchorField r φ (restrictField V g) := by
  unfold anchorField
  rw [restrict_shift hVU,N2_3R.restrictField_apply hVU]

theorem unitTest_mass_of_exists (φ : Test U) (hφ : mass φ=1) :
    mass (unitTest U)=1 := Classical.epsilon_spec (p:=fun ψ : Test U=>mass ψ=1) ⟨φ,hφ⟩

theorem rep_spec_window {r : ℝ} (hr : 0<r) {φ : Test U} (hφ : mass φ=1) (x : ModField U r) :
    reduceField r x.rep=x ∧ x.rep (unitTest U)∈Ico 0 r := by
  have hunit := unitTest_mass_of_exists φ hφ
  have h := Classical.epsilon_spec (p:=fun g : Fld U=>reduceField r g=x ∧
      (r≠0→g (unitTest U)∈Ico 0 |r|)) (by
    obtain ⟨g,rfl⟩ := Quot.exists_rep x
    refine ⟨anchorField r (unitTest U) g,(Quot.sound ⟨_,rfl⟩).symm,fun _=>?_⟩
    rw [abs_of_pos hr]
    exact anchorField_mem hr hunit g)
  exact ⟨h.1,by simpa only [ModField.rep,abs_of_pos hr] using h.2 hr.ne'⟩

theorem rep_reduce_window {r : ℝ} (hr : 0<r) {φ : Test U} (hφ : mass φ=1) (g : Fld U) :
    (reduceField r g).rep=anchorField r (unitTest U) g := by
  have hs := rep_spec_window hr hφ (reduceField r g)
  have hc : fieldCongr r (anchorField r (unitTest U) g) (reduceField r g).rep := by
    apply reduce_eq_iff_window.mp
    rw [hs.1]
    exact (Quot.sound ⟨_,rfl⟩).symm
  exact (anchorField_unique hr (unitTest_mass_of_exists φ hφ) hc (anchorField_mem hr (unitTest_mass_of_exists φ hφ) g) hs.2).symm

theorem character_reduce_window {r : ℝ} (hr : 0<r) {φ ψ : Test U} (hφ : mass φ=1)
    (hψ : resonant r ψ) (g : Fld U) :
    (reduceField r g).character ψ=cis (g ψ) := by
  unfold ModField.character
  rw [rep_reduce_window hr hφ,anchorField,shift_apply_window]
  obtain ⟨n,hn⟩ := hψ
  have he : ((-⌊g (unitTest U)/r⌋:ℤ):ℝ)*r*mass ψ=2*π*((-⌊g (unitTest U)/r⌋*n:ℤ):ℝ) := by
    push_cast
    rw [mul_assoc,hn]
    ring
  rw [he,cis_add,cis_int,mul_one]

theorem measurable_rep_window {r : ℝ} (hr : 0<r) {φ : Test U} (hφ : mass φ=1) :
    Measurable (fun x : ModField U r=>x.rep) := by
  intro B hB
  show MeasurableSet (reduceField r ⁻¹' ((fun x : ModField U r=>x.rep) ⁻¹' B))
  have he : reduceField r ⁻¹' ((fun x : ModField U r=>x.rep) ⁻¹' B)=anchorField r (unitTest U) ⁻¹' B := by
    ext g
    simp only [mem_preimage,rep_reduce_window hr hφ]
  rw [he]
  exact measurable_anchorField r (unitTest U) hB

theorem part_reduce {r : ℝ} (hr : 0<r) (hVU : V≤U) {φ : Test U} (hφ : mass φ=1) (g : Fld U) :
    (reduceField r g).part V=reduceField r (restrictField V g) := by
  unfold ModField.part
  rw [rep_reduce_window hr hφ,anchorField,restrict_shift hVU]
  exact (Quot.sound ⟨_,rfl⟩).symm

end IGBlueprint.Lib.N21_2
