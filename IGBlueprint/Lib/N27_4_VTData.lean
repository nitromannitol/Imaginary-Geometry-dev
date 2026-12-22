import IGBlueprint.Lib.N27_4_CapTurn
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N1_1LiftMeas
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The model data of the validity tests: a continuous cap, two continuous paths and four times
(Node 27.4, card 130). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

abbrev VTCap := ↥(closure (halfDisk 3))
abbrev VTTime := ↥(Icc (0 : ℝ) 1)
abbrev VTData := C(VTCap, ℂ) × C(VTTime, ℂ) × C(VTTime, ℂ) × ℝ × ℝ × ℝ × ℝ

def vtF (d : VTData) (z : ℂ) : ℂ :=
  if h : z ∈ closure (halfDisk 3) then d.1 ⟨z,h⟩ else 0
def vtA (d : VTData) (r : ℝ) : ℂ := d.2.1 (projIcc 0 1 zero_le_one r)
def vtB (d : VTData) (r : ℝ) : ℂ := d.2.2.1 (projIcc 0 1 zero_le_one r)
abbrev vtS (d : VTData) := d.2.2.2.1
abbrev vtU (d : VTData) := d.2.2.2.2.1
abbrev vtT (d : VTData) := d.2.2.2.2.2.1
abbrev vtL (d : VTData) := d.2.2.2.2.2.2

/-! ### Closed half disks -/

theorem vt_mem_closure {s : ℝ} (hs : 0 < s) {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ ≤ s) :
    z ∈ closure (halfDisk s) := by
  rw [closure_halfDisk_eq hs]
  exact ⟨h1, h2⟩

theorem vt_of_mem_closure {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ closure (halfDisk s)) :
    0 ≤ z.im ∧ ‖z‖ ≤ s := by
  rw [closure_halfDisk_eq hs] at h
  exact h

theorem isCompact_vtCap {s : ℝ} (hs : 0 < s) : IsCompact (closure (halfDisk s)) := by
  rw [closure_halfDisk_eq hs]
  exact N27_4CapBoundary.isCompact_closedHalf s

theorem vtCap_subset {s : ℝ} (hs : 0 < s) (h3 : s ≤ 3) :
    closure (halfDisk s) ⊆ closure (halfDisk 3) := fun _ hz =>
  vt_mem_closure three_pos (vt_of_mem_closure hs hz).1 ((vt_of_mem_closure hs hz).2.trans h3)

theorem vt_real_mem {s x : ℝ} (hs : 0 < s) (hx : |x| ≤ s) : (x : ℂ) ∈ closure (halfDisk s) :=
  vt_mem_closure hs (by simp) (by rwa [Complex.norm_real, Real.norm_eq_abs])

theorem vt_zero_mem {s : ℝ} (hs : 0 < s) : (0 : ℂ) ∈ closure (halfDisk s) :=
  vt_mem_closure hs (by simp) (by simpa using hs.le)

instance : CompactSpace VTCap := isCompact_iff_compactSpace.1 (isCompact_vtCap three_pos)

/-! ### Joint continuity -/

theorem vt_cont {X : Type} [TopologicalSpace X] {D : X → VTData}
    (hd : Continuous D) {z : X → ℂ} (hz : Continuous z)
    (hm : ∀ x, z x ∈ closure (halfDisk 3)) :
    Continuous fun x => vtF (D x) (z x) := by
  have h1 : (fun x => vtF (D x) (z x)) = fun x => (D x).1 ⟨z x, hm x⟩ :=
    funext fun x => dif_pos (hm x)
  rw [h1]
  exact hd.fst.eval (hz.subtype_mk hm)

theorem vt_contA : Continuous fun p : VTData × ℝ => vtA p.1 p.2 :=
  continuous_fst.snd.fst.eval (continuous_projIcc.comp continuous_snd)

theorem vt_contB : Continuous fun p : VTData × ℝ => vtB p.1 p.2 :=
  continuous_fst.snd.snd.fst.eval (continuous_projIcc.comp continuous_snd)

theorem vt_contS : Continuous vtS := continuous_snd.snd.snd.fst
theorem vt_contU : Continuous vtU := continuous_snd.snd.snd.snd.fst
theorem vt_contT : Continuous vtT := continuous_snd.snd.snd.snd.snd.fst
theorem vt_contL : Continuous vtL := continuous_snd.snd.snd.snd.snd.snd

theorem vtF_continuousOn (d : VTData) : ContinuousOn (vtF d) (closure (halfDisk 3)) :=
  continuousOn_iff_continuous_domRestrict.2
    (vt_cont continuous_const continuous_subtype_val fun z => z.2)

/-- The projection of a closed relation along a compact set is closed. -/
theorem vt_proj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (hp : IsClosed {q : X × ↥K | P q.1 q.2}) :
    IsClosed {x | ∃ y ∈ K, P x y} := by
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
  have h1 := isClosedMap_fst_of_compactSpace (X := X) (Y := ↥K) _ hp
  have h2 : {x | ∃ y ∈ K, P x y} = Prod.fst '' {q : X × ↥K | P q.1 q.2} := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨x', y⟩, h, rfl⟩
      exact ⟨y, y.2, h⟩
  rw [h2]
  exact h1

theorem vt_gap_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

end IGBlueprint.Lib.N27_4
