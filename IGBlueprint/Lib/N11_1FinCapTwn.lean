import IGBlueprint.Lib.N11_1FinCapSpl
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1FinObs

/-! # Node 11.1, `CapDensity`: the common side of a comparison in the plane

`Ph C s` maps the half-plane onto the common side `Us C s` of the two physical domains. The common side and the
row of gates have the shape that the energy estimates need (`shape`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj half_iff rect_sub real_mem real_not pole_mem pole_not closed_cases)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

theorem Gated.congr {A : Set ℝ} {l : ℝ} {F G : ℂ → ℂ} {D : Set ℂ} (h : Gated A l F D)
    (e : EqOn G F (box A 0 l)) : Gated A l G D where
  openA := h.openA
  pos := h.pos
  diff := h.diff.congr e
  inj := h.inj.congr e.symm
  maps := h.maps.congr e.symm
  rail := fun p hp hr K hK hKc => by
    filter_upwards [h.rail p hp hr K hK hKc, self_mem_nhdsWithin] with z hz hzb
    rwa [e hzb]

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- The common side in the plane, as a map of the half-plane. -/
def Ph (C : Comparison n) (s : Twin) (ζ : ℂ) : ℂ := fc (C.A false).d (s.f false ζ)

/-- The common side. -/
def Us (C : Comparison n) (s : Twin) : Set ℂ := Ph C s '' IGBlueprint.H

section Side

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)
include hC h hS

theorem m_half {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : m (pt ζ) ∈ half := hS.bij.mapsTo (half_iff.2 hζ)

theorem ph_eq (t : Bool) {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : fc (C.A t).d (s.f t ζ) = Ph C s ζ := by
  have h1 : ∀ t, (C.A t).d.f ((C.A t).core (m (pt ζ))) = pt (fc (C.A t).d (s.f t ζ)) := fun t => by
    rw [← hS.map t ζ hζ]
    exact (fc_pt (hC.2.2.2.1 t).1 (h.maps t hζ)).1
  cases t with
  | false => rfl
  | true =>
    have h2 := hC.2.2.1.1 (subset_closure (m_half hC h hS hζ))
    have h3 : (C.A false).d.f ((C.A false).core (m (pt ζ))) = (C.A true).d.f ((C.A true).core (m (pt ζ))) := h2
    rw [h1, h1] at h3
    exact (pt_inj h3).symm

theorem ph_mem (t : Bool) {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : Ph C s ζ ∈ dm (C.A t).d := by
  rw [← ph_eq hC h hS t hζ]
  exact mem_image_of_mem _ (h.maps t hζ)

theorem nc_ph (t : Bool) {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : nc (C.A t).d (Ph C s ζ) = s.f t ζ := by
  rw [← ph_eq hC h hS t hζ, nc_fc (hC.2.2.2.1 t).1 (h.maps t hζ)]

theorem ph_diff : DifferentiableOn ℂ (Ph C s) IGBlueprint.H :=
  (fc_diff (hC.2.2.2.1 false).1).comp (h.diff false) (h.maps false)

theorem ph_inj : InjOn (Ph C s) IGBlueprint.H :=
  (fc_inj (hC.2.2.2.1 false).1).comp (h.inj false) (h.maps false)

theorem ph_up {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : Ph C s ζ ∈ IGBlueprint.H :=
  dm_H (hC.2.2.2.1 false).1 (ph_mem hC h hS false hζ)

theorem us_open : IsOpen (Us C s) :=
  QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H (ph_diff hC h hS) (ph_inj hC h hS)
    QuantumZipper.isOpen_H Subset.rfl

theorem common_iff (t : Bool) (v : ℂ) : pt v ∈ (C.A t).common ↔ ∃ ζ ∈ IGBlueprint.H, s.f t ζ = v := by
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨p', hp', rfl⟩ := hS.bij.surjOn hp
    obtain ⟨ζ, hζ, rfl⟩ := hp'
    exact ⟨ζ, hζ, pt_inj ((hS.map t ζ hζ).trans e)⟩
  · rintro ⟨ζ, hζ, rfl⟩
    rw [hS.map t ζ hζ]
    exact mem_image_of_mem _ (m_half hC h hS hζ)

theorem mem_us (t : Bool) {z : ℂ} (hz : z ∈ dm (C.A t).d) :
    z ∈ Us C s ↔ pt (nc (C.A t).d z) ∈ (C.A t).common := by
  rw [common_iff hC h hS]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨ζ, hζ, (nc_ph hC h hS t hζ).symm⟩
  · rintro ⟨ζ, hζ, e⟩
    exact ⟨ζ, hζ, by rw [← ph_eq hC h hS t hζ, e, fc_nc hz]⟩

theorem gf_us (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 1) : gf (C.A false) i w ∈ Us C s ↔ w.re < 0 := by
  have hv := hC.2.2.2.1 false
  rw [mem_us hC h hS false (gf_mem hv i hw), nc_gf hv i hw, ← gate_pt hv i (box_tall hw)]
  exact hv.2.2.2.2.2.2 i w (rect_eq ▸ hw)

end Side

end IGBlueprint.Lib.N11_1FinCap
