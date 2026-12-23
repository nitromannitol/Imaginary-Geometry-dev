import IGBlueprint.Lib.N47_4FinLas
import IGBlueprint.Lib.N42_1FinCov

/-!
# Node 47.4: the limit of the late bands

`Ot u Z`: the cells of a band in the outward half-plane. `Lat.cells`: all cells of the limit have good data. `Lat.exh`: the cells of the late bands exhaust those
of the limit. `Lat.green`, `Lat.pair`: convergence of the variances and of the means of a test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {Y : ℕ → BankPair} {X' : ℕ → Curve} {τ : ℕ → Sph} {V : ℕ → Region}

/-- The cells in the outward half-plane. -/
def Ot (u : ℂ) (Z : BankPair) : Set ℂ := {ζ | pt ζ ∈ toOut u '' Z.occupied}

theorem mem_cell {t : Sph} {X : Curve} (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) {f : SphereMap} (hf : Z.fits C f) {ζ : ℂ} :
    pt ζ ∈ toOut u '' C.U ↔ ∃ ξ ∈ H, localCoord (toOut u ∘ f) ξ = ζ := by
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, e'⟩ := hf.1.1.1.1.2.2.1.surjOn hx
    refine ⟨ξ, hξ, ?_⟩
    show value (toOut u (f (pt ξ))) = ζ
    rw [e', e]; rfl
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨f (pt ξ), hf.1.1.1.1.2.2.1.mapsTo ⟨ξ, hξ, rfl⟩, ?_⟩
    exact (N17_2Chart.pt_value (h.chart_fin hC hf (subset_closure hξ))).symm

theorem mem_Ot {ζ : ℂ} : ζ ∈ Ot u Z ↔ ∃ C ∈ Z.disks, pt ζ ∈ toOut u '' C.U := by
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨C, hC, x, hx, e⟩
  · rintro ⟨C, hC, x, hx, e⟩
    exact ⟨x, mem_iUnion₂.2 ⟨C, hC, hx⟩, e⟩

theorem cell_img {t : Sph} {X : Curve} (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) {f : SphereMap} (hf : Z.fits C f) :
    {ζ : ℂ | pt ζ ∈ toOut u '' C.U} = localCoord (toOut u ∘ f) '' H := by ext ζ; exact mem_cell h hC hf

theorem cell_op {t : Sph} {X : Curve} (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) : IsOpen {ζ : ℂ | pt ζ ∈ toOut u '' C.U} := by
  obtain ⟨f, hf⟩ := hC.2.2.2
  rw [cell_img h hC hf]
  exact QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H (h.chart_hol hC hf) ((h.chart_inj hC hf).mono subset_closure)

theorem Ot_open {t : Sph} {X : Curve} (h : Rnd K u Z X t) : IsOpen (Ot u Z) := by
  have : Ot u Z = ⋃ C ∈ Z.disks, {ζ : ℂ | pt ζ ∈ toOut u '' C.U} := by
    ext ζ; rw [mem_Ot]; simp
  rw [this]; exact isOpen_biUnion fun C hC => cell_op h hC

theorem Ot_H {t : Sph} {X : Curve} (h : Rnd K u Z X t) : Ot u Z ⊆ H := fun ζ hζ => by
  obtain ⟨C, hC, h1⟩ := (mem_Ot).1 hζ
  obtain ⟨f, hf⟩ := hC.2.2.2
  obtain ⟨ξ, hξ, rfl⟩ := (mem_cell h hC hf).1 h1
  exact h.chart_half hC hf hξ

/-! ### The mean as one function -/

theorem mean_ext {t : Sph} {X : Curve} (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) {R R' : RoundCell} (hR : R.valid K w u Z C)
    (hR' : R'.valid K w u Z C) (hS : Strong R' u Z) : EqOn (cellMean K R) (cellMean K R') H ∧ SameCell R R' := by
  have h1 := valid_uniq (h.no_pole hC) hR hR' hS
  exact ⟨h1.cellMean (fun x => h.chart_fin hC hR.1 (N47_2FinLaw.real_cl x)) hR.2.2.2 hR'.2.2.2, h1⟩

/-- **The mean exists**, if every cell has good data. -/
theorem exists_mean {t : Sph} {X : Curve} (h : Rnd K u Z X t) (hg : ∀ C ∈ Z.disks, ∃ R : RoundCell, R.valid K w u Z C ∧ Strong R u Z) :
    ∃ mf : ℂ → ℝ, MeanOf K w u Z mf := by
  classical
  have : Nonempty RoundCell := ⟨⟨id, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩
  choose! R hR hS using hg
  let P : ℂ → ℝ → Prop := fun ζ c => ∃ C ∈ Z.disks, ∃ ξ ∈ H, localCoord ((R C).chart u) ξ = ζ ∧ cellMean K (R C) ξ = c
  refine ⟨fun ζ => Classical.epsilon (P ζ), fun C hC R' hR' ξ hξ => ?_⟩
  obtain ⟨h1, h2⟩ := mean_ext h hC hR' (hR C hC) (hS C hC)
  have hex : P (localCoord (R'.chart u) ξ) (cellMean K R' ξ) := ⟨C, hC, ξ, hξ, (h2.loc (subset_closure hξ)).symm, (h1 hξ).symm⟩
  obtain ⟨C₁, hC₁, ξ₁, hξ₁, e1, e2⟩ : P (localCoord (R'.chart u) ξ) (Classical.epsilon (P (localCoord (R'.chart u) ξ))) := Classical.epsilon_spec ⟨_, hex⟩
  have hCC : C₁ = C := by
    by_contra hne
    have a1 : pt (localCoord (R'.chart u) ξ) ∈ toOut u '' C₁.U := (mem_cell h hC₁ (hR C₁ hC₁).1).2 ⟨ξ₁, hξ₁, e1⟩
    have a2 : pt (localCoord (R'.chart u) ξ) ∈ toOut u '' C.U := (mem_cell h hC hR'.1).2 ⟨ξ, hξ, rfl⟩
    obtain ⟨x, hx, ex⟩ := a1
    obtain ⟨y, hy, ey⟩ := a2
    have := N64_6Fin.out_injective h.hu (ex.trans ey.symm)
    exact Set.disjoint_left.1 (h.band.1.2.2.2.2.1 C₁ hC₁ C hC hne) hx (this ▸ hy)
  subst hCC
  have e3 : ξ₁ = ξ := h.chart_inj hC (hR _ hC).1 (subset_closure hξ₁) (subset_closure hξ) (e1.trans (h2.loc (subset_closure hξ)))
  show Classical.epsilon _ = _
  rw [← e2, e3, h1 hξ]

/-- **The mean is harmonic in the cells.** -/
theorem MeanOf.harm {t : Sph} {X : Curve} (h : Rnd K u Z X t) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) {C : Chamber} (hC : C ∈ Z.disks) {R : RoundCell}
    (hR : R.valid K w u Z C) : Harmonic {ζ : ℂ | pt ζ ∈ toOut u '' C.U} mf := by
  have hO := QuantumZipper.isOpen_H
  have hd := h.chart_hol hC hR.1
  have hi : InjOn (localCoord (R.chart u)) H := (h.chart_inj hC hR.1).mono subset_closure
  have hU := cell_op h hC
  intro ζ hζ
  obtain ⟨ξ, hξ, rfl⟩ := (mem_cell h hC hR.1).1 hζ
  -- the inverse of the chart
  set F := localCoord (R.chart u) with eF
  have hne : deriv F ξ ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hO hd hi hξ
  have hcell : ∀ ξ ∈ H, F ξ ∈ {ζ : ℂ | pt ζ ∈ toOut u '' C.U} := fun ξ hξ => (mem_cell h hC hR.1).2 ⟨ξ, hξ, rfl⟩
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (F '' H) ∧ ∀ ξ ∈ H, g (F ξ) = ξ := by
    exact ⟨_, QuantumZipper.CA.differentiableOn_univalentOPH_symm hO hd hi, fun ξ hξ => QuantumZipper.CA.univalentOPH_symm_apply_apply hO hd hi hξ⟩
  have himg : F '' H = {ζ : ℂ | pt ζ ∈ toOut u '' C.U} := (cell_img h hC hR.1).symm
  have hga : AnalyticAt ℂ g (F ξ) := hg1.analyticAt (by rw [himg]; exact hU.mem_nhds (hcell ξ hξ))
  have hc : InnerProductSpace.HarmonicAt (cellMean K R) ξ := by
    have h1 : InnerProductSpace.HarmonicOnNhd R.b.mean H := (N25_6Fin.mean_spec hR.2.2.2.1).1
    have h2 : InnerProductSpace.HarmonicOnNhd R.arg H := N4_1.harmonicOnNhd_lift hO hd hR.2.2.1.2.1
    exact (h1 ξ hξ).add ((h2 ξ hξ).const_smul (c := chi (dual K)))
  have h3 := N4_1.harmonicAt_comp (m := cellMean K R) (f := g) (z := F ξ) (by rw [hg2 ξ hξ]; exact hc) hga
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h3
  filter_upwards [hU.mem_nhds (hcell ξ hξ)] with y hy
  obtain ⟨η, hη, rfl⟩ := (mem_cell h hC hR.1).1 hy
  show cellMean K R (g (F η)) = mf (F η)
  rw [hg2 η hη]; exact (hm C hC R hR η hη).symm

end IGBlueprint.Lib.N47_4Fin
