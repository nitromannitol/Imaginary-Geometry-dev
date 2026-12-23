import IGBlueprint.Lib.N72_8FinTla2Lap
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 72.8, `LapStep`: the stage in the chart of the partner

`Γ₁ = ψ⁻¹ ∘ Γ` on a smaller half disc, its argument and the field in it; then all fields of `CapSlit` for the partner (`new_slit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol CapSlit Matched)

variable {k d : ℝ} {ℋ : Set ℝ} {w₁ w v : Word} {X₁ Y XL : Stage} {h g h' : HField} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r q T₁ t t₁ y₀ R : ℝ} {ν σ : ℝ → ℝ} {τ : Tsn.Tube}

/-- The image of the smaller closed half disc is in the good part of the tube, and the upper points come from the window. -/
def Sits (τ : Tsn.Tube) (Γ : ℂ → ℂ) (R : ℝ) : Prop := (∀ z ∈ hdk R, Γ z ∈ τ.ψ '' dom τ) ∧ ∀ z ∈ hdk R, Γ z ∈ H → Γ z ∈ τ.ψ '' points τ.V

/-- The new chart. -/
def chr (τ : Tsn.Tube) (Γ : ℂ → ℂ) : ℂ → ℂ := fun z => bck τ (Γ z)

theorem hdk_cap (hR : R < r) : hdk R ⊆ cap r := fun _ hz => ⟨hz.1, hz.2.trans_lt hR⟩
theorem cap_hdk : cap R ⊆ hdk R := fun _ hz => ⟨hz.1, hz.2.le⟩

theorem half_hdk : halfDisk R ⊆ hdk R := half_sub.trans cap_hdk

theorem chr_eq (hS : Sits τ Γ R) {z : ℂ} (hz : z ∈ hdk R) : τ.ψ (chr τ Γ z) = Γ z ∧ chr τ Γ z ∈ dom τ := psi_bck (hS.1 z hz)

theorem chr_win (hτ : τ.Good) (hS : Sits τ Γ R) {z : ℂ} (hz : z ∈ hdk R) (hH : Γ z ∈ H) : chr τ Γ z ∈ points τ.V := by
  obtain ⟨u, hu, he⟩ := hS.2 z hz hH
  show bck τ (Γ z) ∈ _
  rw [← he, bck_psi hτ (Or.inl hu)]; exact hu

theorem dom_real (hτ : τ.Good) {p : ℂ} (hp : p ∈ dom τ) (h0 : (τ.ψ p).im = 0) : ∃ x ∈ inn τ, p = (x : ℂ) := by
  rcases hp with hp | ⟨x, hx, rfl⟩
  · have : 0 < (τ.ψ p).im := hτ.maps (hτ.up hp)
    exact absurd h0 this.ne'
  · exact ⟨x, hx, rfl⟩

theorem dom_ofReal (hτ : τ.Good) {x : ℝ} (hx : (x : ℂ) ∈ dom τ) : x ∈ inn τ := by
  rcases hx with hp | ⟨y, hy, he⟩
  · have : 0 < (x : ℂ).im := hτ.up hp
    simp at this
  · rwa [← Complex.ofReal_injective he]

theorem chr_real (hτ : τ.Good) (hS : Sits τ Γ R) {z : ℂ} (hz : z ∈ hdk R) (h0 : (Γ z).im = 0) : ∃ x ∈ inn τ, chr τ Γ z = (x : ℂ) ∧ Γ z = ((τ.ψ x).re : ℂ) := by
  obtain ⟨h1, h2⟩ := chr_eq hS hz
  obtain ⟨x, hx, he⟩ := dom_real hτ h2 (by rw [h1]; exact h0)
  exact ⟨x, hx, he, by rw [← h1, he]; exact psi_real hτ hx.1⟩

theorem bck_diff (hτ : τ.Good) : DifferentiableOn ℂ (bck τ) (τ.ψ '' points τ.V) := by
  have hi : InjOn τ.ψ (points τ.V) := (tube_cont hτ).2.mono (subset_union_left.trans (dom_up hτ))
  have hd := hτ.diff.mono hτ.up
  refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm τ.V.isOpen hd hi).congr ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [bck_psi hτ (Or.inl hz)]
  exact (QuantumZipper.CA.univalentOPH_symm_apply_apply τ.V.isOpen hd hi hz).symm

section
variable (hC : CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν) (hτ : τ.Good) (hR : R ∈ Ioo 0 r) (hS : Sits τ Γ R)
include hC hτ hR hS

theorem chr_cont : ContinuousOn (chr τ Γ) (hdk R) := (bck_cont hτ).comp (hC.cont.mono (hdk_cap hR.2)) fun z hz => hS.1 z hz

omit hτ in
theorem chr_inj : InjOn (chr τ Γ) (hdk R) := fun z hz z' hz' e => by
  refine hC.inj (hdk_cap hR.2 hz) (hdk_cap hR.2 hz') ?_
  rw [← (chr_eq hS hz).1, ← (chr_eq hS hz').1, e]

omit hC hτ hS in
theorem half_big : halfDisk R ⊆ halfDisk r := fun _ hz => ⟨hz.1, ball_subset_ball hR.2.le hz.2⟩

theorem chr_maps : MapsTo (chr τ Γ) (halfDisk R) (points τ.V) := fun _ hz => chr_win hτ hS (half_hdk hz) (hC.maps (half_big hR hz))

theorem chr_diff : DifferentiableOn ℂ (chr τ Γ) (halfDisk R) :=
  (bck_diff hτ).comp (hC.diff.mono (half_big hR)) fun z hz => hS.2 z (half_hdk hz) (hC.maps (half_big hR hz))

theorem chr_lift : Lift (halfDisk R) (chr τ Γ) (fun z => a z - τ.β (chr τ Γ z)) := by
  have hb := half_big hR
  have hm := chr_maps hC hτ hR hS
  have hd := chr_diff hC hτ hR hS
  have ho : IsOpen (halfDisk R) := QuantumZipper.isOpen_H.inter isOpen_ball
  refine ⟨(hC.lift.1.mono hb).sub ((hτ.lift.1.mono hτ.up).comp hd.continuousOn hm), fun z hz => ?_⟩
  have h1 : HasDerivAt (τ.ψ ∘ chr τ Γ) (deriv τ.ψ (chr τ Γ z) * deriv (chr τ Γ) z) z :=
    ((hτ.diff _ (hτ.up (hm hz))).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hτ.up (hm hz)))).hasDerivAt.comp z
      ((hd z hz).differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h2 : τ.ψ ∘ chr τ Γ =ᶠ[𝓝 z] Γ := by
    filter_upwards [ho.mem_nhds hz] with u hu using (chr_eq hS (half_hdk hu)).1
  have h3 := hC.lift.2 z (hb hz)
  rw [← h2.deriv_eq, h1.deriv] at h3
  exact N53_1Fin.argOf_div h3 (hτ.lift.2 _ (hτ.up (hm hz)))

theorem chr_fld (hf : restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h) :
    restrictField (hCap R) g = coordField (hCap R) (chr τ Γ) (fun z => a z - τ.β (chr τ Γ z)) (chi k) (shift h' (-d)) := by
  have hb := half_big hR
  have hm := chr_maps hC hτ hR hS
  have hd := chr_diff hC hτ hR hS
  have hl := chr_lift hC hτ hR hS
  have ho : ∀ s : ℝ, points (hCap s) = halfDisk s := fun s => IsOpen.interior_eq (QuantumZipper.isOpen_H.inter isOpen_ball)
  have hwin : win (points τ.V) = τ.V := TopologicalSpace.Opens.ext (IsOpen.interior_eq τ.V.isOpen)
  have l1 : hCap R ≤ hCap r := fun z hz => by
    have hz' : z ∈ halfDisk R := by rw [← ho R]; exact hz
    show z ∈ points (hCap r); rw [ho r]; exact hb hz'
  have l2 : hCap r ≤ hWin := fun z hz => by
    have hz' : z ∈ halfDisk r := by rw [← ho r]; exact hz
    exact hz'.1
  have hVH : τ.V ≤ hWin := fun z hz => hτ.up hz
  have hiV : InjOn τ.ψ (points τ.V) := (tube_cont hτ).2.mono (subset_union_left.trans (dom_up hτ))
  have hi1 : InjOn (chr τ Γ) (halfDisk R) := (chr_inj hC hR hS).mono half_hdk
  have e1 : restrictField τ.V (shift h' (-d)) = coordField τ.V τ.ψ τ.β (chi k) (shift h (-d)) := by
    have := fld_low (d := d) hτ hf (B := points τ.V) τ.V.isOpen Subset.rfl
    rwa [hwin] at this
  have e2 : restrictField (hCap R) (coordField (hCap r) Γ a (chi k) (shift h (-d))) = coordField (hCap R) Γ a (chi k) (shift h (-d)) :=
    N21_2.restrictField_pullAdd l1 (by rw [ho]; exact hC.diff) (by rw [ho]; exact hC.inj.mono half_sub)
      (by rw [ho]; exact fun z hz => hC.maps hz) (by rw [ho]; exact continuousOn_const.mul hC.lift.1) _
  have e3 := N14_1.coordField_restrict_ambient (V := hCap R) (M := τ.V) hVH (f := chr τ Γ) (a := fun z => a z - τ.β (chr τ Γ z)) (chi k) (by rw [ho]; exact hd)
    (by rw [ho]; exact hi1) (by rw [ho]; exact hm) (by rw [ho]; exact hl.1) (shift h' (-d))
  rw [← N28_2Fin.restrict_restrict l1 l2, hC.fld, e2, ← e3, e1]
  symm
  refine N14_1.coordField_comp_on (chi k) (hτ.diff.mono hτ.up) hiV (show MapsTo τ.ψ (points τ.V) (points hWin) from fun z hz => hτ.maps (hτ.up hz)) (hτ.lift.1.mono hτ.up) (by rw [ho]; exact hd) (by rw [ho]; exact hi1)
    (by rw [ho]; exact hm) (by rw [ho]; exact hl.1) (fun z hz => ?_) (fun z hz => ?_) _
  · rw [ho] at hz; exact (chr_eq hS (half_hdk hz)).1
  · show τ.β (chr τ Γ z) + (a z - τ.β (chr τ Γ z)) = a z; ring

end

end IGBlueprint.Lib.N72_8Fin.Ttl
