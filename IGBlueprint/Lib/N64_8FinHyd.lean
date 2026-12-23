import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N48_3FinCur
import IGBlueprint.Lib.N1_1Step1

/-!
# Node 64.8: the hydrodynamic chart in coordinates

`f_eq`: the chart `x.f t` of the exterior is the continuous extension of the inverse of the mapping-out function of the filling.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.YuanCharacterisation (invExt IsBdryExt exists_isBdryExt_invExt)
open IGBlueprint.Lib.N9_4Fin (mem_shut)

/-- The path on the real line. -/
def gm (x : HalfPath) (t : ℝ) : ℂ := x.η t.toNNReal
/-- The chart in coordinates. -/
def fx (x : HalfPath) (t : ℝ≥0) : ℂ → ℂ := invExt (fillH (x.track t))

variable {x : HalfPath}

theorem gm_image (t : ℝ≥0) : gm x '' Icc 0 (t:ℝ) = x.track t := by
  ext z; constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.coe_nonneg, hs.2⟩, by unfold gm; rw [Real.toNNReal_coe]⟩

theorem gm_cont (hx : x.valid) : Continuous (gm x) := hx.1.comp continuous_real_toNNReal
theorem gm_zero (hx : x.valid) : gm x 0 = 0 := by unfold gm; rw [Real.toNNReal_zero]; exact hx.2.1
theorem gm_im (hx : x.valid) (t : ℝ) : 0 ≤ (gm x t).im := hx.2.2.1 _

theorem f_spec (hx : x.valid) (t : ℝ≥0) : IsBdryExt (fillH (x.track t)) (ConformalImage.mapOut (fillH (x.track t))) (fx x t) := by
  obtain ⟨F, hF, -, he⟩ := exists_isBdryExt_invExt t.coe_nonneg (gm_cont hx).continuousOn (fun s _ => gm_im hx s) (gm_zero hx)
  rw [gm_image] at hF he
  have hr : ∀ y : ℝ, (y : ℂ) ∈ QuantumZipper.Hbar := IsBdryExt.ofReal_mem_Hbar
  have hH : QuantumZipper.H ⊆ QuantumZipper.Hbar := QuantumZipper.H_subset_Hbar
  refine ⟨hF.hull, hF.isMapOut, fun w hw => ?_, hF.differentiableOn.congr fun w hw => he (hH hw), hF.continuousOn.congr he, fun y => ?_, ?_⟩
  · unfold fx; rw [he (hH hw)]; exact hF.mem w hw
  · unfold fx; rw [he (hr y)]; exact hF.frontier_mem y
  · obtain ⟨M, hM⟩ := hF.bdd
    exact ⟨M, fun w hw => by unfold fx; rw [he hw]; exact hM w hw⟩

theorem ext_eq (hx : x.valid) (t : ℝ≥0) : x.exterior t = H \ fillH (x.track t) := by
  unfold HalfPath.exterior; exact Hydro.diff_epsilon_isFilling (N48_3Fin.track_compact hx t)

theorem hydro_of (hx : x.valid) (t : ℝ≥0) : Hydro.IsHydro (QuantumZipper.H \ fillH (x.track t)) (x.cap t) (x.f t) := by
  have := (n29_3 _ hx).1 t
  unfold HalfPath.hydro at this
  rw [ext_eq hx] at this; exact this

theorem f_pole (hx : x.valid) (t : ℝ≥0) : x.f t pole = pole := (hydro_of hx t).2.1

/-- **The chart in coordinates.** -/
theorem f_eq (hx : x.valid) (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : x.f t (pt z) = pt (fx x t z) := by
  have hs := f_spec hx t
  have hh := hydro_of hx t
  have key : ∀ w ∈ H, x.f t (pt w) = pt (fx x t w) := fun w hw => by
    obtain ⟨p, hp, e⟩ := hh.1.1.2.2.1.mapsTo (show pt w ∈ half from ⟨w, hw, rfl⟩)
    have h1 := (Hydro.isHydro_unique hs.hull rfl hh).2 _ hs.isMapOut w hw
    rw [Hydro.localCoord_pt e.symm] at h1
    have h2 := hs.mem w hw
    rw [← e, hs.isMapOut.1.2.injOn hp h2.1 (h1.trans h2.2.symm)]
  have hcl : z ∈ closure H := by rw [show closure H = QuantumZipper.Hbar from InteractingSLE.closure_H]; exact hz
  have hne : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (fun w => x.f t (pt w)) (𝓝[H] z) (𝓝 (x.f t (pt z))) := by
    have h2 := hh.1.2 (pt z) (mem_shut.2 hz)
    refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mem_shut.2 (le_of_lt hw)
  have h3 : Tendsto (fun w => pt (fx x t w)) (𝓝[H] z) (𝓝 (pt (fx x t z))) :=
    (OnePoint.continuous_coe.tendsto _).comp ((hs.continuousOn z hz).mono QuantumZipper.H_subset_Hbar)
  exact tendsto_nhds_unique h1 (h3.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (key w hw).symm))

theorem fx_im (hx : x.valid) (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (fx x t z).im := by
  have h1 : fx x t z ∈ closure (fx x t '' H) :=
    ((f_spec hx t).continuousOn z hz |>.mono QuantumZipper.H_subset_Hbar).mem_closure_image (by
      rw [show closure QuantumZipper.H = QuantumZipper.Hbar from InteractingSLE.closure_H]; exact hz)
  refine closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_im) h1
  rintro _ ⟨w, hw, rfl⟩
  exact (show (0:ℝ) < _ from ((f_spec hx t).mem w hw).1.1).le

theorem fx_image (hx : x.valid) (t : ℝ≥0) : fx x t '' H = H \ fillH (x.track t) := by
  have hs := f_spec hx t
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact (hs.mem w hw).1
  · intro hz
    have h1 := hs.isMapOut.1.2.mapsTo hz
    exact ⟨_, h1, hs.isMapOut.1.2.injOn (hs.mem _ h1).1 hz (hs.mem _ h1).2⟩

theorem fx_open (hx : x.valid) (t : ℝ≥0) : IsOpen (fx x t '' H) := by
  rw [fx_image hx]; exact (f_spec hx t).hull.isOpen

theorem fx_real (hx : x.valid) (t : ℝ≥0) (y : ℝ) : fx x t y ∉ fx x t '' H := by
  have h1 := (f_spec hx t).frontier_mem y
  rw [fx_image hx]
  rw [(f_spec hx t).hull.isOpen.frontier_eq] at h1
  exact h1.2

end IGBlueprint.Lib.N64_8Fin
