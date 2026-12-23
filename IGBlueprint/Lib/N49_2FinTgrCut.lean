import IGBlueprint.Lib.N49_2FinSml
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 49.2, step `CutField`: the fields in the domains of the cuts determine the field

`field_congr`: the field of a cut depends only on the driver and the mark. `pull_det`: the coordinate change by a chart determines the field on
the image of the chart. `cutField`: the images exhaust the half-plane (`smallStep`), and a test has compact support.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cu ff tot openH)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The field of a cut depends only on the driver and the mark. -/
theorem field_congr {q : ℂ} {r r' : Radial} {i : ℕ} (hW : r.W = r'.W) (hV : r.V i = r'.V i) (t : ℝ≥0) (K : ℝ) (g : HField) :
    (⟨q, r, i, t⟩ : OneCut).field K g = (⟨q, r', i, t⟩ : OneCut).field K g := by
  obtain ⟨W, V, l⟩ := r
  obtain ⟨W', V', l'⟩ := r'
  obtain rfl : W = W' := hW
  have h1 : V i = V' i := hV
  have h2 : (⟨q, ⟨W, V, l⟩, i, t⟩ : OneCut).α = (⟨q, ⟨W, V', l'⟩, i, t⟩ : OneCut).α := funext fun z => by
    simp only [OneCut.α, OneCut.v, OneCut.gap, OneCut.V, OneCut.W, h1]
  simp only [OneCut.field, OneCut.F, h2, OneCut.v, OneCut.gap, OneCut.V, OneCut.W, Radial.rechart, Radial.inv, h1]

/-- **The coordinate change by a chart determines the field on the image.** -/
theorem pull_det {φ : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hm : MapsTo φ H H) (hb : ContinuousOn b H)
    {g g' : HField} (h : pullAdd hWin φ b g = pullAdd hWin φ b g') (ψ : HTest) (hψ : tsupport ψ ⊆ φ '' H) : g ψ = g' ψ := by
  have hc : IsConformalBijection φ H (φ '' H) := ⟨hd, hi.bijOn_image⟩
  let O : Window := ⟨φ '' H, SmallGammaGeodesics.CC.isOpen_image_conf openH hd hi⟩
  have hO : O ≤ hWin := image_subset_iff.2 hm
  obtain ⟨e1, e2⟩ := InteractingSLE.isConformalBijection_invFunOn openH hc
  set e := Function.invFunOn φ H
  have k : ∀ x : HField, pullAdd O e (fun z => -b (e z)) (pullAdd hWin φ b x) = restrictField O x := fun x => by
    have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O) hd hi hm hb (g := e) (b := fun z => -b (e z)) e1 e2.injOn e2.mapsTo
      (hb.comp e1.continuousOn e2.mapsTo).neg x
    rw [h1, ← N21_2.pullAdd_id_restrict hO]
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z _ => ?_) x
    · exact Function.invFunOn_eq (s := H) (f := φ) hz
    · simp
  have h2 : restrictField O g = restrictField O g' := by rw [← k, ← k, h]
  let χ : Test O := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
  have h3 : asTest hWin χ = ψ := DFunLike.ext _ _ fun z => N4_7.asTest_apply hO χ z
  have h4 := congrArg (fun k : Fld O => k χ) h2
  simp only [N2_3R.restrictField_apply hO, h3] at h4
  exact h4

/-- **The step `CutField`.** -/
theorem cutField : CutField := by
  intro K s q r r' g g' hq F _ hW hV T hT h
  refine N25_2.fld_ext fun ψ => ?_
  have hK : IsCompact (pt '' tsupport ψ) := ψ.hasCompactSupport.isCompact.image OnePoint.continuous_coe
  have h0 : pt 0 ∈ (pt '' tsupport ψ)ᶜ := by
    rintro ⟨z, hz, e⟩
    have h1 : z ∈ H := ψ.tsupport_subset hz
    rw [OnePoint.coe_injective e] at h1
    exact lt_irrefl (0:ℝ) h1
  obtain ⟨n, hn⟩ := ((smallStep s q r hq F T hT).1 _ (hK.isClosed.isOpen_compl.mem_nhds h0)).exists
  obtain ⟨hs, hf⟩ := h n
  rw [← field_congr hW hV] at hf
  have C := F.cu hq hs
  rw [C.field_eq, C.field_eq] at hf
  refine pull_det C.ff_diff C.ff_inj (fun z hz => C.ff_mem hz) (continuousOn_const.mul C.tot_cont) hf ψ fun z hz => ?_
  have hzH : z ∈ H := ψ.tsupport_subset hz
  have h1 : pt z ∈ (⟨q, r, ix s, T n⟩ : OneCut).U := by
    by_contra h'
    exact hn ⟨⟨z, hzH, rfl⟩, h'⟩ ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := C.f_image.surjOn h1
  rw [C.f_pt hw] at e
  exact ⟨w, hw, OnePoint.coe_injective e⟩

end IGBlueprint.Lib.N49_2Fin
