import IGBlueprint.Lib.N4_5X
import InteractingSLE.Spec.Supplement.BHMeanReal
import InteractingSLE.Spec.Supplement.SB2FinLand
import InteractingSLE.Spec.Supplement.GW2RootI30Mobius
import InteractingSLE.Spec.Supplement.RelTransHull
import InteractingSLE.WangWu.Prop418Side
import InteractingSLE.Foundations.Loewner.RealPoints
import QuantumZipper.Proofs.Thm11.ForwardTamed
import QuantumZipper.Proofs.Zipper.F1Side2
import QuantumZipper.Proofs.RS.GenerationBasic

/-! Node 6.4, interior tips. Landing points of the boundary extension of a
centered Loewner inverse map. A real point lands either on the trace or at
a live real point off the closed hull. Between the tip and the image of a
live positive anchor, live real landings are positive and do not pass the
anchor, and the anchor's image lands back at the anchor. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol)

namespace IGBlueprint.Lib.N6_4

open InteractingSLE

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ}

theorem isCompact_trace (hη : IsLoewnerTrace W η) (ht : 0 ≤ t) : IsCompact (η '' Icc 0 t) :=
  isCompact_Icc.image_of_continuousOn (hη.2.1.mono Icc_subset_Ici_self)

theorem tendsto_bext (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    {x : ℂ} (hx : x ∈ Hbar) :
    Tendsto (fwdMapInv W t) (𝓝[QuantumZipper.H] x) (𝓝 (extendFrom QuantumZipper.H (fwdMapInv W t) x)) :=
  tendsto_extendFrom (hη.hasBdryLimits hW hW0 ht x hx)

/-- **Landing cases.** -/
theorem landing_cases (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (x : ℝ) :
    extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∈ η '' Icc 0 t ∨
      ((extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).im = 0 ∧
        extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∉ closure (fwdHull W t)) := by
  by_cases hcl : extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∈ closure (fwdHull W t)
  · left
    have hxH : (x : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (x : ℂ).im by simp
    haveI : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x
    have hc : extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∈ closure (QuantumZipper.H \ fillH (η '' Icc 0 t)) := by
      refine mem_closure_of_tendsto (tendsto_bext hη hW hW0 ht hxH) ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [← hη.2.2 t ht, ← QuantumZipper.RS.image_fwdMapInv_H hW hW0 ht]
      exact mem_image_of_mem _ hζ
    rw [hη.2.2 t ht] at hcl
    exact Theorem14.SB.FinRel.mem_of_mem_closure_fillH_of_mem_closure_compl
      (isCompact_trace hη ht).isClosed hcl hc
  · exact Or.inr ⟨Supp8.BHMean.im_extendFrom_eq_zero_of_notMem_closure hη hW hW0 ht hcl, hcl⟩

theorem zero_mem_closure_hull (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t) :
    (0 : ℂ) ∈ closure (fwdHull W t) := by
  have h := Theorem14.GW2TipSystem.RootI30.initial_mem_closure_fwdHull hW ht
  rwa [hW0, ofReal_zero] at h

/-- A real landing off the closed hull is a live nonzero real point. -/
theorem landing_live (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t)
    {x : ℝ} (him : (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).im = 0)
    (hcl : extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∉ closure (fwdHull W t)) :
    (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re ≠ 0 ∧
      (((extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re : ℝ) : ℂ) = extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∧
      ∃ v, IsForwardSol W (((extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re : ℝ) : ℂ) t v := by
  have hpe : (((extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re : ℝ) : ℂ) =
      extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) := Complex.ext (by simp) (by simp [him])
  have hre : (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re ≠ 0 := by
    intro h0
    apply hcl
    rw [← hpe, h0, ofReal_zero]
    exact zero_mem_closure_hull hW hW0 ht
  refine ⟨hre, hpe, ?_⟩
  exact Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht.le
    (by rw [hpe]; exact hcl) hre

/-- **Sign of a live real landing.** -/
theorem landing_pos (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t)
    {x : ℝ} (hx : 0 < x) (him : (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).im = 0)
    (hcl : extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∉ closure (fwdHull W t)) :
    0 < (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re := by
  obtain ⟨hre, -, v, hv⟩ := landing_live hη hW hW0 ht him hcl
  have hxe := Supp8.BHMean.eq_fwdMap_of_extendFrom_notMem_closure hη hW hW0 ht.le hcl hre
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht.le, le_rfl⟩] at hxe
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · exfalso
    have h := QuantumZipper.re_neg_isForwardSol_real hW ht.le hv (by rw [hW0]; exact hneg)
      t ⟨ht.le, le_rfl⟩
    linarith
  · exact hpos

/-- **Order of live real landings.** -/
theorem landing_le (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t)
    {x y : ℝ} {vy : ℝ → ℂ} (hvy : IsForwardSol W (y : ℂ) t vy) (hxy : x ≤ (vy t).re)
    (him : (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).im = 0)
    (hcl : extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∉ closure (fwdHull W t)) :
    (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re ≤ y := by
  obtain ⟨hre, -, v, hv⟩ := landing_live hη hW hW0 ht him hcl
  have hxe := Supp8.BHMean.eq_fwdMap_of_extendFrom_notMem_closure hη hW hW0 ht.le hcl hre
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht.le, le_rfl⟩] at hxe
  by_contra hlt
  push_neg at hlt
  have h := QuantumZipper.F1.isForwardSol_lt_of_lt ht.le hlt hvy hv t ⟨ht.le, le_rfl⟩
  linarith

/-- **The anchor lands at itself.** -/
theorem landing_anchor (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    {y : ℝ} {vy : ℝ → ℂ} (hvy : IsForwardSol W (y : ℂ) t vy) :
    extendFrom QuantumZipper.H (fwdMapInv W t) (vy t) = y := by
  have hy : (y : ℂ) ∉ closure (fwdHull W t) :=
    Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hW ht hvy
  haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (y : ℂ), z ∈ QuantumZipper.H \ fwdHull W t := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hy)] with z hz hz'
    exact ⟨hz, fun h => hz' (subset_closure h)⟩
  have hlim := tendsto_fwdMap_of_isForwardSol_real hW hW0 ht hvy
  have hreal : (vy t).im = 0 := QuantumZipper.im_isForwardSol_real hW ht hvy t ⟨ht, le_rfl⟩
  have hvH : vy t ∈ Hbar := show (0 : ℝ) ≤ (vy t).im by rw [hreal]
  have hF := (hη.fiber_hyps hW hW0 ht).2.1 _ hvH
  have hlim' : Tendsto (fwdMap W t) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝[Hbar] (vy t)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, hev.mono fun z hz =>
      show (0 : ℝ) ≤ (fwdMap W t z).im from le_of_lt
        (show (0 : ℝ) < (fwdMap W t z).im from QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht hz)⟩
  have hcomp := hF.tendsto.comp hlim'
  have hid : Tendsto (fun z : ℂ => z) (𝓝[QuantumZipper.H] (y : ℂ))
      (𝓝 (extendFrom QuantumZipper.H (fwdMapInv W t) (vy t))) :=
    hcomp.congr' (hev.mono fun z hz => WangWu.extendFrom_fwdMap hW hW0 ht hz)
  exact tendsto_nhds_unique hid (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- **Landings along the tip-to-anchor interval.** -/
theorem landing_interval (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    (ht : 0 < t) {y : ℝ} {vy : ℝ → ℂ} (hvy : IsForwardSol W (y : ℂ) t vy)
    {x : ℝ} (hx : 0 < x) (hxy : x ≤ (vy t).re) :
    extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∈ η '' Icc 0 t ∨
      ((extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).im = 0 ∧
        extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ) ∉ closure (fwdHull W t) ∧
        0 < (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re ∧
        (extendFrom QuantumZipper.H (fwdMapInv W t) (x : ℂ)).re ≤ y) := by
  rcases landing_cases hη hW hW0 ht.le x with h | ⟨him, hcl⟩
  · exact Or.inl h
  · exact Or.inr ⟨him, hcl, landing_pos hη hW hW0 ht hx him hcl,
      landing_le hη hW hW0 ht hvy hxy him hcl⟩

end IGBlueprint.Lib.N6_4
