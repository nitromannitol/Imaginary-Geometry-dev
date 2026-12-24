import IGBlueprint.Lib.N78_MzqRel
import IGBlueprint.Lib.N78_MwcLft
import IGBlueprint.Lib.N22_1CurveParts

/-!
# Node 78.1, `SeenStep`: coded paths from functions on the unit interval

`lft_of`: a function `ζ` in the closed strip, on the clock of a path `f`, gives a coded path with `Lft`. `strict_of`: a clock is strictly increasing if the path is
simple and in the open half plane at a dense set of times, and the reading is injective there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_CcdFin (Pth pj)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut}

/-- The coded path of a function. -/
def mkP (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1)) : Pth := ⟨fun t => f t, hf.comp_continuous continuous_subtype_val Subtype.prop⟩

theorem mkP_pj {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : mkP f hf (pj t) = f t := by
  show f (pj t : ℝ) = f t
  rw [show pj t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht]

theorem crv_mkP {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) : crv (mkP f hf) = Curve.ofFun (pt ∘ f) := by
  rw [crv_eq]
  exact N1_2.ofFun_congr fun t ht => congrArg pt (mkP_pj hf ht)

theorem crv_const (β : Pth) (h : ∀ t, β t = β 0) : crv β = Curve.const (pt (β 0)) := by
  rw [crv_eq]
  exact N1_2.ofFun_congr fun t _ => congrArg pt (h _)

/-- **A coded path from a function on another clock.** -/
theorem lft_of {f : ℝ → Sph} {ζ : ℝ → ℂ} (hζ : ContinuousOn ζ (Icc 0 1)) {ψ : ℝ → ℝ} (p1 : StrictMonoOn ψ (Icc 0 1)) (p2 : ContinuousOn ψ (Icc 0 1))
    (p3 : MapsTo ψ (Icc 0 1) (Icc 0 1)) (p4 : ψ 0 = 0) (p5 : ψ 1 = 1) (hr : ∀ t ∈ Icc (0:ℝ) 1, I.logPoint (ζ (ψ t)) = f t)
    (hs : ∀ u ∈ Icc (0:ℝ) 1, (ζ u).re ∈ Icc 0 I.modulus) (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ u ∈ Ioo a b, (ζ u).re ∈ Ioo 0 I.modulus) :
    ∃ β : Pth, Lft I f β ∧ β 0 = ζ 0 ∧ β 1 = ζ 1 ∧ crv β = Curve.ofFun (pt ∘ ζ) := by
  have hc : ContinuousOn (ζ ∘ ψ) (Icc 0 1) := hζ.comp p2 p3
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨mkP (ζ ∘ ψ) hc, ⟨fun t => ?_, fun t => hr t t.2, fun a b h0 hab h1 => ?_⟩, ?_, ?_, ?_⟩
  · have h := hs _ (p3 t.2)
    exact max_le (by show -(ζ (ψ t)).re ≤ 0; linarith [h.1]) (by show (ζ (ψ t)).re - _ ≤ 0; linarith [h.2])
  · have a0 : (a:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast h0, by exact_mod_cast hab.le.trans h1⟩
    have b0 : (b:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast h0.trans hab.le, by exact_mod_cast h1⟩
    have hab' : (a:ℝ) < b := by exact_mod_cast hab
    obtain ⟨u, hu, h2⟩ := hd _ _ (p3 a0).1 (p1 a0 b0 hab') (p3 b0).2
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Ioo hab'.le (p2.mono (Icc_subset_Icc a0.1 b0.2)) hu
    have cp : Continuous fun t : ℝ => (mkP (ζ ∘ ψ) hc (pj t)).re := Complex.continuous_re.comp ((mkP (ζ ∘ ψ) hc).continuous.comp continuous_projIcc)
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨a0.1.trans hv.1.le, hv.2.le.trans b0.2⟩
    have ho : IsOpen (((fun t : ℝ => (mkP (ζ ∘ ψ) hc (pj t)).re) ⁻¹' Ioo 0 I.modulus) ∩ Ioo (a:ℝ) b) := (isOpen_Ioo.preimage cp).inter isOpen_Ioo
    have hv' : v ∈ ((fun t : ℝ => (mkP (ζ ∘ ψ) hc (pj t)).re) ⁻¹' Ioo 0 I.modulus) ∩ Ioo (a:ℝ) b := by
      refine ⟨?_, hv⟩
      show (mkP (ζ ∘ ψ) hc (pj v)).re ∈ Ioo 0 I.modulus
      rw [mkP_pj hc hvI]; exact h2
    obtain ⟨q, ht⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨v, hv'⟩
    exact ⟨q, ⟨by exact_mod_cast ht.2.1, by exact_mod_cast ht.2.2⟩, ht.1.1, ht.1.2⟩
  · show ζ (ψ 0) = _; rw [p4]
  · show ζ (ψ 1) = _; rw [p5]
  · rw [crv_mkP]
    exact StrongMarkov.ofFun_comp' (F := pt ∘ ζ) (OnePoint.continuous_coe.comp_continuousOn hζ) p3 p2 p1.monotoneOn p4 p5

/-- **The rest, from a function on another clock.** -/
theorem rest_of (hI : I.marked) {g : Sph → Sph} {Y : Curve} {ζ : ℝ → ℂ} (hζ : ContinuousOn ζ (Icc 0 1)) {ψ : ℝ → ℝ} (p1 : StrictMonoOn ψ (Icc 0 1))
    (p2 : ContinuousOn ψ (Icc 0 1)) (p3 : MapsTo ψ (Icc 0 1) (Icc 0 1)) (p4 : ψ 0 = 0) (p5 : ψ 1 = 1)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, I.logPoint (ζ (ψ t)) = g (Y.run t))
    (hs : ∀ u ∈ Icc (0:ℝ) 1, (ζ u).re ∈ Icc 0 I.modulus) (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ u ∈ Ioo a b, (ζ u).re ∈ Ioo 0 I.modulus) :
    Rest g (((I, pt (ζ 0)), Y), Curve.ofFun (pt ∘ ζ)) := by
  obtain ⟨β, h1, h2, -, h4⟩ := lft_of (f := fun t => g (Y.run t)) hζ p1 p2 p3 p4 p5 hr hs hd
  exact ⟨β, ⟨hI, h1⟩, congrArg pt h2, h4.symm⟩

/-- **A strict clock.** -/
theorem strict_of {γ : ℝ → Sph} {F : Sph → Sph} {f : ℝ → Sph} {φ : ℝ → ℝ} (hm : MonotoneOn φ (Icc 0 1)) (hi : InjOn γ (Ico 0 1))
    (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, γ t ∈ half) (hF : InjOn F half) (hr : ∀ t ∈ Icc (0:ℝ) 1, F (γ t) = f (φ t)) :
    StrictMonoOn φ (Icc 0 1) := by
  intro a ha b hb hab
  refine (hm ha hb hab.le).lt_of_ne fun e => ?_
  obtain ⟨u, hu, hu'⟩ := hd a b ha.1 hab hb.2
  obtain ⟨v, hv, hv'⟩ := hd u b (ha.1.trans hu.1.le) hu.2 hb.2
  have uI : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1.le, hu.2.le.trans hb.2⟩
  have vI : v ∈ Icc (0:ℝ) 1 := ⟨uI.1.trans hv.1.le, hv.2.le.trans hb.2⟩
  have c : ∀ w ∈ Icc (0:ℝ) 1, a ≤ w → w ≤ b → φ w = φ a := fun w hw h1 h2 => le_antisymm ((hm hw hb h2).trans e.ge) (hm ha hw h1)
  have h1 : γ u = γ v := hF hu' hv' (by rw [hr u uI, hr v vI, c u uI hu.1.le hu.2.le, c v vI (hu.1.trans hv.1).le hv.2.le])
  exact hv.1.ne (hi ⟨uI.1, hu.2.trans_le hb.2⟩ ⟨vI.1, hv.2.trans_le hb.2⟩ h1)

end IGBlueprint.Lib.N78_Mzq
