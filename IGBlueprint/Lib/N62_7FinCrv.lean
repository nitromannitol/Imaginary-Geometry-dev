import IGBlueprint.Lib.N59_2FinCurve
import IGBlueprint.Lib.N6_3Cut

/-!
# Node 62.7: curves given by functions on `[0, 1]`

`Clocked F φ`: `φ` is the increasing change of clock from the function `F` to the curve `ofFun F`. `exists_strict`: it exists
if `F` is constant on no interval. `ofFun_reparam`, `map_ofFun`, `part_ofFun`: reparametrization, images and final parts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib

/-- A nondecreasing change of clock of `[0, 1]`. -/
structure Clk (φ : ℝ → ℝ) : Prop where
  mono : MonotoneOn φ (Icc 0 1)
  maps : MapsTo φ (Icc 0 1) (Icc 0 1)
  surj : SurjOn φ (Icc 0 1) (Icc 0 1)

namespace Clk

variable {φ : ℝ → ℝ} (h : Clk φ)
include h

theorem zero : φ 0 = 0 := by
  obtain ⟨u, hu, hu'⟩ := h.surj (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  have h1 := h.mono ⟨le_rfl, zero_le_one⟩ hu hu.1
  rw [hu'] at h1
  exact le_antisymm h1 (h.maps ⟨le_rfl, zero_le_one⟩).1

theorem one : φ 1 = 1 := by
  obtain ⟨u, hu, hu'⟩ := h.surj (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have h1 := h.mono hu ⟨zero_le_one, le_rfl⟩ hu.2
  rw [hu'] at h1
  exact le_antisymm (h.maps ⟨zero_le_one, le_rfl⟩).2 h1

theorem cont : ContinuousOn φ (Icc 0 1) := by
  let ψ : unitInterval → unitInterval := fun u => ⟨φ u, h.maps u.2⟩
  have hm : Monotone ψ := fun u v huv => h.mono u.2 v.2 huv
  have hs : Function.Surjective ψ := fun v => by
    obtain ⟨u, hu, hu'⟩ := h.surj v.2
    exact ⟨⟨u, hu⟩, Subtype.ext hu'⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp (hm.continuous_of_surjective hs))

end Clk

/-- Two functions which differ by a change of clock give the same curve. -/
theorem ofFun_reparam {g f : ℝ → Sph} {φ : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (h : Clk φ)
    (he : ∀ u ∈ Icc (0:ℝ) 1, g (φ u) = f u) : Curve.ofFun f = Curve.ofFun g := by
  let ψ : unitInterval → unitInterval := fun u => ⟨φ u, h.maps u.2⟩
  have hm : Monotone ψ := fun u v huv => h.mono u.2 v.2 huv
  have hψ : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 h.cont).subtype_mk _
  let q : RawCurve := ⟨fun u => g u, continuousOn_iff_continuous_domRestrict.1 hg⟩
  let p : RawCurve := q.comp ⟨ψ, hψ⟩
  rw [N17_2Chart.ofFun_eq (p := p) fun u => he u u.2, N17_2Chart.ofFun_eq (p := q) fun u => rfl]
  exact N6_3.ofRaw_comp_mono hψ hm (Subtype.ext h.zero) (Subtype.ext h.one) fun u => rfl

theorem ofFun_congr {g f : ℝ → Sph} (hg : ContinuousOn g (Icc 0 1)) (he : ∀ u ∈ Icc (0:ℝ) 1, g u = f u) :
    Curve.ofFun f = Curve.ofFun g :=
  ofFun_reparam hg ⟨monotone_id.monotoneOn _, fun _ h => h, fun u h => ⟨u, h, rfl⟩⟩ he

theorem ofFun_run (c : Curve) : Curve.ofFun c.run = c := by
  rw [N17_2Chart.ofFun_eq (p := c.rep) fun u => (N1_2.run_eq_rep c u).symm]
  exact N17_2Chart.ofRaw_rep c

/-- The change of clock of a function. -/
structure Clocked (F : ℝ → Sph) (φ : ℝ → ℝ) : Prop extends Clk φ where
  run : ∀ u ∈ Icc (0:ℝ) 1, (Curve.ofFun F).run (φ u) = F u

theorem exists_clocked {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : ∃ φ, Clocked F φ := by
  obtain ⟨φ, h1, h2, h3, -, h4⟩ := N59_2Fin.exists_clock hF
  exact ⟨φ, ⟨⟨h1, h2, h3⟩, h4⟩⟩

/-- If the function is constant on no interval, the change of clock is strictly increasing. -/
theorem Clocked.strict {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a) : StrictMonoOn φ (Icc 0 1) := by
  intro a ha b hb hab
  refine lt_of_le_of_ne (h.mono ha hb hab.le) fun he => ?_
  obtain ⟨c, hc, h1⟩ := hn a b ha.1 hab hb.2
  have hc' : c ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hc.1, hc.2.trans hb.2⟩
  refine h1 ?_
  rw [← h.run c hc', ← h.run a ha]
  congr 1
  exact le_antisymm (he ▸ h.mono hc' hb hc.2) (h.mono ha hc' hc.1)

theorem Clocked.trace {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) : (Curve.ofFun F).trace = F '' Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surj hr
    exact ⟨u, hu, (h.run u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨φ u, h.maps hu, h.run u hu⟩

theorem Clocked.start {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) : (Curve.ofFun F).start = F 0 := by
  have := h.run 0 ⟨le_rfl, zero_le_one⟩
  rwa [h.zero] at this

theorem Clocked.finish {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) : (Curve.ofFun F).finish = F 1 := by
  have := h.run 1 ⟨zero_le_one, le_rfl⟩
  rwa [h.one] at this

theorem Clocked.simple {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) (hi : InjOn F (Icc 0 1)) : (Curve.ofFun F).Simple := by
  intro r hr r' hr' e
  obtain ⟨u, hu, rfl⟩ := h.surj hr
  obtain ⟨u', hu', rfl⟩ := h.surj hr'
  rw [h.run u hu, h.run u' hu'] at e
  rw [hi hu hu' e]

theorem Clocked.openTrace {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) : (Curve.ofFun F).openTrace ⊆ F '' Ioo 0 1 := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, rfl⟩ := h.surj ⟨hr.1.le, hr.2.le⟩
  refine ⟨u, ⟨?_, ?_⟩, (h.run u hu).symm⟩
  · refine lt_of_le_of_ne hu.1 fun h0 => ?_
    rw [← h0, h.zero] at hr; exact lt_irrefl _ hr.1
  · refine lt_of_le_of_ne hu.2 fun h0 => ?_
    rw [h0, h.one] at hr; exact lt_irrefl _ hr.2

/-- A map is continuous on the image of a segment if it is continuous along the segment. -/
theorem contOn_image {F : ℝ → Sph} {P : SphereMap} (hF : ContinuousOn F (Icc 0 1))
    (h : ContinuousOn (fun s => P (F s)) (Icc 0 1)) : ContinuousOn P (F '' Icc 0 1) := by
  refine continuousOn_iff_isClosed.2 fun S hS => ?_
  obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.1 h S hS
  refine ⟨F '' (C ∩ Icc 0 1), ((isCompact_Icc.inter_left hC).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, u, hu, rfl⟩
    have : u ∈ (fun s => P (F s)) ⁻¹' S ∩ Icc 0 1 := ⟨hq, hu⟩
    rw [hCe] at this
    exact ⟨⟨u, this, rfl⟩, ⟨u, hu, rfl⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    rw [← hCe] at hu
    exact hu.1

/-- The image of a curve given by a function. -/
theorem map_ofFun {F : ℝ → Sph} {P : SphereMap} (hF : ContinuousOn F (Icc 0 1))
    (h : ContinuousOn (fun s => P (F s)) (Icc 0 1)) : (Curve.ofFun F).map P = Curve.ofFun fun s => P (F s) := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  refine (ofFun_reparam (g := P ∘ (Curve.ofFun F).run) (φ := φ) ?_ hφ.toClk fun u hu => ?_).symm
  · have h1 := contOn_image hF h
    rw [← hφ.trace] at h1
    exact h1.comp (N59_2Fin.continuous_run _).continuousOn fun u hu => ⟨u, hu, rfl⟩
  · show P ((Curve.ofFun F).run (φ u)) = _
    rw [hφ.run u hu]

/-- The final part of a curve given by a function. -/
theorem part_ofFun {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) (hs : StrictMonoOn φ (Icc 0 1)) {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) :
    φ τ ∈ Ico (0:ℝ) 1 ∧ (Curve.ofFun F).part (φ τ) 1 = Curve.ofFun fun r => F (τ + (1 - τ) * r) := by
  have hτ' : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
  have h1 : φ τ < 1 := by
    have := hs hτ' ⟨zero_le_one, le_rfl⟩ hτ.2
    rwa [h.one] at this
  have hd : 0 < 1 - φ τ := by linarith
  have hd' : 0 < 1 - τ := by linarith [hτ.2]
  have ha : ∀ r ∈ Icc (0:ℝ) 1, τ + (1 - τ) * r ∈ Icc τ 1 := fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hsub : Icc τ 1 ⊆ Icc 0 1 := Icc_subset_Icc hτ.1 le_rfl
  refine ⟨⟨(h.maps hτ').1, h1⟩, ?_⟩
  refine (ofFun_reparam (g := fun s => (Curve.ofFun F).run (φ τ + (1 - φ τ) * s))
    (φ := fun r => (φ (τ + (1 - τ) * r) - φ τ) / (1 - φ τ)) ?_ ⟨?_, ?_, ?_⟩ fun r hr => ?_).symm
  · exact ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn
  · intro r hr r' hr' hrr
    refine div_le_div_of_nonneg_right ?_ hd.le
    have := h.mono (hsub (ha r hr)) (hsub (ha r' hr')) (by nlinarith)
    linarith
  · intro r hr
    have h2 := h.mono hτ' (hsub (ha r hr)) (ha r hr).1
    have h3 := (h.maps (hsub (ha r hr))).2
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  · intro s hs'
    have h2 : φ τ + (1 - φ τ) * s ∈ Icc (0:ℝ) 1 :=
      ⟨by have := (h.maps hτ').1; nlinarith [hs'.1], by nlinarith [hs'.2]⟩
    obtain ⟨u, hu, hu'⟩ := h.surj h2
    have h3 : τ ≤ u := by
      by_contra hn
      have := hs hu hτ' (not_le.1 hn)
      rw [hu'] at this
      nlinarith [hs'.1]
    refine ⟨(u - τ) / (1 - τ), ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').2 (by linarith [hu.2])⟩, ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hd'.ne', add_sub_cancel, hu', add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact h.run _ (hsub (ha r hr))

theorem part_eq (A : Curve) (τ : ℝ) : A.part τ 1 = Curve.ofFun fun r => A.run (τ + (1 - τ) * r) := rfl

end IGBlueprint.Lib.N62_7Fin
