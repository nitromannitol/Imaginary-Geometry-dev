import IGBlueprint.Lib.N78_MyiFlw
import IGBlueprint.Lib.N78_MyiCel
import IGBlueprint.Lib.N78_MueTxt
import IGBlueprint.Lib.N78_MueFrm
import IGBlueprint.Lib.N78_MuaEnd
import IGBlueprint.Lib.N31_5FinCoE

/-!
# Node 78.1, `pair_agree_boundary`: the growth of the mean (`GrowStep`)

The image of a univalent map `φ : H → room I X` is connected, so the held value along it is the formula of ONE record or has no value at all
(`N78_Mue.held_form`), and the correction is 0 or read in ONE chamber (`corr_form`). In the chart of a chamber `φ` becomes a univalent map `H → H`:
the mean of the word is bounded, the turn is the difference of the arguments of two univalent maps, the mean of the flow and the height in the strip
are Lipschitz in the scale of the boundary (`N78_MyiFlw`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myi

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N79_1PosSta (E inv inv_spec inv_diff chart_pt chart_diff chart_inj)
open IGBlueprint.Lib.N79_1Rul.Rai (look)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {φ : ℂ → ℂ}

theorem deck_inj (k : ℤ) : Function.Injective (deck k) := fun a b h => by simpa [deck] using h

theorem deck_diff (k : ℤ) : Differentiable ℂ (deck k) := by unfold deck; fun_prop

/-- **The map in the chart of a region.** -/
theorem in_chart {f : SphereMap} {U : Set ℂ} {x y : Sph} (hf : ChordChart f (pt '' U) x y) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H)
    {k : ℤ} (hU : ∀ z ∈ H, deck k (φ z) ∈ U) :
    DifferentiableOn ℂ (fun z => inv f (deck k (φ z))) H ∧ InjOn (fun z => inv f (deck k (φ z))) H ∧
      ∀ z ∈ H, inv f (deck k (φ z)) ∈ H ∧ localCoord f (inv f (deck k (φ z))) = deck k (φ z) := by
  refine ⟨(inv_diff hf).comp ((deck_diff k).comp_differentiableOn hd) hU, fun a ha b hb h => ?_, fun z hz => inv_spec hf (hU z hz)⟩
  have h1 := congrArg (localCoord f) h
  simp only at h1
  rw [(inv_spec hf (hU a ha)).2, (inv_spec hf (hU b hb)).2] at h1
  exact hi ha hb (deck_inj k h1)

/-- **The turn of a chart in a univalent map.** -/
theorem turn_bound {f : SphereMap} {U : Set ℂ} {x y : Sph} (hf : ChordChart f (pt '' U) x y) {τ : ℂ → ℝ} (hτ : Lift H (localCoord f) τ)
    (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) {k : ℤ} (hU : ∀ z ∈ H, deck k (φ z) ∈ U) (r : ℝ) :
    chartBound (fun z => τ (inv f (deck k (φ z)))) r := by
  obtain ⟨g1, g2, g3⟩ := in_chart hf hd hi hU
  set g : ℂ → ℂ := fun z => inv f (deck k (φ z)) with hg
  obtain ⟨β, hβ⟩ := N31_5Fin.Com.exists_lift_H g1 g2
  have h1 := N6_4Fin.lift_comp QuantumZipper.isOpen_H (chart_diff hf) g1 (fun z hz => (g3 z hz).1) hτ hβ
  have h2 : ∀ {F : ℂ → ℂ} {α : ℂ → ℝ}, DifferentiableOn ℂ F H → InjOn F H → Lift H F α → chartBound α r := fun a b c =>
    winding_bound ⟨a, b.bijOn_image⟩ c r
  have h3 := h2 ((chart_diff hf).comp g1 fun z hz => (g3 z hz).1) ((chart_inj hf).comp g2 fun z hz => (g3 z hz).1) h1
  have h4 := chartBound_add h3 (chartBound_smul (h2 g1 g2 hβ) (-1))
  have e : (fun z => τ (g z)) = fun z => τ (g z) + β z + -1 * β z := by funext z; ring
  rw [e]; exact h4

/-- **The height in the strip.** -/
theorem ext_bound (hI : I.marked) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hm : MapsTo φ H I.openStrip) (k : ℤ) (r : ℝ) :
    chartBound (fun z => I.edgeExt (deck k (φ z))) r := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨C, hC⟩ := N78_Mua.ext_near hI
  have h1 := scl_bound hM.le im_scl hd hi hm r
  have h2 : chartBound (fun z => if z ∈ H then I.edgeExt (φ z) - (φ z).im else 0) r := by
    refine chartBound_bdd (C := C) fun z hz => ?_
    rw [ite_eq_left hz]; exact hC _ (hm hz).2
  have h3 : chartBound (fun _ => fullTurn * k) r := chartBound_bdd (C := |fullTurn * k|) fun _ _ => le_rfl
  intro u hu
  obtain ⟨K, hK, h⟩ := chartBound_add (chartBound_add h2 h1) h3 u hu
  refine ⟨K, hK, fun z hz => ?_⟩
  have h4 := h z hz
  beta_reduce at h4 ⊢
  rw [ite_eq_left hz.1, sub_add_cancel] at h4
  rwa [N78_Mua.ext_deck k hI]

theorem bound_congr {f g : ℂ → ℝ} {r : ℝ} (hf : chartBound f r) (h : ∀ z ∈ H, g z = f z) : chartBound g r := fun u hu => by
  obtain ⟨C, hC, h1⟩ := hf u hu
  exact ⟨C, hC, fun z hz => by rw [h z hz.1]; exact h1 z hz⟩

/-- **The held value grows at most like a logarithm.** -/
theorem held_grow (hU : ValueUnique p I A second) (hI : I.marked) (hA : HeldPath I A second) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H)
    (hm : MapsTo φ H I.openStrip) (hoff : ∀ z ∈ H, I.logPoint (φ z) ∉ inRegion I A) (r : ℝ) :
    chartBound (fun z => heldValue p I A second (E I (φ z))) r := by
  by_cases h : ∃ z ∈ H, ∃ y, HeldValueAt p I A second (E I (φ z)) y
  swap
  · refine chartBound_bdd (C := |none'|) fun z hz => ?_
    rw [held_none fun h1 => h ⟨z, hz, h1⟩]
  obtain ⟨z₀, hz₀, y, hy⟩ := h
  obtain ⟨D, v, c, τ, hR, ζ, hζ, w, h1, h2, -⟩ := held_iff.1 hy
  have hw : pt w ∈ D.U := by
    rw [h1, (chart_pt hR.chart hζ).2]; exact (chart_pt hR.chart hζ).1
  have hN : IsPreconnected (φ '' H) := (convex_halfSpace_im_gt 0).isPreconnected.image _ hd.continuousOn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w = deck k (φ z₀) := by
    obtain ⟨k, hk⟩ := (N79_1PosSta.map_facts hI).2.1 _ (hm hz₀) w (hR.strip hw) h2.symm
    exact ⟨k, by rw [hk]; simp only [deck, fullTurn]; push_cast; ring⟩
  have key := held_form hU hI hA hR hN (by rintro _ ⟨z, hz, rfl⟩; exact hm hz) (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz)
    (mem_image_of_mem φ hz₀) (hk ▸ hw)
  have hin : ∀ z ∈ H, deck k (φ z) ∈ pt ⁻¹' D.U := fun z hz => (key _ (mem_image_of_mem φ hz)).1
  have g3 := (in_chart hR.chart hd hi hin).2.2
  obtain ⟨C, hC⟩ := word_bdd p.q v
  have b1 : chartBound (fun z => v.mean p.q (inv D.chart (deck k (φ z)))) r := chartBound_bdd (C := C) fun z hz => hC _ (g3 z hz).1
  have b2 := chartBound_smul (turn_bound hR.chart hR.lift hd hi hin r) (chi p.q)
  have b3 : chartBound (fun _ => -c) r := chartBound_bdd (C := |(-c)|) fun _ _ => le_rfl
  have b4 := chartBound_smul (ext_bound hI hd hi hm k r) (AnnularCut.γ p)
  refine bound_congr (chartBound_add (chartBound_add (chartBound_add b1 b2) b3) b4) fun z hz => ?_
  rw [(key _ (mem_image_of_mem φ hz)).2]
  unfold form; ring

/-- **The correction grows at most like a logarithm.** -/
theorem corr_grow (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H)
    (hm : MapsTo φ H I.openStrip) (hoff : ∀ z ∈ H, I.logPoint (φ z) ∉ inRegion I A) (hoffB : ∀ z ∈ H, I.logPoint (φ z) ∉ inRegion I B)
    (r : ℝ) : chartBound (fun z => cellCorr p I A second B (E I (φ z))) r := by
  have hN : IsPreconnected (φ '' H) := (convex_halfSpace_im_gt 0).isPreconnected.image _ hd.continuousOn
  have hz₀ : Complex.I ∈ H := show 0 < Complex.I.im by simp
  rcases corr_form (p := p) hI o hN (by rintro _ ⟨z, hz, rfl⟩; exact hm hz) (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz)
    (mem_image_of_mem φ hz₀) with ⟨-, h⟩ | ⟨D, hD, -, k, h⟩
  · refine chartBound_bdd (C := 0) fun z hz => ?_
    rw [h _ (mem_image_of_mem φ hz), abs_zero]
  have hin : ∀ z ∈ H, deck k (φ z) ∈ pt ⁻¹' D.U := fun z hz => (h _ (mem_image_of_mem φ hz)).1
  have hC := N78_Mub.cham_chart hD
  obtain ⟨g1, g2, g3⟩ := in_chart hC hd hi hin
  obtain ⟨s1, s2⟩ := cell_all hI o hD
  have b1 := flow_bound p.q (Classical.epsilon (ChamberWord p I A second D)) s1 g1 g2 (fun z hz => s2 _ (hin z hz) fun h1 =>
    hoffB z hz ⟨_, h1, I.logPoint_deck k (φ z)⟩) r
  obtain ⟨C, hC'⟩ := word_bdd p.q (Classical.epsilon (ChamberWord p I A second D))
  have b2 := chartBound_smul (chartBound_bdd (r := r) (C := C) fun z hz => hC' _ (g3 z hz).1) (-1)
  refine bound_congr (chartBound_add b1 b2) fun z hz => ?_
  rw [(h _ (mem_image_of_mem φ hz)).2]; ring

/-- **`GrowStep`**: the mean read from either path grows at most like a logarithm in every univalent map into the strip off both paths. -/
theorem growStep : N78_Mue.GrowStep := by
  intro p hp I hI X o _ j φ hd hi hm r
  have hA := held_pr o j
  have o' : I.ordered (if (!j) then (pr X j, pr X (!j)) else (pr X (!j), pr X j)) := by cases j <;> exact o
  have hs : MapsTo φ H I.openStrip := fun z hz => (hm hz).1
  have off : ∀ z ∈ H, ∀ i : Bool, I.logPoint (φ z) ∉ inRegion I (pr X i) := fun z hz i h => by
    refine (hm hz).2.2 ?_
    rw [N78_Mub.read_E hI (hs hz)] at h
    cases i; exacts [Or.inl h, Or.inr h]
  exact chartBound_add (held_grow (N78_Mua.heldUnique hp I hI _ _ hA) hI hA hd hi hs (fun z hz => off z hz j) r)
    (corr_grow hI o' hd hi hs (fun z hz => off z hz j) (fun z hz => off z hz (!j)) r)

end IGBlueprint.Lib.N78_Myi
