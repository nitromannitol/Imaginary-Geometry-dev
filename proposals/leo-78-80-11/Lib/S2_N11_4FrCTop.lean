import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.S2_N11_4CutGeom
import IGBlueprint.Lib.N14_1FinTrcInnDom

/-!
# Node 11.4, `ChartStep`: topology

* `punct_local`: a connected set stays connected without a point near which it is a connected set without that point.
* `pull`: an arc in the image of the closed half plane, over which the map is one to one and the preimages lie on the line, is drawn by a continuous
  one-to-one function on the line.
* `wall_punct`: the cut of the alternative domain stays connected without a point `F (r₀, y)`, `|y| < 8/5`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrC

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

theorem punct_local {X : Type*} [TopologicalSpace X] [T1Space X] {A N V : Set X} {p : X} (hA : IsPreconnected A) (hp : p ∈ A)
    (hV : V ∈ 𝓝 p) (hN : IsPreconnected N) (hNA : N ⊆ A \ {p}) (hVN : V ∩ (A \ {p}) ⊆ N) : IsPreconnected (A \ {p}) := by
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → A \ {p} ⊆ u ∪ v → A \ {p} ∩ (u ∩ v) = ∅ → N ⊆ u → A \ {p} ⊆ u := by
    intro u v hu hv hs hd hNu
    have h := isPreconnected_iff_subset_of_disjoint.1 hA (u ∪ interior V) (v ∩ {p}ᶜ) (hu.union isOpen_interior)
      (hv.inter isOpen_compl_singleton) (fun x hx => ?_) ?_
    · rcases h with h | h
      · intro x hx
        rcases h hx.1 with k | k
        · exact k
        · exact hNu (hVN ⟨interior_subset k, hx⟩)
      · exact absurd rfl (h hp).2
    · by_cases e : x = p
      · exact Or.inl (Or.inr (e ▸ mem_interior_iff_mem_nhds.2 hV))
      · rcases hs ⟨hx, e⟩ with k | k
        · exact Or.inl (Or.inl k)
        · exact Or.inr ⟨k, e⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro x ⟨hx, h1, h2, h3⟩
      have h4 : x ∈ u := by
        rcases h1 with k | k
        · exact k
        · exact hNu (hVN ⟨interior_subset k, hx, h3⟩)
      exact notMem_empty x (hd ▸ ⟨⟨hx, h3⟩, h4, h2⟩)
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hs hd => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 hN u v hu hv (hNA.trans hs)
    (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hNA)) with h | h
  · exact Or.inl (key u v hu hv hs hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

/-- A point of the closed half plane which is not inside is on the line. -/
theorem on_line {u : Sph} (h : u ∈ closure half) (hn : u ∉ half) : u = pole ∨ ∃ x : ℝ, u = realPt x := by
  induction u using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    have h0 : 0 ≤ z.im := im_nonneg_of_mem_closure_half h
    have h1 : ¬ 0 < z.im := fun k => hn ⟨z, k, rfl⟩
    have h2 : z.im = 0 := le_antisymm (not_lt.1 h1) h0
    exact Or.inr ⟨z.re, congrArg pt (Complex.ext rfl h2)⟩

theorem line_off (x : ℝ) : realPt x ∉ half := by
  rintro ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl _ (show ((x : ℂ)).im > 0 from hw)

theorem line_cl (x : ℝ) : realPt x ∈ closure half := N2_9.realPt_mem_closure_half x

theorem pole_off : pole ∉ half := by
  rintro ⟨w, -, e⟩
  exact OnePoint.coe_ne_infty w e

/-- **An arc over which a map of the closed half plane is one to one, pulled back to the line.** -/
theorem pull {f : SphereMap} (hf : ContinuousOn f (closure half)) {I : Set ℝ} {γ : ℝ → Sph} (hγ : ContinuousOn γ I) (hi : InjOn γ I)
    (hex : ∀ t ∈ I, ∃ u ∈ closure half, u ∉ half ∧ u ≠ pole ∧ f u = γ t)
    (huq : ∀ t ∈ I, ∀ u ∈ closure half, ∀ v ∈ closure half, f u = γ t → f v = γ t → v = u) :
    ∃ g : ℝ → ℝ, ContinuousOn g I ∧ InjOn g I ∧ ∀ t ∈ I, f (realPt (g t)) = γ t := by
  have h1 : ∀ t, ∃ x : ℝ, t ∈ I → f (realPt x) = γ t := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨u, hu, hn, hp, e⟩ := hex t ht
      obtain ⟨x, rfl⟩ := (on_line hu hn).resolve_left hp
      exact ⟨x, fun _ => e⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose g hg using h1
  refine ⟨g, fun t ht => ?_, fun s hs t ht e => hi hs ht (by rw [← hg s hs, ← hg t ht, e]), hg⟩
  have hT : Tendsto (fun s => realPt (g s)) (𝓝[I] t) (𝓝 (realPt (g t))) := by
    refine isClosed_closure.isCompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun s => line_cl _) ?_
    intro y hy hc
    have h2 : MapClusterPt (f y) (𝓝[I] t) (f ∘ fun s => realPt (g s)) := by
      refine MapClusterPt.tendsto_comp' ?_ hc
      refine (hf y hy).mono_left (inf_le_inf_left _ ?_)
      exact tendsto_principal.2 (Eventually.of_forall fun s => line_cl _)
    have h3 : Tendsto (f ∘ fun s => realPt (g s)) (𝓝[I] t) (𝓝 (γ t)) := by
      refine (hγ t ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hg s hs).symm
    have h4 : f y = γ t := by
      have : (𝓝 (f y) ⊓ 𝓝 (γ t)).NeBot := ClusterPt.mono h2 h3
      exact eq_of_nhds_neBot this
    exact huq t ht _ (line_cl _) y hy (hg t ht) h4
  have h5 : Tendsto (fun s => ((g s : ℝ) : ℂ)) (𝓝[I] t) (𝓝 ((g t : ℝ) : ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hT
  exact (Complex.continuous_re.tendsto _).comp h5

section Box

variable {E : EndBox}

theorem box_ne_pole (hE : E.valid) {z : ℂ} (hz : z ∈ EndBox.frame) : E.F z ≠ pole := fun h =>
  pole_off (h ▸ hE.2.2 ⟨z, hz, rfl⟩)

/-- An open part of the inside of a box is open. -/
theorem box_sub_open (hE : E.valid) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ N14_1FinTrcInn.ins) : IsOpen (E.F '' O) := by
  have h1 : IsClosed (E.F '' (EndBox.frame \ O)) :=
    ((N11_4Cut.isCompact_frame.diff hO).image_of_continuousOn (hE.1.mono sdiff_subset)).isClosed
  have e : E.F '' O = E.F '' N14_1FinTrcInn.ins ∩ (E.F '' (EndBox.frame \ O))ᶜ := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hs hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, h⟩
      exact hw.2 (hE.2.1 hw.1 (N14_1FinTrcInn.ins_sub (hs hz)) h ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      by_contra k
      exact h ⟨z, ⟨N14_1FinTrcInn.ins_sub hz, fun hz' => k ⟨z, hz', rfl⟩⟩, rfl⟩
  rw [e]
  exact (N14_1FinTrcInn.box_open hE).inter h1.isOpen_compl

end Box

section Domain

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph}

theorem box_valid (hJ : J.OK) : (J.box .free).F.box.valid := (hJ.models.midBox J.i).valid.1

theorem punct_block {r₀ y : ℝ} (hr : r₀ < 9 / 2) (hy : |y| < 8 / 5) :
    IsPreconnected ({z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} \ {(⟨r₀, y⟩ : ℂ)}) := by
  have h : StarConvex ℝ (⟨9 / 2, y⟩ : ℂ) ({z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} \ {(⟨r₀, y⟩ : ℂ)}) := by
    rintro z ⟨⟨h1, h2⟩, h3⟩ s t hs ht hst
    have hy' := abs_le.1 hy.le
    have h2' := abs_le.1 h2
    have e1 : (s • (⟨9 / 2, y⟩ : ℂ) + t • z).re = s * (9 / 2) + t * z.re := by simp
    have e2 : (s • (⟨9 / 2, y⟩ : ℂ) + t • z).im = s * y + t * z.im := by simp
    refine ⟨⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩, fun e => ?_⟩
    · rw [e1]; nlinarith [h1.1]
    · rw [e1]; nlinarith [h1.2]
    · rw [e2]; nlinarith
    · rw [e2]; nlinarith
    · have e' : s • (⟨9 / 2, y⟩ : ℂ) + t • z = ⟨r₀, y⟩ := e
      have e3 := e1.symm.trans (congrArg Complex.re e')
      have hs0 : s = 0 := by
        by_contra hne
        have : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
        have h4 : s * (9 / 2) + t * z.re = r₀ := e3
        nlinarith [h1.1]
      have ht1 : t = 1 := by linarith
      rw [hs0, ht1, zero_smul, one_smul, zero_add] at e'
      exact h3 e'
  exact (h.isPathConnected ⟨⟨⟨hr.le, le_rfl⟩, hy.le⟩, fun e =>
    hr.ne' (congrArg Complex.re (show (⟨9 / 2, y⟩ : ℂ) = ⟨r₀, y⟩ from e))⟩).isConnected.isPreconnected

theorem in_block (D : FreeDomain J r₀ K₁ U S) {y : ℝ} (hy : |y| < 8 / 5) : (J.box .free).F.box.F ⟨r₀, y⟩ ∈ K₁ :=
  D.block ⟨_, ⟨⟨le_rfl, D.range.2.le.trans (by norm_num)⟩, hy.le⟩, rfl⟩

theorem block_frame (D : FreeDomain J r₀ K₁ U S) : {z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} ⊆ EndBox.frame := by
  rintro z ⟨h1, h2⟩
  exact ⟨⟨by linarith [h1.1, D.range.1], by linarith [h1.2]⟩, h2.trans (by norm_num)⟩

theorem wall_frame (D : FreeDomain J r₀ K₁ U S) {y : ℝ} (hy : |y| ≤ 4) : (⟨r₀, y⟩ : ℂ) ∈ EndBox.frame :=
  ⟨⟨by linarith [D.range.1], by linarith [D.range.2]⟩, hy⟩

/-- **Taking a point of the wall `re = r₀` away leaves the cut connected.** -/
theorem wall_punct (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) {y : ℝ} (hy : |y| < 8 / 5) :
    IsPreconnected ((halfᶜ ∪ K₁) \ {(J.box .free).F.box.F ⟨r₀, y⟩}) := by
  have hE := box_valid hJ
  set E := (J.box .free).F.box with hEd
  set p := E.F ⟨r₀, y⟩ with hp
  have hpK : p ∈ K₁ := in_block D hy
  have hpf := wall_frame D (hy.le.trans (by norm_num))
  have hph : p ∈ half := hE.2.2 ⟨_, hpf, rfl⟩
  have hr4 : r₀ < 9 / 2 := D.range.2.trans (by norm_num)
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1 : ℝ) (9 / 2) ∧ |z.im| < 8 / 5} with hO
  have hOo : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hOi : O ⊆ N14_1FinTrcInn.ins := by
    rintro z ⟨h1, h2⟩
    have h3 := abs_lt.1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith, by linarith⟩
  have hK : IsPreconnected (K₁ \ {p}) := by
    refine punct_local (V := E.F '' O) (N := E.F '' ({z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} \ {(⟨r₀, y⟩ : ℂ)}))
      D.conn.isPreconnected hpK ((box_sub_open hE hOo hOi).mem_nhds ⟨_, ⟨⟨by show (-1 : ℝ) < r₀; linarith [D.range.1], hr4⟩, hy⟩, rfl⟩) ?_ ?_ ?_
    · exact (punct_block hr4 hy).image _ (hE.1.mono (sdiff_subset.trans (block_frame D)))
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨D.block ⟨z, hz.1, rfl⟩, fun e => hz.2 (hE.2.1 (block_frame D hz.1) hpf e)⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, h1, h2⟩
      refine ⟨z, ⟨⟨⟨?_, hz.1.2.le⟩, hz.2.le⟩, fun e => h2 (congrArg E.F e)⟩, rfl⟩
      by_contra k
      exact region_sub D (D.inner ⟨z, ⟨⟨hz.1.1, not_le.1 k⟩, hz.2⟩, rfl⟩) (Or.inr h1)
  have hlow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨w, hw, e⟩
    obtain ⟨w', hw', e'⟩ := hph
    obtain rfl := OnePoint.coe_injective (e.trans e'.symm)
    exact lt_asymm (show w.im < 0 from hw) hw'
  have h := punctured_preconnected hlow (fun _ : Unit => K₁) fun _ q hq hne =>
    ⟨K₁ \ {p}, Subset.rfl, hK, ⟨hq, hne⟩, J.e.turn pole, ⟨D.far (goal_out _ _), fun e => turn_pole_notMem J.e (by rw [show J.e.turn pole = p from e]; exact hph)⟩,
      turn_pole_notMem _⟩
  rwa [iUnion_const] at h

end Domain

end Lib.N11_4FrC
end IGBlueprint
