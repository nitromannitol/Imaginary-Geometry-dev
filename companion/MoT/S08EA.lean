import IGBlueprint.Lib.N29_6FinTip
import MoT.Anc8Def

/-!
# Piece 8e, part A: limits of a chart at the boundary (topology)

`unique_cluster`: let `f` be a uniformization of the disk with continuous boundary values, and `G` a map into the disk such that `f ∘ G`
has a limit along a filter with connected basis. Then `G` has a limit in the closed disk.
`strip_ultra`: an ultrafilter in the strip goes to a point of the strip, to a point of a side, or to one of the two ends.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08E
open Anc8

/-- The filter has arbitrarily small connected sets. -/
def ConnBasis (l : Filter ℂ) : Prop := ∀ A ∈ l, ∃ B ∈ l, B ⊆ A ∧ IsPreconnected B

/-- The line through two points of the circle, as a function with the sign of the side. -/
def chord (s t : ℝ) (z : ℂ) : ℝ := Real.cos ((t - s) / 2) - (z * cis (-((s + t) / 2))).re

theorem continuous_chord (s t : ℝ) : Continuous (chord s t) := by
  unfold chord; fun_prop

theorem chord_cis (s t θ : ℝ) : chord s t (cis θ) = 2 * (Real.sin ((θ - s) / 2) * Real.sin ((θ - t) / 2)) := by
  have h1 : (cis θ * cis (-((s + t) / 2))).re = Real.cos (θ - (s + t) / 2) := by
    rw [← N29_6Fin.cis_add, cis, Complex.exp_ofReal_mul_I_re]; congr 1
  have h2 := Real.cos_sub ((θ - s) / 2) ((θ - t) / 2)
  have h3 := Real.cos_add ((θ - s) / 2) ((θ - t) / 2)
  rw [show (θ - s) / 2 - (θ - t) / 2 = (t - s) / 2 by ring] at h2
  rw [show (θ - s) / 2 + (θ - t) / 2 = θ - (s + t) / 2 by ring] at h3
  rw [chord, h1, h2, h3]; ring

theorem exists_angle_from (α : ℝ) {z : ℂ} (hz : z ∈ circle) : ∃ θ ∈ Ico α (α + 2 * π), cis θ = z := by
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  refine ⟨toIcoMod Real.two_pi_pos α z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  have h2 : cis z.arg = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [h1, Complex.ofReal_one, one_mul] at this
  rw [toIcoMod]
  conv_rhs => rw [← h2]
  rw [show z.arg - toIcoDiv Real.two_pi_pos α z.arg • (2 * π) = z.arg + 2 * π * ((-toIcoDiv Real.two_pi_pos α z.arg : ℤ) : ℝ) by
    push_cast; rw [zsmul_eq_mul]; ring]
  exact N28_1Fin.cis_add_turn _ _

section Cluster
variable {f : SphereMap} {U : Region} (hf : Extended f disc U)
include hf

/-- Two points of the circle with the same value are separated by a line on which this value is not taken on the circle. -/
theorem exists_chord {q : Sph} {x y : ℂ} (hx : x ∈ circle) (hy : y ∈ circle) (hxy : x ≠ y) :
    ∃ s t, 0 < chord s t x ∧ chord s t y < 0 ∧ ∀ z ∈ circle, f (pt z) = q → chord s t z ≠ 0 := by
  obtain ⟨α, -, rfl⟩ := exists_angle_from 0 hx
  obtain ⟨β, hβ, rfl⟩ := exists_angle_from α hy
  have hαβ : α < β := lt_of_le_of_ne hβ.1 fun h => hxy (by rw [h])
  have h1 := ArcNonconstancy.not_const_on_arc hf hαβ q
  have h2 := ArcNonconstancy.not_const_on_arc hf hβ.2 q
  push Not at h1 h2
  obtain ⟨s, hs, hsq⟩ := h1
  obtain ⟨t, ht, htq⟩ := h2
  have hpi := Real.pi_pos
  refine ⟨s, t, ?_, ?_, ?_⟩
  · rw [chord_cis]
    have a1 : Real.sin ((α - s) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.1]) (by linarith [hs.2, hβ.2])
    have a2 : Real.sin ((α - t) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.1]) (by linarith [ht.2])
    have := mul_pos_of_neg_of_neg a1 a2; linarith
  · rw [chord_cis]
    have a1 : 0 < Real.sin ((β - s) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1, hβ.2])
    have a2 : Real.sin ((β - t) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.1]) (by linarith [ht.2])
    have := mul_neg_of_pos_of_neg a1 a2; linarith
  · intro z hz hzq h0
    obtain ⟨θ, hθ, rfl⟩ := exists_angle_from s hz
    rw [chord_cis] at h0
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left two_ne_zero) with h0 | h0
    · by_cases h3 : θ = s
      · exact hsq (h3 ▸ hzq)
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_le_of_ne hθ.1 (Ne.symm h3)]) (by linarith [hθ.2])).ne' h0
    · rcases lt_trichotomy θ t with h3 | h3 | h3
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθ.1, ht.2, hs.1])).ne h0
      · exact htq (h3 ▸ hzq)
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, ht.1, hs.2])).ne' h0

theorem f_cont : ContinuousOn (fun z => f (pt z)) (closedBall 0 1) :=
  hf.2.comp OnePoint.continuous_coe.continuousOn fun _ hz => ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt hz)

/-- A point of the closed disk whose value is in the image of the disk is in the disk. -/
theorem mem_D_of_value {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : f (pt z) ∈ U) : z ∈ D := by
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact mem_ball_zero_iff.2 h1
  · have h2 := ArcNonconstancy.mapsTo_frontier hf (mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h1 : z ∈ circle))
    rw [hf.1.2.1.1.frontier_eq] at h2
    exact absurd h h2.2

/-- A point of the closed disk whose value is not in the image of the disk is on the circle. -/
theorem mem_circle_of_value {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : f (pt z) ∉ U) : z ∈ circle :=
  mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h1 =>
    h (hf.1.2.2.1.mapsTo (mem_image_of_mem pt (mem_ball_zero_iff.2 h1 : z ∈ D))))

theorem inj_D {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (h : f (pt z) = f (pt z')) : z = z' :=
  OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') h)

/-- **The limit of a chart.** -/
theorem unique_cluster {l : Filter ℂ} [l.NeBot] (hl : ConnBasis l) {A : Set ℂ} (hA : A ∈ l) {G : ℂ → ℂ} (hG : ContinuousOn G A)
    (hGD : MapsTo G A D) {q : Sph} (hq : Tendsto (fun z => f (pt (G z))) l (𝓝 q)) :
    ∃ ζ ∈ closedBall (0 : ℂ) 1, f (pt ζ) = q ∧ Tendsto G l (𝓝 ζ) := by
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hGK : ∀ᶠ z in l, G z ∈ closedBall (0 : ℂ) 1 := mem_of_superset hA fun z hz => ball_subset_closedBall (hGD hz)
  have hc := f_cont hf
  have hval : ∀ ζ ∈ closedBall (0 : ℂ) 1, MapClusterPt ζ l G → f (pt ζ) = q := by
    intro ζ hζ hcl
    have h1 : Tendsto (fun z => f (pt z)) (𝓝 ζ ⊓ map G l) (𝓝 (f (pt ζ))) :=
      (hc ζ hζ).tendsto.mono_left (inf_le_inf_left _ (tendsto_principal.2 hGK))
    have h2 : MapClusterPt (f (pt ζ)) l ((fun z => f (pt z)) ∘ G) := hcl.tendsto_comp' h1
    by_contra hne
    exact (ClusterPt.mono h2 hq).ne (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))
  obtain ⟨ζ, hζ, hcl⟩ := hK.exists_mapClusterPt (tendsto_principal.2 hGK)
  refine ⟨ζ, hζ, hval ζ hζ hcl, hK.tendsto_nhds_of_unique_mapClusterPt hGK fun y hy hycl => ?_⟩
  have e1 := hval ζ hζ hcl
  have e2 := hval y hy hycl
  by_cases hqU : q ∈ U
  · exact inj_D hf (mem_D_of_value hf hy (e2 ▸ hqU)) (mem_D_of_value hf hζ (e1 ▸ hqU)) (e2.trans e1.symm)
  by_contra hne
  obtain ⟨s, t, h1, h2, h3⟩ := exists_chord hf (q := q) (mem_circle_of_value hf hy (e2 ▸ hqU))
    (mem_circle_of_value hf hζ (e1 ▸ hqU)) hne
  have hcc := continuous_chord s t
  -- eventually the chart is off the line
  have hoff : ∀ᶠ z in l, chord s t (G z) ≠ 0 := by
    by_contra hn
    have hfr : ∃ᶠ z in l, G z ∈ closedBall (0 : ℂ) 1 ∩ {w | chord s t w = 0} :=
      ((not_eventually.1 hn).and_eventually hGK).mono fun z hz => ⟨hz.2, not_not.1 hz.1⟩
    obtain ⟨w, hw, hwcl⟩ := (hK.inter_right (isClosed_eq hcc continuous_const)).exists_mapClusterPt_of_frequently hfr
    have e3 := hval w hw.1 hwcl
    exact h3 w (mem_circle_of_value hf hw.1 (e3 ▸ hqU)) e3 hw.2
  obtain ⟨B, hB, hBA, hBc⟩ := hl _ (inter_mem hA hoff)
  have f1 : ∃ᶠ z in l, 0 < chord s t (G z) := hycl.frequently ((isOpen_lt continuous_const hcc).mem_nhds h1)
  have f2 : ∃ᶠ z in l, chord s t (G z) < 0 := hcl.frequently ((isOpen_lt hcc continuous_const).mem_nhds h2)
  obtain ⟨z₁, hz₁, hz₁B⟩ := (f1.and_eventually hB).exists
  obtain ⟨z₂, hz₂, hz₂B⟩ := (f2.and_eventually hB).exists
  obtain ⟨z, hz, hz0⟩ := (hBc.image _ (hcc.comp_continuousOn (hG.mono fun z hz => (hBA hz).1))).ordConnected.out
    (mem_image_of_mem _ hz₂B) (mem_image_of_mem _ hz₁B) ⟨hz₂.le, hz₁.le⟩
  exact (hBA hz).2 hz0

end Cluster

/-! ### The strip -/

theorem mem_S {z : ℂ} : z ∈ S ↔ 0 < z.im ∧ z.im < π := by
  have h1 : IsOpen stripArea := (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  show z ∈ interior stripArea ↔ _
  rw [h1.interior_eq]; rfl

theorem isOpen_S : IsOpen S := quantumStrip.2

theorem convex_S : Convex ℝ S := by
  have h1 : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0
  have h2 : Convex ℝ {z : ℂ | z.im < π} := convex_halfSpace_lt (f := fun z : ℂ => z.im) Complex.imLm.isLinear π
  have h3 : S = {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < π} := by ext z; exact mem_S
  rw [h3]; exact h1.inter h2

theorem connBasis_edge (x y : ℝ) : ConnBasis (edge x y) := by
  intro A hA
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hA
  refine ⟨ball _ ε ∩ S, ?_, h, ((convex_ball _ ε).inter convex_S).isPreconnected⟩
  rw [inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hε)

theorem mem_endNeg {A : Set ℂ} : A ∈ endNeg ↔ ∃ M : ℝ, {z | z.re ≤ M} ∩ S ⊆ A := by
  unfold endNeg
  rw [mem_inf_principal, mem_comap]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨M, hM⟩ := mem_atBot_sets.1 ht
    exact ⟨M, fun z hz => h (hM _ hz.1) hz.2⟩
  · rintro ⟨M, h⟩
    exact ⟨Iic M, Iic_mem_atBot M, fun z hz hS => h ⟨hz, hS⟩⟩

theorem mem_endPos {A : Set ℂ} : A ∈ endPos ↔ ∃ M : ℝ, {z | M ≤ z.re} ∩ S ⊆ A := by
  unfold endPos
  rw [mem_inf_principal, mem_comap]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨M, hM⟩ := mem_atTop_sets.1 ht
    exact ⟨M, fun z hz => h (hM _ hz.1) hz.2⟩
  · rintro ⟨M, h⟩
    exact ⟨Ici M, Ici_mem_atTop M, fun z hz hS => h ⟨hz, hS⟩⟩

theorem connBasis_endNeg : ConnBasis endNeg := by
  intro A hA
  obtain ⟨M, hM⟩ := mem_endNeg.1 hA
  exact ⟨_, mem_endNeg.2 ⟨M, Subset.rfl⟩, hM,
    ((convex_halfSpace_le (f := fun z : ℂ => z.re) Complex.reLm.isLinear M).inter convex_S).isPreconnected⟩

theorem connBasis_endPos : ConnBasis endPos := by
  intro A hA
  obtain ⟨M, hM⟩ := mem_endPos.1 hA
  exact ⟨_, mem_endPos.2 ⟨M, Subset.rfl⟩, hM,
    ((convex_halfSpace_ge (f := fun z : ℂ => z.re) Complex.reLm.isLinear M).inter convex_S).isPreconnected⟩

theorem mid_mem (x : ℝ) : (x : ℂ) + (π / 2 : ℝ) * Complex.I ∈ S := by
  have := Real.pi_pos
  rw [mem_S]; simp; linarith

instance neBot_endNeg : endNeg.NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨M, hM⟩ := mem_endNeg.1 (h ▸ mem_bot : (∅ : Set ℂ) ∈ endNeg)
  exact hM ⟨by simp, mid_mem M⟩

instance neBot_endPos : endPos.NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨M, hM⟩ := mem_endPos.1 (h ▸ mem_bot : (∅ : Set ℂ) ∈ endPos)
  exact hM ⟨by simp, mid_mem M⟩

theorem neBot_edge (x : ℝ) {y : ℝ} (hy : y = 0 ∨ y = π) : (edge x y).NeBot := by
  have hpi := Real.pi_pos
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set d := min (ε / 2) (π / 2) with hd
  have h0 : 0 < d := lt_min (by linarith) (by linarith)
  have h1 : d ≤ π / 2 := min_le_right _ _
  have h2 : d < ε := (min_le_left _ _).trans_lt (by linarith)
  rcases hy with rfl | rfl
  · refine ⟨(x : ℂ) + (d : ℝ) * Complex.I, by rw [mem_S]; simp; constructor <;> linarith, ?_⟩
    rw [dist_eq_norm, show (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - (x + (d : ℝ) * Complex.I) = -((d : ℝ) * Complex.I) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact h2
  · refine ⟨(x : ℂ) + ((π - d : ℝ) : ℂ) * Complex.I, by rw [mem_S]; simp; constructor <;> linarith, ?_⟩
    rw [dist_eq_norm, show (x : ℂ) + (π : ℂ) * Complex.I - (x + ((π - d : ℝ) : ℂ) * Complex.I) = (d : ℝ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact h2

instance neBot_low (x : ℝ) : (edge x 0).NeBot := neBot_edge x (Or.inl rfl)
instance neBot_up (x : ℝ) : (edge x π).NeBot := neBot_edge x (Or.inr rfl)

theorem S_mem_edge (x y : ℝ) : S ∈ edge x y := self_mem_nhdsWithin
theorem S_mem_endNeg : S ∈ endNeg := mem_endNeg.2 ⟨0, inter_subset_right⟩
theorem S_mem_endPos : S ∈ endPos := mem_endPos.2 ⟨0, inter_subset_right⟩

/-- **Where an ultrafilter in the strip goes.** -/
theorem strip_ultra (𝒰 : Ultrafilter ℂ) (h : S ∈ 𝒰) : (∃ z ∈ S, (𝒰 : Filter ℂ) ≤ 𝓝 z) ∨
    (∃ x : ℝ, (𝒰 : Filter ℂ) ≤ edge x 0 ∨ (𝒰 : Filter ℂ) ≤ edge x π) ∨ (𝒰 : Filter ℂ) ≤ endNeg ∨ (𝒰 : Filter ℂ) ≤ endPos := by
  by_cases h1 : ∃ M : ℝ, {z : ℂ | z.re ∈ Icc (-M) M} ∈ 𝒰
  · obtain ⟨M, hM⟩ := h1
    have hK : IsCompact (Icc (-M) M ×ℂ Icc 0 π) := isCompact_Icc.reProdIm isCompact_Icc
    have hKU : (Icc (-M) M ×ℂ Icc 0 π) ∈ 𝒰 := by
      filter_upwards [hM, h] with z hz hzS
      exact ⟨hz, (mem_S.1 hzS).1.le, (mem_S.1 hzS).2.le⟩
    obtain ⟨z, hz, hle⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK 𝒰 (le_principal_iff.2 hKU)
    have hw : (𝒰 : Filter ℂ) ≤ 𝓝[S] z := le_inf hle (le_principal_iff.2 h)
    have hz2 : z.im ∈ Icc 0 π := hz.2
    rcases hz2.1.eq_or_lt with h2 | h2
    · refine Or.inr (Or.inl ⟨z.re, Or.inl ?_⟩)
      unfold edge
      rwa [h2, Complex.re_add_im]
    rcases hz2.2.eq_or_lt with h3 | h3
    · refine Or.inr (Or.inl ⟨z.re, Or.inr ?_⟩)
      unfold edge
      rwa [← h3, Complex.re_add_im]
    · exact Or.inl ⟨z, mem_S.2 ⟨h2, h3⟩, hle⟩
  · push Not at h1
    by_cases h2 : {z : ℂ | 0 ≤ z.re} ∈ 𝒰
    · refine Or.inr (Or.inr (Or.inr fun A hA => ?_))
      obtain ⟨M, hM⟩ := mem_endPos.1 hA
      filter_upwards [h2, h, Ultrafilter.compl_mem_iff_notMem.2 (h1 M)] with z a1 a2 a3
      refine hM ⟨?_, a2⟩
      by_contra! hn
      have a1 : 0 ≤ z.re := a1
      have hn : z.re < M := lt_of_not_ge hn
      exact a3 ⟨by linarith, hn.le⟩
    · refine Or.inr (Or.inr (Or.inl fun A hA => ?_))
      obtain ⟨M, hM⟩ := mem_endNeg.1 hA
      filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 h2, h, Ultrafilter.compl_mem_iff_notMem.2 (h1 (-M))] with z a1 a2 a3
      refine hM ⟨?_, a2⟩
      by_contra! hn
      have a1 : z.re < 0 := lt_of_not_ge a1
      have hn : M < z.re := lt_of_not_ge hn
      exact a3 ⟨by linarith, by linarith⟩

/-- The limits of `f` at the sides and the ends of the strip are in `J`. -/
structure LimIn {X : Type*} [TopologicalSpace X] (f : ℂ → X) (J : Set X) : Prop where
  low : ∀ x : ℝ, ∃ y ∈ J, Tendsto f (edge x 0) (𝓝 y)
  up : ∀ x : ℝ, ∃ y ∈ J, Tendsto f (edge x π) (𝓝 y)
  neg : ∃ y ∈ J, Tendsto f endNeg (𝓝 y)
  pos : ∃ y ∈ J, Tendsto f endPos (𝓝 y)

section LimIn
variable {f : ℂ → ℂ} {J : Set ℂ} (h : LimIn f J) (hc : ContinuousOn f S)
include h hc

theorem LimIn.ultra (𝒰 : Ultrafilter ℂ) (hU : S ∈ 𝒰) : ∃ y ∈ f '' S ∪ J, Tendsto f 𝒰 (𝓝 y) := by
  rcases strip_ultra 𝒰 hU with ⟨z, hz, h1⟩ | ⟨x, h1 | h1⟩ | h1 | h1
  · exact ⟨f z, Or.inl ⟨z, hz, rfl⟩, (hc.continuousAt (isOpen_S.mem_nhds hz)).tendsto.mono_left h1⟩
  · obtain ⟨y, hy, h2⟩ := h.low x; exact ⟨y, Or.inr hy, h2.mono_left h1⟩
  · obtain ⟨y, hy, h2⟩ := h.up x; exact ⟨y, Or.inr hy, h2.mono_left h1⟩
  · obtain ⟨y, hy, h2⟩ := h.neg; exact ⟨y, Or.inr hy, h2.mono_left h1⟩
  · obtain ⟨y, hy, h2⟩ := h.pos; exact ⟨y, Or.inr hy, h2.mono_left h1⟩

/-- The image of the strip has its new boundary points in `J`. -/
theorem LimIn.closure_sub : closure (f '' S) ⊆ f '' S ∪ J := by
  intro y hy
  have h1 : (comap f (𝓝 y) ⊓ 𝓟 S).NeBot := by
    rw [inf_principal_neBot_iff]
    intro A hA
    obtain ⟨B, hB, hBA⟩ := mem_comap.1 hA
    obtain ⟨_, h2, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hy B hB
    exact ⟨z, hBA h2, hz⟩
  have h2 := Ultrafilter.of_le (comap f (𝓝 y) ⊓ 𝓟 S)
  obtain ⟨y', hy', h3⟩ := h.ultra hc _ (le_principal_iff.1 (h2.trans inf_le_right))
  rwa [tendsto_nhds_unique (tendsto_comap.mono_left (h2.trans inf_le_left)) h3]

theorem LimIn.bounded : Bornology.IsBounded (f '' S) := by
  by_contra hn
  have h1 : (comap (fun z => ‖f z‖) atTop ⊓ 𝓟 S).NeBot := by
    rw [inf_principal_neBot_iff]
    intro A hA
    obtain ⟨B, hB, hBA⟩ := mem_comap.1 hA
    obtain ⟨M, hM⟩ := mem_atTop_sets.1 hB
    by_contra he
    refine hn (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩)
    rintro _ ⟨z, hz, rfl⟩
    by_contra! hlt
    exact he ⟨z, hBA (hM _ hlt.le), hz⟩
  have h2 := Ultrafilter.of_le (comap (fun z => ‖f z‖) atTop ⊓ 𝓟 S)
  obtain ⟨y, -, h3⟩ := h.ultra hc _ (le_principal_iff.1 (h2.trans inf_le_right))
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_comap.mono_left (h2.trans inf_le_left)) _ h3.norm

end LimIn

end MoT.S08E
