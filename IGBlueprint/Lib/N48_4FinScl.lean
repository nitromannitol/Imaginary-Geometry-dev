import IGBlueprint.Lib.N48_1FinSame
import IGBlueprint.Lib.N29_8PlaneFix
import IGBlueprint.Lib.N34_5FinDsk
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N4_6PullCongr

/-!
# Node 48.4: a scaled lens is determined by its component

`occ_same`: two calibrated and scaled lenses between the same two walls with the same domain and the same ends have the same chart, the same
lift and the same argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open QuantumZipper.CA (realMobius)

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

variable {l l' : Lens} {a c : Passage}

/-- A continuous injective map on a compact set has a continuous inverse. -/
theorem tendsto_of_inj {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hi : InjOn f K) {F : Filter ι} {x : ι → X} (hx : ∀ i, x i ∈ K) {x₀ : X} (h₀ : x₀ ∈ K)
    (h : Tendsto (fun i => f (x i)) F (𝓝 (f x₀))) : Tendsto x F (𝓝 x₀) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hx) fun y hy hc => ?_
  refine hi hy h₀ ?_
  have h1 : ContinuousWithinAt f K y := hf y hy
  have h2 : MapClusterPt (f y) F (fun i => f (x i)) := by
    have h3 : ClusterPt y (map x F ⊓ 𝓟 K) := by
      rw [inf_eq_left.2 (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hx)))]; exact hc
    have h4 : (𝓝 y ⊓ (map x F ⊓ 𝓟 K)).NeBot := h3
    have h5 : Tendsto f (𝓝 y ⊓ (map x F ⊓ 𝓟 K)) (𝓝 (f y) ⊓ map (fun i => f (x i)) F) := by
      refine tendsto_inf.2 ⟨h1.mono_left ?_, ?_⟩
      · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
      · exact (show Tendsto f (map x F) (map (fun i => f (x i)) F) from tendsto_map'_iff.2 tendsto_map).mono_left (inf_le_right.trans inf_le_left)
    exact h5.neBot
  by_contra hn
  obtain ⟨U, V, hU, hV, h6, h7, h8⟩ := t2_separation hn
  have h9 : (𝓝 (f y) ⊓ map (fun i => f (x i)) F).NeBot := h2
  have h10 : (∅ : Set Y) ∈ 𝓝 (f y) ⊓ map (fun i => f (x i)) F :=
    disjoint_iff_inter_eq_empty.1 h8 ▸ inter_mem_inf (hU.mem_nhds h6) (h (hV.mem_nhds h7))
  exact h9.ne (empty_mem_iff_bot.1 h10)

theorem occ_project (hG : InjOn Complex.exp (a.gapRegion c)) (ha : ProperLine a.pos) (hc : ProperLine c.pos) (h : l.incident a c) (hs : l.scaled)
    (h' : l'.incident a c) (hs' : l'.scaled) (e : points l.dom = points l'.dom) (e0 : l.entry = l'.entry) (e1 : l.exit = l'.exit) :
    EqOn l.project l'.project H := by
  obtain ⟨hL, -⟩ := exists_walls ha hc h.1 h.2.2
  obtain ⟨hL', -⟩ := exists_walls ha hc h'.1 h'.2.2
  have sub : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨z, -, e⟩ := h.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hp : l.physical = l'.physical := congrArg (Complex.exp '' ·) e
  obtain ⟨d1, i1⟩ := N34_5FinDsk.lift_conf h.1
  obtain ⟨d2, i2⟩ := N34_5FinDsk.lift_conf h'.1
  have b1 : BijOn l.project H l.physical :=
    ⟨fun z hz => mem_image_of_mem _ (hL.maps hz), fun x hx y hy he => i1 hx hy (hG (sub (hL.maps hx)) (sub (hL.maps hy)) he),
      fun x hx => by rw [← N34_5FinPrj.project_image h.1] at hx; exact hx⟩
  have b2 : BijOn l'.project H l.physical :=
    ⟨fun z hz => hp ▸ mem_image_of_mem _ (hL'.maps hz), fun x hx y hy he => i2 hx hy (hG (sub (e ▸ hL'.maps hx)) (sub (e ▸ hL'.maps hy)) he),
      fun x hx => by rw [hp, ← N34_5FinPrj.project_image h'.1] at hx; exact hx⟩
  obtain ⟨p, q, r, s, hdet, hM⟩ := N29_8Plane.exists_mob d1.cexp b1 d2.cexp b2
  have hch : ∀ z ∈ H, l.chart (pt z) = l'.chart (pt (realMobius p q r s z)) := fun z hz => by
    obtain ⟨m1, m2⟩ := hM z hz
    have h3 := hG (sub (hL.maps hz)) (sub (e ▸ hL'.maps m1)) m2
    rw [hL.chart z (H_sub hz), hL'.chart _ (H_sub m1), h3]
  let z : ℝ → ℂ := fun t => ((max t 0 + (if t ≤ 0 then 1 else 0) : ℝ) : ℂ) * Complex.I
  have hz : ∀ t, z t ∈ H := fun t => by
    show 0 < (((max t 0 + (if t ≤ 0 then 1 else 0) : ℝ) : ℂ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    split_ifs with h
    · positivity
    · have := not_le.1 h
      rw [max_eq_left this.le]; linarith
  have hz' : ∀ t : ℝ, 0 < t → z t = (t : ℂ) * Complex.I := fun t ht => by
    show ((max t 0 + (if t ≤ 0 then 1 else 0) : ℝ) : ℂ) * Complex.I = _
    rw [max_eq_left ht.le, ite_eq_right (not_le.2 ht), add_zero]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hin : ∀ z ∈ H, pt z ∈ closure half := fun z hz => subset_closure ⟨z, hz, rfl⟩
  have t0 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (((0:ℝ) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto 0).mul_const _).mono_left nhdsWithin_le_nhds
    rw [Complex.ofReal_zero, zero_mul] at h1
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hz' t ht).symm)
  have t1 : Tendsto (fun t => ‖z t‖) atTop atTop := by
    refine tendsto_id.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
    show t = ‖z t‖
    rw [hz' t ht, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
  have key : ∀ {F : Filter ℝ} {x₀ : Sph}, x₀ ∈ closure half → l.chart x₀ = l'.chart x₀ → Tendsto (fun t => pt (z t)) F (𝓝 x₀) →
      Tendsto (fun t => pt (realMobius p q r s (z t))) F (𝓝 x₀) := by
    intro F x₀ hx e' ht
    refine tendsto_of_inj hK h'.1.2.2.1 h'.1.2.2.2.1.injOn (fun t => hin _ (hM _ (hz t)).1) hx ?_
    rw [← e']
    exact (((h.1.2.2.1 x₀ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun t => hin _ (hz t)⟩))).congr
      fun t => hch _ (hz t)
  have k0 := key (F := 𝓝[>] 0) (x₀ := pt 0) (by simpa [realPt] using N9_8.realPt_mem_closure_half 0) e0 ((OnePoint.continuous_coe.tendsto 0).comp t0)
  have k1 := key (F := atTop) (x₀ := pole) (N1_2.onAxis_mem_closure_half N1_2.onAxis_pole) e1 (by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact t1)
  obtain ⟨ρ, hρ, hρM⟩ := N29_8Plane.mob_dil hdet (Eventually.of_forall hz) t0 ((N1_1.continuousAt_value 0).tendsto.comp k0)
    (Eventually.of_forall hz) t1 (N29_8Plane.far_of_pole k1)
  have hρ1 : ρ = 1 := by
    obtain ⟨x, hx, x1, x2⟩ := hs
    obtain ⟨y, hy, y1, y2⟩ := hs'
    simp only [← hp] at y2
    obtain ⟨m1, m2⟩ := hM x hx
    have h5 : l'.project (realMobius p q r s x) = l'.project y := (m2.symm.trans x2).trans y2.symm
    have h6 := b2.injOn m1 hy h5
    rw [hρM _ hx] at h6
    have h7 := congrArg norm h6
    rw [norm_mul, x1, y1, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one] at h7
    exact h7
  intro x hx
  refine (hM x hx).2.trans ?_
  rw [hρM x hx, hρ1, Complex.ofReal_one, one_mul]; rfl

/-- **Scaled lenses of one component carry the same chord.** -/
theorem gapChord_same (hG : InjOn Complex.exp (a.gapRegion c)) (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hI : a.I = univ)
    (h : l.incident a c) (hk : l.calibrated a c) (hs : l.scaled) (h' : l'.incident a c) (hk' : l'.calibrated a c) (hs' : l'.scaled)
    (e : points l.dom = points l'.dom) (e0 : l.entry = l'.entry) (e1 : l.exit = l'.exit) (p : Seed) (g : PlaneField) :
    l.field p 0 g = l'.field p 0 g ∧ EqOn l.chart l'.chart (closure half) := by
  have hp := occ_project hG ha hc h hs h' hs' e e0 e1
  obtain ⟨-, h1, h2, h3⟩ := N48_1Fin.lens_code ha hc hI h h' hk hk' hG hp
  refine ⟨N4_6FieldRead.pullAdd_congr_on g hp fun z hz => ?_, h1⟩
  show _ - _ * (l.liftMap z).im - _ * (l.liftMap z).re - _ * l.argument z = _
  rw [h2 hz, h3 hz]

end IGBlueprint.Lib.N48_4Fin
