import IGBlueprint.Lib.N76_4Loop
import IGBlueprint.Lib.N76_4ExtCollar
import IGBlueprint.Lib.PrintedSewCount
import IGBlueprint.Lib.N79_1RingUnique

/-!
Node 76.4: two sides of two loops, sewn along a map `T` of a neighbourhood of the first loop which
exchanges inside and outside. No beads here: the exterior Riemann map
(`N30_1FinKoebe.exists_uni_bijOn`), the collar (`exists_collar`) and the sewing lemma
(`sew_curve`).

The side `B0` is the exterior of a disc in a coordinate `z`, by the Riemann map. On a thin annulus
about the unit circle of this coordinate the map `T` is a conformal map `phi`, and `sew_curve` sews
the exterior of the disc to the inside of the curve of `phi`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.SphereTopology (toPole toPole_apply_pt toPole_self invertHomeo)
open IGBlueprint.Lib.N30_1FinKoebe IGBlueprint.Lib.N79_1Ring

namespace SewTwo

theorem eq_pole_or_pt (v : Sph) : v = pole ∨ ∃ z, v = pt z := by
  induction v using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, rfl⟩

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z w : ℂ} : pt z = pt w ↔ z = w := OnePoint.coe_eq_coe

theorem pt_value {v : Sph} (h : v ≠ pole) : pt (value v) = v := by
  obtain ⟨z, rfl⟩ := (eq_pole_or_pt v).resolve_left h
  rfl

theorem openEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem continuous_pt' : Continuous pt := openEmbedding_pt.continuous

theorem invert_pt_zero : invert (pt 0) = pole := by
  show (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = pole
  rw [if_pos rfl]

theorem invert_pt_ne {z : ℂ} (hz : z ≠ 0) : invert (pt z) = pt z⁻¹ := by
  show (if z = 0 then pole else pt z⁻¹) = pt z⁻¹
  rw [if_neg hz]

theorem continuousOn_value : ContinuousOn value {pole}ᶜ := by
  intro v hv
  obtain ⟨z, rfl⟩ := (eq_pole_or_pt v).resolve_left hv
  exact (openEmbedding_pt.continuousAt_iff.1
    (show ContinuousAt (value ∘ pt) z from continuousAt_id)).continuousWithinAt

theorem image_preimage_pt {X : Set Sph} (h : pole ∉ X) : pt '' (pt ⁻¹' X) = X := by
  refine image_preimage_eq_of_subset fun v hv => ?_
  obtain ⟨z, rfl⟩ := (eq_pole_or_pt v).resolve_left (fun e => h (e ▸ hv))
  exact ⟨z, rfl⟩

theorem isCompact_preimage_pt {X : Set Sph} (hX : IsCompact X) (h : pole ∉ X) :
    IsCompact (pt ⁻¹' X) := by
  rw [openEmbedding_pt.isInducing.isCompact_iff, image_preimage_pt h]
  exact hX

theorem isPreconnected_preimage_pt {X : Set Sph} (hX : IsPreconnected X) (h : pole ∉ X) :
    IsPreconnected (pt ⁻¹' X) := by
  rw [← openEmbedding_pt.isInducing.isPreconnected_image, image_preimage_pt h]
  exact hX

/-- An open preconnected plane set stays preconnected when one of its points is removed. -/
theorem isPreconnected_diff_zero {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (h0 : (0:ℂ) ∈ U) : IsPreconnected (U \ {0}) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hP : IsPreconnected (IGBlueprint.PrintedIV.Sew.ann 0 ε) :=
    IGBlueprint.PrintedIV.Sew.isPreconnected_ann le_rfl
  have hPs : IGBlueprint.PrintedIV.Sew.ann 0 ε ⊆ U \ {0} := fun w hw =>
    ⟨hb (mem_ball_zero_iff.2 hw.2), norm_pos_iff.1 hw.1⟩
  have hPb : ∀ w : ℂ, w ∈ ball (0:ℂ) ε → w ≠ 0 → w ∈ IGBlueprint.PrintedIV.Sew.ann 0 ε :=
    fun w hw h => ⟨norm_pos_iff.2 h, mem_ball_zero_iff.1 hw⟩
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → U \ {0} ⊆ u ∪ v →
      IGBlueprint.PrintedIV.Sew.ann 0 ε ⊆ u → (U \ {0} ∩ v).Nonempty →
      (U \ {0} ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv huv hPu hne
    have h1 := hc (u ∪ ball 0 ε) (v ∩ {0}ᶜ) (hu.union isOpen_ball)
      (hv.inter isOpen_compl_singleton) (fun w hw => by
        by_cases h : w = 0
        · exact Or.inl (Or.inr (h ▸ mem_ball_self hε))
        · rcases huv ⟨hw, h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨h', h⟩)
      ⟨0, h0, Or.inr (mem_ball_self hε)⟩
      (by
        obtain ⟨w, hw, hwv⟩ := hne
        exact ⟨w, hw.1, hwv, hw.2⟩)
    obtain ⟨w, hwU, hw1, hwv, hw0⟩ := h1
    refine ⟨w, ⟨hwU, hw0⟩, ?_, hwv⟩
    rcases hw1 with h | h
    · exact h
    · exact hPu (hPb w h hw0)
  intro u v hu hv huv hsu hsv
  by_cases hdis : (IGBlueprint.PrintedIV.Sew.ann 0 ε ∩ (u ∩ v)).Nonempty
  · exact hdis.mono (inter_subset_inter_left _ hPs)
  have hor : IGBlueprint.PrintedIV.Sew.ann 0 ε ⊆ u ∨ IGBlueprint.PrintedIV.Sew.ann 0 ε ⊆ v := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ := h
    refine hdis (hP u v hu hv (hPs.trans huv) ?_ ?_)
    · exact ⟨y, hy, (huv (hPs hy)).resolve_right hyv⟩
    · exact ⟨x, hx, (huv (hPs hx)).resolve_left hxu⟩
  rcases hor with h | h
  · exact key u v hu hv huv h hsv
  · rw [inter_comm u v]
    exact key v u hv hu (by rwa [union_comm]) h hsu

/-- The points of the sphere outside the closed disc of radius `s`. -/
def Eout (s : ℝ) : Set Sph := (pt '' closedBall (0:ℂ) s)ᶜ

/-- The points of the sphere outside the open disc of radius `s`. -/
def Fout (s : ℝ) : Set Sph := (pt '' ball (0:ℂ) s)ᶜ

theorem isOpen_Eout (s : ℝ) : IsOpen (Eout s) :=
  ((isCompact_closedBall _ _).image continuous_pt').isClosed.isOpen_compl

theorem isClosed_Fout (s : ℝ) : IsClosed (Fout s) :=
  (openEmbedding_pt.isOpenMap _ isOpen_ball).isClosed_compl

theorem pt_mem_Eout {s : ℝ} {z : ℂ} : pt z ∈ Eout s ↔ s < ‖z‖ := by
  rw [Eout, mem_compl_iff, openEmbedding_pt.injective.mem_set_image, mem_closedBall_zero_iff,
    not_le]

theorem pt_mem_Fout {s : ℝ} {z : ℂ} : pt z ∈ Fout s ↔ s ≤ ‖z‖ := by
  rw [Fout, mem_compl_iff, openEmbedding_pt.injective.mem_set_image, mem_ball_zero_iff, not_lt]

theorem pole_mem_Eout (s : ℝ) : pole ∈ Eout s := fun ⟨z, _, h⟩ => pt_ne_pole z h

theorem pole_mem_Fout (s : ℝ) : pole ∈ Fout s := fun ⟨z, _, h⟩ => pt_ne_pole z h

theorem Fout_subset_Eout {a s : ℝ} (h : a < s) : Fout s ⊆ Eout a := by
  intro v hv
  rcases eq_pole_or_pt v with rfl | ⟨z, rfl⟩
  · exact pole_mem_Eout a
  · exact pt_mem_Eout.2 (h.trans_le (pt_mem_Fout.1 hv))

theorem Fout_anti {s t : ℝ} (h : s ≤ t) : Fout t ⊆ Fout s :=
  compl_subset_compl.2 (image_mono (ball_subset_ball h))

theorem Eout_subset_Fout (s : ℝ) : Eout s ⊆ Fout s :=
  compl_subset_compl.2 (image_mono ball_subset_closedBall)

theorem tendsto_of_sub {f : ℂ → ℂ} (h : Tendsto (fun z => f z - z) (cobounded ℂ) (𝓝 0)) :
    Tendsto f (cobounded ℂ) (cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-1) (tendsto_norm_cobounded_atTop (E := ℂ))))
  filter_upwards [h.eventually (ball_mem_nhds (0:ℂ) one_pos)] with z hz
  rw [dist_zero_right] at hz
  have := norm_sub_norm_le z (f z)
  rw [norm_sub_rev] at this
  linarith

theorem tendsto_pt_cobounded : Tendsto pt (cobounded ℂ) (𝓝 pole) := by
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

theorem continuousOn_map {f : ℂ → ℂ} {s : ℝ} (hf : ContinuousOn f {z | s < ‖z‖})
    (h : Tendsto f (cobounded ℂ) (cobounded ℂ)) : ContinuousOn (OnePoint.map f) (Eout s) := by
  intro v hv
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_pole_or_pt v with rfl | ⟨z, rfl⟩
  · refine OnePoint.continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_pt_cobounded.comp h
  · refine OnePoint.continuousAt_coe.2 ?_
    have hz : s < ‖z‖ := pt_mem_Eout.1 hv
    exact continuous_pt'.continuousAt.comp
      (hf.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz))

/-- An injective holomorphic map near infinity, tending to infinity, takes every large value. -/
theorem far_surj {F : ℂ → ℂ} {s : ℝ} (hd : DifferentiableOn ℂ F {z | s < ‖z‖})
    (hi : InjOn F {z | s < ‖z‖}) (h : Tendsto F (cobounded ℂ) (cobounded ℂ)) (M : ℝ) :
    ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → ∃ z, M < ‖z‖ ∧ F z = w := by
  obtain ⟨N, -, hN⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
    (h.eventually (eventually_ne_cobounded (0:ℂ)))
  set N' := max (max N s) (max M 0) + 1 with hN'
  have h0N : 0 < N' := by
    have := (le_max_right M 0).trans (le_max_right (max N s) _)
    linarith
  have hbig : ∀ t : ℂ, t ∈ ball (0:ℂ) N'⁻¹ → t ≠ 0 → N' < ‖t⁻¹‖ := by
    intro t ht h0
    rw [norm_inv]
    exact (lt_inv_comm₀ h0N (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 ht)
  have hNs : s < N' := by
    have := (le_max_right N s).trans (le_max_left _ (max M 0))
    linarith
  have hNN : N ≤ N' := by
    have := (le_max_left N s).trans (le_max_left _ (max M 0))
    linarith
  have hNM : M < N' := by
    have := (le_max_left M 0).trans (le_max_right (max N s) _)
    linarith
  set q : ℂ → ℂ := Function.update (fun t => (F t⁻¹)⁻¹) 0 0 with hq
  have hq0 : q 0 = 0 := Function.update_self _ _ _
  have hqe : ∀ t : ℂ, t ≠ 0 → q t = (F t⁻¹)⁻¹ := fun t ht => Function.update_of_ne ht _ _
  have hne : ∀ t : ℂ, t ∈ ball (0:ℂ) N'⁻¹ → t ≠ 0 → q t ≠ 0 := by
    intro t ht h0
    rw [hqe t h0]
    exact inv_ne_zero (hN (show N ≤ ‖t⁻¹‖ from hNN.trans (hbig t ht h0).le))
  have hδ : 0 < N'⁻¹ := inv_pos.2 h0N
  have hqd : DifferentiableOn ℂ q (ball 0 N'⁻¹) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 0)
      (ball_mem_nhds 0 hδ)).1 ⟨?_, ?_⟩
    · rintro t ⟨ht, h0⟩
      have h0' : t ≠ 0 := h0
      have hs' : s < ‖t⁻¹‖ := hNs.trans (hbig t ht h0')
      have hF : DifferentiableAt ℂ (fun x => (F x⁻¹)⁻¹) t :=
        ((hd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hs')).comp t
          (differentiableAt_inv h0')).inv
          (hN (show N ≤ ‖t⁻¹‖ from hNN.trans (hbig t ht h0').le))
      refine (hF.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_compl_singleton.mem_nhds h0'] with x hx
      exact hqe x hx
    · rw [hq, continuousAt_update_same]
      exact tendsto_inv₀_cobounded.comp (h.comp tendsto_inv₀_nhdsNE_zero)
  have hqi : InjOn q (ball 0 N'⁻¹) := by
    intro t ht u hu htu
    by_cases h0 : t = 0
    · by_contra hn
      exact hne u hu (fun e => hn (h0.trans e.symm)) (by rw [← htu, h0, hq0])
    by_cases h1 : u = 0
    · exact absurd (by rw [htu, h1, hq0]) (hne t ht h0)
    rw [hqe t h0, hqe u h1, inv_inj] at htu
    exact inv_inj.1 (hi (hNs.trans (hbig t ht h0)) (hNs.trans (hbig u hu h1)) htu)
  have hop := isOpen_image_of_injOn isOpen_ball hqd hqi isOpen_ball Subset.rfl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop 0 ⟨0, mem_ball_self hδ, hq0⟩
  refine ⟨ε⁻¹, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans hw)
  have hwb : w⁻¹ ∈ ball (0:ℂ) ε := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hw
  obtain ⟨t, ht, he⟩ := hb hwb
  have h0 : t ≠ 0 := fun e => inv_ne_zero hw0 (by rw [← he, e, hq0])
  rw [hqe t h0, inv_inj] at he
  exact ⟨t⁻¹, hNM.trans (hbig t ht h0), he⟩

theorem isOpen_map_image {F : ℂ → ℂ} {s : ℝ} (hd : DifferentiableOn ℂ F {z | s < ‖z‖})
    (hi : InjOn F {z | s < ‖z‖}) (h : Tendsto F (cobounded ℂ) (cobounded ℂ)) {U : Set Sph}
    (hU : IsOpen U) (hUs : U ⊆ Eout s) : IsOpen (OnePoint.map F '' U) := by
  have hpre : pt ⁻¹' (OnePoint.map F '' U) = F '' (pt ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨v, hv, he⟩
      rcases eq_pole_or_pt v with rfl | ⟨z, rfl⟩
      · exact absurd he.symm (pt_ne_pole w)
      · exact ⟨z, hv, pt_inj.1 he⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨pt z, hz, rfl⟩
  have hsub : pt ⁻¹' U ⊆ {z | s < ‖z‖} := fun z hz => pt_mem_Eout.1 (hUs hz)
  have hop : IsOpen (F '' (pt ⁻¹' U)) :=
    isOpen_image_of_injOn (isOpen_lt continuous_const continuous_norm) hd hi
      (hU.preimage continuous_pt') hsub
  by_cases hp : pole ∈ OnePoint.map F '' U
  · have hpU : pole ∈ U := by
      obtain ⟨v, hv, he⟩ := hp
      rcases eq_pole_or_pt v with rfl | ⟨z, rfl⟩
      · exact hv
      · exact absurd he (pt_ne_pole (F z))
    refine (OnePoint.isOpen_iff_of_mem hp).2 ?_
    obtain ⟨-, hcp⟩ := (OnePoint.isOpen_iff_of_mem hpU).1 hU
    obtain ⟨M, hM⟩ := hcp.isBounded.exists_norm_le
    obtain ⟨R, hR⟩ := far_surj hd hi h M
    have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' (OnePoint.map F '' U) = F '' (pt ⁻¹' U) := hpre
    rw [e]
    refine ⟨hop.isClosed_compl, (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
      hop.isClosed_compl fun w hw => ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    obtain ⟨z, hz, he⟩ := hR w (not_le.1 hlt)
    refine hw ⟨z, ?_, he⟩
    by_contra hn
    exact absurd (hM z hn) (not_le.2 hz)
  · refine (OnePoint.isOpen_iff_of_notMem hp).2 ?_
    have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' (OnePoint.map F '' U) = F '' (pt ⁻¹' U) := hpre
    rw [e]
    exact hop

/-- The exterior map is bounded on every bounded part of the exterior of the disc. -/
theorem bounded_collar {K : Set ℂ} {c : ℂ} {r : ℝ} {g : ℂ → ℂ} (hr : 0 < r)
    (hg : Uni (closedBall c r) g) (hbij : BijOn g (closedBall c r)ᶜ Kᶜ) (hK : IsCompact K)
    (R : ℝ) : ∃ C : ℝ, ∀ u : ℂ, r < ‖u - c‖ → ‖u - c‖ ≤ R → ‖g u‖ ≤ C := by
  obtain ⟨M, hM⟩ := hK.isBounded.subset_ball 0
  obtain ⟨ε, hε, hcol⟩ := exists_collar hr hg hbij isOpen_ball hM
  set S : Set ℂ := closedBall c R ∩ {u | r + ε / 2 ≤ ‖u - c‖} with hS
  have hSc : IsCompact S := (isCompact_closedBall c R).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hSD : S ⊆ (closedBall c r)ᶜ := fun u hu => by
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
    exact lt_of_lt_of_le (by linarith) hu.2
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn (hg.diff.continuousOn.mono hSD)
  refine ⟨max M C, fun u h1 h2 => ?_⟩
  by_cases h : ‖u - c‖ < r + ε
  · exact (mem_ball_zero_iff.1 (hcol u h1 h)).le.trans (le_max_left _ _)
  · refine (hC u ⟨?_, ?_⟩).trans (le_max_right _ _)
    · rwa [mem_closedBall, dist_eq_norm]
    · show r + ε / 2 ≤ ‖u - c‖
      linarith [not_lt.1 h]

theorem value_toPole (p w : ℂ) : value (toPole p (pt w)) = (w - p)⁻¹ := by
  rw [toPole_apply_pt]
  by_cases h : w - p = 0
  · rw [h, invert_pt_zero, inv_zero]
    rfl
  · rw [invert_pt_ne h]
    rfl

end SewTwo

open SewTwo

theorem sew_two (L B0 B1 L' B0' B1' O : Set Sph) (T : Sph → Sph)
    (h1 : LoopSides L B0 B1) (h2 : LoopSides L' B0' B1')
    (hO : IsOpen O) (hLO : L ⊆ O) (h0 : pt 0 ∉ O) (hp : pole ∉ O)
    (hTO : IsOpen (T '' O)) (h0' : pt 0 ∉ T '' O) (hp' : pole ∉ T '' O)
    (hTc : ContinuousOn T O) (hTi : InjOn T O)
    (hTh : ∀ z : ℂ, pt z ∈ O → DifferentiableAt ℂ (fun z => value (T (pt z))) z)
    (hTL : T '' L = L') (hT0 : T '' (O ∩ B0) ⊆ B1') (hT1 : T '' (O ∩ B1) ⊆ B0') :
    ∃ (W : Set Sph) (Φ Φ' : Sph → Sph), Sewn L B0 B0' O T W Φ Φ' := by
  have hB0L : B0 ⊆ Lᶜ := h1.union ▸ subset_union_left
  have hB0c : ∀ v : Sph, v ∈ B0 ↔ v ∉ B1 ∪ L := by
    intro v
    constructor
    · rintro hv (h | h)
      · exact disjoint_left.1 h1.disj hv h
      · exact hB0L hv h
    · intro hv
      rw [mem_union, not_or] at hv
      have : v ∈ B0 ∪ B1 := h1.union ▸ hv.2
      exact this.resolve_right hv.1
  -- the compact set in the coordinate `1/z`
  set K : Set ℂ := pt ⁻¹' (invertHomeo ⁻¹' (B1 ∪ L)) with hKd
  have hmemK : ∀ w : ℂ, w ∈ K ↔ invert (pt w) ∈ B1 ∪ L := fun _ => Iff.rfl
  have hX : pole ∉ invertHomeo ⁻¹' (B1 ∪ L) := (hB0c (pt 0)).1 h1.start
  have hBc : IsCompact (B1 ∪ L) := h1.closure1 ▸ isClosed_closure.isCompact
  have hKcp : IsCompact K := isCompact_preimage_pt (invertHomeo.isCompact_preimage.2 hBc) hX
  have h0K : (0:ℂ) ∈ K := by
    rw [hmemK, invert_pt_zero]
    exact Or.inl h1.finish
  have hKconn : IsConnected K := by
    refine ⟨⟨0, h0K⟩, isPreconnected_preimage_pt ?_ hX⟩
    exact invertHomeo.isPreconnected_preimage.2 (h1.closure1 ▸ h1.conn1.closure.isPreconnected)
  have hKnt : K.Nontrivial := by
    have ho : IsOpen ((fun w => invert (pt w)) ⁻¹' B1) :=
      h1.open1.preimage (invertHomeo.continuous.comp continuous_pt')
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho 0 (show invert (pt 0) ∈ B1 by
      rw [invert_pt_zero]; exact h1.finish)
    have h2 : ((δ / 2 : ℝ) : ℂ) ∈ ball (0:ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    refine ⟨0, h0K, ((δ / 2 : ℝ) : ℂ), Or.inl (hb h2), ?_⟩
    exact (Complex.ofReal_ne_zero.2 (half_pos hδ).ne').symm
  set U0 : Set ℂ := pt ⁻¹' B0 with hU0d
  have hU0 : IsOpen U0 := h1.open0.preimage continuous_pt'
  have h0U : (0:ℂ) ∈ U0 := h1.start
  have hpB0 : pole ∉ B0 := fun h => disjoint_left.1 h1.disj h h1.finish
  have hKcc : IsConnected Kᶜ := by
    have e : Kᶜ = Inv.inv '' (U0 \ {0}) := by
      ext w
      constructor
      · intro hw
        have hw0 : w ≠ 0 := fun e => hw (e ▸ h0K)
        refine ⟨w⁻¹, ⟨?_, inv_ne_zero hw0⟩, inv_inv w⟩
        show pt w⁻¹ ∈ B0
        rw [← invert_pt_ne hw0]
        exact (hB0c _).2 hw
      · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
        have hy0' : y ≠ 0 := hy0
        refine (hB0c (invert (pt y⁻¹))).1 ?_
        rw [invert_pt_ne (inv_ne_zero hy0'), inv_inv]
        exact hy
    rw [e]
    refine IsConnected.image ⟨?_, isPreconnected_diff_zero hU0
      (isPreconnected_preimage_pt h1.conn0.isPreconnected hpB0) h0U⟩ _
      (continuousOn_inv₀.mono fun y hy => hy.2)
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hU0 0 h0U
    have h2 : ((δ / 2 : ℝ) : ℂ) ∈ ball (0:ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    exact ⟨_, hb h2, Complex.ofReal_ne_zero.2 (half_pos hδ).ne'⟩
  obtain ⟨c, r, g, hr, hg, hbij⟩ := exists_uni_bijOn hKcp hKconn hKnt hKcc
  -- the collar
  set V : Set ℂ := (fun w => invert (pt w)) ⁻¹' (O ∪ B1) with hVd
  have hVo : IsOpen V := (hO.union h1.open1).preimage (invertHomeo.continuous.comp continuous_pt')
  have hKV : K ⊆ V := fun w hw => by
    rcases hw with h | h
    · exact Or.inr h
    · exact Or.inl (hLO h)
  obtain ⟨ε, hε, hcol⟩ := exists_collar hr hg hbij hVo hKV
  set ρ : ℝ := r + ε / 2 with hρd
  have hρ : 0 < ρ := by positivity
  set a : ℝ := r / ρ with had
  set b : ℝ := (r + 3 * ε / 4) / ρ with hbd
  have hρa : ρ * a = r := mul_div_cancel₀ _ hρ.ne'
  have hρb : ρ * b = r + 3 * ε / 4 := mul_div_cancel₀ _ hρ.ne'
  have ha0 : 0 < a := div_pos hr hρ
  have ha1 : a < 1 := (div_lt_one hρ).2 (by linarith)
  have hb1 : 1 < b := (one_lt_div hρ).2 (by linarith)
  have hρn : ∀ z : ℂ, ‖(c + ρ * z) - c‖ = ρ * ‖z‖ := fun z => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  set D : Set ℂ := (closedBall c r)ᶜ with hDd
  have hDo : IsOpen D := isClosed_closedBall.isOpen_compl
  have hmemD : ∀ u : ℂ, u ∈ D ↔ r < ‖u - c‖ := fun u => by
    rw [hDd, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
  have hzD : ∀ z : ℂ, a < ‖z‖ → c + ρ * z ∈ D := fun z hz => by
    rw [hmemD, hρn, ← hρa]
    exact mul_lt_mul_of_pos_left hz hρ
  set hh : ℂ → ℂ := fun z => g (c + ρ * z) with hhd
  have hhK : ∀ z : ℂ, a < ‖z‖ → hh z ∈ Kᶜ := fun z hz => hbij.mapsTo (hzD z hz)
  have hh0 : ∀ z : ℂ, a < ‖z‖ → hh z ≠ 0 := fun z hz e => hhK z hz (e ▸ h0K)
  set k : ℂ → ℂ := fun z => (hh z)⁻¹ with hkd
  have hk0 : ∀ z : ℂ, a < ‖z‖ → k z ≠ 0 := fun z hz => inv_ne_zero (hh0 z hz)
  have hkB : ∀ z : ℂ, a < ‖z‖ → pt (k z) ∈ B0 := fun z hz => by
    show pt (hh z)⁻¹ ∈ B0
    rw [← invert_pt_ne (hh0 z hz)]
    exact (hB0c _).2 (hhK z hz)
  have hkO : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → pt (k z) ∈ O := by
    intro z h2 h3
    have hV' : hh z ∈ V := by
      refine hcol _ ((hmemD _).1 (hzD z h2)) ?_
      rw [hρn]
      have := mul_lt_mul_of_pos_left h3 hρ
      rw [hρb] at this
      linarith
    have h4 : invert (pt (hh z)) = pt (k z) := invert_pt_ne (hh0 z h2)
    rcases hV' with h | h
    · change invert (pt (hh z)) ∈ O at h
      rwa [h4] at h
    · change invert (pt (hh z)) ∈ B1 at h
      rw [h4] at h
      exact absurd h (disjoint_left.1 h1.disj (hkB z h2))
  have hhd' : ∀ z : ℂ, a < ‖z‖ → DifferentiableAt ℂ hh z := fun z hz =>
    (hg.diff.differentiableAt (hDo.mem_nhds (hzD z hz))).comp z
      ((differentiableAt_id.const_mul (ρ : ℂ)).const_add c)
  have hkd' : ∀ z : ℂ, a < ‖z‖ → DifferentiableAt ℂ k z := fun z hz =>
    (hhd' z hz).inv (hh0 z hz)
  have hhinj : ∀ z w : ℂ, a < ‖z‖ → a < ‖w‖ → hh z = hh w → z = w := fun z w hz hw e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne')
      (add_left_cancel (hg.inj (hzD z hz) (hzD w hw) e))
  -- the coordinate `z` on the side `B0`
  set ginv : ℂ → ℂ := Function.invFunOn g D with hgid
  have himg : g '' D = Kᶜ := hbij.image_eq
  have hgi : DifferentiableOn ℂ ginv Kᶜ := himg ▸ differentiableOn_invFunOn hDo hg.diff hg.inj
  set ζ : ℂ → ℂ := fun y => (ginv y⁻¹ - c) / ρ with hζd
  set χ : Sph → Sph := fun q => if q = pt 0 then pole else pt (ζ (value q)) with hχd
  have hχ0 : χ (pt 0) = pole := if_pos rfl
  have hχpt : ∀ y : ℂ, y ≠ 0 → χ (pt y) = pt (ζ y) := fun y hy =>
    if_neg (fun e => hy (pt_inj.1 e))
  have hχk : ∀ z : ℂ, a < ‖z‖ → χ (pt (k z)) = pt z := by
    intro z hz
    rw [hχpt _ (hk0 z hz), pt_inj]
    have h2 : ginv (hh z) = c + ρ * z := hg.inj.leftInvOn_invFunOn (hzD z hz)
    show (ginv ((hh z)⁻¹)⁻¹ - c) / ρ = z
    rw [inv_inv, h2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
  have hyK : ∀ y : ℂ, y ≠ 0 → pt y ∈ B0 → y⁻¹ ∈ Kᶜ := fun y hy hyB => by
    refine (hB0c (invert (pt y⁻¹))).1 ?_
    rw [invert_pt_ne (inv_ne_zero hy), inv_inv]
    exact hyB
  have hB : ∀ q ∈ B0, q = pt 0 ∨ ∃ z : ℂ, a < ‖z‖ ∧ q = pt (k z) := by
    intro q hq
    obtain ⟨y, rfl⟩ := (eq_pole_or_pt q).resolve_left (fun e => hpB0 (e ▸ hq))
    by_cases hy : y = 0
    · exact Or.inl (by rw [hy])
    refine Or.inr ⟨ζ y, ?_⟩
    have hm : y⁻¹ ∈ g '' D := himg ▸ hyK y hy hq
    have h2 : ginv y⁻¹ ∈ D := Function.invFunOn_mem hm
    have h3 : g (ginv y⁻¹) = y⁻¹ := Function.invFunOn_eq hm
    have h4 : c + ρ * ζ y = ginv y⁻¹ := by
      show c + ρ * ((ginv y⁻¹ - c) / ρ) = ginv y⁻¹
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
      ring
    have h5 : a < ‖ζ y‖ := by
      have h6 := (hmemD _).1 h2
      rw [← h4, hρn, ← hρa] at h6
      exact lt_of_mul_lt_mul_left h6 hρ.le
    refine ⟨h5, ?_⟩
    show pt y = pt (g (c + ρ * ζ y))⁻¹
    rw [h4, h3, inv_inv]
  set e : Sph → Sph := fun v => invert (OnePoint.map hh v) with hed
  have hepole : e pole = pt 0 := rfl
  have hept : ∀ z : ℂ, a < ‖z‖ → e (pt z) = pt (k z) := fun z hz => invert_pt_ne (hh0 z hz)
  have hecase : ∀ v ∈ Eout a, e v ∈ B0 ∧ χ (e v) = v := by
    intro v hv
    rcases eq_pole_or_pt v with rfl | ⟨z, rfl⟩
    · rw [hepole]
      exact ⟨h1.start, hχ0⟩
    · have hz := pt_mem_Eout.1 hv
      rw [hept z hz]
      exact ⟨hkB z hz, hχk z hz⟩
  have hBχ : ∀ q ∈ B0, χ q ∈ Eout a ∧ e (χ q) = q := by
    intro q hq
    rcases hB q hq with rfl | ⟨z, hz, rfl⟩
    · rw [hχ0]
      exact ⟨pole_mem_Eout a, hepole⟩
    · rw [hχk z hz]
      exact ⟨pt_mem_Eout.2 hz, hept z hz⟩
  have hgt : Tendsto g (cobounded ℂ) (cobounded ℂ) := tendsto_of_sub hg.inf
  have hlin : Tendsto (fun z : ℂ => c + ρ * z) (cobounded ℂ) (cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right _ (-‖c‖)
        ((tendsto_norm_cobounded_atTop (E := ℂ)).const_mul_atTop hρ)))
    refine Eventually.of_forall fun z => ?_
    have := norm_sub_norm_le ((ρ:ℂ) * z) (-c)
    rw [norm_neg, sub_neg_eq_add, add_comm ((ρ:ℂ) * z), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ] at this
    linarith
  have hec : ContinuousOn e (Eout a) :=
    invertHomeo.continuous.comp_continuousOn (continuousOn_map
      (fun z hz => (hhd' z hz).continuousAt.continuousWithinAt) (hgt.comp hlin))
  have hginv : Tendsto ginv (cobounded ℂ ⊓ 𝓟 Kᶜ) (cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun R => ?_)
    obtain ⟨C, hC⟩ := bounded_collar hr hg hbij hKcp (R + ‖c‖)
    rw [eventually_inf_principal]
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop C] with w hw hwK
    have hm : w ∈ g '' D := himg ▸ hwK
    have h2 : ginv w ∈ D := Function.invFunOn_mem hm
    have h3 : g (ginv w) = w := Function.invFunOn_eq hm
    by_contra hlt
    have h4 := norm_sub_le (ginv w) c
    have h5 := hC _ ((hmemD _).1 h2) (by linarith [not_le.1 hlt])
    rw [h3] at h5
    exact absurd h5 (not_le.2 hw)
  have hζinf : Tendsto ζ (𝓝[≠] 0) (cobounded ℂ) := by
    have h2 : Tendsto (fun y : ℂ => ginv y⁻¹) (𝓝[≠] 0) (cobounded ℂ) := by
      refine hginv.comp (tendsto_inf.2 ⟨tendsto_inv₀_nhdsNE_zero, tendsto_principal.2 ?_⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU0.mem_nhds h0U)]
        with y hy hyU
      exact hyK y hy hyU
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have h3 : Tendsto (fun y : ℂ => (‖ginv y⁻¹‖ + (-‖c‖)) / ρ) (𝓝[≠] 0) atTop :=
      (tendsto_atTop_add_const_right _ _
        (tendsto_norm_cobounded_atTop.comp h2)).atTop_div_const hρ
    refine tendsto_atTop_mono (fun y => ?_) h3
    show (‖ginv y⁻¹‖ + (-‖c‖)) / ρ ≤ ‖(ginv y⁻¹ - c) / ρ‖
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, ← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (norm_sub_norm_le _ _) hρ.le
  have hζd' : ∀ y : ℂ, y ≠ 0 → pt y ∈ B0 → DifferentiableAt ℂ ζ y := fun y hy hyB =>
    (((hgi.differentiableAt (hKcp.isClosed.isOpen_compl.mem_nhds (hyK y hy hyB))).comp y
      (differentiableAt_inv hy)).sub_const c).div_const _
  have hχc : ContinuousOn χ B0 := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨y, rfl⟩ := (eq_pole_or_pt q).resolve_left (fun e => hpB0 (e ▸ hq))
    refine openEmbedding_pt.continuousAt_iff.1 ?_
    by_cases hy : y = 0
    · subst hy
      rw [continuousAt_iff_punctured_nhds]
      show Tendsto (χ ∘ pt) (𝓝[≠] 0) (𝓝 (χ (pt 0)))
      rw [hχ0]
      refine (tendsto_pt_cobounded.comp hζinf).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hχpt x hx).symm
    · refine ((continuous_pt'.continuousAt.comp (hζd' y hy hq).continuousAt)).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with x hx
      exact (hχpt x hx).symm
  -- the parts of `B0` far out in the coordinate
  set H : ℝ → Set Sph := fun s => e '' Fout s with hHd
  have hHc : ∀ s, a < s → IsClosed (H s) := fun s hs =>
    ((isClosed_Fout s).isCompact.image_of_continuousOn
      (hec.mono (Fout_subset_Eout hs))).isClosed
  have hHB : ∀ s, a < s → H s ⊆ B0 := by
    rintro s hs _ ⟨v, hv, rfl⟩
    exact (hecase v (Fout_subset_Eout hs hv)).1
  have hH : ∀ s, a < s → ∀ q ∈ B0, (q ∈ H s ↔ χ q ∈ Fout s) := by
    intro s hs q hq
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [(hecase v (Fout_subset_Eout hs hv)).2]
    · exact fun h => ⟨χ q, h, (hBχ q hq).2⟩
  have hHk : ∀ s, a < s → ∀ z : ℂ, a < ‖z‖ → (pt (k z) ∈ H s ↔ s ≤ ‖z‖) := by
    intro s hs z hz
    rw [hH s hs _ (hkB z hz), hχk z hz, pt_mem_Fout]
  have hnH : ∀ s, a < s → ∀ q ∈ B0, q ∉ H s → ∃ z : ℂ, a < ‖z‖ ∧ ‖z‖ < s ∧ q = pt (k z) := by
    intro s hs q hq hn
    rcases hB q hq with rfl | ⟨z, hz, rfl⟩
    · exact absurd ((hH s hs _ hq).2 (hχ0 ▸ pole_mem_Fout s)) hn
    · exact ⟨z, hz, not_le.1 fun h => hn ((hHk s hs z hz).2 h), rfl⟩
  have hLH : ∀ s, a < s → ∀ x ∈ L, x ∉ H s := fun s hs x hx h => hB0L (hHB s hs h) hx
  -- the map on the annulus
  have hTp : ∀ p ∈ O, T p ≠ pole := fun p hpO e => hp' ⟨p, hpO, e⟩
  have hTv : ∀ p ∈ O, pt (value (T p)) = T p := fun p hpO => pt_value (hTp p hpO)
  have hTvi : ∀ p ∈ O, ∀ q ∈ O, value (T p) = value (T q) → p = q := fun p hpO q hqO h =>
    hTi hpO hqO (by rw [← hTv p hpO, ← hTv q hqO, h])
  have hTo : ∀ S : Set Sph, IsOpen S → S ⊆ O → IsOpen (pt ⁻¹' (T '' S)) := by
    intro S hS hSO
    have e' : pt ⁻¹' (T '' S) = (fun x => value (T (pt x))) '' (pt ⁻¹' S) := by
      ext w
      constructor
      · rintro ⟨p, hpS, he⟩
        obtain ⟨x, rfl⟩ := (eq_pole_or_pt p).resolve_left (fun e => hp (e ▸ hSO hpS))
        exact ⟨x, hpS, by show value (T (pt x)) = w; rw [he]; rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨pt x, hx, (hTv _ (hSO hx)).symm⟩
    rw [e']
    refine isOpen_image_of_injOn (hO.preimage continuous_pt')
      (fun x hx => (hTh x hx).differentiableWithinAt) (fun x hx y hy h => ?_)
      (hS.preimage continuous_pt') (preimage_mono hSO)
    exact pt_inj.1 (hTvi _ hx _ hy h)
  set phi : ℂ → ℂ := fun z => value (T (pt (k z))) with hphid
  have hphiT : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → pt (phi z) = T (pt (k z)) := fun z h2 h3 =>
    hTv _ (hkO z h2 h3)
  have hd : DifferentiableOn ℂ phi {z | a < ‖z‖ ∧ ‖z‖ < b} := fun z hz =>
    ((hTh (k z) (hkO z hz.1 hz.2)).comp z (hkd' z hz.1)).differentiableWithinAt
  have hi : InjOn phi {z | a < ‖z‖ ∧ ‖z‖ < b} := by
    intro z hz w hw h
    have h2 := hTvi _ (hkO z hz.1 hz.2) _ (hkO w hw.1 hw.2) h
    exact hhinj z w hz.1 hw.1 (inv_inj.1 (pt_inj.1 h2))
  have A : IGBlueprint.PrintedIV.Sew.Annular phi a b := ⟨ha1, hb1, hd, hi⟩
  have hcurve : ∀ u : ℂ, u ∈ IGBlueprint.PrintedIV.Sew.curve phi →
      ∃ z : ℂ, ‖z‖ = 1 ∧ pt u = T (pt (k z)) := by
    rintro u ⟨z, hz, rfl⟩
    have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨z, h2, hphiT z (h2 ▸ ha1) (h2 ▸ hb1)⟩
  -- the other side of the second loop
  have hB0L' : B0' ⊆ L'ᶜ := h2.union ▸ subset_union_left
  have hpB0' : pole ∉ B0' := fun h => disjoint_left.1 h2.disj h h2.finish
  have hpL' : pole ∉ L' := fun h => by
    have : pole ∈ B0' ∪ B1' := Or.inr h2.finish
    rw [h2.union] at this
    exact this h
  set M : Set Sph := O \ H 1 with hMd
  have hMo : IsOpen M := hO.sdiff (hHc 1 ha1)
  have hMO : M ⊆ O := diff_subset
  set Y : Set Sph := B0' ∪ T '' M with hYd
  set Y0 : Set ℂ := pt ⁻¹' Y with hY0d
  have hY0o : IsOpen Y0 := (h2.open0.preimage continuous_pt').union (hTo M hMo hMO)
  have hY0c : ∀ u ∈ Y0, u ∉ IGBlueprint.PrintedIV.Sew.curve phi := by
    intro u hu hc
    obtain ⟨z, hz, he⟩ := hcurve u hc
    have hza : a < ‖z‖ := hz ▸ ha1
    have hzO : pt (k z) ∈ O := hkO z hza (hz ▸ hb1)
    have hB1 : pt u ∈ B1' := he ▸ hT0 ⟨_, ⟨hzO, hkB z hza⟩, rfl⟩
    rcases hu with h | ⟨m, hm, hme⟩
    · exact disjoint_left.1 h2.disj h hB1
    · have : m = pt (k z) := hTi (hMO hm) hzO (hme.trans he)
      exact hm.2 (this ▸ (hHk 1 ha1 z hza).2 hz.ge)
  set C : Set Sph := ((B0 ∩ χ ⁻¹' Eout 1) ∪ B1)ᶜ with hCd
  have hCc : IsCompact C :=
    (((hχc.isOpen_inter_preimage h1.open0 (isOpen_Eout 1)).union h1.open1).isClosed_compl).isCompact
  have hCB : ∀ q ∈ C, q ∈ L ∨ ∃ z : ℂ, a < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ q = pt (k z) := by
    intro q hq
    rw [hCd, mem_compl_iff, mem_union, not_or] at hq
    by_cases hqL : q ∈ L
    · exact Or.inl hqL
    have hqB : q ∈ B0 := (hB0c q).2 fun h => h.elim hq.2 hqL
    refine Or.inr ?_
    rcases hB q hqB with rfl | ⟨z, hz, rfl⟩
    · exact absurd ⟨hqB, show χ (pt 0) ∈ Eout 1 from hχ0 ▸ pole_mem_Eout 1⟩ hq.1
    · refine ⟨z, hz, not_lt.1 fun h => hq.1 ⟨hqB, ?_⟩, rfl⟩
      show χ (pt (k z)) ∈ Eout 1
      rw [hχk z hz]
      exact pt_mem_Eout.2 h
  have hCO : C ⊆ O := fun q hq => by
    rcases hCB q hq with h | ⟨z, hz, h1z, rfl⟩
    · exact hLO h
    · exact hkO z hz (h1z.trans_lt hb1)
  set Z : Set Sph := closure B0' ∪ T '' C with hZd
  have hZc : IsCompact Z :=
    isClosed_closure.isCompact.union (hCc.image_of_continuousOn (hTc.mono hCO))
  have hpZ : pole ∉ Z := by
    rintro (h | ⟨q, hq, he⟩)
    · rw [h2.closure0] at h
      exact h.elim hpB0' hpL'
    · exact hTp q (hCO hq) he
  have hLM : L ⊆ M := fun x hx => ⟨hLO hx, hLH 1 ha1 x hx⟩
  have hYZ : Y ⊆ Z := by
    rintro v (h | ⟨m, hm, rfl⟩)
    · exact Or.inl (subset_closure h)
    by_cases hm1 : m ∈ B1
    · exact Or.inl (subset_closure (hT1 ⟨m, ⟨hm.1, hm1⟩, rfl⟩))
    refine Or.inr ⟨m, ?_, rfl⟩
    rw [hCd, mem_compl_iff, mem_union, not_or]
    refine ⟨fun h => hm.2 ((hH 1 ha1 m h.1).2 (Eout_subset_Fout 1 h.2)), hm1⟩
  have hZY : ∀ u : ℂ, pt u ∈ Z → u ∈ Y0 ∨ u ∈ IGBlueprint.PrintedIV.Sew.curve phi := by
    rintro u (h | ⟨q, hq, he⟩)
    · rw [h2.closure0] at h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rw [← hTL] at h
        exact Or.inl (Or.inr (image_mono hLM h))
    rcases hCB q hq with h | ⟨z, hz, h1z, rfl⟩
    · exact Or.inl (Or.inr ⟨q, hLM h, he⟩)
    rcases lt_or_eq_of_le h1z with h | h
    · refine Or.inl (Or.inr ⟨_, ⟨hkO z hz (h.trans hb1), fun hm => ?_⟩, he⟩)
      exact absurd ((hHk 1 ha1 z hz).1 hm) (not_le.2 h)
    · refine Or.inr ⟨z, mem_sphere_zero_iff_norm.2 h, pt_inj.1 ?_⟩
      rw [hphiT z hz (h ▸ hb1)]
      exact he
  set Z0 : Set ℂ := pt ⁻¹' Z with hZ0d
  have hZ0c : IsCompact Z0 := isCompact_preimage_pt hZc hpZ
  have hY0Z : Y0 ⊆ Z0 := preimage_mono hYZ
  have hclop : ∀ S : Set ℂ, IsPreconnected S → S ⊆ (IGBlueprint.PrintedIV.Sew.curve phi)ᶜ →
      (S ∩ Y0).Nonempty → S ⊆ Y0 := by
    intro S hS hSc hne
    refine hS.subset_of_closure_inter_subset hY0o hne fun u hu => ?_
    have h3 : u ∈ Z0 := closure_minimal hY0Z hZ0c.isClosed hu.1
    exact (hZY u h3).resolve_right (hSc hu.2)
  have hin : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < 1 → phi z ∈ Y0 := by
    intro z h3 h4
    show pt (phi z) ∈ Y
    rw [hphiT z h3 (h4.trans hb1)]
    refine Or.inr ⟨_, ⟨hkO z h3 (h4.trans hb1), fun hm => ?_⟩, rfl⟩
    exact absurd ((hHk 1 ha1 z h3).1 hm) (not_le.2 h4)
  -- the curve is positively oriented
  set z1 : ℂ := (((a + 1) / 2 : ℝ) : ℂ) with hz1d
  set z2 : ℂ := (((1 + b) / 2 : ℝ) : ℂ) with hz2d
  have hnz : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hz1 : z1 ∈ IGBlueprint.PrintedIV.Sew.ann a 1 := by
    have h3 : ‖z1‖ = (a + 1) / 2 := hnz _ (by linarith)
    exact ⟨by rw [h3]; linarith, by rw [h3]; linarith⟩
  have hz2 : z2 ∈ IGBlueprint.PrintedIV.Sew.ann 1 b := by
    have h3 : ‖z2‖ = (1 + b) / 2 := hnz _ (by linarith)
    exact ⟨by rw [h3]; linarith, by rw [h3]; linarith⟩
  have hsub1 : IGBlueprint.PrintedIV.Sew.ann a 1 ⊆ IGBlueprint.PrintedIV.Sew.ann a b :=
    fun w hw => ⟨hw.1, hw.2.trans hb1⟩
  have himc : phi '' IGBlueprint.PrintedIV.Sew.ann a 1 ⊆
      (IGBlueprint.PrintedIV.Sew.curve phi)ᶜ :=
    A.image_subset_compl hsub1 fun z hz => hz.2.ne
  have hor : (IGBlueprint.PrintedIV.Sew.inside phi).Nonempty := by
    obtain ⟨R, hR0, hR⟩ := A.exists_far
    obtain ⟨R2, hR2⟩ := hZ0c.isBounded.exists_norm_le
    set u0 : ℂ := ((max R R2 + 1 : ℝ) : ℂ) with hu0d
    have h3 : ‖u0‖ = max R R2 + 1 := hnz _ (by linarith [le_max_left R R2])
    obtain ⟨hu0c, hu0w⟩ := hR u0 (by rw [h3]; linarith [le_max_left R R2])
    have hOc : IsOpen (IGBlueprint.PrintedIV.Sew.curve phi)ᶜ :=
      A.isCompact_curve.isClosed.isOpen_compl
    set W0 := connectedComponentIn (IGBlueprint.PrintedIV.Sew.curve phi)ᶜ u0 with hW0
    have hW0s : W0 ⊆ (IGBlueprint.PrintedIV.Sew.curve phi)ᶜ := connectedComponentIn_subset _ _
    have hu0W : u0 ∈ W0 := mem_connectedComponentIn hu0c
    rcases A.two_sides (r1 := a) (r2 := b) ha0.le le_rfl ha1 hb1 le_rfl hu0c with h | h
    · exfalso
      have h4 : W0 ⊆ Y0 := hclop W0 isPreconnected_connectedComponentIn hW0s
        ⟨phi z1, h (mem_image_of_mem _ hz1), hin z1 hz1.1 hz1.2⟩
      have h5 := hR2 u0 (hY0Z (h4 hu0W))
      rw [h3] at h5
      linarith [le_max_right R R2]
    · have h4 : IGBlueprint.PrintedIV.Sew.wind phi (phi z2) = 0 := by
        rw [A.wind_const hOc.connectedComponentIn isPreconnected_connectedComponentIn hW0s
          (h (mem_image_of_mem _ hz2)) hu0W]
        exact hu0w
      have h5 := A.wind_jump (r1 := a) (r2 := b) ha0.le le_rfl ha1 hb1 le_rfl hz1 hz2
      rw [h4, zero_add] at h5
      exact ⟨phi z1, (IGBlueprint.PrintedIV.Sew.mem_inside_iff phi _).2
        ⟨himc (mem_image_of_mem _ hz1), h5⟩⟩
  obtain ⟨hsin, -, -⟩ := A.sides hor
  have hinside : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < 1 → phi z ∈ IGBlueprint.PrintedIV.Sew.inside phi :=
    fun z h3 h4 => hsin z h3 (norm_nonneg _) h4
  have hinY : IGBlueprint.PrintedIV.Sew.inside phi ⊆ Y0 := by
    have e' : IGBlueprint.PrintedIV.Sew.inside phi =
        {u | u ∉ IGBlueprint.PrintedIV.Sew.curve phi ∧ IGBlueprint.PrintedIV.Sew.wind phi u = 1} :=
      Set.ext fun u => IGBlueprint.PrintedIV.Sew.mem_inside_iff phi u
    have h3 := (A.isPreconnected_side hor (r1 := a) (r2 := b) ha0.le le_rfl ha1 hb1 le_rfl).1
    rw [← e'] at h3
    refine hclop _ h3 (fun u hu => ((IGBlueprint.PrintedIV.Sew.mem_inside_iff phi u).1 hu).1)
      ⟨phi z1, hinside z1 hz1.1 hz1.2, hin z1 hz1.1 hz1.2⟩
  -- the loop of the second side lies inside the curve
  have hLin : ∀ x ∈ L, value (T x) ∈ IGBlueprint.PrintedIV.Sew.inside phi ∧
      value (T x) ∈ closure (pt ⁻¹' B0') := by
    intro x hx
    have hxO := hLO hx
    set ux := value (T x) with huxd
    have huxp : pt ux = T x := hTv x hxO
    have huxc : ux ∈ closure (pt ⁻¹' B0') := by
      rw [← openEmbedding_pt.isOpenMap.preimage_closure_eq_closure_preimage continuous_pt']
      show pt ux ∈ closure B0'
      rw [h2.closure0, huxp]
      exact Or.inr (hTL ▸ mem_image_of_mem T hx)
    refine ⟨?_, huxc⟩
    have huxY : ux ∈ Y0 := by
      show pt ux ∈ Y
      rw [huxp]
      exact Or.inr ⟨x, hLM hx, rfl⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 A.isCompact_curve.isClosed.isOpen_compl ux
      (hY0c ux huxY)
    have hW : IsOpen ((O ∩ T ⁻¹' (pt '' ball ux δ)) \ H 1) :=
      (hTc.isOpen_inter_preimage hO (openEmbedding_pt.isOpenMap _ isOpen_ball)).sdiff (hHc 1 ha1)
    have hxW : x ∈ (O ∩ T ⁻¹' (pt '' ball ux δ)) \ H 1 :=
      ⟨⟨hxO, ux, mem_ball_self hδ, huxp⟩, hLH 1 ha1 x hx⟩
    have hxc : x ∈ closure B0 := h1.closure0 ▸ Or.inr hx
    obtain ⟨q, hqW, hqB⟩ := mem_closure_iff.1 hxc _ hW hxW
    obtain ⟨z, h3, h4, rfl⟩ := hnH 1 ha1 q hqB hqW.2
    obtain ⟨v, hv, hve⟩ := hqW.1.2
    have hphiv : phi z ∈ ball ux δ := by
      have : v = phi z := pt_inj.1 (hve.trans (hphiT z h3 (h4.trans hb1)).symm)
      exact this ▸ hv
    have h5 := (IGBlueprint.PrintedIV.Sew.mem_inside_iff phi _).1 (hinside z h3 h4)
    refine (IGBlueprint.PrintedIV.Sew.mem_inside_iff phi _).2 ⟨hb (mem_ball_self hδ), ?_⟩
    rw [A.wind_const isOpen_ball (convex_ball ux δ).isPreconnected hb (mem_ball_self hδ) hphiv]
    exact h5.2
  have hE0 : pt ⁻¹' B0' ⊆ IGBlueprint.PrintedIV.Sew.inside phi := by
    obtain ⟨x, hx⟩ := h1.connected.nonempty
    obtain ⟨hxin, hxc⟩ := hLin x hx
    have hE0o : IsOpen (pt ⁻¹' B0') := h2.open0.preimage continuous_pt'
    have hE0c : pt ⁻¹' B0' ⊆ (IGBlueprint.PrintedIV.Sew.curve phi)ᶜ :=
      fun u hu => hY0c u (Or.inl hu)
    have hio : IsOpen (IGBlueprint.PrintedIV.Sew.inside phi) := by
      have e' : IGBlueprint.PrintedIV.Sew.inside phi = {u | u ∉ IGBlueprint.PrintedIV.Sew.curve phi
          ∧ IGBlueprint.PrintedIV.Sew.wind phi u = 1} :=
        Set.ext fun u => IGBlueprint.PrintedIV.Sew.mem_inside_iff phi u
      rw [e']
      exact A.isOpen_side 1
    obtain ⟨e0, he0i, he0⟩ := mem_closure_iff.1 hxc _ hio hxin
    intro u hu
    refine (IGBlueprint.PrintedIV.Sew.mem_inside_iff phi u).2 ⟨hE0c hu, ?_⟩
    rw [A.wind_const hE0o (isPreconnected_preimage_pt h2.conn0.isPreconnected hpB0') hE0c hu he0]
    exact ((IGBlueprint.PrintedIV.Sew.mem_inside_iff phi e0).1 he0i).2
  -- sewing
  obtain ⟨F, G, r', r1, har', hr'1, h1r1, hr1b, hFd, hFi, hGd, hGi, hFO, hFG, hcomp⟩ :=
    IGBlueprint.PrintedIV.Sew.sew_curve ha1 hb1 hd hi hor
  have har1 : a < r1 := ha1.trans h1r1
  have hFt : Tendsto F (cobounded ℂ) (cobounded ℂ) :=
    tendsto_of_sub (hFO.trans_tendsto tendsto_inv₀_cobounded)
  set Gd : Set ℂ := IGBlueprint.PrintedIV.Sew.inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}
    with hGdd
  have hGdo : IsOpen Gd := by
    have e' : IGBlueprint.PrintedIV.Sew.inside phi =
        {u | u ∉ IGBlueprint.PrintedIV.Sew.curve phi ∧ IGBlueprint.PrintedIV.Sew.wind phi u = 1} :=
      Set.ext fun u => IGBlueprint.PrintedIV.Sew.mem_inside_iff phi u
    have h3 : IsOpen (IGBlueprint.PrintedIV.Sew.inside phi) := by
      rw [e']
      exact A.isOpen_side 1
    exact h3.union (A.isOpen_image (IGBlueprint.PrintedIV.Sew.isOpen_ann r' r1)
      fun z hz => ⟨har'.trans_lt hz.1, hz.2.trans_le hr1b⟩)
  have hkey : ∀ v ∈ Gd, ∀ z : ℂ, r1 ≤ ‖z‖ → G v ≠ F z := by
    intro v hv z hz he
    have hdis : ∀ u ∈ IGBlueprint.PrintedIV.Sew.inside phi, G u ≠ F z := fun u hu h =>
      disjoint_left.1 hcomp.disjoint (mem_image_of_mem F (h1r1.le.trans hz)) ⟨u, hu, h⟩
    rcases hv with hv | ⟨w, hw, rfl⟩
    · exact hdis v hv he
    rcases lt_or_ge ‖w‖ 1 with h | h
    · exact hdis _ (hinside w (har'.trans_lt hw.1) h) he
    · rw [← hFG w hw.1 hw.2] at he
      have : w = z := hFi hw.1 (hr'1.trans (h1r1.trans_le hz)) he
      exact absurd (this ▸ hw.2) (not_lt.2 hz)
  set W : Set Sph := O \ H r1 with hWd
  have hWo : IsOpen W := hO.sdiff (hHc r1 har1)
  have hWO : W ⊆ O := diff_subset
  have hLW : L ⊆ W := fun x hx => ⟨hLO hx, hLH r1 har1 x hx⟩
  have hTW : ∀ q ∈ W, value (T q) ∈ Gd := by
    intro q hq
    by_cases hqL : q ∈ L
    · exact Or.inl (hLin q hqL).1
    by_cases hqB1 : q ∈ B1
    · refine Or.inl (hE0 ?_)
      show pt (value (T q)) ∈ B0'
      rw [hTv q hq.1]
      exact hT1 ⟨q, ⟨hq.1, hqB1⟩, rfl⟩
    have hqB : q ∈ B0 := (hB0c q).2 fun h => h.elim hqB1 hqL
    obtain ⟨z, h3, h4, rfl⟩ := hnH r1 har1 q hqB hq.2
    rcases lt_or_ge ‖z‖ 1 with h | h
    · exact Or.inl (hinside z h3 h)
    · exact Or.inr ⟨z, ⟨hr'1.trans_le h, h4⟩, rfl⟩
  have hdom : ∀ p ∈ B0' ∪ T '' W, p ≠ pole ∧ value p ∈ Gd := by
    rintro p (h | ⟨q, hq, rfl⟩)
    · have hpp : p ≠ pole := fun e => hpB0' (e ▸ h)
      refine ⟨hpp, Or.inl (hE0 ?_)⟩
      show pt (value p) ∈ B0'
      rwa [pt_value hpp]
    · exact ⟨hTp q (hWO hq), hTW q hq⟩
  set P : Set Sph := B0 ∩ χ ⁻¹' Eout r' with hPd
  have hPo : IsOpen P := hχc.isOpen_inter_preimage h1.open0 (isOpen_Eout r')
  have hPW : B0 ∪ W = P ∪ W := by
    refine Subset.antisymm (union_subset (fun q hq => ?_) subset_union_right)
      (union_subset_union_left _ inter_subset_left)
    by_cases h : χ q ∈ Eout r'
    · exact Or.inl ⟨hq, h⟩
    refine Or.inr ?_
    rcases hB q hq with rfl | ⟨z, hz, rfl⟩
    · exact absurd (hχ0 ▸ pole_mem_Eout r') h
    rw [hχk z hz, pt_mem_Eout, not_lt] at h
    have h3 : ‖z‖ < r1 := h.trans_lt (hr'1.trans h1r1)
    exact ⟨hkO z hz (h3.trans_le hr1b), fun hm => absurd ((hHk r1 har1 z hz).1 hm) (not_le.2 h3)⟩
  set Ψ : Sph → Sph := fun q => if q ∈ W then pt (G (value (T q))) else OnePoint.map F (χ q)
    with hΨd
  set Ψ' : Sph → Sph := fun p => pt (G (value p)) with hΨ'd
  have hΨW : ∀ q ∈ W, Ψ q = pt (G (value (T q))) := fun q hq => if_pos hq
  have hΨP : ∀ q ∈ P, Ψ q = OnePoint.map F (χ q) := by
    intro q hq
    by_cases hqW : q ∈ W
    swap
    · exact if_neg hqW
    rw [hΨW q hqW]
    obtain ⟨hqB, hqE⟩ := hq
    obtain ⟨z, h3, h4, rfl⟩ := hnH r1 har1 q hqB hqW.2
    have h5 : r' < ‖z‖ := by
      have h6 : χ (pt (k z)) ∈ Eout r' := hqE
      rwa [hχk z h3, pt_mem_Eout] at h6
    rw [hχk z h3]
    show pt (G (phi z)) = pt (F z)
    rw [hFG z h5 h4]
  have hout : ∀ q ∈ B0 ∪ W, q ∉ W → q ∈ B0 ∧ χ q ∈ Fout r1 := by
    intro q hq hn
    have hqB : q ∈ B0 := hq.resolve_right hn
    refine ⟨hqB, (hH r1 har1 q hqB).1 ?_⟩
    by_contra h
    obtain ⟨z, h3, h4, he⟩ := hnH r1 har1 q hqB h
    exact hn ⟨he ▸ hkO z h3 (h4.trans_le hr1b), h⟩
  have hFsub : Fout r1 ⊆ Eout r' := Fout_subset_Eout (hr'1.trans h1r1)
  have hmapinj : InjOn (OnePoint.map F) (Fout r1) := by
    intro v hv w hw h
    rcases eq_pole_or_pt v with rfl | ⟨x, rfl⟩ <;> rcases eq_pole_or_pt w with rfl | ⟨y, rfl⟩
    · rfl
    · exact absurd h.symm (pt_ne_pole (F y))
    · exact absurd h (pt_ne_pole (F x))
    · rw [pt_inj]
      exact hFi (pt_mem_Eout.1 (hFsub hv)) (pt_mem_Eout.1 (hFsub hw)) (pt_inj.1 h)
  have hmix : ∀ q ∈ B0 ∪ W, q ∉ W → ∀ v ∈ Gd, OnePoint.map F (χ q) ≠ pt (G v) := by
    intro q hq hn v hv h
    obtain ⟨-, hqF⟩ := hout q hq hn
    rcases eq_pole_or_pt (χ q) with h3 | ⟨z, h3⟩
    · rw [h3] at h
      exact pt_ne_pole _ h.symm
    · rw [h3] at h hqF
      exact hkey v hv z (pt_mem_Fout.1 hqF) (pt_inj.1 h).symm
  have hΨinj : InjOn Ψ (B0 ∪ W) := by
    intro q hq p hp h
    by_cases hqW : q ∈ W <;> by_cases hpW : p ∈ W
    · rw [hΨW q hqW, hΨW p hpW, pt_inj] at h
      exact hTvi q (hWO hqW) p (hWO hpW) (hGi (hTW q hqW) (hTW p hpW) h)
    · rw [hΨW q hqW, show Ψ p = OnePoint.map F (χ p) from if_neg hpW] at h
      exact absurd h.symm (hmix p hp hpW _ (hTW q hqW))
    · rw [hΨW p hpW, show Ψ q = OnePoint.map F (χ q) from if_neg hqW] at h
      exact absurd h (hmix q hq hqW _ (hTW p hpW))
    · rw [show Ψ q = OnePoint.map F (χ q) from if_neg hqW,
        show Ψ p = OnePoint.map F (χ p) from if_neg hpW] at h
      obtain ⟨hqB, hqF⟩ := hout q hq hqW
      obtain ⟨hpB, hpF⟩ := hout p hp hpW
      have h3 := hmapinj hqF hpF h
      rw [← (hBχ q hqB).2, ← (hBχ p hpB).2, h3]
  have hΨ'inj : InjOn Ψ' (B0' ∪ T '' W) := by
    intro p hp q hq h
    have h3 := hGi (hdom p hp).2 (hdom q hq).2 (pt_inj.1 h)
    rw [← pt_value (hdom p hp).1, ← pt_value (hdom q hq).1, h3]
  have hPE : MapsTo χ P (Eout r') := fun q hq => hq.2
  have hΨc : ContinuousOn Ψ (B0 ∪ W) := by
    rw [hPW]
    refine ContinuousOn.union_of_isOpen ?_ ?_ hPo hWo
    · have hFc : ContinuousOn (OnePoint.map F) (Eout r') :=
        continuousOn_map hFd.continuousOn hFt
      exact (hFc.comp (hχc.mono inter_subset_left) hPE).congr hΨP
    · refine ContinuousOn.congr ?_ hΨW
      exact continuous_pt'.comp_continuousOn (hGd.continuousOn.comp
        (continuousOn_value.comp (hTc.mono hWO) fun q hq => hTp q (hWO hq)) hTW)
  have hΨ'c : ContinuousOn Ψ' (B0' ∪ T '' W) :=
    continuous_pt'.comp_continuousOn (hGd.continuousOn.comp
      (continuousOn_value.mono fun p hp => (hdom p hp).1) fun p hp => (hdom p hp).2)
  have hcover : Ψ '' (B0 ∪ W) ∪ Ψ' '' (B0' ∪ T '' W) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases eq_pole_or_pt y with rfl | ⟨w, rfl⟩
    · refine Or.inl ⟨pt 0, Or.inl h1.start, ?_⟩
      have h3 : pt 0 ∉ W := fun h => h0 (hWO h)
      rw [show Ψ (pt 0) = OnePoint.map F (χ (pt 0)) from if_neg h3, hχ0]
      rfl
    have hw : w ∈ F '' {z | 1 ≤ ‖z‖} ∪ G '' IGBlueprint.PrintedIV.Sew.inside phi := by
      have : F '' {z | 1 ≤ ‖z‖} ∪ G '' IGBlueprint.PrintedIV.Sew.inside phi = univ :=
        hcomp.sup_eq_top
      rw [this]
      trivial
    rcases hw with ⟨z, hz, rfl⟩ | ⟨u, hu, rfl⟩
    · have hza : a < ‖z‖ := ha1.trans_le hz
      have hP : pt (k z) ∈ P := ⟨hkB z hza, by
        show χ (pt (k z)) ∈ Eout r'
        rw [hχk z hza]
        exact pt_mem_Eout.2 (hr'1.trans_le hz)⟩
      refine Or.inl ⟨_, Or.inl (hkB z hza), ?_⟩
      rw [hΨP _ hP, hχk z hza]
      rfl
    · have hY : pt u ∈ Y := hinY hu
      refine Or.inr ⟨pt u, ?_, rfl⟩
      rcases hY with h | h
      · exact Or.inl h
      · refine Or.inr (image_mono (fun q (hq : q ∈ M) => ?_) h)
        exact ⟨hq.1, fun hm => hq.2 (image_mono (Fout_anti h1r1.le) hm)⟩
  have hagree : ∀ z ∈ B0 ∪ W, ∀ z' ∈ B0' ∪ T '' W, (Ψ z = Ψ' z' ↔ z ∈ W ∧ z' = T z) := by
    intro q hq p hp
    constructor
    · intro h
      by_cases hqW : q ∈ W
      · refine ⟨hqW, ?_⟩
        rw [hΨW q hqW] at h
        have h3 := hGi (hTW q hqW) (hdom p hp).2 (pt_inj.1 h)
        rw [← pt_value (hdom p hp).1, ← h3, hTv q (hWO hqW)]
      · rw [show Ψ q = OnePoint.map F (χ q) from if_neg hqW] at h
        exact absurd h (hmix q hq hqW _ (hdom p hp).2)
    · rintro ⟨hqW, rfl⟩
      exact hΨW q hqW
  have hΨo : ∀ S, S ⊆ B0 ∪ W → IsOpen S → IsOpen (Ψ '' S) := by
    intro S hS hSo
    have e' : Ψ '' S = Ψ '' (S ∩ P) ∪ Ψ '' (S ∩ W) := by
      rw [← image_union, ← inter_union_distrib_left, inter_eq_left.2 (hPW ▸ hS)]
    rw [e']
    refine IsOpen.union ?_ ?_
    · have e1 : Ψ '' (S ∩ P) = OnePoint.map F '' (Eout r' ∩ e ⁻¹' S) := by
        rw [image_congr (fun q (hq : q ∈ S ∩ P) => hΨP q hq.2), ← image_image (OnePoint.map F) χ]
        congr 1
        ext v
        constructor
        · rintro ⟨q, ⟨hqS, hqB, hqE⟩, rfl⟩
          refine ⟨hqE, ?_⟩
          show e (χ q) ∈ S
          rwa [(hBχ q hqB).2]
        · rintro ⟨hv, hvS⟩
          have hva : v ∈ Eout a := by
            rcases eq_pole_or_pt v with rfl | ⟨x, rfl⟩
            · exact pole_mem_Eout a
            · exact pt_mem_Eout.2 (har'.trans_lt (pt_mem_Eout.1 hv))
          obtain ⟨h3, h4⟩ := hecase v hva
          exact ⟨e v, ⟨hvS, h3, show χ (e v) ∈ Eout r' by rw [h4]; exact hv⟩, h4⟩
      rw [e1]
      have hsub : Eout r' ⊆ Eout a := by
        intro v hv
        rcases eq_pole_or_pt v with rfl | ⟨x, rfl⟩
        · exact pole_mem_Eout a
        · exact pt_mem_Eout.2 (har'.trans_lt (pt_mem_Eout.1 hv))
      exact isOpen_map_image hFd hFi hFt
        ((hec.mono hsub).isOpen_inter_preimage (isOpen_Eout r') hSo) inter_subset_left
    · have hSW : IsOpen (S ∩ W) := hSo.inter hWo
      have hSWO : S ∩ W ⊆ O := inter_subset_right.trans hWO
      have e1 : Ψ '' (S ∩ W) = pt '' (G '' (pt ⁻¹' (T '' (S ∩ W)))) := by
        have e2 : pt ⁻¹' (T '' (S ∩ W)) = (fun q => value (T q)) '' (S ∩ W) := by
          ext w
          constructor
          · rintro ⟨q, hq, he⟩
            exact ⟨q, hq, by show value (T q) = w; rw [he]; rfl⟩
          · rintro ⟨q, hq, rfl⟩
            exact ⟨q, hq, (hTv q (hSWO hq)).symm⟩
        rw [e2, image_image, image_image]
        exact image_congr fun q hq => hΨW q hq.2
      rw [e1]
      refine openEmbedding_pt.isOpenMap _ (isOpen_image_of_injOn hGdo hGd hGi
        (hTo _ hSW hSWO) ?_)
      rintro w ⟨q, hq, he⟩
      have h3 : w = value (T q) := by rw [he]; rfl
      exact h3 ▸ hTW q hq.2
  have hΨ'o : ∀ S, S ⊆ B0' ∪ T '' W → IsOpen S → IsOpen (Ψ' '' S) := by
    intro S hS hSo
    have h3 : pole ∉ S := fun h => (hdom _ (hS h)).1 rfl
    have e1 : Ψ' '' S = pt '' (G '' (pt ⁻¹' S)) := by
      conv_lhs => rw [← image_preimage_pt h3]
      rw [image_image, image_image]
      rfl
    rw [e1]
    refine openEmbedding_pt.isOpenMap _ (isOpen_image_of_injOn hGdo hGd hGi
      (hSo.preimage continuous_pt') fun w hw => ?_)
    exact (hdom _ (hS hw)).2
  -- the normalization
  have h0G : (0:ℂ) ∈ IGBlueprint.PrintedIV.Sew.inside phi := hE0 h2.start
  set p0 : ℂ := G 0 with hp0
  set μ : Sph ≃ₜ Sph := toPole p0 with hμ
  have hΨ0 : Ψ (pt 0) = pole := by
    have h3 : pt 0 ∉ W := fun h => h0 (hWO h)
    rw [show Ψ (pt 0) = OnePoint.map F (χ (pt 0)) from if_neg h3, hχ0]
    rfl
  have hΦc : ContinuousOn (μ ∘ Ψ) (B0 ∪ W) := μ.continuous.comp_continuousOn hΨc
  have hμp : μ pole = pt 0 := rfl
  have hBWo : IsOpen (B0 ∪ W) := h1.open0.union hWo
  -- holomorphy away from the point `0`
  have hhol : ∀ x : ℂ, x ≠ 0 → pt x ∈ B0 ∪ W → μ (Ψ (pt x)) ≠ pole →
      DifferentiableAt ℂ (fun y => value (μ (Ψ (pt y)))) x := by
    intro x hx0 hx hne
    have hfin : ∀ w : ℂ, Ψ (pt x) = pt w → w - p0 ≠ 0 := by
      intro w hw h
      refine hne ?_
      rw [hw, sub_eq_zero.1 h]
      exact toPole_self p0
    by_cases hxW : pt x ∈ W
    · have hev : ∀ᶠ y in 𝓝 x, pt y ∈ W :=
        (hWo.preimage continuous_pt').mem_nhds hxW
      have hd1 : DifferentiableAt ℂ (fun y => (G (value (T (pt y))) - p0)⁻¹) x :=
        (((hGd.differentiableAt (hGdo.mem_nhds (hTW _ hxW))).comp x
          (hTh x (hWO hxW))).sub_const p0).inv (hfin _ (hΨW _ hxW))
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      rw [hΨW _ hy, hμ, value_toPole]
    · have hxP : pt x ∈ P := by
        rw [hPW] at hx
        exact hx.resolve_right hxW
      have hev : ∀ᶠ y in 𝓝 x, pt y ∈ P ∧ y ≠ 0 :=
        Filter.Eventually.and ((hPo.preimage continuous_pt').mem_nhds hxP)
          (isOpen_compl_singleton.mem_nhds hx0)
      have hPsi : ∀ y : ℂ, pt y ∈ P → y ≠ 0 → Ψ (pt y) = pt (F (ζ y)) := by
        intro y hy hy0
        rw [hΨP _ hy, hχpt y hy0]
        rfl
      have hζr : r' < ‖ζ x‖ := by
        have h3 : χ (pt x) ∈ Eout r' := hxP.2
        rwa [hχpt x hx0, pt_mem_Eout] at h3
      have hd1 : DifferentiableAt ℂ (fun y => (F (ζ y) - p0)⁻¹) x :=
        (((hFd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hζr)).comp x
          (hζd' x hx0 hxP.1)).sub_const p0).inv (hfin _ (hPsi x hxP hx0))
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      rw [hPsi y hy.1 hy.2, hμ, value_toPole]
  refine ⟨W, μ ∘ Ψ, μ ∘ Ψ', ?_⟩
  refine
    { openW := hWo, loop := hLW, sub := hWO, cont := hΦc
      inj := μ.injective.comp_injOn hΨinj
      cont' := μ.continuous.comp_continuousOn hΨ'c
      inj' := μ.injective.comp_injOn hΨ'inj
      cover := ?_, agree := ?_, opn := ?_, opn' := ?_, zero := ?_, zero' := ?_, holo := ?_,
      holo' := ?_ }
  · rw [image_comp, image_comp, ← image_union, hcover, image_univ, μ.surjective.range_eq]
  · intro q hq p hp
    exact μ.injective.eq_iff.trans (hagree q hq p hp)
  · intro S hS hSo
    rw [image_comp]
    exact μ.isOpenMap _ (hΨo S hS hSo)
  · intro S hS hSo
    rw [image_comp]
    exact μ.isOpenMap _ (hΨ'o S hS hSo)
  · show μ (Ψ (pt 0)) = pt 0
    rw [hΨ0, hμp]
  · show μ (pt (G (value (pt 0)))) = pole
    exact toPole_self p0
  · intro x hx hne
    change DifferentiableAt ℂ (fun y => value (μ (Ψ (pt y)))) x
    change μ (Ψ (pt x)) ≠ pole at hne
    by_cases hx0 : x = 0
    swap
    · exact hhol x hx0 hx hne
    subst hx0
    have hcΦ : ContinuousAt (fun y => μ (Ψ (pt y))) 0 :=
      (hΦc.continuousAt (hBWo.mem_nhds hx)).comp continuous_pt'.continuousAt
    have h00 : μ (Ψ (pt 0)) = pt 0 := by rw [hΨ0, hμp]
    have hcv : ContinuousAt (fun y => value (μ (Ψ (pt y)))) 0 := by
      refine ContinuousAt.comp (g := value) ?_ hcΦ
      exact continuousOn_value.continuousAt (isOpen_compl_singleton.mem_nhds hne)
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      hcv).differentiableAt
    have hev : ∀ᶠ y in 𝓝 (0:ℂ), pt y ∈ B0 ∪ W ∧ μ (Ψ (pt y)) ≠ pole :=
      Filter.Eventually.and ((hBWo.preimage continuous_pt').mem_nhds hx) (hcΦ.eventually_ne hne)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with y hy hy0
    exact hhol y hy0 hy.1 hy.2
  · intro x hx hne
    change DifferentiableAt ℂ (fun y => value (μ (pt (G (value (pt y)))))) x
    change μ (pt (G (value (pt x)))) ≠ pole at hne
    have hxG : x ∈ Gd := (hdom _ hx).2
    have h3 : G x - p0 ≠ 0 := by
      intro h
      refine hne ?_
      show μ (pt (G x)) = pole
      rw [sub_eq_zero.1 h]
      exact toPole_self p0
    have e1 : (fun y => value (μ (pt (G (value (pt y)))))) = fun y => (G y - p0)⁻¹ := by
      funext y
      exact value_toPole p0 (G y)
    rw [e1]
    exact ((hGd.differentiableAt (hGdo.mem_nhds hxG)).sub_const p0).inv h3

end IGBlueprint.Lib.N76_4
