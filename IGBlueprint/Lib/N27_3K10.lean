import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 27.3: a first contact lies in a frame with rational cuts

`exists_small_region`: every neighborhood of a point contains the closure of a listed region around it.
`exists_cuts`: the cuts for two paths whose pasts accumulate at one point each. `frame_first`: a first
contact of two fine rays lies in a listed region with rational cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K10

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

/-- Every neighborhood of a point contains the closure of a listed region around this point. -/
theorem exists_small_region {c : ℂ} {W : Set ℂ} (hW : W ∈ 𝓝 c) :
    ∃ D ∈ regions, IsOpen D ∧ c ∈ D ∧ closure D ⊆ W := by
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  have h2 : IsPreconnected ({c} : Set ℂ)ᶜ :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) c).isPreconnected
  obtain ⟨D, hD, h3, h4⟩ := N27_5Fin.exists_region isCompact_singleton h2 isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self hε)) isBounded_ball
  exact ⟨D, hD, N27_5Fin.regions_open hD, h3 rfl,
    ((closure_mono h4).trans closure_ball_subset_closedBall).trans h1⟩

/-- **The cuts.** The past of `a` accumulates only at `z`, and `z`, `z'` lie in the closed pasts. -/
theorem exists_cuts {a b : Passage} (pa : IsPath a) (pb : IsPath b) {z z' : ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hz : z ∉ D) (hz' : z' ∉ D)
    (ca : ∀ t ∈ a.I, a.earlier t ⊆ insert z (a.pos '' (a.I ∩ Iic t)))
    (za : ∀ t ∈ a.I, z ∈ a.earlier t) (zb : ∀ t ∈ b.I, z' ∈ b.earlier t)
    {T s t : ℝ} (h : a.firstAt b T s t) (hs : a.pos s ∈ D) :
    ∃ s₀ s₁ t₀ t₁ : ℚ, s ∈ Ioo (s₀ : ℝ) s₁ ∧ t ∈ Ioo (t₀ : ℝ) t₁ ∧ (s₁ : ℝ) < T ∧
      Frm D a b s₀ s₁ t₀ t₁ := by
  obtain ⟨-, hsT, h1, h2, h3, h4⟩ := h
  have hf : a.fresh s := by
    refine ⟨h1.1, ⟨h1.2.1.1, mem_Iic.2 le_rfl⟩, fun N hN hc => h1.2.2 N hN (closure_mono ?_ hc)⟩
    exact image_mono fun x hx => ⟨⟨hx.1.1, le_trans hx.1.2 hsT.le⟩, hx.2⟩
  obtain ⟨p, q, -, hps, hsq, hqT, hpq⟩ := N27_5Fin.exists_freshInterval pa hf (sub_one_lt s) hsT
  obtain ⟨p', q', -, hpt, htq, -, hpq'⟩ :=
    N27_5Fin.exists_freshInterval pb h2 (sub_one_lt t) (lt_add_one t)
  have hca : ContinuousAt a.pos s := N28_2Fin.localArc_cont h1.1
  have hcb : ContinuousAt b.pos t := N28_2Fin.localArc_cont h2.1
  -- the first cut of `b`
  obtain ⟨l, u, htl, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hcb.preimage_mem_nhds (hD.mem_nhds (h3 ▸ hs)))
  obtain ⟨t₀, k1, k2⟩ := exists_rat_btwn (max_lt hpt htl.1)
  obtain ⟨k3, k4⟩ := max_lt_iff.1 k1
  have offb := N27_5Fin.fresh_off hpq' k3.le
  have hsb : a.pos s ∉ b.earlier t₀ :=
    h3 ▸ disjoint_left.1 offb (mem_image_of_mem _ ⟨k2, htq.le⟩)
  -- the cuts of `a`
  obtain ⟨l', u', hsl, hlu'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hca.preimage_mem_nhds
    ((hD.sdiff (N28_2Fin.isClosed_earlier (a := b) (s := t₀))).mem_nhds ⟨hs, hsb⟩))
  obtain ⟨s₀, j1, j2⟩ := exists_rat_btwn (max_lt hps hsl.1)
  obtain ⟨j3, j4⟩ := max_lt_iff.1 j1
  obtain ⟨s₁, i1, i2⟩ := exists_rat_btwn (lt_min hsq hsl.2)
  obtain ⟨i3, i4⟩ := lt_min_iff.1 i2
  have offa := N27_5Fin.fresh_off hpq j3.le
  have hta : b.pos t ∉ a.earlier s₀ :=
    h3 ▸ disjoint_left.1 offa (mem_image_of_mem _ ⟨j2, hsq.le⟩)
  have hA : ∀ y ∈ Icc (s₀ : ℝ) s₁, a.pos y ∈ D \ b.earlier t₀ := fun y hy =>
    hlu' ⟨j4.trans_le hy.1, hy.2.trans_lt i4⟩
  -- the second cut of `b`
  obtain ⟨l₂, u₂, htl₂, hlu₂⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hcb.preimage_mem_nhds
    ((hD.sdiff (N28_2Fin.isClosed_earlier (a := a) (s := s₀))).mem_nhds ⟨h3 ▸ hs, hta⟩))
  obtain ⟨t₁, m1, m2⟩ := exists_rat_btwn (lt_min htq htl₂.2)
  obtain ⟨m3, m4⟩ := lt_min_iff.1 m2
  have hsI : (s₀ : ℝ) ∈ a.I := hpq.2.1 ⟨j3.le, (j2.trans hsq).le⟩
  have htI : (t₀ : ℝ) ∈ b.I := hpq'.2.1 ⟨k3.le, (k2.trans htq).le⟩
  have hB : ∀ y ∈ Icc (t₀ : ℝ) t₁, b.pos y ∈ D \ a.earlier s₀ := fun y hy => by
    rcases lt_or_ge y t with hy1 | hy1
    · have hyD : b.pos y ∈ D := hlu ⟨k4.trans_le hy.1, hy1.trans htl.2⟩
      refine ⟨hyD, fun hc => ?_⟩
      rcases ca _ hsI hc with e | ⟨x, hx, e⟩
      · exact hz (e ▸ hyD)
      · exact disjoint_left.1 h4 ⟨y, ⟨hpq'.2.1 ⟨k3.le.trans hy.1, hy1.le.trans htq.le⟩, hy1⟩, rfl⟩
          ⟨x, ⟨hx.1, hx.2.trans (j2.trans hsT).le⟩, e⟩
    · exact hlu₂ ⟨htl₂.1.trans_le hy1, hy.2.trans_lt m4⟩
  refine ⟨s₀, s₁, t₀, t₁, ⟨j2, i1⟩, ⟨k2, m1⟩, i3.trans hqT, j2.trans i1, k2.trans m1,
    hpq.2.1 ⟨(hps.trans i1).le, i3.le⟩, hpq'.2.1 ⟨(hpt.trans m1).le, m3.le⟩,
    (N28_2Fin.injOn_fresh hpq).mono (Icc_subset_Icc j3.le i3.le),
    (N28_2Fin.injOn_fresh hpq').mono (Icc_subset_Icc k3.le m3.le),
    image_subset_iff.2 fun y hy => (hA y hy).1, image_subset_iff.2 fun y hy => (hB y hy).1,
    offa.mono_left (image_mono (Ioc_subset_Ioc le_rfl i3.le)),
    offb.mono_left (image_mono (Ioc_subset_Ioc le_rfl m3.le)),
    disjoint_left.2 ?_, disjoint_left.2 ?_, ⟨z, za _ hsI, hz⟩, ⟨z', zb _ htI, hz'⟩,
    ⟨s, ⟨j2, i1⟩, t, ⟨k2, m1⟩, h3⟩⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (hA y hy).2
  · rintro _ ⟨y, hy, rfl⟩; exact (hB y hy).2

/-- The ray does not return to its starting point. -/
theorem ray_ne {U : Window} {z : ℂ} {γ : Ray} (h : Fine (around U z) γ) {k θ t : ℝ}
    (ht : t ∈ (Passage.ray U z γ k θ).I) : (Passage.ray U z γ k θ).pos t ≠ z := by
  show (Passage.fromRay U z γ (.flow k 0 0) θ 0).pos t ≠ z
  rw [h.pos_eq ht]
  exact fun h0 => h.ne_zero ht (by simpa using h0)

set_option linter.unusedVariables false in
/-- **A first contact lies in a frame**: a listed region with rational cuts. -/
theorem frame_first {k : ℝ} (hk : flowing k) {U : Window} {z z' : ℂ} {θ θ' : ℝ} {γ γ' : Ray}
    (hF : Fine (around U z) γ) (hF' : Fine (around U z') γ') (hU : U ≠ ⊤) {T s t : ℝ} :
    let a := Passage.ray U z γ k θ; let b := Passage.ray U z' γ' k θ'
    a.firstAt b T s t → ∀ W : Set ℂ, IsOpen W → a.pos s ∈ W → ∃ D ∈ regions, closure D ⊆ W ∧ ∃ s₀ s₁ t₀ t₁ : ℚ,
      s ∈ Ioo (s₀ : ℝ) s₁ ∧ t ∈ Ioo (t₀ : ℝ) t₁ ∧ (s₁ : ℝ) < T ∧ Frm D a b s₀ s₁ t₀ t₁ := by
  intro a b h W hW hsW
  have h1 : a.pos s ≠ z := ray_ne hF h.2.2.1.2.1.1
  have h2 : a.pos s ≠ z' := h.2.2.2.2.1 ▸ ray_ne hF' h.2.2.2.1.2.1.1
  have h3 : W ∩ ({z}ᶜ ∩ {z'}ᶜ) ∈ 𝓝 (a.pos s) :=
    (hW.inter (isOpen_compl_singleton.inter isOpen_compl_singleton)).mem_nhds ⟨hsW, h1, h2⟩
  obtain ⟨D, hD, hDo, hsD, hDW⟩ := exists_small_region h3
  refine ⟨D, hD, hDW.trans inter_subset_left, exists_cuts hF.isPath hF'.isPath hDo
    (fun hz => (hDW (subset_closure hz)).2.1 rfl) (fun hz => (hDW (subset_closure hz)).2.2 rfl)
    (fun t ht => (hF.earlier_subset ht).trans (insert_subset_insert (image_mono fun x hx =>
      ⟨N28_2Fin.low_alive ht hx, hx⟩)))
    (fun t ht => hF.seed_mem ht) (fun t ht => hF'.seed_mem ht) h hsD⟩

end IGBlueprint.Lib.N27_3K10
