import IGBlueprint.Lib.N78_MypTrn
import IGBlueprint.Lib.N78_MypLch
import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N13_2FinOv
import IGBlueprint.Lib.N6_4FinJoin
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N4_1Seg

/-!
# Node 78.1, `SameStep`: from the nests to the edge

Two curves from 0 in the closed half plane, `c` in the head chart and `X` in the tip chart. If in every nest of a family which exhausts the image of the transition map the curve `c` up to the
inner edge is the image of `X` (`hseg`), then the two images on the sphere agree up to the edge `E` (`same_through`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Myp.Pic (Z)

attribute [-instance] IGBlueprint.curveTopology

/-- The first time is a hit, or there is no hit. -/
theorem hit_or {A : Set Sph} (hA : IsClosed A) (c : Curve) :
    c.run (c.firstTime A) ∈ A ∨ c.firstTime A = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∉ A := by
  obtain ⟨-, h1⟩ := N37_3.firstTime_mem c A
  rcases (N37_3.firstTime_le_iff hA c _).1 le_rfl with h | ⟨t, ht, hm⟩
  · have h1 : c.firstTime A = 1 := le_antisymm h1 h
    by_cases h2 : ∃ t ∈ Icc (0 : ℝ) 1, c.run t ∈ A
    · obtain ⟨t, ht, hm⟩ := h2
      have h3 : t = 1 := le_antisymm ht.2 (h1 ▸ N37_3.firstTime_le ht hm)
      left; rw [h1, ← h3]; exact hm
    · push Not at h2; exact Or.inr ⟨h1, h2⟩
  · rw [← N17_2Chart.run_coe] at hm
    rw [le_antisymm (N37_3.firstTime_le t.2 hm) ht]; exact Or.inl hm

/-- If the curve is off `A` up to `t`, then it is at or before its first time. -/
theorem le_first {A : Set Sph} (hA : IsClosed A) {c : Curve} {t : ℝ} (ht : t ≤ 1) (h : ∀ s ∈ Icc (0 : ℝ) t, c.run s ∉ A) : t ≤ c.firstTime A := by
  by_contra hn
  rcases hit_or hA c with h1 | ⟨h1, -⟩
  · exact h _ ⟨(N37_3.firstTime_mem c A).1, (not_le.1 hn).le⟩ h1
  · rw [h1] at hn; exact hn ht

/-- The base of a cap is off its edge. -/
theorem off_cap {A : Cap} (hA : A.valid) {z : ℂ} (hz : z ∈ points A.inside ∪ Complex.ofReal '' Ioo A.l A.r) : pt z ∉ A.edge.trace := by
  obtain ⟨-, -, ⟨hC, -⟩, h1, h2, h3, -⟩ := hA
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact (comp_sub h3 ⟨z, hz, rfl⟩ : _ ∈ half \ A.edge.trace).2
  · rintro ⟨t, ht, e⟩
    have e : A.edge.run t = realPt x := e
    rcases ht.1.eq_or_lt with h | h
    · rw [← h] at e
      have h4 : realPt A.l = realPt x := h1.symm.trans e
      exact hx.1.ne (Complex.ofReal_injective (OnePoint.coe_injective h4))
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h'] at e
      have h4 : realPt A.r = realPt x := h2.symm.trans e
      exact hx.2.ne' (Complex.ofReal_injective (OnePoint.coe_injective h4))
    · exact real_off x (e ▸ hC.2.1 ⟨t, ⟨h, h'⟩, rfl⟩)

section Main
variable {y : Curve} {E D V : Set Sph} {f₁ f : SphereMap} {φ : ℂ → ℂ} {b : ℝ → ℝ} {W : Word} {α : ℂ → ℝ} {N : Nest} {c X : Curve}

theorem off_E (P : Pic y E D V f₁ f) {u : ℂ} (hu : u ∈ Wh (Z E f)) : f (pt u) ∉ E := by
  rcases hu with h | ⟨x, hx, rfl⟩
  · exact fun hE => (comp_sub P.VC (P.e.1.2.2.1.mapsTo ⟨u, h, rfl⟩)).2 (Or.inl hE)
  · exact hx

/-- A point of the closed inner cap comes from a point `u`; the launch takes it to `u`. -/
theorem inner_pt (T : Tr E f₁ f φ b) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f)) {p : Sph}
    (hp : p ∈ closure (onSphere N.inner.inside)) : ∃ u ∈ Wh (Z E f), p = pt (ext φ b u) ∧ (bl φ (Z E f) b W α).embed p = pt u := by
  obtain ⟨h1, h2⟩ := N28_2P2.mem_closure_points hN.2.2.1 (N4_1.closure_inner_subset hN hp)
  obtain ⟨u, hu, e⟩ := hcl h2
  refine ⟨u, hu, by rw [e, h1], ?_⟩
  rw [← h1, bl_pt, ← e, T.toVal.bk_ext hu]

/-- One nest: the pieces up to the inner edge have the same image, and both are off the edge `E`. -/
theorem one_nest (T : Tr E f₁ f φ b) (P : Pic y E D V f₁ f) (hc0 : c.start = pt 0) (hc : c.trace ⊆ closure half) (hX0 : X.start = pt 0)
    (hX : X.trace ⊆ closure half) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f)) (hB : (bl φ (Z E f) b W α).valid N)
    (hseg : c.through N.inner.edge.trace = (bl φ (Z E f) b W α).segment N X) :
    (c.through N.inner.edge.trace).map f₁ = (X.through ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace)).map f ∧
      (∀ t ∈ Icc 0 (c.firstTime N.inner.edge.trace), f₁ (c.run t) ∉ E) ∧
      ∀ t ∈ Icc 0 (X.firstTime ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace)), f (X.run t) ∉ E := by
  set B := bl φ (Z E f) b W α with hBd
  have hin := fun (p : Sph) (hp : p ∈ closure (onSphere N.inner.inside)) => inner_pt (W := W) (α := α) T hN hcl hp
  have hFc := N4_1.isCompact_F hN hB
  have hci : closure (onSphere N.inner.inside) ⊆ closure half := closure_mono fun p ⟨z, hz, e⟩ => ⟨z, N4_1.inside_le_hWin hN.1 hz, e⟩
  have hinv : ∀ p ∈ closure (onSphere N.inner.inside), InverseOn B.embed (closure (onSphere N.outer.inside)) (B.embed p) = p := fun p hp => by
    have h1 : ∃ x, x ∈ closure (onSphere N.outer.inside) ∧ B.embed x = B.embed p := ⟨p, N4_1.closure_inner_subset hN hp, rfl⟩
    have h2 := Classical.epsilon_spec h1
    exact hB.2.2.2.1 h2.1 (N4_1.closure_inner_subset hN hp) h2.2
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hseg]
    show ((X.through (B.embed '' N.inner.edge.trace)).map _).map f₁ = _
    have htr := N4_1.segment_trace_subset hN hB hX0 hX
    rw [N7_3Base.curve_map_map hFc isClosed_closure.isCompact P.e₁.2 (N4_1.continuousOn_inverseOn hN hB) (by
      rintro _ ⟨p, hp, rfl⟩; rw [hinv p hp]; exact hci hp) htr]
    refine N17_2Chart.map_congr htr ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [Function.comp_apply, hinv p hp]
    obtain ⟨u, hu, e1, e2⟩ := hin p hp
    rw [e2, e1, T.eq hu]
  · obtain ⟨u, hu, e1, -⟩ := hin _ (N37_3.run_mem_closure hN.1 hc0 hc ht.1 ht.2)
    rw [e1, T.eq hu]; exact off_E P hu
  · have h0 : X.run 0 ∈ B.embed '' closure (onSphere N.inner.inside) := by
      have h1 : X.run 0 = pt 0 := hX0
      rw [h1, ← hB.2.1]
      refine ⟨pt 0, ?_, rfl⟩
      rw [zero_eq]; exact N4_1.realPt_mem_closure hN.1 ⟨hN.1.1.le, hN.1.2.1.le⟩
    obtain ⟨p, hp, e⟩ := N4_1.run_mem_of_local hFc.isClosed (N4_1.hloc_launch hN hB) h0 hX ht.1 ht.2
    obtain ⟨u, hu, -, e2⟩ := hin p hp
    rw [← e, e2]; exact off_E P hu

/-- A nest which holds `c` up to the time `t`. -/
theorem find_nest (T : Tr E f₁ f φ b) (P : Pic y E D V f₁ f) (hc0 : c.start = pt 0) (hc : c.trace ⊆ closure half) {𝒩 : Set Nest} (h𝒩 : ∀ N ∈ 𝒩, N.valid)
    (hex : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Wh (Z E f) → ∃ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) ∧
      MapsTo (ext φ b) Q (points N.inner.inside ∪ Complex.ofReal '' Ioo N.inner.l N.inner.r)) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (hE : ∀ s ∈ Icc 0 t, f₁ (c.run s) ∉ E) :
    ∃ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) ∧ ∀ s ∈ Icc 0 t, c.run s ∉ N.inner.edge.trace := by
  set S := c.run '' Icc 0 t with hS
  have hcr := N17_2Window.continuous_run c
  have hSc : S ⊆ closure half := by rintro _ ⟨s, hs, rfl⟩; exact hc ⟨s, ⟨hs.1, hs.2.trans ht⟩, rfl⟩
  have hcov := T.cover P (isPreconnected_Icc.image _ hcr.continuousOn) hSc ⟨0, ⟨le_rfl, ht0⟩, hc0⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hE s hs)
  have hSk : IsCompact (pt ⁻¹' S) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_).2 (isCompact_Icc.image hcr)
    rintro q hq; obtain ⟨z, -, e⟩ := hcov hq; exact ⟨z, e⟩
  have hu : ∀ z ∈ pt ⁻¹' S, ∃ u ∈ Wh (Z E f), ext φ b u = z := fun z hz => by
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hcov hz
    exact ⟨u, hu, OnePoint.coe_injective e⟩
  have hbc : ContinuousOn (bk φ (Z E f) b) (pt ⁻¹' S) := fun z hz => by
    obtain ⟨u, hu', rfl⟩ := hu z hz
    exact (T.toVal.bk_cont hu').mono fun w hw => N1_1.mem_closure_half (hSc hw)
  obtain ⟨N, hN, h1, h2⟩ := hex _ (hSk.image_of_continuousOn hbc) (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu', rfl⟩ := hu z hz
    rwa [T.toVal.bk_ext hu'])
  refine ⟨N, hN, h1, fun s hs => ?_⟩
  obtain ⟨_, ⟨u, hu', rfl⟩, e⟩ := hcov ⟨s, hs, rfl⟩
  rw [← e]
  refine off_cap (h𝒩 N hN).1 (h2 ⟨ext φ b u, ?_, T.toVal.bk_ext hu'⟩)
  show pt (ext φ b u) ∈ S
  rw [e]; exact ⟨s, hs, rfl⟩

/-- **From the nests to the edge.** -/
theorem same_through (T : Tr E f₁ f φ b) (P : Pic y E D V f₁ f) (hc0 : c.start = pt 0) (hc : c.trace ⊆ closure half) (hX0 : X.start = pt 0)
    (hX : X.trace ⊆ closure half) {𝒩 : Set Nest} (h𝒩 : ∀ N ∈ 𝒩, N.valid)
    (hex : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Wh (Z E f) → ∃ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) ∧
      MapsTo (ext φ b) Q (points N.inner.inside ∪ Complex.ofReal '' Ioo N.inner.l N.inner.r))
    (hB : ∀ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) → (bl φ (Z E f) b W α).valid N)
    (hseg : ∀ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh (Z E f) → c.through N.inner.edge.trace = (bl φ (Z E f) b W α).segment N X) :
    (c.map f₁).through E = (X.map f).through E := by
  rw [(N11_3Fin.through_map hc P.e₁.2 P.Ec).1, (N11_3Fin.through_map hX P.e.2 P.Ec).1]
  set k₁ := closure half ∩ f₁ ⁻¹' E with hk₁
  set k := closure half ∩ f ⁻¹' E with hk
  have c₁ : IsClosed k₁ := P.e₁.2.preimage_isClosed_of_isClosed isClosed_closure P.Ec
  have ck : IsClosed k := P.e.2.preimage_isClosed_of_isClosed isClosed_closure P.Ec
  set τ := c.firstTime k₁ with hτ
  set σ := X.firstTime k with hσ
  obtain ⟨hτ0, hτ1⟩ := N37_3.firstTime_mem c k₁
  have one := fun N hN hcl => one_nest (W := W) (α := α) T P hc0 hc hX0 hX (h𝒩 N hN) hcl (hB N hN hcl) (hseg N hN hcl)
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half := fun t ht => hc ⟨t, ht, rfl⟩
  have hXm : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ closure half := fun t ht => hX ⟨t, ht, rfl⟩
  rcases hit_or c₁ c with hh | ⟨hh, hno⟩
  · -- `c` hits the edge at `τ`
    have hτp : 0 < τ := by
      refine lt_of_le_of_ne hτ0 fun h => ?_
      rw [← hτ, ← h] at hh
      have h1 : c.run 0 = pt 0 := hc0
      rw [h1] at hh
      have h2 : f₁ (pt 0) ∈ E := hh.2
      rw [P.h₁] at h2; exact P.tipE h2
    set t : ℕ → ℝ := fun n => τ * (1 - 1 / ((n : ℝ) + 1)) with ht
    have hn1 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
    have htn : ∀ n, 0 ≤ t n ∧ t n < τ := fun n => ⟨mul_nonneg hτ0 (by linarith [(hn1 n).2]), by
      have := mul_pos hτp (hn1 n).1
      show τ * (1 - 1 / ((n : ℝ) + 1)) < τ; linarith⟩
    have hoff : ∀ n, ∀ s ∈ Icc 0 (t n), f₁ (c.run s) ∉ E := fun n s hs hE => by
      have h1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((htn n).2.le.trans hτ1)⟩
      exact absurd (N37_3.firstTime_le h1 (show c.run s ∈ k₁ from ⟨hcm s h1, hE⟩)) (not_le.2 (hs.2.trans_lt (htn n).2))
    choose M hM hMc hMe using fun n => find_nest T P hc0 hc h𝒩 hex (htn n).1 ((htn n).2.le.trans hτ1) (hoff n)
    set s : ℕ → ℝ := fun n => c.firstTime (M n).inner.edge.trace with hs
    set r : ℕ → ℝ := fun n => X.firstTime ((bl φ (Z E f) b W α).embed '' (M n).inner.edge.trace) with hr
    have hst : ∀ n, t n ≤ s n := fun n => le_first (N19_2.isCompact_trace _).isClosed ((htn n).2.le.trans hτ1) (hMe n)
    have hsτ : ∀ n, s n ≤ τ := fun n => le_first c₁ (N37_3.firstTime_mem c _).2 fun u hu h => (one _ (hM n) (hMc n)).2.1 u hu h.2
    have hrσ : ∀ n, r n ≤ σ := fun n => le_first ck (N37_3.firstTime_mem X _).2 fun u hu h => (one _ (hM n) (hMc n)).2.2 u hu h.2
    have hlt : Tendsto t atTop (𝓝 τ) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := h1.const_mul τ
      simpa [ht] using h2
    have hls : Tendsto s atTop (𝓝 τ) := tendsto_of_tendsto_of_tendsto_of_le_of_le hlt tendsto_const_nhds hst hsτ
    obtain ⟨ρ, hρ, κ, hκ, hlr⟩ := isCompact_Icc.tendsto_subseq fun n => N37_3.firstTime_mem X ((bl φ (Z E f) b W α).embed '' (M n).inner.edge.trace)
    have hcf₁ : Continuous (f₁ ∘ N8_1Fin.fold) := P.e₁.2.comp_continuous N8_1Fin.continuous_fold N8_1Fin.fold_mem
    have hcf : Continuous (f ∘ N8_1Fin.fold) := P.e.2.comp_continuous N8_1Fin.continuous_fold N8_1Fin.fold_mem
    have hm : ∀ {g : SphereMap} {d : Curve}, d.trace ⊆ closure half → d.map (g ∘ N8_1Fin.fold) = d.map g := fun hd =>
      N17_2Chart.map_congr hd fun p hp => by rw [Function.comp_apply, N8_1Fin.fold_eq hp]
    have hpt : ∀ {d : Curve} (_ : d.trace ⊆ closure half) {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → (d.part 0 u).trace ⊆ closure half := fun hd u hu => by
      rw [N15_1.trace_part _ le_rfl hu.1 hu.2]
      rintro _ ⟨v, hv, rfl⟩; exact hd ⟨v, ⟨hv.1, hv.2.trans hu.2⟩, rfl⟩
    have l1 : Tendsto (fun n => (c.part 0 (s (κ n))).map (f₁ ∘ N8_1Fin.fold)) atTop (𝓝 ((c.part 0 τ).map (f₁ ∘ N8_1Fin.fold))) :=
      ((N17_2Chart.continuous_mapCurve hcf₁).tendsto _).comp (HalfDiscLine.tendsto_part c (hls.comp hκ.tendsto_atTop))
    have l2 : Tendsto (fun n => (X.part 0 (r (κ n))).map (f ∘ N8_1Fin.fold)) atTop (𝓝 ((X.part 0 ρ).map (f ∘ N8_1Fin.fold))) :=
      ((N17_2Chart.continuous_mapCurve hcf).tendsto _).comp (HalfDiscLine.tendsto_part X hlr)
    have l3 : ∀ n, (c.part 0 (s (κ n))).map (f₁ ∘ N8_1Fin.fold) = (X.part 0 (r (κ n))).map (f ∘ N8_1Fin.fold) := fun n => by
      rw [hm (hpt hc (N37_3.firstTime_mem c _)), hm (hpt hX (N37_3.firstTime_mem X _))]
      exact (one _ (hM (κ n)) (hMc (κ n))).1
    have l4 := tendsto_nhds_unique (l1.congr l3) l2
    rw [hm (hpt hc ⟨hτ0, hτ1⟩), hm (hpt hX hρ)] at l4
    have h5 := congrArg Curve.finish l4
    rw [N6_4Fin.finish_part_map hc P.e₁.2 le_rfl hτ0 hτ1, N6_4Fin.finish_part_map hX P.e.2 le_rfl hρ.1 hρ.2] at h5
    have h6 : σ ≤ ρ := N37_3.firstTime_le hρ ⟨hXm ρ hρ, show f (X.run ρ) ∈ E from h5 ▸ hh.2⟩
    have h7 : ρ ≤ σ := le_of_tendsto hlr (Eventually.of_forall fun n => hrσ (κ n))
    show (c.part 0 τ).map f₁ = (X.part 0 σ).map f
    rw [l4, le_antisymm h7 h6]
  · -- `c` never hits the edge
    obtain ⟨N, hN, hcl, hNe⟩ := find_nest T P hc0 hc h𝒩 hex zero_le_one le_rfl fun s hs hE => hno s hs ⟨hcm s hs, hE⟩
    obtain ⟨o1, -, o3⟩ := one N hN hcl
    have hEc : IsClosed ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace) := N4_1.isClosed_E (h𝒩 N hN) (hB N hN hcl)
    have hs1 : c.firstTime N.inner.edge.trace = 1 := le_antisymm (N37_3.firstTime_mem c _).2 (le_first (N19_2.isCompact_trace _).isClosed le_rfl hNe)
    have hr1 : X.firstTime ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace) = 1 := by
      rcases hit_or hEc X with ⟨p, hp, e⟩ | h
      · exfalso
        have hpc : p ∈ closure (onSphere N.inner.inside) := frontier_subset_closure (by rw [N4_1.frontier_of_valid (h𝒩 N hN).1]; exact Or.inl hp)
        have h1 := hseg N hN hcl
        have h2 := congrArg Curve.finish h1
        have h3 : ((bl φ (Z E f) b W α).segment N X).finish = InverseOn (bl φ (Z E f) b W α).embed (closure (onSphere N.outer.inside))
            (X.through ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace)).finish :=
          (N7_4Fin.map_facts' ((N4_1.continuousOn_inverseOn (h𝒩 N hN) (hB N hN hcl)).mono (N4_1.segment_trace_subset (h𝒩 N hN) (hB N hN hcl) hX0 hX))).2.1
        have h4 : (X.through ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace)).finish = (bl φ (Z E f) b W α).embed p := (N1_1J.part_finish _ _ _).trans e.symm
        have h5 : InverseOn (bl φ (Z E f) b W α).embed (closure (onSphere N.outer.inside)) ((bl φ (Z E f) b W α).embed p) = p := by
          have a1 : ∃ x, x ∈ closure (onSphere N.outer.inside) ∧ (bl φ (Z E f) b W α).embed x = (bl φ (Z E f) b W α).embed p :=
            ⟨p, N4_1.closure_inner_subset (h𝒩 N hN) hpc, rfl⟩
          have a2 := Classical.epsilon_spec a1
          exact (hB N hN hcl).2.2.2.1 a2.1 (N4_1.closure_inner_subset (h𝒩 N hN) hpc) a2.2
        have h6 : (c.through N.inner.edge.trace).finish = c.run 1 := by
          show (c.part 0 (c.firstTime N.inner.edge.trace)).finish = _
          rw [N1_1J.part_finish, hs1]
        rw [h6, h3, h4, h5] at h2
        exact hNe 1 ⟨zero_le_one, le_rfl⟩ (h2 ▸ hp)
      · exact h.1
    have hσ1 : σ = 1 := le_antisymm (N37_3.firstTime_mem X _).2 (le_first ck le_rfl fun u hu h => o3 u (by rw [hr1]; exact hu) h.2)
    have o1 : (c.part 0 (c.firstTime N.inner.edge.trace)).map f₁ = (X.part 0 (X.firstTime ((bl φ (Z E f) b W α).embed '' N.inner.edge.trace))).map f := o1
    show (c.part 0 τ).map f₁ = (X.part 0 σ).map f
    rw [hτ, hh, hσ1]; rw [hs1, hr1] at o1; exact o1

end Main
end IGBlueprint.Lib.N78_Myp
