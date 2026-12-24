import IGBlueprint.Lib.N78_MypTop
import IGBlueprint.Lib.N78_MypExt
import IGBlueprint.Lib.N11_4RchJor
import IGBlueprint.Lib.N14_1FinTrcCorArc

/-!
# Node 78.1, `SameStep`: the interval at the tip

`no_return`: the real points where `f` is off the edge form one interval around 0. (An arc from the tip along the head and the wall separates; the edge is connected to infinity.)
`Tr`: the transition map with its interval and values. `Tr.cover`: a connected set in the closed half plane which starts at 0 and which `f₁` keeps off the edge lies in the image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint.Lib.N37_4Fin (Edge)
open IGBlueprint.Lib.N78_Myp.Pic (Z)

theorem jarc_sub {A : Set ℂ} {x y w : ℂ} (h : JArc A x y) (hw : w ∈ A) : ∃ A' ⊆ A, JArc A' x w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨β, hc, hi, rfl, rfl, rfl⟩
  · rw [mem_singleton_iff.1 hw]; exact ⟨_, Subset.rfl, jarc_pt x⟩
  · obtain ⟨t, ht, rfl⟩ := hw
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact ⟨{β 0}, singleton_subset_iff.2 ⟨0, i0, rfl⟩, jarc_pt _⟩
    · have m : MapsTo (fun s : ℝ => t * s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
      refine ⟨(fun s => β (t * s)) '' Icc 0 1, ?_, Or.inr ⟨fun s => β (t * s), hc.comp (by fun_prop) m, fun s hs s' hs' e => ?_, by simp, by simp, rfl⟩⟩
      · rintro _ ⟨s, hs, rfl⟩; exact ⟨_, m hs, rfl⟩
      · exact mul_left_cancel₀ h0.ne' (hi (m hs) (m hs') e)

/-- Points of a real segment from 0. -/
theorem seg_real {t : ℝ} {z : ℂ} (hz : z ∈ segment ℝ (0 : ℂ) (t : ℂ)) : ∃ s : ℝ, z = s ∧ (0 ≤ s ∧ s ≤ t ∨ t ≤ s ∧ s ≤ 0) := by
  obtain ⟨a, c, ha, hc, h1, rfl⟩ := hz
  refine ⟨c * t, by simp, ?_⟩
  have hc1 : c ≤ 1 := by linarith
  rcases le_total 0 t with h | h
  · exact Or.inl ⟨mul_nonneg hc h, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hc h⟩

namespace Pic
variable {y : Curve} {E D V : Set Sph} {f₁ f : SphereMap}

theorem yp (P : Pic y E D V f₁ f) : pole ∉ y.trace := fun h => disjoint_left.1 P.yE h P.pE

/-- The head as an arc in the plane, from the tip to 0. -/
theorem arcY (P : Pic y E D V f₁ f) : ∃ A : Set ℂ, JArc A (value y.finish) 0 ∧ pt '' A ⊆ y.trace ∧ y.trace ⊆ pt '' A := by
  have hv : ∀ q ∈ y.trace, pt (value q) = q := fun q hq => N14_2Fin.pt_value_eq fun e => P.yp (e ▸ hq)
  rcases P.ys with ⟨hs, -⟩ | hc
  · have m : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv' : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (y.run (1 - t))) = y.run (1 - t) := fun t ht => hv _ ⟨_, m ht, rfl⟩
    refine ⟨(fun t => value (y.run (1 - t))) '' Icc 0 1, Or.inr ⟨_, ?_, fun s hs' t ht e => ?_, by simp [Curve.finish], ?_, rfl⟩, ?_, ?_⟩
    · refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ hv')
      exact (N1_2.continuousOn_run y).comp (by fun_prop) m
    · have h1 := hs (m hs') (m ht) (by rw [← hv' s hs', ← hv' t ht]; exact congrArg pt e)
      linarith
    · have h0 : y.run 0 = pt 0 := P.y0
      show value (y.run (1 - 1)) = 0
      rw [sub_self, h0]; rfl
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_, m ht, (hv' t ht).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, ⟨1 - t, m ht, rfl⟩, by rw [hv' _ (m ht)]; simp⟩
  · have h1 := P.tipY
    have ht : y.trace = {pt 0} := by rw [hc, DefectA06.trace_const]
    rw [ht] at h1 ⊢
    rw [mem_singleton_iff.1 h1]
    exact ⟨{0}, jarc_pt 0, by simp, by simp⟩

/-- A real point where `f` is off the edge: an arc from the tip to its image, off the edge and off the component. -/
theorem arcTo (P : Pic y E D V f₁ f) {x : ℝ} (hx : f (realPt x) ∉ E) :
    ∃ A : Set ℂ, JArc A (value y.finish) (value (f (realPt x))) ∧ pt '' A ⊆ (y.trace ∪ halfᶜ) \ E := by
  obtain ⟨A, hA, h1, h2⟩ := P.arcY
  have hyE : ∀ q ∈ y.trace, q ∈ (y.trace ∪ halfᶜ) \ E := fun q hq => ⟨Or.inl hq, disjoint_left.1 P.yE hq⟩
  by_cases hy : f (realPt x) ∈ y.trace
  · obtain ⟨w, hw, e⟩ := h2 hy
    rw [← e]
    obtain ⟨A', hA', h3⟩ := jarc_sub hA hw
    exact ⟨A', h3, fun q hq => hyE q (h1 (image_mono hA' hq))⟩
  · have hcl : f (realPt x) ∈ closure half := closure_mono P.vh (img_cl P.e (real_cl x))
    rcases cl_cases hcl with h | h | ⟨t, h⟩
    · rcases P.side (real_cl x) (real_off x) with h' | h' | h'
      exacts [absurd h' hx, absurd h' hy, absurd h h']
    · exact absurd (h ▸ P.pE) hx
    rw [h] at hx ⊢
    have hseg : ∀ z ∈ segment ℝ (0 : ℂ) (t : ℂ), pt z ∈ (y.trace ∪ halfᶜ) \ E := fun z hz => by
      obtain ⟨s, rfl, hs⟩ := seg_real hz
      refine ⟨Or.inr (real_off s), fun hE => ?_⟩
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0, Complex.ofReal_zero] at hE
        exact disjoint_left.1 P.yE ⟨0, ⟨le_rfl, zero_le_one⟩, P.y0⟩ hE
      refine hx (P.out s t hE ?_)
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨lt_of_le_of_ne h3 hs0.symm, h4⟩
      · exact Or.inr ⟨h3, lt_of_le_of_ne h4 hs0⟩
    obtain ⟨z, hz, A', hA', h3, h4⟩ := hA.first (jarc_seg (0 : ℂ) (t : ℂ)).compact.isClosed (left_mem_segment ℝ _ _)
    have h5 : segment ℝ z (t : ℂ) ⊆ segment ℝ 0 (t : ℂ) := (convex_segment _ _).segment_subset hz (right_mem_segment ℝ _ _)
    refine ⟨A' ∪ segment ℝ z (t : ℂ), h3.union (jarc_seg z _) fun q hq => h4 ⟨hq.1, h5 hq.2⟩, ?_⟩
    rintro _ ⟨w, hw | hw, rfl⟩
    · exact hyE _ (h1 ⟨w, hA' hw, rfl⟩)
    · exact hseg w (h5 hw)

/-- **No return.** Beyond a point on the edge the chart stays on the edge. -/
theorem no_return (P : Pic y E D V f₁ f) {s x : ℝ} (h : 0 < s ∧ s < x ∨ x < s ∧ s < 0) (hs : f (realPt s) ∈ E) : f (realPt x) ∈ E := by
  by_contra hx
  obtain ⟨A, hA, hAo⟩ := P.arcTo hx
  have hx0 : x ≠ 0 := by rintro rfl; rcases h with h | h <;> linarith [h.1, h.2]
  have hv : ∀ q ∈ closure half, f q ∉ E → pt (value (f q)) = f q := fun q _ hE => N14_2Fin.pt_value_eq fun e => hE (e ▸ P.pE)
  have hvt : pt (value y.finish) = y.finish := N14_2Fin.pt_value_eq fun e => P.tipE (e ▸ P.pE)
  have hvx := hv _ (real_cl x) hx
  obtain ⟨N₁, n1, n2, n3, n4⟩ := P.join _ (real_cl s) (real_off s) hs
  obtain ⟨N₂, m1, m2, m3, m4⟩ := P.join pole N4_5.pole_mem_closure_half pole_off P.fp
  have hN : IsPreconnected (N₁ ∪ N₂) := n2.union _ n4 m4 m2
  have hNE : N₁ ∪ N₂ ⊆ E := union_subset n1 m1
  have hNV : Disjoint (N₁ ∪ N₂) V := disjoint_left.2 fun q hq hqV => (comp_sub P.VC hqV).2 (Or.inl (hNE hq))
  rcases hA with ⟨e, -⟩ | ⟨τ, hc, hi, e0, e1, hτ⟩
  · refine hx0 (P.tip' ?_)
    rw [← hvx, ← e, hvt]
  have ho : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∈ (y.trace ∪ halfᶜ) \ E := fun t ht => hAo ⟨_, hτ ▸ ⟨t, ht, rfl⟩, rfl⟩
  have ho1 : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∉ V := fun t ht hV => (ho t ht).1.elim (fun h => (comp_sub P.VC hV).2 (Or.inr h)) fun h => h (P.vh hV)
  have ho2 : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∉ N₁ ∪ N₂ := fun t ht h => (ho t ht).2 (hNE h)
  have p0 : f (realPt 0) = pt (τ 0) := by rw [e0, hvt, ← zero_eq]; exact P.h
  have p1 : f (realPt x) = pt (τ 1) := by rw [e1, hvx]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact N11_4Rch.crosscut P.e P.vp h1 h2 hc hi p0 p1 ho1 hN hNV ho2 (Or.inl n3) (Or.inr m3)
  · have m : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact N11_4Rch.crosscut (τ := fun t => τ (1 - t)) P.e P.vp h1 h2 (hc.comp (by fun_prop) m)
      (fun s hs t ht e => by have := hi (m hs) (m ht) e; linarith) (by simpa using p1) (by simpa using p0)
      (fun t ht => ho1 _ (m ht)) hN hNV (fun t ht => ho2 _ (m ht)) (Or.inl n3) (Or.inr m3)

theorem Z_conn (P : Pic y E D V f₁ f) : OrdConnected (Z E f) := by
  have h0 : f (realPt 0) ∉ E := by rw [← zero_eq, P.h]; exact P.tipE
  refine ⟨fun a ha c hc s hs hE => ?_⟩
  rcases lt_trichotomy s 0 with h | h | h
  · rcases hs.1.eq_or_lt with e | e
    · exact ha (e ▸ hE)
    · exact ha (P.no_return (Or.inr ⟨e, h⟩) hE)
  · exact h0 (h ▸ hE)
  · rcases hs.2.eq_or_lt with e | e
    · exact hc (e ▸ hE)
    · exact hc (P.no_return (Or.inl ⟨h, e⟩) hE)

end Pic

/-- The transition map of a picture, with its values. -/
structure Tr (E : Set Sph) (f₁ f : SphereMap) (φ : ℂ → ℂ) (b : ℝ → ℝ) : Prop extends Val φ (Z E f) b where
  z : (0 : ℝ) ∈ Z E f
  b0 : b 0 = 0
  tr : ∀ u ∈ H, f₁ (pt (φ u)) = f (pt u)
  trb : ∀ x ∈ Z E f, f₁ (realPt (b x)) = f (realPt x)

theorem Pic.exists_Tr {y : Curve} {E D V : Set Sph} {f₁ f : SphereMap} (P : Pic y E D V f₁ f) : ∃ φ b, Tr E f₁ f φ b := by
  obtain ⟨φ, hd, hi, hφ, he⟩ := P.exists_trans
  obtain ⟨b, hb⟩ := exists_Val (P.edge hd hi hφ he P.Z_open P.Z_conn fun x hx => hx)
  have h1 : ∀ x ∈ Z E f, f₁ (realPt (b x)) = f (realPt x) := fun x hx => P.val hφ he hx ((hb.lim x hx).mono_right nhdsWithin_le_nhds)
  have hz : (0 : ℝ) ∈ Z E f := show f (realPt 0) ∉ E by rw [← zero_eq, P.h]; exact P.tipE
  exact ⟨φ, b, hb, hz, Complex.ofReal_eq_zero.1 (OnePoint.coe_injective (P.tip (real_cl _) ((h1 0 hz).trans (by rw [← zero_eq]; exact P.h)))), he, h1⟩

namespace Tr
variable {y : Curve} {E D V : Set Sph} {f₁ f : SphereMap} {φ : ℂ → ℂ} {b : ℝ → ℝ}

theorem eq (T : Tr E f₁ f φ b) {z : ℂ} (hz : z ∈ Wh (Z E f)) : f₁ (pt (ext φ b z)) = f (pt z) := by
  rcases hz with h | ⟨x, hx, rfl⟩
  · rw [ext_up h]; exact T.tr z h
  · rw [ext_real]; exact T.trb x hx

/-- **The image of `H ∪ J`** catches every connected set from 0 which is off the edge. -/
theorem cover (T : Tr E f₁ f φ b) (P : Pic y E D V f₁ f) {S : Set Sph} (hS : IsPreconnected S) (hSc : S ⊆ closure half) (h0 : pt 0 ∈ S)
    (hE : ∀ s ∈ S, f₁ s ∉ E) : S ⊆ pt '' (ext φ b '' Wh (Z E f)) := by
  set R := pt '' (ext φ b '' Wh (Z E f)) with hR
  have hRo : ∀ s ∈ R, ∀ᶠ q in 𝓝 s, q ∈ closure half → q ∈ R := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have e := OnePoint.isOpenEmbedding_coe.map_nhds_eq (ext φ b z)
    show ∀ᶠ q in 𝓝 ((ext φ b z : ℂ) : OnePoint ℂ), _
    rw [← e, eventually_map]
    filter_upwards [T.toVal.opn hz one_pos] with w hw hc
    obtain ⟨u, hu, e⟩ := hw (N1_1.mem_closure_half hc)
    exact ⟨w, ⟨u, hu.2, e⟩, rfl⟩
  have hRc : ∀ s ∈ S, s ∈ closure R → s ∈ R := fun s hs hcl => by
    obtain ⟨U, hU, hUs⟩ := mem_closure_iff_ultrafilter.1 hcl
    have hc : ∀ q ∈ R, ∃ z ∈ Wh (Z E f), pt (ext φ b z) = q := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    choose! c hc1 hc2 using hc
    have hq : ∀ᶠ q in (U : Filter Sph), q ∈ R := hU
    obtain ⟨ζ, hζ⟩ : ∃ ζ, Tendsto (fun q => pt (c q)) U (𝓝 ζ) := ⟨_, (U.map fun q => pt (c q)).le_nhds_lim⟩
    have hcl' : ∀ᶠ q in (U : Filter Sph), pt (c q) ∈ closure half := hq.mono fun q hq => N14_1.mem_closure_half_of_im (Wh_im (hc1 q hq))
    have hζc : ζ ∈ closure half := isClosed_closure.mem_of_tendsto hζ hcl'
    have hRh : ∀ q ∈ R, q ∈ closure half := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact N14_1.mem_closure_half_of_im (T.toVal.im hz)
    have h1 : Tendsto f₁ U (𝓝 (f₁ s)) := (P.e₁.2 s (hSc hs)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUs, hq.mono hRh⟩)
    have h2 : Tendsto (fun q => f (pt (c q))) U (𝓝 (f ζ)) := (P.e.2 ζ hζc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hζ, hcl'⟩)
    have h3 : f₁ s = f ζ := tendsto_nhds_unique (h1.congr' (hq.mono fun q hq => by rw [← T.eq (hc1 q hq), hc2 q hq])) h2
    have h4 := hE s hs
    rcases cl_cases hζc with ⟨u, hu, rfl⟩ | rfl | ⟨x, rfl⟩
    · have h5 : f₁ s ∈ D := h3 ▸ P.sub (P.e.1.2.2.1.mapsTo ⟨u, hu, rfl⟩)
      have h6 := N36_2Fin.bd_of P.e₁ P.dp s (hSc hs) h5
      have h7 : f₁ (pt (φ u)) = f₁ s := (T.tr u hu).trans h3.symm
      have h8 := P.e₁.1.2.2.1.injOn ⟨_, T.ed.maps hu, rfl⟩ h6 h7
      exact ⟨φ u, ⟨u, Or.inl hu, ext_up hu⟩, h8⟩
    · exact absurd (h3 ▸ P.fp) h4
    · have hx : x ∈ Z E f := show f (realPt x) ∉ E from h3 ▸ h4
      have hxW : (x : ℂ) ∈ Wh (Z E f) := Or.inr ⟨x, hx, rfl⟩
      have h5 : Tendsto c U (𝓝 (x : ℂ)) := OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hζ
      have h6 := (T.toVal.contOn _ hxW).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h5, hq.mono hc1⟩)
      have h7 : Tendsto (fun q => pt (ext φ b (c q))) U (𝓝 (pt (ext φ b x))) := (OnePoint.continuous_coe.tendsto _).comp h6
      have h8 := tendsto_nhds_unique (h7.congr' (hq.mono fun q hq => hc2 q hq)) hUs
      exact ⟨_, ⟨_, hxW, rfl⟩, h8⟩
  have h0R : pt 0 ∈ R := ⟨0, ⟨((0 : ℝ) : ℂ), Or.inr ⟨0, T.z, rfl⟩, by rw [ext_real, T.b0, Complex.ofReal_zero]⟩, rfl⟩
  choose! O hO hOs using fun s hs => (eventually_nhds_iff.1 (hRo s hs))
  by_contra hn
  obtain ⟨s, hs, hsR⟩ := not_subset.1 hn
  obtain ⟨q, hq, hq1, hq2⟩ := hS (⋃ s ∈ R, O s) (closure R)ᶜ (isOpen_biUnion fun s hs => (hOs s hs).1) isClosed_closure.isOpen_compl
    (fun q hq => by
      by_cases h : q ∈ R
      · exact Or.inl (mem_iUnion₂.2 ⟨q, h, (hOs q h).2⟩)
      · exact Or.inr fun hc => h (hRc q hq hc)) ⟨_, h0, mem_iUnion₂.2 ⟨_, h0R, (hOs _ h0R).2⟩⟩ ⟨s, hs, fun hc => hsR (hRc s hs hc)⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq1
  exact hq2 (subset_closure (hO p hp q hqp (hSc hq)))

end Tr
end IGBlueprint.Lib.N78_Myp
