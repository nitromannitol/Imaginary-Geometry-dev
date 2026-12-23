import IGBlueprint.Lib.N46_3FinGdXSee
import IGBlueprint.Lib.N46_3FinBdd
import IGBlueprint.Lib.N60_4FinJor
import IGBlueprint.Lib.N68_1FinInt
import IGBlueprint.Lib.N53_1FinHTwo
import IGBlueprint.Lib.N46_3FinRdXTwo

/-!
# Node 46.3, `ReadStep`: the past in the logarithmic plane and the tails of the arms

`Pas`: the interior `O` of the past of a visit, bounded by the two arms. `pas_of`: from 46.1. **`tail_line`**: far to the right the past is the whole
strip, so each arm runs in the end along one of the two walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk pk_injective)
open IGBlueprint.Lib.N53_1Fin (Tl line_closed late_right)

variable {a b : OffRay} {u : ℂ} {O : Set ℂ}

/-- The interior of the past. -/
structure Pas (a b : OffRay) (O : Set ℂ) : Prop where
  opn : IsOpen O
  fr : frontier O = a.u '' Ici 0 ∪ b.u '' Ici 0
  fa : Fill (frontier O) a.u b.u
  fb : Fill (frontier O) b.u a.u
  reg : interior (closure O) ⊆ O

theorem emb_packed : IsOpenEmbedding packed := OnePoint.isOpenEmbedding_coe.comp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_pk pk_injective N29_5Fin.isOpenMap_pk)

theorem trace_arc (h : Ari a u) : a.packedArc.trace = packed '' (a.u '' Ici 0) ∪ {pt 1} := by
  have h5 : a.packedArc = Curve.ofFun fun t => pt (fn a t) := by
    unfold OffRay.packedArc
    congr 1; funext t
    unfold fn; split_ifs <;> rfl
  have h6 : a.packedArc.trace = (fun t => pt (fn a t)) '' Icc 0 1 := by
    rw [h5]; exact N5_2.trace_ofFun (OnePoint.continuous_coe.comp_continuousOn (fn_cont h))
  rw [h6]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · right
      show pt (fn a 1) = pt 1
      unfold fn; rw [ite_eq_right (lt_irrefl _)]
    · left
      refine ⟨_, ⟨lk t, div_nonneg ht.1 (by linarith), rfl⟩, ?_⟩
      show packed (a.u (lk t)) = pt (fn a t)
      unfold fn; rw [ite_eq_left h1]; rfl
  · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | h1)
    · obtain ⟨h1, h2⟩ := lb_mem hs
      refine ⟨lb s, ⟨h1, h2.le⟩, ?_⟩
      show pt (fn a (lb s)) = packed (a.u s)
      unfold fn; rw [ite_eq_left h2, lk_lb hs]; rfl
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      show pt (fn a 1) = x
      unfold fn; rw [ite_eq_right (lt_irrefl _)]; exact (mem_singleton_iff.1 h1).symm

theorem packed_ne (w : ℂ) : packed w ≠ pt 1 := fun h => by
  have h4 : pk w = 1 := OnePoint.coe_injective h
  have h5 : |(pk w).re| + |(pk w).im| < 1 := N29_5Fin.pk_mem w
  rw [h4] at h5; norm_num at h5

/-- An arm is simple near each time. -/
theorem lnj_of {s₀ : ℝ} (h : a.passage.localArc s₀) : Lnj a.u s₀ := by
  obtain ⟨d, hd, -, -, h1, -⟩ := h
  exact ⟨d, hd, fun x hx y hy e => h1 hx hy (congrArg Complex.exp e)⟩

/-- **The past of a visit.** -/
theorem pas_of {G : Region} (hG : JordanDisk G) (hp : pole ∉ closure G) (a1 : Ari a u) (a2 : Ari b u) (la : ∀ t > 0, Lnj a.u t) (lb : ∀ t > 0, Lnj b.u t)
    (hF : frontier G = a.packedArc.trace ∪ b.packedArc.trace) : Pas a b {w | packed w ∈ G} := by
  have hE := emb_packed
  have hpG : pole ∉ G := fun h => hp (subset_closure h)
  rw [trace_arc a1, trace_arc a2] at hF
  have hu : packed u ∈ frontier G := hF ▸ .inl (.inl ⟨u, ⟨0, self_mem_Ici, a1.base 0 le_rfl⟩, rfl⟩)
  have h1 : pt 1 ∈ frontier G := hF ▸ .inl (.inr rfl)
  obtain ⟨f, ⟨⟨hf, f0, f1⟩, fi⟩⟩ := N60_4Fin.strip_ends hG hpG hu h1 (packed_ne u)
  have hO : IsOpen G := by obtain ⟨g, ⟨⟨-, ⟨h, -⟩, -⟩, -⟩, -⟩ := hG; exact h
  have hcl : closure {w | packed w ∈ G} = {w | packed w ∈ closure G} := (hE.isOpenMap.preimage_closure_eq_closure_preimage hE.continuous G).symm
  have hfr : frontier {w | packed w ∈ G} = {w | packed w ∈ frontier G} := (hE.isOpenMap.preimage_frontier_eq_frontier_preimage hE.continuous G).symm
  have hfr' : frontier {w | packed w ∈ G} = a.u '' Ici 0 ∪ b.u '' Ici 0 := by
    rw [hfr, hF]
    ext w
    have e1 : ∀ A : Set ℂ, packed w ∈ packed '' A ↔ w ∈ A := fun A => hE.injective.mem_set_image
    have e2 : packed w ∉ ({pt 1} : Set Sph) := packed_ne w
    simp only [mem_ofPred_eq, mem_union, e1, e2, or_false]
  -- the frontier is a line
  have hfrim : ∀ x ∈ frontier IGBlueprint.half, f x ∈ frontier G := fun x hx => by
    have hx' := frontier_subset_closure hx
    have h2 : f x ∈ closure G := by
      have h3 := image_closure_of_isCompact isClosed_closure.isCompact hf.2
      rw [← hf.1.2.2.1.image_eq, ← h3]; exact mem_image_of_mem f hx'
    refine ⟨h2, fun h3 => ?_⟩
    rw [hO.interior_eq, ← hf.1.2.2.1.image_eq] at h3
    obtain ⟨y, hy, e⟩ := h3
    rw [fi (subset_closure hy) hx' e] at hy
    have ho : IsOpen IGBlueprint.half := hf.1.1.1
    rw [ho.frontier_eq] at hx
    exact hx.2 hy
  have hre : ∀ y : ℝ, pt (y : ℂ) ∈ frontier IGBlueprint.half := fun y => by
    have ho : IsOpen IGBlueprint.half := hf.1.1.1
    rw [ho.frontier_eq]
    refine ⟨N46_2Fin.pt_mem_closure (by simp), ?_⟩
    rintro ⟨w, hw, e⟩
    have h3 : 0 < w.im := hw
    rw [OnePoint.coe_injective e] at h3; simp at h3
  have hval : ∀ y : ℝ, ∃ w, f (pt y) = packed w := fun y => by
    have h2 := hfrim _ (hre y)
    have h3 : f (pt y) ≠ pt 1 := fun h => by
      have := fi (frontier_subset_closure (hre y)) N1_1.pole_mem_closure_half (h.trans f1.symm)
      exact OnePoint.coe_ne_infty _ this
    rw [hF] at h2
    rcases h2 with (⟨w, -, e⟩ | h2) | ⟨w, -, e⟩ | h2
    · exact ⟨w, e.symm⟩
    · exact absurd h2 h3
    · exact ⟨w, e.symm⟩
    · exact absurd h2 h3
  choose Ψ hΨ using hval
  have hcv : IsEmbedding fun y : ℝ => f (pt y) := by
    have h2 : IsEmbedding fun x : closure IGBlueprint.half => f x := by
      have : CompactSpace (closure IGBlueprint.half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
      exact (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hf.2) (injOn_iff_injective.1 fi)).isEmbedding
    have h3 : IsEmbedding fun y : ℝ => (⟨pt y, frontier_subset_closure (hre y)⟩ : closure IGBlueprint.half) := by
      refine IsEmbedding.of_comp ?_ continuous_subtype_val ?_
      · exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _
      · exact OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
    exact h2.comp h3
  have hΨe : IsEmbedding Ψ := by
    have h2 : (fun y : ℝ => f (pt y)) = packed ∘ Ψ := funext hΨ
    rw [h2] at hcv
    exact (hE.isEmbedding.of_comp_iff).1 hcv
  have hrg : range Ψ = frontier {w | packed w ∈ G} := by
    rw [hfr]
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      show packed (Ψ y) ∈ frontier G
      exact hΨ y ▸ hfrim _ (hre y)
    · intro hw
      have hw' : packed w ∈ frontier G := hw
      have h2 : packed w ∈ f '' closure IGBlueprint.half := by
        rw [image_closure_of_isCompact isClosed_closure.isCompact hf.2, hf.1.2.2.1.image_eq]; exact frontier_subset_closure hw'
      obtain ⟨x, hx, e⟩ := h2
      have h3 : x ≠ pole := fun h => packed_ne w (by rw [← e, h]; exact f1)
      obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h3
      have h4 : (v : ℂ).im = 0 := by
        have h5 : 0 ≤ v.im := by
          have hs : closure H ⊆ {z : ℂ | 0 ≤ z.im} := closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
          refine hs ?_
          have : closure H = (OnePoint.some : ℂ → Sph) ⁻¹' closure IGBlueprint.half := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image H
          rw [this]; exact hx
        rcases h5.eq_or_lt with h | h
        · exact h.symm
        · exfalso
          have h6 := hf.1.2.2.1.mapsTo (show pt v ∈ IGBlueprint.half from ⟨v, h, rfl⟩)
          have e' : f (pt v) = packed w := e
          rw [e'] at h6
          exact hw'.2 (by rwa [hO.interior_eq])
      refine ⟨v.re, hE.injective ?_⟩
      rw [← hΨ, ← e]
      congr 2
      exact Complex.ext rfl (by simp [h4])
  have e0 : a.u 0 = b.u 0 := (a1.base 0 le_rfl).trans (a2.base 0 le_rfl).symm
  have ma : ∀ t ≥ 0, a.u t ∈ range Ψ := fun t ht => hrg ▸ hfr' ▸ .inl ⟨t, ht, rfl⟩
  have mb : ∀ t ≥ 0, b.u t ∈ range Ψ := fun t ht => hrg ▸ hfr' ▸ .inr ⟨t, ht, rfl⟩
  refine ⟨hO.preimage hE.continuous, hfr', ?_, ?_, ?_⟩
  · rw [← hrg]; exact two_fill hΨe a1.cont.continuousOn a2.cont.continuousOn e0 ma mb (by rw [hrg, hfr']) la lb
  · rw [← hrg]; exact two_fill hΨe a2.cont.continuousOn a1.cont.continuousOn e0.symm mb ma (by rw [hrg, hfr', union_comm]) lb la
  · intro w hw
    rw [hcl] at hw
    have h2 := N68_1Fin.strip_int ⟨⟨hf, f0, f1⟩, fi⟩ hp
    refine h2 (mem_interior.2 ⟨packed '' interior {w | packed w ∈ closure G}, ?_, hE.isOpenMap _ isOpen_interior, w, hw, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    exact (interior_subset hv : v ∈ {w | packed w ∈ closure G})

end IGBlueprint.Lib.N46_3Fin.RdX
