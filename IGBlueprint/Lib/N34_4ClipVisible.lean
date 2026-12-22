import IGBlueprint.Lib.N34_4ClipHull
import IGBlueprint.Lib.N34_4HullCompare

/-!
# Node 34.4: a stretch of an arc with one visible point is visible from infinity
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- The inverse of an injective continuous curve on a compact set of times is continuous. -/
theorem continuousOn_invFunOn_curve44 {φ : ℝ → ℂ} {M : Set ℝ} (hM : IsCompact M)
    (hc : ContinuousOn φ M) (hinj : InjOn φ M) : ContinuousOn (invFunOn φ M) (φ '' M) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  refine ⟨φ '' (M ∩ T), ?_, ?_⟩
  · exact ((hM.inter_right hT).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  · ext z
    constructor
    · rintro ⟨hzT, m, hm, rfl⟩
      rw [mem_preimage, hinj.leftInvOn_invFunOn hm] at hzT
      exact ⟨⟨m, ⟨hm, hzT⟩, rfl⟩, m, hm, rfl⟩
    · rintro ⟨⟨m, hm, rfl⟩, -⟩
      refine ⟨?_, m, hm.1, rfl⟩
      rw [mem_preimage, hinj.leftInvOn_invFunOn hm.1]
      exact hm.2

/-- A point of the closure of the unfilled region which lies in the filling lies on the obstacle. -/
theorem mem_of_closure_fill44 {B : Set ℂ} (hB : IsClosed B) {z : ℂ} (hz : z ∈ H)
    (hcl : z ∈ closure (H \ InteractingSLE.fillH B)) (hn : z ∉ H \ InteractingSLE.fillH B) :
    z ∈ B := by
  have hfill : z ∈ InteractingSLE.fillH B := by
    by_contra h
    exact hn ⟨hz, h⟩
  by_contra hzB
  rcases hfill.2 with h | h
  · exact hzB (hB.closure_eq ▸ h)
  have ho : IsOpen (H \ closure B) := QuantumZipper.isOpen_H.sdiff isClosed_closure
  have hzm : z ∈ H \ closure B := ⟨hz, by rwa [hB.closure_eq]⟩
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hcl _ ho.connectedComponentIn
    (mem_connectedComponentIn hzm)
  have hvm := connectedComponentIn_subset _ _ hv1
  refine hv2.2 ⟨hvm.1, Or.inr ?_⟩
  show Bornology.IsBounded (connectedComponentIn (H \ closure B) v)
  rw [← connectedComponentIn_eq hv1]
  exact h

theorem clip_visible {G U : Set ℂ} {T : ℂ → ℂ} {α β : ℝ → ℂ} {u τ s₀ xa : ℝ} (hG : ClipBox G U T)
    (hup : ∀ z ∈ U, 0 < (T z).im) (h1 : ClipArc G U T α u) (h2 : ClipArc G U T β τ)
    (hs : 0 < s₀) (hsa : s₀ < xa) (hau : xa < u) (hin : ∀ x ∈ Icc s₀ xa, α x ∈ U)
    (hsep : ∀ x ∈ Ioc s₀ xa, ∀ y ∈ Icc 0 τ, α x ≠ β y) {h : ℂ → ℂ}
    (hh : Ext44 (T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 τ))) h) (hi : InjOn h Hbar)
    {l : ℝ} (hl : l ∈ Ioc s₀ xa) (hlv : T (α l) ∈ h '' Hbar) :
    (fun x => T (α x)) '' Icc s₀ xa ⊆ h '' Hbar := by
  set B : Set ℂ := T '' (G ∩ (α '' Icc 0 u ∪ β '' Icc 0 τ)) with hBdef
  have hBob : Obstacle44 B := clip_obstacle hG h1 h2
  have hBc : IsClosed B := by
    rw [hBdef, clip_union]
    exact ((clip_isCompact hG h1.cont).union (clip_isCompact hG h2.cont)).isClosed
  have hVeq : h '' Hbar = closure (H \ InteractingSLE.fillH B) := by
    refine Subset.antisymm ?_ fun z hz => hh.surj_closure hBob hz
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hh.mem_closure hζ
  have hVc : IsClosed (h '' Hbar) := hVeq ▸ isClosed_closure
  have hre : ∀ r : ℝ, ((r : ℝ) : ℂ) ∈ Hbar := fun r => show (0 : ℝ) ≤ ((r : ℝ) : ℂ).im by simp
  have hTαc : ∀ y ∈ Ioo 0 u, α y ∈ U → ContinuousAt (fun x => T (α x)) y := by
    intro y hy hyU
    exact (hG.cont.continuousAt (mem_of_superset (hG.openU.mem_nhds hyU) hG.sub)).comp
      (h1.cont.continuousAt (Icc_mem_nhds hy.1 hy.2))
  have hmemI : ∀ y ∈ Ioc s₀ xa, y ∈ Ioo 0 u := fun y hy => ⟨hs.trans hy.1, hy.2.trans_lt hau⟩
  set E : Set ℝ := {x | T (α x) ∈ h '' Hbar} with hE
  have hopen : ∀ x ∈ Ioc s₀ xa, x ∈ E → x ∈ interior E := by
    intro x hx hxE
    have hxu := hmemI x hx
    have hxU : α x ∈ U := hin x ⟨hx.1.le, hx.2⟩
    obtain ⟨ζ, hζ, hζe⟩ : T (α x) ∈ h '' Hbar := hxE
    have hxB : T (α x) ∈ B :=
      ⟨_, ⟨hG.sub hxU, Or.inl ⟨x, ⟨hxu.1.le, hxu.2.le⟩, rfl⟩⟩, rfl⟩
    have hxH : T (α x) ∈ H := hup _ hxU
    -- the preimage is real
    have h0 : ζ.im = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) hζ
      have h3 : h ζ ∈ H \ InteractingSLE.fillH B := hh.image ▸ mem_image_of_mem h hlt
      rw [hζe] at h3
      exact h3.2 ⟨hxH, Or.inl (subset_closure hxB)⟩
    obtain ⟨ξ, rfl⟩ : ∃ ξ : ℝ, ζ = (ξ : ℂ) :=
      ⟨ζ.re, Complex.ext (by simp) (by simp [h0])⟩
    -- a short stretch of `α` around `x`
    have hnb : {y : ℝ | α y ∈ U ∧ y ∈ Ioo 0 u} ∈ 𝓝 x :=
      inter_mem ((h1.cont.continuousAt (Icc_mem_nhds hxu.1 hxu.2)).preimage_mem_nhds
        (hG.openU.mem_nhds hxU)) (isOpen_Ioo.mem_nhds hxu)
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hnb
    set ε : ℝ := ε₀ / 2 with hε
    have hε0 : 0 < ε := by positivity
    set J : Set ℝ := Icc (x - ε) (x + ε) with hJ
    have hJ' : ∀ y ∈ J, α y ∈ U ∧ y ∈ Ioo 0 u := fun y hy => by
      refine hball ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hJu : J ⊆ Icc 0 u := fun y hy => Ioo_subset_Icc_self (hJ' y hy).2
    have hxJ : x ∈ J := ⟨by linarith, by linarith⟩
    set φ : ℝ → ℂ := fun y => T (α y) with hφ
    have hφc : ContinuousOn φ J := hG.cont.comp (h1.cont.mono hJu) fun y hy => hG.sub (hJ' y hy).1
    have hφi : InjOn φ J := fun a ha b hb e =>
      h1.inj (hJu ha) (hJu hb) (hG.inj (hG.sub (hJ' a ha).1) (hG.sub (hJ' b hb).1) e)
    -- the rest of the obstacle stays away from the point
    set K : Set ℂ := G ∩ (α '' (Icc 0 u \ Ioo (x - ε) (x + ε)) ∪ β '' Icc 0 τ) with hK
    have hKc : IsCompact (T '' K) := by
      refine (hG.compG.inter_right (IsClosed.union ?_ ?_)).image_of_continuousOn
        (hG.cont.mono inter_subset_left)
      · exact ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
          (h1.cont.mono diff_subset)).isClosed
      · exact (isCompact_Icc.image_of_continuousOn h2.cont).isClosed
    have hKn : T (α x) ∉ T '' K := by
      rintro ⟨q, ⟨hqG, hq⟩, hqe⟩
      have hqx : q = α x := hG.inj hqG (hG.sub hxU) hqe
      rw [hqx] at hq
      rcases hq with ⟨y, hy, hye⟩ | ⟨y, hy, hye⟩
      · have : y = x := h1.inj hy.1 ⟨hxu.1.le, hxu.2.le⟩ hye
        exact hy.2 (this ▸ ⟨by linarith, by linarith⟩)
      · exact hsep x hx y hy hye.symm
    have hW : (T '' K)ᶜ ∩ H ∈ 𝓝 (T (α x)) :=
      inter_mem (hKc.isClosed.isOpen_compl.mem_nhds hKn) (QuantumZipper.isOpen_H.mem_nhds hxH)
    have hhc : ContinuousWithinAt h Hbar (ξ : ℂ) := hh.cont _ (hre ξ)
    obtain ⟨η₀, hη₀, hη⟩ := Metric.mem_nhdsWithin_iff.1
      (hhc.preimage_mem_nhdsWithin (hζe.symm ▸ hW))
    set η : ℝ := η₀ / 2 with hηd
    have hη0 : 0 < η := by positivity
    set I' : Set ℝ := Icc (ξ - η) (ξ + η) with hI'
    have hval : ∀ r ∈ I', h (r : ℂ) ∈ φ '' J := by
      intro r hr
      have h3 : h (r : ℂ) ∈ (T '' K)ᶜ ∩ H := by
        refine hη ⟨?_, hre r⟩
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h4 : h (r : ℂ) ∈ B :=
        mem_of_closure_fill44 hBc h3.2 (hh.mem_closure (hre r)) (hh.line r)
      obtain ⟨q, ⟨hqG, hq⟩, hqe⟩ := h4
      rcases hq with ⟨y, hy, rfl⟩ | hq
      · by_cases hyx : y ∈ Ioo (x - ε) (x + ε)
        · exact ⟨y, Ioo_subset_Icc_self hyx, hqe⟩
        · exact absurd ⟨_, ⟨hqG, Or.inl ⟨y, ⟨hy, hyx⟩, rfl⟩⟩, hqe⟩ h3.1
      · exact absurd ⟨_, ⟨hqG, Or.inr hq⟩, hqe⟩ h3.1
    set ψ : ℝ → ℝ := fun r => invFunOn φ J (h (r : ℂ)) with hψ
    have hψJ : ∀ r ∈ I', ψ r ∈ J ∧ φ (ψ r) = h (r : ℂ) := fun r hr =>
      ⟨invFunOn_mem (hval r hr), invFunOn_eq (hval r hr)⟩
    have hψc : ContinuousOn ψ I' :=
      (continuousOn_invFunOn_curve44 isCompact_Icc hφc hφi).comp
        (hh.cont.comp Complex.continuous_ofReal.continuousOn fun r _ => hre r) hval
    have hψi : InjOn ψ I' := by
      intro a ha b hb e
      have h3 : h (a : ℂ) = h (b : ℂ) := by rw [← (hψJ a ha).2, ← (hψJ b hb).2, e]
      exact Complex.ofReal_injective (hi (hre a) (hre b) h3)
    have hξI : ξ ∈ I' := ⟨by linarith, by linarith⟩
    have hlo : ξ - η ∈ I' := ⟨le_rfl, by linarith⟩
    have hhi : ξ + η ∈ I' := ⟨by linarith, le_rfl⟩
    have hψξ : ψ ξ = x := hφi (hψJ ξ hξI).1 hxJ ((hψJ ξ hξI).2.trans hζe)
    have hab : ξ - η ≤ ξ + η := by linarith
    have hfin : ∀ a b : ℝ, a < x → x < b → Ioo a b ⊆ ψ '' I' → x ∈ interior E := by
      intro a b ha hb hsub
      refine mem_interior.2 ⟨Ioo a b, fun y hy => ?_, isOpen_Ioo, ha, hb⟩
      obtain ⟨r, hr, rfl⟩ := hsub hy
      show φ (ψ r) ∈ h '' Hbar
      rw [(hψJ r hr).2]
      exact mem_image_of_mem h (hre r)
    have hlt1 : ξ - η < ξ := by linarith
    have hlt2 : ξ < ξ + η := by linarith
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab hψc hψi with hM | hM
    · refine hfin (ψ (ξ - η)) (ψ (ξ + η)) (hψξ ▸ hM hlo hξI hlt1) (hψξ ▸ hM hξI hhi hlt2) ?_
      exact Ioo_subset_Icc_self.trans (intermediate_value_Icc hab hψc)
    · refine hfin (ψ (ξ + η)) (ψ (ξ - η)) (hψξ ▸ hM hξI hhi hlt2) (hψξ ▸ hM hlo hξI hlt1) ?_
      exact Ioo_subset_Icc_self.trans (intermediate_value_Icc' hab hψc)
  have hIoc : Ioc s₀ xa ⊆ interior E := by
    refine isPreconnected_Ioc.subset_of_closure_inter_subset isOpen_interior
      ⟨l, hl, hopen l hl hlv⟩ ?_
    rintro y ⟨hy, hyI⟩
    refine hopen y hyI ?_
    have hc := hTαc y (hmemI y hyI) (hin y ⟨hyI.1.le, hyI.2⟩)
    have h3 : (fun x => T (α x)) y ∈ closure ((fun x => T (α x)) '' interior E) :=
      mem_closure_image hc hy
    refine hVc.closure_subset_iff.2 ?_ h3
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset hz : z ∈ E)
  have hIcc : ContinuousOn (fun x => T (α x)) (Icc s₀ xa) :=
    hG.cont.comp (h1.cont.mono (Icc_subset_Icc hs.le hau.le)) fun y hy => hG.sub (hin y hy)
  have h3 := (show ContinuousOn (fun x => T (α x)) (closure (Ioc s₀ xa)) by
    rwa [closure_Ioc hsa.ne]).image_closure
  rw [closure_Ioc hsa.ne] at h3
  refine h3.trans (hVc.closure_subset_iff.2 ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact (interior_subset (hIoc hz) : z ∈ E)

end IGBlueprint.Lib.N34_4
