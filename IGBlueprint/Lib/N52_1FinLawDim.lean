import IGBlueprint.Lib.N52_1FinLawDefs
import IGBlueprint.Lib.ExtMillerWuLg
import IGBlueprint.Lib.N29_9FinSame

/-!
# Node 52.1, step 5: the dimension of the contacts

`lawDim`: countably many cells cover the contacts, which gives the upper bound; in a small cell the contacts after the first one
give the lower bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- Points of a line near one of its points have near times. -/
theorem line_near {f : ℝ → ℂ} (hf : ProperLine f) {s : ℝ} {N : Set ℝ} (hN : N ∈ 𝓝 s) :
    ∃ O ∈ 𝓝 (f s), ∀ r, f r ∈ O → r ∈ N := by
  rw [(N29_9Fin.line_embedding hf).isInducing.nhds_eq_comap s] at hN
  obtain ⟨O, hO, h⟩ := hN
  exact ⟨O, hO, fun r hr => h hr⟩

/-- A univalent map does not decrease the dimension. -/
theorem le_dimH_image {φ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hφ : DifferentiableOn ℂ φ V) (hi : InjOn φ V) {A : Set ℂ}
    (hA : A ⊆ V) : dimH A ≤ dimH (φ '' A) := by
  set G := (QuantumZipper.CA.univalentOPH hV hφ hi).symm with hG
  have h1 : IsOpen (φ '' V) := (QuantumZipper.CA.univalentOPH hV hφ hi).open_target
  have h2 : A = G '' (φ '' A) := by
    rw [image_image]
    exact (image_congr fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply hV hφ hi (hA hz)).trans (image_id' A) |>.symm
  conv_lhs => rw [h2]
  exact ExtMillerWu.dimH_image_open h1 (QuantumZipper.CA.differentiableOn_univalentOPH_symm hV hφ hi) (image_mono hA)

section
variable {D : ℝ} {a b : ℝ → ℂ} {s t δ : ℝ} {c e : ℝ → ℂ} {C : Set (ℝ × ℝ)} {V : Set ℂ} {φ : ℂ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}
  {τ σ : ℝ → ℝ} (K : Cell D a b s t δ c e C V φ s₀ s₁ t₀ t₁ τ σ)
include K

/-- A contact of the lines in the cell is a contact of the gate lines. -/
theorem Cell.mem {r r' : ℝ} (hr : r ∈ Ioc s₀ s₁) (hr' : r' ∈ Ioc t₀ t₁) (h : a r = b r') : (τ r, σ r') ∈ C :=
  (K.con r hr r' hr').2 (K.inj (K.first r hr).1 (K.second r' hr').1 (by rw [(K.first r hr).2, (K.second r' hr').2, h]))

theorem Cell.s_mem : s ∈ Ioc s₀ s₁ := ⟨K.s₀s, K.ss₁.le⟩
theorem Cell.t_mem : t ∈ Ioc t₀ t₁ := ⟨K.t₀t, K.tt₁.le⟩

/-- The dimension of the contacts in the cell. -/
theorem Cell.dim_le {F : Set ℂ} (hF : ∀ z ∈ F, ∃ r ∈ Ioc s₀ s₁, ∃ r' ∈ Ioc t₀ t₁, a r = z ∧ b r' = z) :
    dimH (Complex.exp '' F) ≤ ENNReal.ofReal D := by
  have h1 : Complex.exp '' F ⊆ φ '' (c '' (Prod.fst '' C) ∩ V) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, r', hr', rfl, h⟩ := hF z hz
    exact ⟨c (τ r), ⟨⟨τ r, ⟨_, K.mem hr hr' h.symm, rfl⟩, rfl⟩, (K.first r hr).1⟩, (K.first r hr).2⟩
  exact (dimH_mono h1).trans ((ExtMillerWu.dimH_image_open K.op K.hol inter_subset_right).trans
    ((dimH_mono inter_subset_left).trans K.up))

end

theorem mono_surj {τ : ℝ → ℝ} {s₀ s₁ r : ℝ} (hc : ContinuousOn τ (Icc s₀ s₁)) (hm : StrictMonoOn τ (Icc s₀ s₁))
    (hr : r ∈ Ioo s₀ s₁) : ∃ ε > 0, ∀ u, |u - τ r| < ε → ∃ q ∈ Ioo s₀ s₁, τ q = u := by
  have h0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, (hr.1.trans hr.2).le⟩
  have h1 : s₁ ∈ Icc s₀ s₁ := ⟨(hr.1.trans hr.2).le, le_rfl⟩
  have hr' := Ioo_subset_Icc_self hr
  have h2 := hm h0 hr' hr.1
  have h3 := hm hr' h1 hr.2
  refine ⟨min (τ r - τ s₀) (τ s₁ - τ r), lt_min (by linarith) (by linarith), fun u hu => ?_⟩
  obtain ⟨h4, h5⟩ := abs_lt.1 hu
  have h6 := min_le_left (τ r - τ s₀) (τ s₁ - τ r)
  have h7 := min_le_right (τ r - τ s₀) (τ s₁ - τ r)
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioo (hr.1.trans hr.2).le hc (show u ∈ Ioo (τ s₀) (τ s₁) from
    ⟨by linarith, by linarith⟩)
  exact ⟨q, hq, he⟩

/-- **The dimension of the contacts.** -/
theorem lawDim : LawDim := by
  intro D a b ha hb _ hcell I J hI hJ hne
  apply le_antisymm
  · -- countably many cells
    set F := a '' I ∩ b '' J with hF
    have hloc : ∀ z ∈ F, ∃ u ∈ 𝓝[F] z, dimH (Complex.exp '' (F ∩ u)) ≤ ENNReal.ofReal D := by
      rintro z ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
      obtain ⟨c, e, C, V, φ, s₀, s₁, t₀, t₁, τ, σ, K⟩ := hcell s t hst.symm 1 one_pos
      obtain ⟨O, hO, h1⟩ := line_near ha (Ioo_mem_nhds K.s₀s K.ss₁)
      obtain ⟨O', hO', h2⟩ := line_near hb (Ioo_mem_nhds K.t₀t K.tt₁)
      rw [hst] at hO'
      refine ⟨O ∩ O', mem_nhdsWithin_of_mem_nhds (inter_mem hO hO'), K.dim_le ?_⟩
      rintro z ⟨⟨⟨r, -, rfl⟩, r', -, hr'⟩, hz, hz'⟩
      exact ⟨r, Ioo_subset_Ioc_self (h1 r hz), r', Ioo_subset_Ioc_self (h2 r' (hr' ▸ hz')), rfl, hr'⟩
    choose! u hu hdu using hloc
    obtain ⟨T, hTF, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hu
    have h1 : Complex.exp '' F ⊆ ⋃ z ∈ T, Complex.exp '' (F ∩ u z) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcov hz)
      exact mem_iUnion₂.2 ⟨w, hw, z, ⟨hz, hzw⟩, rfl⟩
    refine (dimH_mono h1).trans ?_
    rw [dimH_bUnion hTc]
    exact iSup₂_le fun z hz => hdu z (hTF hz)
  · obtain ⟨z, ⟨s, hs, rfl⟩, t, ht, hst⟩ := hne
    have hba : ∀ᶠ r in 𝓝 s, r ∈ I ∧ a r ∈ ball (a s) 1 :=
      (show ∀ᶠ r in 𝓝 s, r ∈ I from hI.mem_nhds hs).and (ha.cont.continuousAt.eventually_mem (ball_mem_nhds _ one_pos))
    have hbb : ∀ᶠ r in 𝓝 t, r ∈ J ∧ b r ∈ ball (a s) 1 :=
      (show ∀ᶠ r in 𝓝 t, r ∈ J from hJ.mem_nhds ht).and (hb.cont.continuousAt.eventually_mem (by rw [hst]; exact ball_mem_nhds _ one_pos))
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hba
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 hbb
    have m1 := min_le_left δ₁ δ₂
    have m2 := min_le_right δ₁ δ₂
    obtain ⟨c, e, C, V, φ, s₀, s₁, t₀, t₁, τ, σ, K⟩ := hcell s t hst.symm (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    have h1' : ∀ r ∈ Ioo s₀ s₁, r ∈ I ∧ a r ∈ ball (a s) 1 := fun r hr => h1 r (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, K.s₀l, K.s₁l])
    have h2' : ∀ r ∈ Ioo t₀ t₁, r ∈ J ∧ b r ∈ ball (a s) 1 := fun r hr => h2 r (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, K.t₀l, K.t₁l])
    obtain ⟨r, hr, r', hr', hlow⟩ := K.low
    obtain ⟨ε₁, hε₁, g1⟩ := mono_surj K.cτ K.mτ ⟨hr.1, hr.2.trans_lt K.ss₁⟩
    obtain ⟨ε₂, hε₂, g2⟩ := mono_surj K.cσ K.mσ ⟨hr'.1, hr'.2.trans_lt K.tt₁⟩
    set S := c '' (Prod.fst '' Near C (τ r, σ r') (min ε₁ ε₂)) with hS
    have key : ∀ w ∈ S, w ∈ V ∧ φ w ∈ Complex.exp '' (a '' I ∩ b '' J) := by
      rintro _ ⟨_, ⟨q, ⟨hq, q1, q2⟩, rfl⟩, rfl⟩
      obtain ⟨x, hx, ex⟩ := g1 q.1 (q1.trans_le (min_le_left _ _))
      obtain ⟨y, hy, ey⟩ := g2 q.2 (q2.trans_le (min_le_right _ _))
      have f1 := K.first x (Ioo_subset_Ioc_self hx)
      have f2 := K.second y (Ioo_subset_Ioc_self hy)
      have h3 := K.eq q hq
      rw [← ex, ← ey] at h3
      rw [← ex]
      refine ⟨f1.1, a x, ⟨⟨x, (h1' x hx).1, rfl⟩, y, (h2' y hy).1, ?_⟩, f1.2.symm⟩
      refine (N29_1.exp_injOn_ball _ (h1' x hx).2 (h2' y hy).2 ?_).symm
      rw [← f1.2, ← f2.2, h3]
    refine (hlow _ (lt_min hε₁ hε₂)).trans ((le_dimH_image K.op K.hol K.inj fun w hw => (key w hw).1).trans (dimH_mono ?_))
    rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).2

end IGBlueprint.Lib.N52_1Fin
