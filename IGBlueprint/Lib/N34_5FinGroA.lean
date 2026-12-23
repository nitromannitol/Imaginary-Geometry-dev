import IGBlueprint.Lib.N34_5FinRadA
import IGBlueprint.Lib.N34_5FinRadB
import IGBlueprint.Lib.N34_5FinTip
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 34.5, step `GrowStep`: one mark

`T` is the time of a mark, `f` is the chart of the domain at `T`, and `β` is the lifted path, which enters at the time `σ`.
* `chart_inner`: a boundary point of the disk has no value in the domain.
* `Lifted.level`: the clock does not change between `T` and `σ`.
* `Lifted.removed`: the part which is removed up to a time is close to `W` if the lifted path is.
* `Lifted.flat_end`, `Lifted.flat_close`: what the lifted path does where the clock is constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {γ : ℝ → ℂ} {b : ℝ} {A : ℝ → ℝ} {U : ℝ → Window}

/-- **A boundary point has no value in the domain.** -/
theorem chart_inner {V : Window} {s : ℝ} {F : SphereMap} {G : ℂ → Sph} (h : normalizedDisk V s F) (hG : ContinuousOn G (closure D))
    (hv : ∀ z ∈ D, G z = pt (localCoord F z)) {ω z : ℂ} (hω : ω ∈ closure D) (hz : z ∈ D) (he : G ω = pt (localCoord F z)) : ω = z := by
  obtain ⟨-, h1⟩ := N34_5FinDsk.coord_conf (S := D) (V := points V) h.1
  have h2 := InteractingSLE.isConformalBijection_invFunOn isOpen_ball h1
  have h3 := h1.2.injOn.leftInvOn_invFunOn
  have hn : (𝓝[D] ω).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hω
  have h4 : Tendsto (fun x => pt (localCoord F x)) (𝓝[D] ω) (𝓝 (pt (localCoord F z))) := by
    rw [← he]
    exact ((hG ω hω).mono subset_closure).congr' (eventually_mem_nhdsWithin.mono fun x hx => hv x hx)
  have h5 : Tendsto (localCoord F) (𝓝[D] ω) (𝓝 (localCoord F z)) :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 h4
  have h6 : ContinuousAt (Function.invFunOn (localCoord F) D) (localCoord F z) :=
    h2.1.continuousOn.continuousAt (V.isOpen.mem_nhds (h1.2.mapsTo hz))
  have h7 := h6.tendsto.comp h5
  rw [h3 hz] at h7
  refine tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (h7.congr' ?_)
  exact eventually_mem_nhdsWithin.mono fun x hx => h3 hx

/-- Equal levels give equal domains. -/
theorem Clk.srv_eq (C : Clk γ b A U) {s t : ℝ} (hs : s < b) (ht : t < b) (h : A s = A t) : Srv γ s = Srv γ t := by
  rw [← C.dom s hs, ← C.dom t ht, h]

section Mark

variable {T σ : ℝ} {F : SphereMap} {G : ℂ → Sph} {W : ℂ} {β : ℝ → ℂ}

/-- **The clock does not change before the path enters.** -/
theorem Lifted.level (hI : Inc γ b) (C : Clk γ b A U) (hT : T < b) (L : Lifted γ b T G W σ β) : A σ = A T := by
  have h1 : ∀ t ≤ σ, γ t ∉ Srv γ T := fun t ht => by
    rcases ht.lt_or_eq with h | rfl
    · exact L.out t h
    · intro h
      have h2 : γ ⁻¹' Srv γ T ∈ 𝓝 t := hI.cont.continuousAt.preimage_mem_nhds ((srv_open hI T).mem_nhds h)
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
      refine L.out (t - δ / 2) (by linarith) (h3 ?_)
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  have h2 : Srv γ T = Srv γ σ := by
    refine Subset.antisymm ?_ (srv_mono γ L.le)
    refine (srv_conn hI hT).isPreconnected.subset_connectedComponentIn (srv_zero hI hT) ?_
    rintro _ hz ⟨r, hr, rfl⟩
    exact h1 r hr hz
  rw [← C.dom T hT, ← C.dom σ L.lt] at h2
  have h3 : U (A T) = U (A σ) := TopologicalSpace.Opens.ext h2
  obtain ⟨F₁, h4⟩ := C.chart (A σ)
  obtain ⟨F₂, h5⟩ := C.chart (A T)
  rw [h3] at h5
  exact lvl_eq h4 h5

/-- The image of a point of the lifted path which is in the open disk. -/
theorem Lifted.val (L : Lifted γ b T G W σ β) (hv : ∀ z ∈ D, G z = pt (localCoord F z)) {t : ℝ} (ht : t ∈ Icc σ b) (h : β t ∈ D) :
    localCoord F (β t) = γ t := by
  have h1 := (L.maps t ht).2
  rw [hv _ h] at h1
  exact OnePoint.coe_injective h1

/-- **The removed part is close to `W` if the lifted path is.** -/
theorem Lifted.removed (C : Clk γ b A U) (hT : T < b) (hF : normalizedDisk (U (A T)) (A T) F) (hW : ‖W‖ = 1)
    (hG : ContinuousOn G (closure D)) (hv : ∀ z ∈ D, G z = pt (localCoord F z)) (L : Lifted γ b T G W σ β) {t ε : ℝ} (ht : t < b)
    (h : ∀ r ∈ Icc σ t, ‖β r - W‖ < ε) {z : ℂ} (hz : z ∈ D) (hzt : localCoord F z ∉ Srv γ t) : ‖z - W‖ < 2 * ε := by
  by_contra hc
  have hK : β '' Icc σ t ⊆ ball W ε := by rintro _ ⟨r, hr, rfl⟩; exact mem_ball_iff_norm.2 (h r hr)
  have h1 := far_mem hW hK hz (fun h2 => hc (mem_ball_iff_norm.1 h2))
  have h0 : (0 : ℂ) ∈ D \ β '' Icc σ t := by
    by_contra h2
    rw [connectedComponentIn_eq_empty h2] at h1
    exact h1
  have hsub : connectedComponentIn (D \ β '' Icc σ t) 0 ⊆ D \ β '' Icc σ t := connectedComponentIn_subset _ _
  have hF0 : localCoord F 0 = 0 := congrArg value hF.2.1
  refine hzt ?_
  refine (isPreconnected_connectedComponentIn.image (localCoord F) ((chart_diff hF).continuousOn.mono
    (hsub.trans sdiff_subset))).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, hF0⟩ ?_ (mem_image_of_mem _ h1)
  rintro _ ⟨x, hx, rfl⟩ ⟨r, hr, he⟩
  obtain ⟨hxD, hxK⟩ := hsub hx
  rcases lt_or_ge r σ with h2 | h2
  · refine L.out r h2 ?_
    rw [he, ← C.dom T hT]
    exact (chart_val hF hxD).1
  · have h3 := L.maps r ⟨h2, (mem_Iic.1 hr).trans ht.le⟩
    refine hxK ⟨r, ⟨h2, hr⟩, chart_inner hF hG hv h3.1 hxD ?_⟩
    rw [h3.2, he]

/-- **The path cannot move along the circle**: if the clock is constant after `σ`, the constant piece is one point. -/
theorem Lifted.flat_end (hI : Inc γ b) (C : Clk γ b A U) (hT : T < b) (hF : normalizedDisk (U (A T)) (A T) F)
    (hv : ∀ z ∈ D, G z = pt (localCoord F z)) (L : Lifted γ b T G W σ β) {t : ℝ} (hσ : σ ≤ t) (ht : t < b) (h : A σ = A t) : σ = t := by
  by_contra hne
  obtain ⟨r, hr, h1⟩ := L.thin σ ⟨le_rfl, L.lt.le⟩ t ⟨hσ, ht.le⟩ (lt_of_le_of_ne hσ hne)
  have hrb : r < b := hr.2.trans_lt ht
  have h2 : A r = A T := by
    rw [← L.level hI C hT]
    exact le_antisymm ((C.mono hrb ht hr.2).trans h.ge) (C.mono L.lt hrb hr.1)
  refine srv_off γ (le_refl r) ?_
  rw [C.srv_eq hrb hT h2, ← C.dom T hT, ← L.val hv ⟨hr.1, hrb.le⟩ h1]
  exact (chart_val hF h1).1

/-- **A constant piece of the clock**: the path stays close to `W`. -/
theorem Lifted.flat_close (C : Clk γ b A U) (hT : T < b) (hF : normalizedDisk (U (A T)) (A T) F) (hW : ‖W‖ = 1)
    (hG : ContinuousOn G (closure D)) (hv : ∀ z ∈ D, G z = pt (localCoord F z)) (L : Lifted γ b T G W σ β) {t₁ t₂ ε : ℝ} (hσ : σ ≤ t₁)
    (ht : t₂ < b) (hA : A t₁ = A t₂) (h : ∀ r ∈ Icc σ t₁, ‖β r - W‖ < ε) : ∀ r ∈ Icc t₁ t₂, ‖β r - W‖ ≤ 2 * ε := by
  intro r hr
  have hε : 0 < ε := (norm_nonneg _).trans_lt (h σ ⟨le_rfl, hσ⟩)
  rcases (hr.1.trans hr.2).eq_or_lt with h1 | h1
  · have h2 : r = t₁ := le_antisymm (hr.2.trans h1.ge) hr.1
    linarith [h r ⟨h2 ▸ hσ, h2.le⟩]
  have hsub : Icc t₁ t₂ ⊆ Icc σ b := Icc_subset_Icc hσ ht.le
  have h2 : ∀ q ∈ Icc t₁ t₂, β q ∈ D → β q ∈ closedBall W (2 * ε) := fun q hq hD => by
    have hqb : q < b := hq.2.trans_lt ht
    have h3 : A q = A t₁ := le_antisymm ((C.mono hqb ht hq.2).trans hA.ge) (C.mono (hr.1.trans_lt (hr.2.trans_lt ht)) hqb hq.1)
    refine mem_closedBall_iff_norm.2 (L.removed C hT hF hW hG hv (hr.1.trans_lt (hr.2.trans_lt ht)) h hD ?_).le
    rw [L.val hv (hsub hq) hD, ← C.srv_eq hqb (hr.1.trans_lt (hr.2.trans_lt ht)) h3]
    exact srv_off γ le_rfl
  have h4 : r ∈ closure {q | q ∈ Icc t₁ t₂ ∧ β q ∈ D} := by
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    have h5 : max t₁ (r - δ / 2) < min t₂ (r + δ / 2) :=
      max_lt (lt_min h1 (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
    have h6 : Icc (max t₁ (r - δ / 2)) (min t₂ (r + δ / 2)) ⊆ Icc t₁ t₂ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    obtain ⟨q, hq, h7⟩ := L.thin _ (hsub (h6 (left_mem_Icc.2 h5.le))) _ (hsub (h6 (right_mem_Icc.2 h5.le))) h5
    refine ⟨q, ⟨h6 hq, h7⟩, ?_⟩
    have h8 := (le_max_right _ _).trans hq.1
    have h9 := hq.2.trans (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h5 := ((L.cont r (hsub hr)).mono (fun q hq => hsub hq.1)).mem_closure_image h4
  refine mem_closedBall_iff_norm.1 (closure_minimal ?_ isClosed_closedBall h5)
  rintro _ ⟨q, hq, rfl⟩
  exact h2 q hq.1 hq.2

end Mark

end IGBlueprint.Lib.N34_5Fin
