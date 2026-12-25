import MoT.S08GD
import MoT.S08GE

/-!
# Piece 8g, part G: the chart in the current disk

`exists_cut`: for a ray without repeats, a chart `ψ` of the slit plane with wall coordinates `x₁, x₂`, and an inward time `v`, the chart
`F = Φ⁻¹ ∘ ψ` has all the properties of `CutChart`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (slit)
open scoped Real NNReal

namespace MoT.S08G
open Anc7 Anc8 MoT.S08C MoT.S08D
open IGBlueprint.Lib.N29_6Fin (off)

/-! ### Shifts and ends -/

theorem edge_shift (c x y : ℝ) : Tendsto (fun z : ℂ => z + c) (edge x y) (edge (x + c) y) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using (add_mem_S c).2 hz⟩
  have h : Continuous fun z : ℂ => z + c := by fun_prop
  have h2 := h.tendsto ((x : ℂ) + y * Complex.I)
  rw [show (x : ℂ) + y * Complex.I + c = ((x + c : ℝ) : ℂ) + y * Complex.I by push_cast; ring] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem endPos_shift (c : ℝ) : Tendsto (fun z : ℂ => z + c) endPos endPos :=
  tendsto_endPos.2 ⟨by simpa using tendsto_atTop_add_const_right _ c tendsto_re_pos, by
    filter_upwards [mem_endPos] with z hz using (add_mem_S c).2 hz⟩

theorem endNeg_shift (c : ℝ) : Tendsto (fun z : ℂ => z + c) endNeg endNeg :=
  tendsto_endNeg.2 ⟨by simpa using tendsto_atBot_add_const_right _ c tendsto_re_neg, by
    filter_upwards [mem_endNeg] with z hz using (add_mem_S c).2 hz⟩

theorem convex_S : Convex ℝ S := by
  have h : S = Complex.imLm ⁻¹' Ioo 0 π := by ext z; rw [mem_S]; rfl
  rw [h]; exact (convex_Ioo _ _).linear_preimage _

theorem edge_mem_closure (x : ℝ) {y : ℝ} (hy : y = 0 ∨ y = π) : (x : ℂ) + y * Complex.I ∈ closure S := by
  have h2 : Tendsto (fun t : ℝ => (x : ℂ) + ((y + t * (π / 2 - y) : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((x : ℂ) + y * Complex.I)) := by
    have : Continuous fun t : ℝ => (x : ℂ) + ((y + t * (π / 2 - y) : ℝ) : ℂ) * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  have hp := Real.pi_pos
  rw [mem_S]
  have h3 : ((x : ℂ) + ((y + t * (π / 2 - y) : ℝ) : ℂ) * Complex.I).im = y + t * (π / 2 - y) := by simp
  rw [h3]
  rcases hy with rfl | rfl
  · constructor <;> nlinarith [ht.1, ht.2, mul_pos ht.1 hp]
  · constructor <;> nlinarith [ht.1, ht.2, mul_pos ht.1 hp]

theorem edge_neBot (x : ℝ) {y : ℝ} (hy : y = 0 ∨ y = π) : (edge x y).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (edge_mem_closure x hy)

theorem disc_closure {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) : pt ζ ∈ closure disc := by
  have h : ζ ∈ closure D := by rwa [D, closure_ball _ one_ne_zero]
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt h)

section Cut
variable {e : PlaneRay} (h : Free e) {ψ : ℂ → ℂ} (c : SlitChart e ψ) (v : ℝ)
include h

theorem inv_cont : ContinuousOn (fun ζ : ℂ => e.inv v (pt ζ)) (closedBall 0 1) :=
  (QClock.rd h.gen v).1.2.comp OnePoint.continuous_coe.continuousOn fun _ hζ => disc_closure hζ

/-- `F` lies over `ψ`. -/
def Over (e : PlaneRay) (v : ℝ) (ψ F : ℂ → ℂ) : Prop := ∀ z ∈ S, F z ∈ D ∧ e.inv v (pt (F z)) = pt (ψ z)⁻¹

theorem cluster_val {F : ℂ → ℂ} (hF : Over e v ψ F) {l : Filter ℂ} (hl : S ∈ l) {p : Sph}
    (hp : Tendsto (fun z => pt (ψ z)⁻¹) l (𝓝 p)) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hc : MapClusterPt ζ l F) :
    e.inv v (pt ζ) = p := by
  obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 hc
  have h2 : Tendsto F U (𝓝[closedBall 0 1] ζ) := tendsto_nhdsWithin_iff.2 ⟨h1, by
    filter_upwards [hU hl] with z hz using ball_subset_closedBall (hF z hz).1⟩
  have h3 := (inv_cont h v ζ hζ).tendsto.comp h2
  refine tendsto_nhds_unique h3 ((hp.mono_left hU).congr' ?_)
  filter_upwards [hU hl] with z hz using (hF z hz).2.symm

theorem exists_val {F : ℂ → ℂ} (hF : Over e v ψ F) {l : Filter ℂ} [l.NeBot] (hl : S ∈ l) {p : Sph}
    (hp : Tendsto (fun z => pt (ψ z)⁻¹) l (𝓝 p)) : ∃ ζ ∈ closedBall (0 : ℂ) 1, e.inv v (pt ζ) = p := by
  have hev : ∀ᶠ z in l, F z ∈ closedBall (0 : ℂ) 1 := by filter_upwards [hl] with z hz using ball_subset_closedBall (hF z hz).1
  obtain ⟨ζ, hζ, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently hev.frequently
  exact ⟨ζ, hζ, cluster_val h v hF hl hp hζ hc⟩

theorem lim_one {F : ℂ → ℂ} (hF : Over e v ψ F) {l : Filter ℂ} (hl : S ∈ l) {p : Sph}
    (hp : Tendsto (fun z => pt (ψ z)⁻¹) l (𝓝 p)) {a : ℂ}
    (ha : ∀ ζ ∈ closedBall (0 : ℂ) 1, e.inv v (pt ζ) = p → ζ = a) : Tendsto F l (𝓝 a) :=
  (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
    (by filter_upwards [hl] with z hz using ball_subset_closedBall (hF z hz).1)
    fun ζ hζ hc => ha ζ hζ (cluster_val h v hF hl hp hζ hc)

/-- With two possible values the limit at a point of an edge still exists, since `F` is continuous near it. -/
theorem lim_two {F : ℂ → ℂ} (hF : Over e v ψ F) (hFc : ContinuousOn F S) {q : ℂ} {p : Sph}
    (hp : Tendsto (fun z => pt (ψ z)⁻¹) (𝓝[S] q) (𝓝 p)) {a b : ℂ}
    (hab : ∀ ζ ∈ closedBall (0 : ℂ) 1, e.inv v (pt ζ) = p → ζ = a ∨ ζ = b) :
    Tendsto F (𝓝[S] q) (𝓝 a) ∨ Tendsto F (𝓝[S] q) (𝓝 b) := by
  by_cases hne : a = b
  · subst hne; exact Or.inl (lim_one h v hF self_mem_nhdsWithin hp fun ζ hζ hq => (hab ζ hζ hq).elim id id)
  obtain ⟨A, B, hA, hB, haA, hbB, hdis⟩ := t2_separation hne
  have hev : ∀ᶠ z in 𝓝[S] q, F z ∈ A ∪ B := by
    by_contra hcon
    have hfr : ∃ᶠ z in 𝓝[S] q, F z ∉ A ∪ B := not_eventually.1 hcon
    have hK : IsCompact (closedBall (0 : ℂ) 1 \ (A ∪ B)) := (isCompact_closedBall _ _).diff (hA.union hB)
    obtain ⟨ζ, hζ, hc⟩ := hK.exists_mapClusterPt_of_frequently (f := F) (l := 𝓝[S] q)
      ((hfr.and_eventually self_mem_nhdsWithin).mono fun z hz => ⟨ball_subset_closedBall (hF z hz.2).1, hz.1⟩)
    rcases hab ζ hζ.1 (cluster_val h v hF self_mem_nhdsWithin hp hζ.1 hc) with rfl | rfl
    · exact hζ.2 (Or.inl haA)
    · exact hζ.2 (Or.inr hbB)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hconn : IsPreconnected (F '' (ball q r ∩ S)) :=
    ((convex_ball q r).inter convex_S).isPreconnected.image F (hFc.mono inter_subset_right)
  have hin : ball q r ∩ S ∈ 𝓝[S] q := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hr)) self_mem_nhdsWithin
  have fin : ∀ {a b : ℂ} {A B : Set ℂ}, IsOpen B → b ∈ B → Disjoint A B →
      (∀ ζ ∈ closedBall (0 : ℂ) 1, e.inv v (pt ζ) = p → ζ = a ∨ ζ = b) → F '' (ball q r ∩ S) ⊆ A → Tendsto F (𝓝[S] q) (𝓝 a) := by
    intro a b A B hB hbB hdis hab hs
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
      (by filter_upwards [self_mem_nhdsWithin] with z hz using ball_subset_closedBall (hF z hz).1) fun ζ hζ hc => ?_
    refine (hab ζ hζ (cluster_val h v hF self_mem_nhdsWithin hp hζ hc)).resolve_right ?_
    rintro rfl
    obtain ⟨z, hz1, hz2⟩ := ((mapClusterPt_iff_frequently.1 hc B (hB.mem_nhds hbB)).and_eventually hin).exists
    exact disjoint_left.1 hdis (hs (mem_image_of_mem F hz2)) hz1
  rcases hconn.subset_or_subset hA hB hdis (by rintro _ ⟨z, hz, rfl⟩; exact hsub hz) with h1 | h1
  · exact Or.inl (fin hB hbB hdis hab h1)
  · exact Or.inr (fin hA haA hdis.symm (fun ζ hζ hq => (hab ζ hζ hq).symm) h1)

/-! ### The chart -/

theorem chart_val {ζ y : ℂ} (hq : e.inv v (pt ζ) = pt y⁻¹) (hy : y ≠ 0) : rayChart e (-v) ζ = y := by
  simp only [rayChart, neg_neg, localCoord, Function.comp_apply, hq]
  have h2 : invert (pt y⁻¹) = if y⁻¹ = 0 then pole else pt y⁻¹⁻¹ := rfl
  rw [h2, ite_eq_right (inv_ne_zero hy), inv_inv]; rfl

theorem chart_ext : QClock.Ext e v (rayChart e (-v)) := by
  have := QClock.ext_data h.gen v
  rwa [← neg_neg v, ← rayChart, neg_neg] at this

include c in
/-- The chart over `ψ`. -/
theorem exists_over : ∃ F : ℂ → ℂ, Over e v ψ F ∧ DifferentiableOn ℂ F S ∧ InjOn F S := by
  have hE := chart_ext h v
  set Φ := rayChart e (-v)
  have hlift : ∀ z ∈ S, ∃ ζ ∈ D, e.inv v (pt ζ) = pt (ψ z)⁻¹ := fun z hz => by
    have h1 := mem_slitPlane.1 (c.bij.mapsTo hz)
    have h2 : (ψ z)⁻¹ ∉ e.trace v := by
      rintro (h2 | ⟨r, -, h2⟩)
      · exact h1 (Or.inl h2)
      · exact h1 (Or.inr ⟨r, h2⟩)
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, hq⟩ := (QClock.rd h.gen v).1.1.2.2.1.surjOn (mem_domain h v h2)
    exact ⟨ζ, hζ, hq⟩
  set F : ℂ → ℂ := fun z => Function.invFunOn Φ D (ψ z) with hF
  have hval : ∀ z ∈ S, ∀ ζ ∈ D, e.inv v (pt ζ) = pt (ψ z)⁻¹ → F z = ζ := fun z hz ζ hζ hq => by
    have h1 : Φ ζ = ψ z := chart_val h v hq (c.bij.mapsTo hz).1
    show Function.invFunOn Φ D (ψ z) = ζ
    rw [← h1]; exact hE.inj.leftInvOn_invFunOn hζ
  have hov : Over e v ψ F := fun z hz => by
    obtain ⟨ζ, hζ, hq⟩ := hlift z hz
    rw [hval z hz ζ hζ hq]; exact ⟨hζ, hq⟩
  refine ⟨F, hov, ?_, fun z hz z' hz' he => c.bij.injOn hz hz' ?_⟩
  · have h1 := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hE.diff hE.inj (ψ := Function.invFunOn Φ D)
      fun ζ hζ => hE.inj.leftInvOn_invFunOn hζ
    exact h1.comp c.diff fun z hz => ⟨F z, (hov z hz).1, chart_val h v (hov z hz).2 (c.bij.mapsTo hz).1⟩
  · have h1 := (hov z hz).2
    rw [he, (hov z' hz').2] at h1
    exact (inv_injective (OnePoint.coe_injective h1)).symm

/-! ### The boundary values -/

include c in
theorem to_pole : Tendsto (fun z => pt (ψ z)⁻¹) endNeg (𝓝 pole) := by
  have h3 : Tendsto (fun z => (ψ z)⁻¹) endNeg (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨c.neg, ?_⟩)
    filter_upwards [mem_endNeg] with z hz using (c.bij.mapsTo hz).1
  exact OnePoint.tendsto_coe_infty.comp (by rwa [coclosedCompact_eq_cocompact])

include c in
theorem to_zero : Tendsto (fun z => pt (ψ z)⁻¹) endPos (𝓝 (pt 0)) :=
  (OnePoint.continuous_coe.tendsto 0).comp (tendsto_inv₀_cobounded.comp (by rw [Metric.cobounded_eq_cocompact]; exact c.pos))

theorem to_ray {x y s : ℝ} (hl : Tendsto ψ (edge x y) (𝓝 (e.η s)⁻¹)) :
    Tendsto (fun z => pt (ψ z)⁻¹) (edge x y) (𝓝 (pt (e.η s))) := by
  have h1 := hl.inv₀ (inv_ne_zero (h.ne s))
  rw [inv_inv] at h1
  exact (OnePoint.continuous_coe.tendsto _).comp h1

theorem inv_force : e.inv v (pt (cis (e.v v))) = pt 0 := by
  obtain ⟨ψ, g, x₁, x₂, b⟩ := h.exists_base
  have c : SlitChart e ψ := ⟨b.diff, b.bij, b.neg, b.pos⟩
  obtain ⟨F, hF, -⟩ := exists_over h c v
  have := endPos_neBot
  obtain ⟨ζ, hζ, hq⟩ := exists_val h v hF mem_endPos (to_zero h c)
  rwa [← fiber_zero h v hζ hq]

theorem fiber_tip {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hq : e.inv v (pt ζ) = pt (e.η v)) : ζ = cis (e.w v) := by
  rw [← ball_union_sphere] at hζ
  rcases hζ with h3 | h3
  · exact absurd (Or.inr ⟨v, le_refl v, rfl⟩) (notin_trace h v h3 hq)
  · rcases circle_cases h v h3 with rfl | h4 | ⟨s, x, hx, rfl⟩
    · rw [inv_force h v] at hq; exact absurd (OnePoint.coe_injective hq).symm (h.ne v)
    · exact h4
    · obtain ⟨T, -, hT⟩ := bank_time h v s
      rw [(hT x hx).2] at hq
      exact absurd (h.inj (OnePoint.coe_injective hq)) (hT x hx).1.ne

theorem fiber_drawn {s : ℝ} (hs : s < v) : ∃ a b : ℂ, ∀ ζ ∈ closedBall (0 : ℂ) 1, e.inv v (pt ζ) = pt (e.η s) → ζ = a ∨ ζ = b := by
  have key : ∀ i : Side, ∃ a : ℂ, ∀ x ∈ Ioo (0 : ℝ) 1, e.inv v (pt (cis (off e v i x - e.U v))) = pt (e.η s) →
      cis (off e v i x - e.U v) = a := fun i => by
    obtain ⟨T, hTi, hT⟩ := bank_time h v i
    have h2 : ∀ x ∈ Ioo (0 : ℝ) 1, e.inv v (pt (cis (off e v i x - e.U v))) = pt (e.η s) → T x = s := fun x hx hq => by
      rw [(hT x hx).2] at hq; exact h.inj (OnePoint.coe_injective hq)
    by_cases h1 : ∃ x ∈ Ioo (0 : ℝ) 1, T x = s
    · obtain ⟨x, hx, h3⟩ := h1
      exact ⟨_, fun x' hx' hq => by rw [hTi hx' hx ((h2 x' hx' hq).trans h3.symm)]⟩
    · exact ⟨0, fun x hx hq => absurd ⟨x, hx, h2 x hx hq⟩ h1⟩
  obtain ⟨a, ha⟩ := key .left
  obtain ⟨b, hb⟩ := key .right
  refine ⟨a, b, fun ζ hζ hq => ?_⟩
  rw [← ball_union_sphere] at hζ
  rcases hζ with h3 | h3
  · exact absurd (Or.inr ⟨s, hs.le, rfl⟩) (notin_trace h v h3 hq)
  · rcases circle_cases h v h3 with rfl | rfl | ⟨i, x, hx, rfl⟩
    · rw [inv_force h v] at hq; exact absurd (OnePoint.coe_injective hq).symm (h.ne s)
    · rw [inv_tip h v] at hq; exact absurd (h.inj (OnePoint.coe_injective hq)) hs.ne'
    · cases i
      · exact Or.inl (ha x hx hq)
      · exact Or.inr (hb x hx hq)

theorem bank_values {F : ℂ → ℂ} (hF : Over e v ψ F) (hFc : ContinuousOn F S) {x : ℝ → ℝ} {y : ℝ} (hy : y = 0 ∨ y = π)
    (hl : ∀ s, Tendsto ψ (edge (x s) y) (𝓝 (e.η s)⁻¹)) : BankValues e v F x y := by
  refine ⟨fun s hs => ?_, ?_, fun s hs => ?_⟩
  · have hn := edge_neBot (x s) hy
    have h1 := to_ray h (hl s)
    obtain ⟨a, b, hab⟩ := fiber_drawn h v hs
    obtain ⟨ζ, hζ⟩ : ∃ ζ, Tendsto F (edge (x s) y) (𝓝 ζ) := (lim_two h v hF hFc h1 hab).elim (fun h => ⟨a, h⟩) fun h => ⟨b, h⟩
    have hmem : ζ ∈ closedBall (0 : ℂ) 1 := isClosed_closedBall.mem_of_tendsto hζ (by
      filter_upwards [self_mem_nhdsWithin] with z hz using ball_subset_closedBall (hF z hz).1)
    have hq := cluster_val h v hF self_mem_nhdsWithin h1 hmem hζ.mapClusterPt
    refine ⟨ζ, ?_, ?_, ?_, hζ⟩
    · rw [← ball_union_sphere] at hmem
      exact hmem.resolve_left fun h3 => notin_trace h v h3 hq (Or.inr ⟨s, hs.le, rfl⟩)
    · rintro rfl
      rw [rayTip, neg_neg, inv_tip h v] at hq; exact hs.ne' (h.inj (OnePoint.coe_injective hq))
    · rintro rfl
      rw [rayForce, neg_neg, inv_force h v] at hq; exact h.ne s (OnePoint.coe_injective hq).symm
  · rw [rayTip, neg_neg]
    exact lim_one h v hF self_mem_nhdsWithin (to_ray h (hl v)) fun ζ hζ hq => fiber_tip h v hζ hq
  · exact lim_one h v hF self_mem_nhdsWithin (to_ray h (hl s)) fun ζ hζ hq => fiber_later h v hs hζ hq

/-- **The chart in the current disk.** -/
theorem exists_cut (c : SlitChart e ψ) {x₁ x₂ : ℝ → ℝ} (w : Walls e ψ x₁ x₂) : ∃ F, CutChart e ψ x₁ x₂ v F := by
  obtain ⟨F, hF, hFd, hFi⟩ := exists_over h c v
  have hlow := bank_values h v hF hFd.continuousOn (Or.inl rfl) (by simpa using w.low)
  have hup := bank_values h v hF hFd.continuousOn (Or.inr rfl) w.up
  have hbij := (QClock.rd h.gen v).1.1.2.2.1
  have h0 := (QClock.rd h.gen v).2.1
  have hin : ∀ t : ℝ≥0, 0 < t → (e.inward v).tip t ∈ D ∧ e.inv v (pt ((e.inward v).tip t)) = pt (e.η (v + t)) := fun t ht => by
    have h1 := tip_mem h v (s := v + t) (by simpa using ht)
    simpa using h1
  have hval : ∀ t : ℝ≥0, e.inv v (pt ((e.inward v).tip t)) = pt (e.η (v + t)) := N73_1Fin.chart_tip h.gen v
  have htip0 : (e.inward v).tip 0 = cis (e.w v) := by
    refine fiber_tip h v ?_ (by simpa using hval 0)
    have h1 := RadSew.tip_mem_closure (N28_1Fin.inward_allGen h.gen v).cont ((N24_5.step_of_generated h.gen v 0).1)
    rwa [D, closure_ball _ one_ne_zero] at h1
  have hneg : Tendsto F endNeg (𝓝 0) := lim_one h v hF mem_endNeg (to_pole h c) fun ζ hζ hq => fiber_pole h v hζ hq
  have hpos : Tendsto F endPos (𝓝 (cis (e.v v))) := lim_one h v hF mem_endPos (to_zero h c) fun ζ hζ hq => fiber_zero h v hζ hq
  have hF0 : ∀ z ∈ S, F z ≠ 0 := fun z hz h1 => by
    have h2 := (hF z hz).2
    rw [h1, h0] at h2; exact OnePoint.coe_ne_infty _ h2.symm
  refine ⟨F, ⟨fun z hz => ⟨(hF z hz).1, chart_val h v (hF z hz).2 (c.bij.mapsTo hz).1⟩, ?_, hlow, hup, fun t ht => (hin t ht).1,
    fun s t hst => ?_, hneg, ?_⟩⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(hF z hz).1, ?_⟩
      rintro (h1 | ⟨t, h1⟩)
      · exact hF0 z hz h1
      · have h2 := (hF z hz).2
        rw [← h1, hval] at h2
        exact (c.bij.mapsTo hz).2 ⟨_, OnePoint.coe_injective h2⟩
    · rintro ζ ⟨hζ, hn⟩
      rw [mem_insert_iff, not_or] at hn
      have hq : e.inv v (pt ζ) ≠ pole := fun hq => hn.1 (fiber_pole h v (ball_subset_closedBall hζ) hq)
      have hq' := (QClock.pt_value hq).symm
      set y := value (e.inv v (pt ζ))
      have hy := notin_trace h v hζ hq'
      have hy0 : y ≠ 0 := fun h1 => hy (Or.inl h1)
      have hyS : y⁻¹ ∈ slitPlane e := by
        refine ⟨inv_ne_zero hy0, ?_⟩
        rw [inv_inv]
        rintro ⟨s, hs⟩
        rcases le_or_gt s v with h1 | h1
        · exact hy (Or.inr ⟨s, h1, hs⟩)
        · rw [← hs] at hq'
          exact hn.2 ⟨_, (fiber_later h v h1 (ball_subset_closedBall hζ) hq').symm⟩
      obtain ⟨z, hz, h1⟩ := c.bij.surjOn hyS
      have h2 := (hF z hz).2
      rw [h1, inv_inv, ← hq'] at h2
      exact ⟨z, hz, OnePoint.coe_injective (hbij.injOn (mem_image_of_mem pt (hF z hz).1) (mem_image_of_mem pt hζ) h2)⟩
  · have h1 := (hval s).symm.trans ((congrArg (fun x => e.inv v (pt x)) hst).trans (hval t))
    have h2 := h.inj (OnePoint.coe_injective h1)
    exact NNReal.coe_injective (by linarith)
  · set m : ℝ := max (x₁ v) (x₂ v) with hm
    have hD : points Anc6.Frame.disk.win = D := isOpen_ball.interior_eq
    have hfr : frontier (points Anc6.Frame.disk.win) = circle := by rw [hD]; exact frontier_ball _ one_ne_zero
    have htc : ∀ θ, cis θ ∈ circle := fun θ => mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ)
    have hside : ∀ {x : ℝ → ℝ} {y : ℝ}, Descends x → x v ≤ m → BankValues e v F x y → ∀ r : ℝ, 0 < r →
        ∃ ζ ∈ circle, ζ ≠ rayTip e (-v) ∧ ζ ≠ rayForce e (-v) ∧ Tendsto (fun z => F (z + (m : ℝ))) (edge r y) (𝓝 ζ) := by
      intro x y hx hxm hb r hr
      obtain ⟨s, hs⟩ := hx.onto (r + m)
      have hsv : s < v := hx.anti.lt_iff_gt.1 (by rw [hs]; linarith)
      obtain ⟨ζ, h1, h2, h3, h4⟩ := hb.drawn s hsv
      rw [hs] at h4
      exact ⟨ζ, h1, h2, h3, h4.comp (edge_shift m r y)⟩
    have s0 := hside w.run₁ (le_max_left _ _) hlow
    have s1 := hside w.run₂ (le_max_right _ _) hup
    have gd : DifferentiableOn ℂ (fun z => F (z + (m : ℝ))) S := hFd.comp (by fun_prop) fun z hz => (add_mem_S m).2 hz
    have gi : InjOn (fun z => F (z + (m : ℝ))) S := fun z hz z' hz' he =>
      add_right_cancel (hFi ((add_mem_S m).2 hz) ((add_mem_S m).2 hz') he)
    have gm : MapsTo (fun z => F (z + (m : ℝ))) S D := fun z hz => (hF _ ((add_mem_S m).2 hz)).1
    have hfree := free_end gd gi gm (Complex.norm_exp_ofReal_mul_I (e.v v))
      (fun r hr => by obtain ⟨ζ, h1, -, -, h4⟩ := s0 r hr; exact ⟨ζ, h1, h4⟩)
      (fun r hr => by obtain ⟨ζ, h1, -, -, h4⟩ := s1 r hr; exact ⟨ζ, h1, h4⟩) (hpos.comp (endPos_shift m))
    have hV : rayForce e (-v) = cis (e.v v) := by rw [rayForce, neg_neg]
    have hU : rayTip e (-v) = cis (e.w v) := by rw [rayTip, neg_neg]
    have hR : points Anc6.rightStrip = {z ∈ S | 0 < z.re} := by
      have h1 : IsOpen {z : ℂ | z ∈ stripArea ∧ 0 < z.re} := by
        have h2 : {z : ℂ | z ∈ stripArea ∧ 0 < z.re} = S ∩ {z | 0 < z.re} := by
          ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_S]; rfl
        rw [h2]; exact isOpen_S.inter (isOpen_lt continuous_const Complex.continuous_re)
      refine h1.interior_eq.trans ?_
      ext z; simp only [mem_ofPred_eq, mem_S]; rfl
    refine ⟨⟨gd, gi, by rw [hD]; exact gm⟩, ?_, ?_, ?_, fun _ => ?_, fun r hr y hy => ?_, ?_, ?_⟩
    · rw [hfr, hU]; exact htc _
    · rw [hfr, hV]; exact htc _
    · rw [hU, hV]; intro h1
      have h2 := inv_tip h v
      rw [h1, inv_force h v] at h2
      exact h.ne v (OnePoint.coe_injective h2).symm
    · rintro ⟨z, hz, h1⟩; exact hF0 _ ((add_mem_S m).2 hz) h1
    · rw [hfr]
      rcases hy with rfl | rfl
      · exact s0 r hr
      · exact s1 r hr
    · rw [hD, hV, hR]; exact hfree.1
    · rw [hV]; exact hfree.2

end Cut
end MoT.S08G
