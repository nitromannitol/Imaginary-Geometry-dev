import MoT.Anc7Def
import MoT.S08D
import MoT.S08EA

/-!
# Piece 8e, part D: the component is in the current domain, and its chart in the current disk

`Cut`: the data of Lemma 8.1 for one ray: two consecutive contacts, a strip chart `Ψ` and a cut `v` in the gap. In the coordinates of the
library ray the component is the image of `E = exp(-Ψ)`. `E_domain`: it is in the domain of `∞` at the time `v`. `exists_F`: the chart `F`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.Lib.N29_7Fin (slit)
open scoped Real NNReal

namespace MoT.S08E
open Anc7 Anc8 S08C S08D
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The gap of the ray which belongs to two consecutive contacts. -/
theorem gap_of_consecutive {a : PlaneRay} {l : ℝ → ℂ} (h : N37_4Fin.Ln a) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = a.η t)
    {s₀ u₀ s₁ u₁ : ℝ} (c : Consecutive l s₀ u₀ s₁ u₁) :
    u₀ < u₁ ∧ TimeGap (repeatTimes a.η) (max u₀ s₀) (max u₁ s₁) := by
  have h1 := (pair_order h hl he c.first c.second).2 c.lt
  refine ⟨h1, (gap_iff h hl he c.first c.second).2 ⟨h1, fun z hz hzI => c.none z hz ⟨?_, ?_⟩⟩⟩
  · exact (pair_order h hl he c.first hz).1 hzI.1
  · exact (pair_order h hl he hz c.second).1 hzI.2

/-- The data of Lemma 8.1 at one cut. -/
structure Cut (a : PlaneRay) (l : ℝ → ℂ) (s₀ u₀ s₁ u₁ : ℝ) (Ψ : ℂ → ℂ) (x₁ x₂ : ℝ → ℝ) (v : ℝ) : Prop where
  ln : N37_4Fin.Ln a
  cont : Continuous l
  exp : ∀ t, Complex.exp (l t) = a.η t
  cons : Consecutive l s₀ u₀ s₁ u₁
  ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂
  mem : v ∈ Ioo (max s₀ u₀) (max s₁ u₁)

/-- The chart of the component in the coordinates of the library ray. -/
def E (Ψ : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (-Ψ z)

namespace Cut
variable {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v)
include C

theorem gen : a.generated := C.ln.fine.gen
theorem good : N28_1Fin.GoodPlane a := C.ln.fine.good
theorem ult : u₀ < u₁ := (gap_of_consecutive C.ln C.cont C.exp C.cons).1

theorem gap : TimeGap (repeatTimes a.η) (max s₀ u₀) (max s₁ u₁) := by
  rw [max_comm s₀, max_comm s₁]; exact (gap_of_consecutive C.ln C.cont C.exp C.cons).2

/-- The times in the gap are fresh. -/
theorem fresh {τ : ℝ} (hτ : τ ∈ Ioo (max s₀ u₀) (max s₁ u₁)) {r : ℝ} (hr : r < τ) : a.η r ≠ a.η τ :=
  fun h => C.gap.free τ hτ ⟨r, hr, h⟩

theorem ne : s₁ ≠ u₁ := (pair_ne C.ln C.cont C.exp C.cons.second).symm

/-! ### The image of the chart -/

theorem E_diff : DifferentiableOn ℂ (E Ψ) S := C.ch.diff.neg.cexp

theorem E_inj : InjOn (E Ψ) S := fun z hz w hw h => C.ch.inj hz hw (by
  have h1 : Complex.exp (-Ψ z) = Complex.exp (-Ψ w) := h
  rw [Complex.exp_neg, Complex.exp_neg] at h1
  exact inv_injective h1)

omit C in
theorem lim_E {F : Filter ℂ} {p : ℂ} (h : Tendsto Ψ F (𝓝 p)) : Tendsto (E Ψ) F (𝓝 (Complex.exp (-p))) :=
  Complex.continuous_exp.continuousAt.tendsto.comp h.neg

theorem E_low {s : ℝ} (hs : s ∈ Ioo s₀ s₁) : Tendsto (E Ψ) (edge (x₁ s) 0) (𝓝 (a.η s)) := by
  have h1 := lim_E (C.ch.low s hs)
  rwa [neg_neg, C.exp] at h1

theorem E_up {u : ℝ} (hu : u ∈ Ioo u₀ u₁) : Tendsto (E Ψ) (edge (x₂ u) π) (𝓝 (a.η u)) := by
  have h1 := lim_E (C.ch.up u hu)
  rwa [neg_add, neg_neg, Complex.exp_add, C.exp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one] at h1

theorem E_neg : Tendsto (E Ψ) endNeg (𝓝 (a.η s₁)) := by
  have h1 := lim_E C.ch.neg
  rwa [neg_neg, C.exp] at h1

theorem E_pos : Tendsto (E Ψ) endPos (𝓝 (a.η s₀)) := by
  have h1 := lim_E C.ch.pos
  rwa [neg_neg, C.exp] at h1

theorem eta_start : a.η s₀ = a.η (max s₀ u₀) := by
  rcases le_total s₀ u₀ with h | h
  · rw [max_eq_right h]; exact (pair_eta C.exp C.cons.first).symm
  · rw [max_eq_left h]

/-- **The chart is onto the component.** -/
theorem image_eq : (fun z => -Ψ z + 2 * π * Complex.I) '' S = jordanIn (wallLoop l (u₀, s₀) (u₁, s₁)) := by
  have hL := lift_line C.ln C.cont C.exp
  obtain ⟨_, _, _, _, A⟩ := cell_of_gap C.ln C.cont C.exp C.cons.first C.cons.second (gap_of_consecutive C.ln C.cont C.exp C.cons).2
  have hJ := A.jordan hL
  set J := wallLoop l (u₀, s₀) (u₁, s₁) with hJd
  set f : ℂ → ℂ := fun z => -Ψ z + 2 * π * Complex.I with hf
  have hfd : DifferentiableOn ℂ f S := C.ch.diff.neg.add_const _
  have hfi : InjOn f S := fun z hz w hw h => C.E_inj hz hw (by
    have h1 : -Ψ z = -Ψ w := add_right_cancel h
    show Complex.exp _ = Complex.exp _; rw [h1])
  have hlim : ∀ {F : Filter ℂ} {p : ℂ}, Tendsto Ψ F (𝓝 p) → Tendsto f F (𝓝 (-p + 2 * π * Complex.I)) := fun h => h.neg.add_const _
  have hx1 : l u₀ = l s₀ + 2 * π * Complex.I := C.cons.first
  have hy1 : l u₁ = l s₁ + 2 * π * Complex.I := C.cons.second
  have hLim : LimIn f J := by
    refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ : x ∈ x₁ '' Ioo s₀ s₁ := C.ch.run₁.onto ▸ mem_univ x
      refine ⟨_, Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩, ?_⟩
      simpa using hlim (C.ch.low s hs)
    · obtain ⟨u, hu, rfl⟩ : x ∈ x₂ '' Ioo u₀ u₁ := C.ch.run₂.onto ▸ mem_univ x
      refine ⟨_, Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩, ?_⟩
      have := hlim (C.ch.up u hu)
      rwa [show -(-l u + 2 * π * Complex.I) + 2 * π * Complex.I = l u by ring] at this
    · refine ⟨_, Or.inl ⟨u₁, right_mem_Icc.2 C.ult.le, rfl⟩, ?_⟩
      have := hlim C.ch.neg
      rwa [neg_neg, ← hy1] at this
    · refine ⟨_, Or.inl ⟨u₀, left_mem_Icc.2 C.ult.le, rfl⟩, ?_⟩
      have := hlim C.ch.pos
      rwa [neg_neg, ← hx1] at this
  have ho : IsOpen (f '' S) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_S hfd hfi
  have hcl := hLim.closure_sub hfd.continuousOn
  have hb := hLim.bounded hfd.continuousOn
  have hfr : frontier (f '' S) ⊆ J := by
    rw [ho.frontier_eq]; rintro w ⟨h1, h2⟩; exact (hcl h1).resolve_left h2
  have key : ∀ {A : Set ℂ}, IsPreconnected A → Disjoint A J → (A ∩ f '' S).Nonempty → A ⊆ f '' S := fun hA hd hn =>
    N29_8Lens.sub_of_frontier hA hn (hd.mono_right hfr)
  have d1 : Disjoint (jordanIn J) J := disjoint_left.2 fun w hw hwJ => hw.1 hwJ
  have d2 : Disjoint (jordanOut J) J := disjoint_left.2 fun w hw hwJ => by
    have h1 : w ∈ Jᶜ := by rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]; exact Or.inr hw
    exact h1 hwJ
  have hout : Disjoint (f '' S) (jordanOut J) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    rintro ⟨w, hw, hw'⟩
    exact (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.1
      (hb.subset (key (InteractingSLE.WangWu.isPreconnected_jordanOut hJ) d2 ⟨w, hw', hw⟩))
  have hin : f '' S ⊆ jordanIn J := by
    intro w hw
    by_cases hwJ : w ∈ J
    · obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (InteractingSLE.WangWu.mem_closure_jordanOut hJ hwJ) _ ho hw
      exact absurd hp' (disjoint_left.1 hout hp)
    · have h1 : w ∈ Jᶜ := hwJ
      rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h1
      exact h1.resolve_right (disjoint_left.1 hout hw)
  have hne : (f '' S).Nonempty := ⟨_, mem_image_of_mem f (mid_mem 0)⟩
  obtain ⟨w, hw⟩ := hne
  exact Subset.antisymm hin (key (InteractingSLE.WangWu.isPreconnected_jordanIn hJ) d1 ⟨w, hin hw, hw⟩)

/-- The component of the whole slit plane. -/
theorem E_comp : IsComp (slit a) (E Ψ '' S) := by
  have hL := lift_line C.ln C.cont C.exp
  have hB := lift_below C.ln C.cont C.exp
  obtain ⟨_, _, _, _, A⟩ := cell_of_gap C.ln C.cont C.exp C.cons.first C.cons.second (gap_of_consecutive C.ln C.cont C.exp C.cons).2
  have h1 := A.exp_comp hL hB
  rw [slit_lift C.exp]
  rw [← C.image_eq, image_image] at h1
  have h2 : (fun z => Complex.exp (-Ψ z + 2 * π * Complex.I)) = E Ψ := by
    funext z; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; rfl
  rwa [h2] at h1

theorem E_ne {z : ℂ} (hz : z ∈ S) (t : ℝ) : E Ψ z ≠ a.η t := fun h => by
  obtain ⟨w, -, he⟩ := C.E_comp
  have h1 : E Ψ z ∈ slit a := by
    have := he ▸ mem_image_of_mem (E Ψ) hz; exact connectedComponentIn_subset _ _ this
  exact h1 (Or.inr ⟨t, h.symm⟩)

/-! ### Times after the cut -/

omit C in
theorem coe_rest {τ : ℝ} (h : v ≤ τ) : v + ((τ - v).toNNReal : ℝ) = τ := by
  rw [Real.coe_toNNReal _ (sub_nonneg.2 h)]; ring

theorem inv_tip {τ : ℝ} (h : v ≤ τ) : a.inv v (pt ((a.inward v).tip (τ - v).toNNReal)) = pt (a.η τ) := by
  have h1 := (N28_1Fin.step_at C.gen v (τ - v).toNNReal).2.1
  rwa [coe_rest h] at h1

theorem notMem_trace {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) : a.η τ ∉ a.trace v := by
  rintro (h | ⟨r, hr, h⟩)
  · exact C.good.ne τ h
  · exact C.fresh ⟨C.mem.1.trans hτ.1, hτ.2⟩ ((show r ≤ v from hr).trans_lt hτ.1) h

theorem tip_mem {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) : (a.inward v).tip (τ - v).toNNReal ∈ D := by
  refine (N28_1Fin.closure_D_cases (N28_1Fin.tip_closure C.gen v _)).resolve_right fun h => ?_
  have h1 := N28_1Fin.trace_of_tip_circle C.gen h
  rw [coe_rest hτ.1.le] at h1
  exact C.notMem_trace hτ h1

theorem ext : Extended (a.inv v) disc (a.domain v) := (N24_5Ray.atTip_of_generated C.gen v).1.1

theorem eta_domain {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) : pt (a.η τ) ∈ a.domain v := by
  rw [← C.inv_tip hτ.1.le]
  exact C.ext.1.2.2.1.mapsTo (mem_image_of_mem pt (C.tip_mem hτ))

/-- A wall point of a time between the cut and the closing time, as a limit of the chart. -/
theorem exists_wall {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) :
    (s₁ = max s₁ u₁ ∧ τ ∈ Ioo s₀ s₁) ∨ (u₁ = max s₁ u₁ ∧ τ ∈ Ioo u₀ u₁) := by
  have h0 := C.mem.1.trans hτ.1
  rcases le_total s₁ u₁ with h | h
  · refine Or.inr ⟨(max_eq_right h).symm, (le_max_right _ _).trans_lt h0, ?_⟩
    have := hτ.2; rwa [max_eq_right h] at this
  · refine Or.inl ⟨(max_eq_left h).symm, (le_max_left _ _).trans_lt h0, ?_⟩
    have := hτ.2; rwa [max_eq_left h] at this

/-- **The component is in the domain at the cut.** -/
theorem E_domain {z : ℂ} (hz : z ∈ S) : pt (E Ψ z) ∈ a.domain v := by
  obtain ⟨τ, hτ1, hτ2⟩ := exists_between C.mem.2
  have hτ : τ ∈ Ioo v (max s₁ u₁) := ⟨hτ1, hτ2⟩
  have hO : IsOpen (a.domain v) := C.ext.1.2.1.1
  have hO' : IsOpen (pt ⁻¹' a.domain v) := hO.preimage OnePoint.continuous_coe
  obtain ⟨F, hF, hS, hlim⟩ : ∃ F : Filter ℂ, F.NeBot ∧ S ∈ F ∧ Tendsto (E Ψ) F (𝓝 (a.η τ)) := by
    rcases C.exists_wall hτ with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨_, inferInstance, S_mem_edge _ _, C.E_low h⟩
    · exact ⟨_, inferInstance, S_mem_edge _ _, C.E_up h⟩
  obtain ⟨w, hwS, hw⟩ := (Filter.eventually_and.2 ⟨hS, hlim.eventually (hO'.mem_nhds (C.eta_domain hτ))⟩).exists
  have hcon : IsPreconnected (pt '' (E Ψ '' S)) :=
    (convex_S.isPreconnected.image _ C.E_diff.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  have hsub : pt '' (E Ψ '' S) ⊆ (pt '' a.trace v)ᶜ := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨p, hp, he⟩
    have he : p = E Ψ y := OnePoint.coe_injective he
    rcases hp with h0 | ⟨r, -, h0⟩
    · rw [he] at h0; exact Complex.exp_ne_zero _ h0
    · exact C.E_ne hy r (he.symm.trans h0.symm)
  have hd : a.domain v = connectedComponentIn (pt '' a.trace v)ᶜ (pt (E Ψ w)) := connectedComponentIn_eq hw
  rw [hd]
  exact hcon.subset_connectedComponentIn (mem_image_of_mem _ (mem_image_of_mem _ hwS)) hsub (mem_image_of_mem _ (mem_image_of_mem _ hz))

omit C in
theorem rayChart_eq (ζ : ℂ) : rayChart a (-v) ζ = (value (a.inv v (pt ζ)))⁻¹ := by
  unfold rayChart; rw [neg_neg]; exact N24_5Ray.recip_apply _ _

/-- **The chart in the current disk.** -/
theorem exists_F : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧ InjOn F S ∧ MapsTo F S D ∧ ∀ z ∈ S, a.inv v (pt (F z)) = pt (E Ψ z) := by
  have hr := (N24_5Ray.atTip_of_generated C.gen v).1
  have h0 : (0 : ℂ) ∈ a.trace v := Or.inl rfl
  have hd := N24_5Ray.differentiableOn_recip hr h0
  have hi := N24_5Ray.injOn_recip hr h0
  set φ := N24_5Ray.recip (a.inv v) with hφ
  have hex : ∀ z ∈ S, ∃ ζ ∈ D, a.inv v (pt ζ) = pt (E Ψ z) := fun z hz => by
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, h1⟩ := C.ext.1.2.2.1.surjOn (C.E_domain hz)
    exact ⟨ζ, hζ, h1⟩
  have hval : ∀ {ζ z : ℂ}, a.inv v (pt ζ) = pt (E Ψ z) → φ ζ = Complex.exp (Ψ z) := fun {ζ z} h => by
    rw [hφ, N24_5Ray.recip_apply, h]
    show (E Ψ z)⁻¹ = _
    rw [E, Complex.exp_neg, inv_inv]
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hd hi with he
  have hF : ∀ z ∈ S, e.symm (Complex.exp (Ψ z)) ∈ D ∧ a.inv v (pt (e.symm (Complex.exp (Ψ z)))) = pt (E Ψ z) := fun z hz => by
    obtain ⟨ζ, hζ, h1⟩ := hex z hz
    rw [← hval h1, QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hd hi hζ]
    exact ⟨hζ, h1⟩
  refine ⟨fun z => e.symm (Complex.exp (Ψ z)), ?_, fun z hz w hw h => ?_, fun z hz => (hF z hz).1, fun z hz => (hF z hz).2⟩
  · refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hd hi).comp C.ch.diff.cexp fun z hz => ?_
    obtain ⟨ζ, hζ, h1⟩ := hex z hz
    exact ⟨ζ, hζ, hval h1⟩
  · have h1 := (hF z hz).2.symm.trans ((congrArg (fun x => a.inv v (pt x)) h).trans (hF w hw).2)
    exact C.E_inj hz hw (OnePoint.coe_injective h1)

end Cut

end MoT.S08E
