import IGBlueprint.Lib.N28_2P5Side
import IGBlueprint.Lib.N28_1JordanGeom

/-!
# Contacts near a corner come in the order of the boundary curve

`B` is a simple curve from the real line to infinity which stays in the closed upper half plane, or stays there up
to a time `L` and is below the real line after it. `A` is a simple curve from an interior point to the real point
`y = B t0`. If after the time `r` the curve `A` stays on one side of `B`, goes on in the direction of `B` at every
first contact, and has no arc in common with `B`, then near its end the contacts come at places of `B` before `y`,
in the order of `B`.

The proof uses the Jordan curve theorem and the local connectivity of the two sides of a Jordan curve. Between two
consecutive contacts the two curves bound a Jordan domain; the direction condition decides whether `A` goes on
inside it or outside it.
-/

set_option autoImplicit false

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.Lib.N28_2P5

namespace CornerOrderStop

/-- The open upper half plane. -/
def upper : Set ℂ := {z | 0 < z.im}

/-- A simple curve which starts on the real line and goes to infinity. It is in the closed upper half
plane for ever, or up to a time `L` and below the real line after `L`. -/
structure BoundaryCurve (B : ℝ → ℂ) : Prop where
  cont : ContinuousOn B (Ici 0)
  inj : InjOn B (Ici 0)
  closedUpper : (∀ u, 0 ≤ u → 0 ≤ (B u).im) ∨
    ∃ L, 0 ≤ L ∧ (∀ u ∈ Icc 0 L, 0 ≤ (B u).im) ∧ ∀ u, L < u → (B u).im < 0
  start : (B 0).im = 0
  esc : Tendsto (fun u => ‖B u‖) atTop atTop

/-- A simple curve on `[0, 1]` which is in the upper half plane before time `1`. -/
structure InnerCurve (A : ℝ → ℂ) : Prop where
  cont : ContinuousOn A (Icc 0 1)
  inj : InjOn A (Icc 0 1)
  inside : ∀ s ∈ Ico (0 : ℝ) 1, A s ∈ upper

/-- `Ω` is one of the components of the complement of `B` in the upper half plane. -/
def IsSide (B : ℝ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ z ∈ upper \ B '' Ici 0, Ω = connectedComponentIn (upper \ B '' Ici 0) z

/-- The time `s` is the first time after `q` at which `A` is on `B`, and `A q` is not on `B`. -/
def FirstContact (A B : ℝ → ℂ) (q s : ℝ) : Prop :=
  A q ∉ B '' Ici 0 ∧ q < s ∧ A s ∈ B '' Ici 0 ∧ ∀ v ∈ Ico q s, A v ∉ B '' Ici 0

/-- At the contact `A s = B u` the curve `A` goes on in the direction of `B`: the past of `A` and the
future of `B` together separate, near the contact, the next piece of `A` from the past of `B`. Only the
pieces within the time `η` of the contact are used. -/
def GoesAlong (A B : ℝ → ℂ) (s u : ℝ) : Prop :=
  ∀ η > 0, ∃ N ∈ 𝓝 (A s), ∀ᶠ r in 𝓝[>] s ×ˢ 𝓝[<] u, ∀ C ⊆ N, IsPreconnected C →
    A r.1 ∈ C → B r.2 ∈ C → (C ∩ (A '' Icc (s - η) s ∪ B '' Icc u (u + η))).Nonempty

/-! ## Plane topology -/

/-- Each side of a Jordan curve is locally connected at every point of the curve. -/
theorem side_locConn {Γ E : Set ℂ} (hΓ : IsJordanCurve Γ) (hE : E = jordanIn Γ ∨ E = jordanOut Γ) {p : ℂ}
    (hp : p ∈ Γ) {N : Set ℂ} (hN : N ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∃ W : Set ℂ, IsPreconnected W ∧ W ⊆ E ∩ N ∧ V ∩ E ⊆ W ∧ V ∩ Γ ⊆ closure W := by
  have hdisj : E ⊆ Γᶜ := by
    rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]
    rcases hE with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨φ, h⟩ := exists_sideChart hΓ hE
  rw [← h.circle] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  have hx' := sphere_punct hx
  have hpre : φ ⁻¹' N ∈ 𝓝[closedBall (0 : ℂ) 1 \ {0}] x := (h.cont x hx').preimage_mem_nhdsWithin hN
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ρ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hρ (by norm_num)
  set H := ball x r ∩ ball (0 : ℂ) 1 with hH
  have hH0 : H ⊆ ball 0 1 \ {0} := by
    intro w hw
    refine ⟨hw.2, fun h0 => ?_⟩
    rw [mem_singleton_iff] at h0
    have h1 := hw.1
    rw [h0, mem_ball, dist_zero_left] at h1
    rw [mem_sphere_zero_iff_norm] at hx
    have := min_le_right ρ (1 / 2)
    linarith
  have hHcl : H ⊆ closedBall 0 1 \ {0} := fun w hw => ⟨ball_subset_closedBall (hH0 hw).1, (hH0 hw).2⟩
  obtain ⟨V, hV, hVo⟩ := h.opn x hx (ball x r) (ball_mem_nhds x hr0)
  refine ⟨V, hV, φ '' H, ?_, ?_, ?_, ?_⟩
  · exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image φ (h.cont.mono hHcl)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨h.inside (hH0 hw), hρN ⟨ball_subset_ball (min_le_left _ _) hw.1, hHcl hw⟩⟩
  · rintro z ⟨hzV, hzE⟩
    obtain ⟨w, ⟨hwb, hwc⟩, rfl⟩ := hVo z hzV (Or.inl hzE)
    refine ⟨w, ⟨hwb, ?_⟩, rfl⟩
    rw [union_punct] at hwc
    rcases hwc with h1 | h1
    · exact h1.1
    · exact absurd (h.circle ▸ mem_image_of_mem φ h1) (hdisj hzE)
  · rintro z ⟨hzV, hzΓ⟩
    obtain ⟨w, ⟨hwb, hwc⟩, rfl⟩ := hVo z hzV (Or.inr hzΓ)
    have h1 : w ∈ closure H := by
      apply isOpen_ball.inter_closure
      refine ⟨hwb, ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hwc.1
    exact ((h.cont w hwc).mono hHcl).mem_closure_image h1

/-- Two arcs with the same ends and nothing else in common form a Jordan curve. -/
theorem jordan_two {α β : ℝ → ℂ} {a b s t : ℝ} (hab : a < b) (hst : s ≠ t)
    (hα : ContinuousOn α (Icc a b)) (hαi : InjOn α (Icc a b))
    (hβ : ContinuousOn β (uIcc s t)) (hβi : InjOn β (uIcc s t))
    (h1 : α a = β s) (h2 : α b = β t) (h3 : ∀ x ∈ Ioo a b, ∀ v ∈ uIcc s t, α x ≠ β v) :
    IsJordanCurve (α '' Icc a b ∪ β '' uIcc s t) := by
  set η : ℝ → ℂ := fun τ => if τ ≤ 1 then α (a + τ * (b - a)) else β (t + (τ - 1) * (s - t)) with hη
  have m1 : MapsTo (fun τ : ℝ => a + τ * (b - a)) (Icc 0 1) (Icc a b) := by
    intro τ hτ
    constructor
    · nlinarith [hτ.1]
    · nlinarith [hτ.2]
  have m2 : MapsTo (fun τ : ℝ => t + (τ - 1) * (s - t)) (Icc 1 2) (uIcc s t) := by
    intro τ hτ
    have h : τ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact (convex_uIcc s t).add_smul_sub_mem right_mem_uIcc left_mem_uIcc h
  have e1 : ∀ τ ∈ Icc (0 : ℝ) 1, η τ = α (a + τ * (b - a)) := fun τ hτ => if_pos hτ.2
  have e2 : ∀ τ ∈ Icc (1 : ℝ) 2, η τ = β (t + (τ - 1) * (s - t)) := by
    intro τ hτ
    rcases hτ.1.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · subst h
      simp only [hη, le_refl, if_true, one_mul, sub_self, zero_mul, add_zero]
      rw [← h2]; congr 1; ring
  have hc : ContinuousOn η (Icc 0 2) := by
    rw [← Icc_union_Icc_eq_Icc (zero_le_one' ℝ) one_le_two]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hα.comp (by fun_prop) m1).congr e1
    · exact (hβ.comp (by fun_prop) m2).congr e2
  have cross : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Ioo (1 : ℝ) 2, η τ ≠ η σ := by
    intro τ hτ σ hσ h
    have hσ' : σ ∈ Icc (1 : ℝ) 2 := Ioo_subset_Icc_self hσ
    rw [e1 τ hτ, e2 σ hσ'] at h
    have hv := m2 hσ'
    have hx := m1 hτ
    rcases hx.1.lt_or_eq with hx1 | hx1
    · rcases hx.2.lt_or_eq with hx2 | hx2
      · exact h3 _ ⟨hx1, hx2⟩ _ hv h
      · simp only at hx2
        rw [hx2, h2] at h
        have h4 := hβi right_mem_uIcc hv h
        have h5 : (σ - 1) * (s - t) = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith [hσ.1]
        · exact hst (by linarith)
    · simp only at hx1
      rw [← hx1, h1] at h
      have h4 := hβi left_mem_uIcc hv h
      have h5 : (σ - 2) * (s - t) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith [hσ.2]
      · exact hst (by linarith)
  have hi : InjOn η (Ico 0 2) := by
    intro τ hτ σ hσ h
    rcases le_or_gt τ 1 with h4 | h4 <;> rcases le_or_gt σ 1 with h5 | h5
    · rw [e1 τ ⟨hτ.1, h4⟩, e1 σ ⟨hσ.1, h5⟩] at h
      have := hαi (m1 ⟨hτ.1, h4⟩) (m1 ⟨hσ.1, h5⟩) h
      exact mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith)
    · exact absurd h (cross τ ⟨hτ.1, h4⟩ σ ⟨h5, hσ.2⟩)
    · exact absurd h.symm (cross σ ⟨hσ.1, h5⟩ τ ⟨h4, hτ.2⟩)
    · rw [e2 τ ⟨h4.le, hτ.2.le⟩, e2 σ ⟨h5.le, hσ.2.le⟩] at h
      have := hβi (m2 ⟨h4.le, hτ.2.le⟩) (m2 ⟨h5.le, hσ.2.le⟩) h
      have h6 : (τ - 1) = σ - 1 := mul_right_cancel₀ (sub_ne_zero.2 hst) (by linarith)
      linarith
  have he : η 0 = η 2 := by
    rw [e1 0 ⟨le_rfl, zero_le_one⟩, e2 2 ⟨one_le_two, le_rfl⟩]
    rw [zero_mul, add_zero, h1]; congr 1; ring
  have himg : η '' Icc 0 2 = α '' Icc a b ∪ β '' uIcc s t := by
    apply Subset.antisymm
    · rintro _ ⟨τ, hτ, rfl⟩
      rcases le_or_gt τ 1 with h4 | h4
      · rw [e1 τ ⟨hτ.1, h4⟩]; exact Or.inl ⟨_, m1 ⟨hτ.1, h4⟩, rfl⟩
      · rw [e2 τ ⟨h4.le, hτ.2⟩]; exact Or.inr ⟨_, m2 ⟨h4.le, hτ.2⟩, rfl⟩
    · rintro z (⟨x, hx, rfl⟩ | ⟨v, hv, rfl⟩)
      · have hba : 0 < b - a := sub_pos.2 hab
        have h4 : (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hx.1]) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
        refine ⟨(x - a) / (b - a), ⟨h4.1, h4.2.trans one_le_two⟩, ?_⟩
        rw [e1 _ h4, div_mul_cancel₀ _ hba.ne']; congr 1; ring
      · have h4 : (v - t) / (s - t) ∈ Icc (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hst with h | h
          · rw [uIcc_of_le h.le] at hv
            rw [← neg_div_neg_eq]
            have h5 : 0 < -(s - t) := by linarith
            exact ⟨div_nonneg (by linarith [hv.2]) h5.le, (div_le_one h5).2 (by linarith [hv.1])⟩
          · rw [uIcc_of_ge h.le] at hv
            have h5 : 0 < s - t := by linarith
            exact ⟨div_nonneg (by linarith [hv.1]) h5.le, (div_le_one h5).2 (by linarith [hv.2])⟩
        have h6 : 1 + (v - t) / (s - t) ∈ Icc (1 : ℝ) 2 := ⟨by linarith [h4.1], by linarith [h4.2]⟩
        refine ⟨1 + (v - t) / (s - t), ⟨by linarith [h4.1], h6.2⟩, ?_⟩
        rw [e2 _ h6, add_sub_cancel_left, div_mul_cancel₀ _ (sub_ne_zero.2 hst)]; congr 1; ring
  rw [← himg]
  exact IGBlueprint.Lib.N30_1RayLoops.isJordanCurve_image_loop two_pos hc hi he

/-- A proper simple line, seen from a point off it, is a Jordan curve through `0`. -/
theorem jordan_line {γ : ℝ → ℂ} {z0 : ℂ} (hc : Continuous γ) (hi : Function.Injective γ)
    (hbot : Tendsto (fun x => ‖γ x‖) atBot atTop) (htop : Tendsto (fun x => ‖γ x‖) atTop atTop)
    (hz0 : ∀ x, γ x ≠ z0) :
    IsJordanCurve (insert 0 (range fun x => (γ x - z0)⁻¹)) := by
  set f : ℝ → ℂ := fun x => (γ x - z0)⁻¹ with hf
  have hfc : Continuous f := (hc.sub continuous_const).inv₀ fun x => sub_ne_zero.2 (hz0 x)
  have hfi : Function.Injective f := fun x y h => hi (sub_left_injective (inv_injective h))
  have hf0 : ∀ x, f x ≠ 0 := fun x => inv_ne_zero (sub_ne_zero.2 (hz0 x))
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x => ‖γ x‖) l atTop → Tendsto f l (𝓝 0) := by
    intro l hl
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun x => norm_sub_norm_le (γ x) z0) ?_
    exact tendsto_atTop_add_const_right _ _ hl
  set θ : ℝ → ℝ := fun τ => Real.tan (Real.pi * (τ - 1 / 2)) with hθ
  set η : ℝ → ℂ := fun τ => if τ ∈ Ioo (0 : ℝ) 1 then f (θ τ) else 0 with hη
  have hpi := Real.pi_pos
  have harg : ∀ τ ∈ Ioo (0 : ℝ) 1, Real.pi * (τ - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun τ hτ => ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hein : ∀ τ ∈ Ioo (0 : ℝ) 1, η τ = f (θ τ) := fun τ hτ => if_pos hτ
  have h0 : η 0 = 0 := if_neg fun h => lt_irrefl _ h.1
  have h1 : η 1 = 0 := if_neg fun h => lt_irrefl _ h.2
  have hmap : ∀ e : ℝ, Tendsto (fun τ => Real.pi * (τ - 1 / 2)) (𝓝[Ioo 0 1] e)
      (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] (Real.pi * (e - 1 / 2))) := by
    intro e
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((by fun_prop : Continuous fun τ : ℝ => Real.pi * (τ - 1 / 2)).tendsto e).mono_left
        nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono harg
  have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → Tendsto η (𝓝[Ioo 0 1] e) (𝓝 0) := by
    intro e he
    have h2 : Tendsto (fun τ => f (θ τ)) (𝓝[Ioo 0 1] e) (𝓝 0) := by
      rcases he with rfl | rfl
      · have h3 := hmap 0
        rw [show Real.pi * (0 - 1 / 2) = -(Real.pi / 2) by ring] at h3
        refine (hlim _ hbot).comp (Real.tendsto_tan_neg_pi_div_two.comp (h3.mono_right ?_))
        exact nhdsWithin_mono _ Ioo_subset_Ioi_self
      · have h3 := hmap 1
        rw [show Real.pi * (1 - 1 / 2) = Real.pi / 2 by ring] at h3
        refine (hlim _ htop).comp (Real.tendsto_tan_pi_div_two.comp (h3.mono_right ?_))
        exact nhdsWithin_mono _ Ioo_subset_Iio_self
    exact h2.congr' (eventually_mem_nhdsWithin.mono fun τ hτ => (hein τ hτ).symm)
  have hcont : ContinuousOn η (Icc 0 1) := by
    intro τ hτ
    have hsplit : Icc (0 : ℝ) 1 = Ioo 0 1 ∪ {0, 1} := by
      rw [union_comm]
      ext x
      constructor
      · intro hx
        rcases hx.1.lt_or_eq with h | h
        · rcases hx.2.lt_or_eq with h' | h'
          · exact Or.inr ⟨h, h'⟩
          · exact Or.inl (Or.inr h')
        · exact Or.inl (Or.inl h.symm)
      · rintro ((rfl | rfl) | h)
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · exact Ioo_subset_Icc_self h
    by_cases h : τ ∈ Ioo (0 : ℝ) 1
    · refine ContinuousAt.continuousWithinAt ?_
      have h3 : ContinuousAt θ τ := by
        refine ContinuousAt.comp (g := Real.tan) ?_ (by fun_prop)
        exact Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo (harg τ h)).ne'
      refine (hfc.continuousAt.comp h3).congr ?_
      exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h) fun x hx => (hein x hx).symm
    · have he : τ = 0 ∨ τ = 1 := by
        rw [hsplit] at hτ
        exact hτ.resolve_left h
      have hη0 : η τ = 0 := by rcases he with rfl | rfl <;> assumption
      rw [ContinuousWithinAt, hη0, hsplit, nhdsWithin_union]
      refine Tendsto.sup (hend τ he) ?_
      have h4 : ({0, 1} : Set ℝ).Finite := toFinite _
      intro U hU
      rw [mem_map]
      have h5 : ∀ x ∈ ({0, 1} : Set ℝ), x ∈ η ⁻¹' U := by
        rintro x (rfl | rfl)
        · rw [mem_preimage, h0]; exact mem_of_mem_nhds hU
        · rw [mem_preimage, h1]; exact mem_of_mem_nhds hU
      exact mem_of_superset self_mem_nhdsWithin h5
  have hinj : InjOn η (Ico 0 1) := by
    have key : ∀ τ ∈ Ico (0 : ℝ) 1, τ ≠ 0 → τ ∈ Ioo (0 : ℝ) 1 := fun τ h h' =>
      ⟨lt_of_le_of_ne h.1 h'.symm, h.2⟩
    intro τ hτ σ hσ h
    by_cases h2 : τ = 0 <;> by_cases h3 : σ = 0
    · rw [h2, h3]
    · rw [h2, h0, hein σ (key σ hσ h3)] at h
      exact absurd h.symm (hf0 _)
    · rw [h3, h0, hein τ (key τ hτ h2)] at h
      exact absurd h (hf0 _)
    · rw [hein τ (key τ hτ h2), hein σ (key σ hσ h3)] at h
      have h4 := Real.injOn_tan (harg τ (key τ hτ h2)) (harg σ (key σ hσ h3)) (hfi h)
      have h5 := mul_left_cancel₀ hpi.ne' h4
      linarith
  have himg : η '' Icc 0 1 = insert 0 (range f) := by
    apply Subset.antisymm
    · rintro _ ⟨τ, -, rfl⟩
      by_cases h : τ ∈ Ioo (0 : ℝ) 1
      · rw [hein τ h]; exact Or.inr ⟨_, rfl⟩
      · exact Or.inl (if_neg h)
    · rintro z (rfl | ⟨x, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
      · have h2 := Real.arctan_mem_Ioo x
        have h3 : Real.arctan x / Real.pi + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
          have h4 : -(1 / 2) < Real.arctan x / Real.pi := by
            rw [lt_div_iff₀ hpi]; linarith [h2.1]
          have h5 : Real.arctan x / Real.pi < 1 / 2 := by
            rw [div_lt_iff₀ hpi]; linarith [h2.2]
          exact ⟨by linarith, by linarith⟩
        refine ⟨_, Ioo_subset_Icc_self h3, ?_⟩
        rw [hein _ h3]
        congr 1
        simp only [hθ, add_sub_cancel_right]
        rw [mul_div_cancel₀ _ hpi.ne', Real.tan_arctan]
  rw [← himg]
  exact IGBlueprint.Lib.N30_1RayLoops.isJordanCurve_image_loop one_pos hcont hinj (h0.trans h1.symm)

/-! ## The boundary curve -/

theorem isClosed_image {B : ℝ → ℂ} (hB : BoundaryCurve B) {C : Set ℝ} (hC : IsClosed C) (h0 : C ⊆ Ici 0) :
    IsClosed (B '' C) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hB.esc.eventually_gt_atTop (‖z‖ + 1))
  have hk : IsCompact (B '' (C ∩ Icc 0 R)) :=
    (isCompact_Icc.inter_left hC).image_of_continuousOn (hB.cont.mono fun x hx => h0 hx.1)
  have h1 : z ∈ closure (B '' (C ∩ Icc 0 R)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have h2 : U ∩ ball z 1 ∈ 𝓝 z := inter_mem hU (ball_mem_nhds z one_pos)
    obtain ⟨w, ⟨hwU, hwb⟩, u, huC, rfl⟩ := mem_closure_iff_nhds.1 hz _ h2
    refine ⟨B u, hwU, u, ⟨huC, h0 huC, ?_⟩, rfl⟩
    by_contra hcon
    have h3 := hR u (le_of_lt (not_le.1 hcon))
    have h4 := norm_le_norm_add_norm_sub' (B u) z
    rw [mem_ball, dist_eq_norm] at hwb
    linarith
  rw [hk.isClosed.closure_eq] at h1
  exact image_mono inter_subset_left h1

theorem im_low {B : ℝ → ℂ} (hB : BoundaryCurve B) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 ≤ (B v).im) :
    0 ≤ (B u).im := by
  rcases hB.closedUpper with h | ⟨L, -, h1, h2⟩
  · exact h u hu
  · have : v ≤ L := by
      by_contra hcon
      exact absurd (h2 v (not_le.1 hcon)) (not_lt.2 hv)
    exact h1 u ⟨hu, huv.trans this⟩

/-- `B` completed to a proper simple line: its part in the closed upper half plane with rays going down. -/
theorem exists_line {B : ℝ → ℂ} (hB : BoundaryCurve B) (hc : ∃ u, 0 ≤ u ∧ 0 < (B u).im) :
    ∃ γ : ℝ → ℂ, ∃ z0 : ℂ, Continuous γ ∧ Function.Injective γ ∧ Tendsto (fun x => ‖γ x‖) atBot atTop ∧
      Tendsto (fun x => ‖γ x‖) atTop atTop ∧ (∀ x, γ x ≠ z0) ∧ z0.im < 0 ∧
      (∀ u, 0 ≤ u → 0 ≤ (B u).im → γ u = B u) ∧ (∀ x, 0 < (γ x).im → γ x ∈ B '' Ici 0) := by
  have down : ∀ (w : ℂ) (g : ℝ → ℝ) (l : Filter ℝ), Tendsto g l atBot →
      Tendsto (fun x => ‖w + (g x : ℂ) * Complex.I‖) l atTop := by
    intro w g l hg
    have h1 : Tendsto (fun x => -g x + -‖w‖) l atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp hg)
    refine tendsto_atTop_mono (fun x => ?_) h1
    have h2 := norm_sub_norm_le ((g x : ℂ) * Complex.I) (-w)
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add,
      add_comm _ w] at h2
    have h3 := neg_le_abs (g x)
    linarith
  have hB0 := hB.start
  rcases hB.closedUpper with hup | ⟨L, hL, hlow, hbelow⟩
  · set γ : ℝ → ℂ := fun x => if x ≤ 0 then B 0 + (x : ℂ) * Complex.I else B (max x 0) with hγ
    have e1 : ∀ x ≤ 0, γ x = B 0 + (x : ℂ) * Complex.I := fun x hx => if_pos hx
    have e2 : ∀ x, 0 ≤ x → γ x = B x := by
      intro x hx
      rcases hx.lt_or_eq with h | h
      · simp only [hγ, if_neg (not_le.2 h), max_eq_left hx]
      · subst h; simp [hγ]
    have im1 : ∀ x ≤ 0, (γ x).im = x := by
      intro x hx; rw [e1 x hx]; simp [hB0]
    refine ⟨γ, ⟨(B 0).re + 1, -1⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu _ => e2 u hu, ?_⟩
    · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
      · exact hB.cont.comp_continuous (by fun_prop) fun x => le_max_right x 0
      · rintro x rfl; simp
    · intro x y h
      rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
      · have := congrArg Complex.im h
        rwa [im1 x hx, im1 y hy] at this
      · rcases hx.lt_or_eq with hx' | hx'
        · have := congrArg Complex.im h
          rw [im1 x hx, e2 y hy.le] at this
          linarith [hup y hy.le]
        · rw [e2 x hx'.ge, e2 y hy.le] at h
          exact hB.inj hx'.ge (mem_Ici.2 hy.le) h
      · rcases hy.lt_or_eq with hy' | hy'
        · have := congrArg Complex.im h
          rw [im1 y hy, e2 x hx.le] at this
          linarith [hup x hx.le]
        · rw [e2 y hy'.ge, e2 x hx.le] at h
          exact hB.inj (mem_Ici.2 hx.le) hy'.ge h
      · rw [e2 x hx.le, e2 y hy.le] at h
        exact hB.inj (mem_Ici.2 hx.le) (mem_Ici.2 hy.le) h
    · exact (down (B 0) id atBot tendsto_id).congr'
        ((eventually_le_atBot 0).mono fun x hx => by show _ = ‖γ x‖; rw [e1 x hx]; rfl)
    · exact hB.esc.congr' ((eventually_ge_atTop 0).mono fun x hx => by show _ = ‖γ x‖; rw [e2 x hx])
    · intro x h
      rcases le_or_gt x 0 with hx | hx
      · rw [e1 x hx] at h
        have := congrArg Complex.re h
        simp at this
      · have := congrArg Complex.im h
        rw [e2 x hx.le] at this
        simp at this
        linarith [hup x hx.le]
    · norm_num
    · intro x hx
      rcases le_or_gt x 0 with h | h
      · rw [im1 x h] at hx; linarith
      · exact ⟨x, mem_Ici.2 h.le, (e2 x h.le).symm⟩
  · have hL0 : 0 < L := by
      obtain ⟨u, hu, hui⟩ := hc
      rcases hL.lt_or_eq with h | h
      · exact h
      · exfalso
        rcases hu.lt_or_eq with h' | h'
        · exact absurd (hbelow u (h ▸ h')) (not_lt.2 hui.le)
        · rw [← h', hB0] at hui; exact lt_irrefl _ hui
    have hBL : (B L).im = 0 := by
      refine le_antisymm ?_ (hlow L ⟨hL, le_rfl⟩)
      have h1 : Tendsto (fun x => (B x).im) (𝓝[>] L) (𝓝 (B L).im) := by
        refine Complex.continuous_im.continuousAt.tendsto.comp ?_
        exact ((hB.cont.continuousAt (Ici_mem_nhds hL0)).tendsto).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun x hx => (hbelow x hx).le)
    have hne : (B 0).re ≠ (B L).re := by
      intro h
      have h1 : B 0 = B L := Complex.ext h (by rw [hB0, hBL])
      exact hL0.ne (hB.inj self_mem_Ici hL h1)
    set γ : ℝ → ℂ := fun x => if x ≤ 0 then B 0 + (x : ℂ) * Complex.I else
      if x ≤ L then B (max x 0) else B L + ((L - x : ℝ) : ℂ) * Complex.I with hγ
    have e1 : ∀ x ≤ 0, γ x = B 0 + (x : ℂ) * Complex.I := fun x hx => if_pos hx
    have e2 : ∀ x ∈ Icc 0 L, γ x = B x := by
      intro x hx
      rcases hx.1.lt_or_eq with h | h
      · simp only [hγ, if_neg (not_le.2 h), if_pos hx.2, max_eq_left hx.1]
      · subst h; simp [hγ]
    have e3 : ∀ x, L < x → γ x = B L + ((L - x : ℝ) : ℂ) * Complex.I := by
      intro x hx
      simp only [hγ, if_neg (not_le.2 (hL0.trans hx)), if_neg (not_le.2 hx)]
    have im1 : ∀ x ≤ 0, (γ x).im = x := by
      intro x hx; rw [e1 x hx]; simp [hB0]
    have im3 : ∀ x, L < x → (γ x).im = L - x := by
      intro x hx; rw [e3 x hx]; simp [hBL]
    have re1 : ∀ x ≤ 0, (γ x).re = (B 0).re := by
      intro x hx; rw [e1 x hx]; simp
    have re3 : ∀ x, L < x → (γ x).re = (B L).re := by
      intro x hx; rw [e3 x hx]; simp
    have tri : ∀ x : ℝ, x < 0 ∨ x ∈ Icc 0 L ∨ L < x := by
      intro x
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      · rcases le_or_gt x L with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr h')
    refine ⟨γ, ⟨max (B 0).re (B L).re + 1, -1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le ?_ (by fun_prop) continuous_id continuous_const ?_
        · exact hB.cont.comp_continuous (by fun_prop) fun x => le_max_right x 0
        · rintro x rfl; simp [hL]
      · rintro x rfl; simp [hL]
    · intro x y h
      have hi := congrArg Complex.im h
      have hr := congrArg Complex.re h
      rcases tri x with hx | hx | hx <;> rcases tri y with hy | hy | hy
      · rwa [im1 x hx.le, im1 y hy.le] at hi
      · rw [im1 x hx.le, e2 y hy] at hi; linarith [hlow y hy]
      · rw [re1 x hx.le, re3 y hy] at hr; exact absurd hr hne
      · rw [im1 y hy.le, e2 x hx] at hi; linarith [hlow x hx]
      · rw [e2 x hx, e2 y hy] at h; exact hB.inj hx.1 hy.1 h
      · rw [e2 x hx, im3 y hy] at hi; linarith [hlow x hx]
      · rw [re3 x hx, re1 y hy.le] at hr; exact absurd hr.symm hne
      · rw [im3 x hx, e2 y hy] at hi; linarith [hlow y hy]
      · rw [im3 x hx, im3 y hy] at hi; linarith
    · exact (down (B 0) id atBot tendsto_id).congr'
        ((eventually_le_atBot 0).mono fun x hx => by show _ = ‖γ x‖; rw [e1 x hx]; rfl)
    · have h1 : Tendsto (fun x : ℝ => L - x) atTop atBot := by
        have := tendsto_atBot_add_const_left atTop L (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot)
        exact this.congr fun x => (sub_eq_add_neg L x).symm
      exact (down (B L) _ atTop h1).congr' ((eventually_gt_atTop L).mono fun x hx => by show _ = ‖γ x‖; rw [e3 x hx])
    · intro x h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      rcases tri x with hx | hx | hx
      · rw [re1 x hx.le] at hr
        simp only at hr
        linarith [le_max_left (B 0).re (B L).re]
      · rw [e2 x hx] at hi
        simp only at hi
        linarith [hlow x hx]
      · rw [re3 x hx] at hr
        simp only at hr
        linarith [le_max_right (B 0).re (B L).re]
    · norm_num
    · intro u hu hui
      refine e2 u ⟨hu, ?_⟩
      by_contra hcon
      exact absurd (hbelow u (not_le.1 hcon)) (not_lt.2 hui)
    · intro x hx
      rcases tri x with h | h | h
      · rw [im1 x h.le] at hx; linarith
      · exact ⟨x, h.1, (e2 x h).symm⟩
      · rw [im3 x h] at hx; linarith

/-! ## The loop between two consecutive contacts -/

theorem gap_facts {A B : ℝ → ℂ} {Ω : Set ℂ} {r t0 : ℝ}
    (hB : BoundaryCurve B) (hA : InnerCurve A) (ht0 : 0 ≤ t0) (hy : (B t0).im = 0)
    (hend : A 1 = B t0) (hr : r ∈ Ico (0 : ℝ) 1) (hΩ : IsSide B Ω)
    (hside : ∀ s ∈ Icc r 1, A s ∈ closure Ω)
    (hdir : ∀ q s u : ℝ, r ≤ q → s < 1 → 0 ≤ u → FirstContact A B q s → A s = B u → GoesAlong A B s u)
    {a b ua ub : ℝ} (har : r ≤ a) (hab : a < b) (hb1 : b < 1) (hua : 0 ≤ ua) (hub : 0 ≤ ub)
    (ha : A a = B ua) (hb : A b = B ub) (hfree : ∀ x ∈ Ioo a b, A x ∉ B '' Ici 0) :
    (ub < ua → t0 ∈ Ioo ub ua) ∧ (ua < ub → t0 ∉ Icc ua ub) := by
  have ha0 : 0 ≤ a := hr.1.trans har
  have hb0 : 0 < b := ha0.trans_lt hab
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, (hab.trans hb1).le⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb0.le, hb1.le⟩
  have hsubAB : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1.le
  have imA : ∀ s, 0 ≤ s → s < 1 → 0 < (A s).im := fun s h0 h1 => hA.inside s ⟨h0, h1⟩
  have imua : 0 < (B ua).im := ha ▸ imA a ha0 (hab.trans hb1)
  have imub : 0 < (B ub).im := hb ▸ imA b hb0.le hb1
  have hne : ua ≠ ub := by
    intro h
    exact hab.ne (hA.inj haI hbI (by rw [ha, hb, h]))
  have hI0 : uIcc ua ub ⊆ Ici 0 := fun v hv => le_trans (le_min hua hub) hv.1
  have hIim : ∀ v ∈ uIcc ua ub, 0 ≤ (B v).im := by
    intro v hv
    refine im_low hB (hI0 hv) hv.2 ?_
    rcases max_choice ua ub with h | h
    · rw [h]; exact imua.le
    · rw [h]; exact imub.le
  obtain ⟨γ, z0, γc, γi, γbot, γtop, γz0, z0im, γB, γup⟩ := exists_line hB ⟨ua, hua, imua⟩
  set J := A '' Icc a b ∪ B '' uIcc ua ub with hJdef
  have hJ : IsJordanCurve J := by
    refine jordan_two hab hne (hA.cont.mono hsubAB) (hA.inj.mono hsubAB) (hB.cont.mono hI0) (hB.inj.mono hI0)
      ha hb fun x hx v hv h => hfree x hx ?_
    exact ⟨v, hI0 hv, h.symm⟩
  obtain ⟨hio, hic, hib, hine, hoo, hoc, hou, hfi, hfo⟩ := JordanSides hJ
  have hcompl : Jᶜ = jordanIn J ∪ jordanOut J := InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut J
  have hdio : Disjoint (jordanIn J) (jordanOut J) := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J
  have inJ : jordanIn J ⊆ Jᶜ := hcompl ▸ subset_union_left
  have outJ : jordanOut J ⊆ Jᶜ := hcompl ▸ subset_union_right
  have split : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Jᶜ → S ⊆ jordanIn J ∨ S ⊆ jordanOut J := fun S hS h =>
    hS.subset_or_subset hio hoo hdio (hcompl ▸ h)
  have unb : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Jᶜ → ¬ IsBounded S → S ⊆ jordanOut J := fun S hS h hu =>
    (split S hS h).resolve_left fun h' => hu (hib.subset h')
  have Jim : ∀ z ∈ J, 0 ≤ z.im := by
    rintro z (⟨x, hx, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact (imA x (ha0.trans hx.1) (hx.2.trans_lt hb1)).le
    · exact hIim v hv
  set low : Set ℂ := {z | z.im < 0} with hlowdef
  have low_out : low ⊆ jordanOut J := by
    refine unb low (convex_halfSpace_im_lt 0).isPreconnected (fun z hz h => not_lt.2 (Jim z h) hz) fun h => ?_
    obtain ⟨R, hR⟩ := h.subset_closedBall 0
    have h1 : (⟨0, -(|R| + 1)⟩ : ℂ) ∈ low := by
      show -(|R| + 1) < 0
      linarith [abs_nonneg R]
    have h2 := hR h1
    rw [mem_closedBall_zero_iff] at h2
    have h3 := Complex.abs_im_le_norm (⟨0, -(|R| + 1)⟩ : ℂ)
    simp only [abs_neg] at h3
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)] at h3
    linarith [le_abs_self R]
  have Dup : jordanIn J ⊆ upper := by
    intro z hz
    have h0 : 0 ≤ z.im := by
      by_contra hcon
      exact disjoint_left.1 hdio hz (low_out (not_le.1 hcon))
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hio z hz
      have h1 : z - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ ball z ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      have h2 : z - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ low := by
        show (z - ((ε / 2 : ℝ) : ℂ) * Complex.I).im < 0
        simp [← h]
        positivity
      exact disjoint_left.1 hdio (hsub h1) (low_out h2)
  have BinJ : ∀ v ∈ uIcc ua ub, B v ∈ J := fun v hv => Or.inr ⟨v, hv, rfl⟩
  have AnotB : ∀ x ∈ Icc a b, ∀ v, 0 ≤ v → A x = B v → v ∈ uIcc ua ub := by
    intro x hx v hv h
    rcases hx.1.lt_or_eq with h1 | h1
    · rcases hx.2.lt_or_eq with h2 | h2
      · exact absurd ⟨v, hv, h.symm⟩ (hfree x ⟨h1, h2⟩)
      · rw [h2, hb] at h
        rw [← hB.inj hub hv h]; exact right_mem_uIcc
    · rw [← h1, ha] at h
      rw [← hB.inj hua hv h]; exact left_mem_uIcc
  have BnJ : ∀ v, 0 ≤ v → v ∉ uIcc ua ub → B v ∈ Jᶜ := by
    rintro v hv hvI (⟨x, hx, h⟩ | ⟨w, hw, h⟩)
    · exact hvI (AnotB x hx v hv h)
    · exact hvI (hB.inj (hI0 hw) hv h ▸ hw)
  have BE : ∀ v, 0 ≤ v → v ∉ uIcc ua ub → B v ∈ jordanOut J := by
    intro v hv hvI
    have hmin : 0 ≤ min ua ub := le_min hua hub
    rcases lt_or_ge (max ua ub) v with h | h
    · have hsub : Ioi (max ua ub) ⊆ Ici 0 := fun w hw =>
        le_of_lt (lt_of_le_of_lt (hmin.trans min_le_max) hw)
      refine unb (B '' Ioi (max ua ub)) (isPreconnected_Ioi.image B (hB.cont.mono hsub)) ?_ ?_ ⟨v, h, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact BnJ w (hsub hw) fun h' => not_lt.2 h'.2 hw
      · intro hbd
        obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
        obtain ⟨w, hwR, hw⟩ := ((hB.esc.eventually_gt_atTop R).and (eventually_gt_atTop (max ua ub))).exists
        have := hR (mem_image_of_mem B hw)
        rw [mem_closedBall_zero_iff] at this
        linarith
    · have hv' : v < min ua ub := by
        by_contra hcon
        exact hvI ⟨not_lt.1 hcon, h⟩
      have h0m : (0 : ℝ) < min ua ub := hv.trans_lt hv'
      have hsub : Ico 0 (min ua ub) ⊆ Ici 0 := fun w hw => hw.1
      have hdis : B '' Ico 0 (min ua ub) ⊆ Jᶜ := by
        rintro _ ⟨w, hw, rfl⟩
        exact BnJ w hw.1 fun h' => not_lt.2 h'.1 hw.2
      have h00 : B 0 ∈ Jᶜ := hdis ⟨0, ⟨le_rfl, h0m⟩, rfl⟩
      have hJcl : IsClosed J := by
        rw [← isOpen_compl_iff, hcompl]; exact hio.union hoo
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJcl.isOpen_compl _ h00
      have h1 : B 0 - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ ball (B 0) ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      have h2 : B 0 - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ low := by
        show (B 0 - ((ε / 2 : ℝ) : ℂ) * Complex.I).im < 0
        simp [hB.start]
        positivity
      have h3 : ball (B 0) ε ⊆ jordanOut J :=
        (split _ (convex_ball _ _).isPreconnected hball).resolve_left fun h' =>
          disjoint_left.1 hdio (h' h1) (low_out h2)
      refine (split _ (isPreconnected_Ico.image B (hB.cont.mono hsub)) hdis).resolve_left
        (fun h' => ?_) ⟨v, ⟨hv, hv'⟩, rfl⟩
      exact disjoint_left.1 hdio (h' ⟨0, ⟨le_rfl, h0m⟩, rfl⟩) (h3 (mem_ball_self hε))
  have BD : ∀ v, 0 ≤ v → B v ∉ jordanIn J := by
    intro v hv h
    by_cases hvI : v ∈ uIcc ua ub
    · exact inJ h (BinJ v hvI)
    · exact disjoint_left.1 hdio h (BE v hv hvI)
  -- the domain of the loop is in `Ω`
  have hBcl : IsClosed (B '' Ici 0) := isClosed_image hB isClosed_Ici Subset.rfl
  have hUo : IsOpen (upper \ B '' Ici 0) :=
    (isOpen_lt continuous_const Complex.continuous_im).sdiff hBcl
  obtain ⟨z1, hz1, hΩeq⟩ := hΩ
  have hΩsub : Ω ⊆ upper \ B '' Ici 0 := hΩeq ▸ connectedComponentIn_subset _ _
  have hz1Ω : z1 ∈ Ω := hΩeq ▸ mem_connectedComponentIn hz1
  have hΩpre : IsPreconnected Ω := hΩeq ▸ isPreconnected_connectedComponentIn
  have DΩ : jordanIn J ⊆ Ω := by
    set m := (a + b) / 2 with hm
    have hm1 : a < m := by rw [hm]; linarith
    have hm2 : m < b := by rw [hm]; linarith
    have hmU : A m ∈ upper \ B '' Ici 0 :=
      ⟨imA m (ha0.trans hm1.le) (hm2.trans hb1), hfree m ⟨hm1, hm2⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ hmU
    have hmcl : A m ∈ closure Ω := hside m ⟨har.trans hm1.le, (hm2.trans hb1).le⟩
    obtain ⟨w, hwb, hwΩ⟩ := mem_closure_iff_nhds.1 hmcl _ (ball_mem_nhds (A m) hε)
    have hmJ : A m ∈ closure (jordanIn J) := by
      apply frontier_subset_closure
      rw [hfi]; exact Or.inl ⟨m, ⟨hm1.le, hm2.le⟩, rfl⟩
    obtain ⟨d, hdb, hdD⟩ := mem_closure_iff_nhds.1 hmJ _ (ball_mem_nhds (A m) hε)
    have h1 : IsPreconnected (Ω ∪ ball (A m) ε) :=
      hΩpre.union w hwΩ hwb (convex_ball _ _).isPreconnected
    have h2 : IsPreconnected (Ω ∪ ball (A m) ε ∪ jordanIn J) :=
      h1.union d (Or.inr hdb) hdD hic
    have h3 : Ω ∪ ball (A m) ε ∪ jordanIn J ⊆ upper \ B '' Ici 0 := by
      refine union_subset (union_subset hΩsub hball) fun z hz => ⟨Dup hz, ?_⟩
      rintro ⟨v, hv, rfl⟩
      exact BD v hv hz
    have h4 := h2.subset_connectedComponentIn (Or.inl (Or.inl hz1Ω)) h3
    rw [← hΩeq] at h4
    exact subset_union_right.trans h4
  -- the line, seen from `z0`
  set T : ℂ → ℂ := fun z => (z - z0)⁻¹ with hT
  set S : ℂ → ℂ := fun w => w⁻¹ + z0 with hS
  have ST : ∀ z, S (T z) = z := fun z => by simp [hS, hT]
  set Γ := insert (0 : ℂ) (range fun x => (γ x - z0)⁻¹) with hΓdef
  have hΓ : IsJordanCurve Γ := jordan_line γc γi γbot γtop γz0
  have z0U : ∀ z ∈ upper, z - z0 ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero] at h
    have : 0 < z0.im := h ▸ hz
    linarith
  have hTΩ : ∃ E1, (E1 = jordanIn Γ ∨ E1 = jordanOut Γ) ∧ T '' Ω ⊆ E1 := by
    obtain ⟨hio', -, -, -, hoo', -⟩ := JordanSides hΓ
    have h1 : IsPreconnected (T '' Ω) := by
      refine hΩpre.image T (ContinuousOn.inv₀ (by fun_prop) fun z hz => z0U z (hΩsub hz).1)
    have h2 : T '' Ω ⊆ Γᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (h | ⟨x, h⟩)
      · exact inv_ne_zero (z0U z (hΩsub hz).1) h
      · have h3 : γ x = z := sub_left_injective (inv_injective h)
        exact (hΩsub hz).2 (h3 ▸ γup x (h3 ▸ (hΩsub hz).1))
    rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h2
    rcases h1.subset_or_subset hio' hoo' (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut Γ) h2 with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨E1, hE1, hTE1⟩ := hTΩ
  have lineLC : ∀ x : ℝ, ∀ N ∈ 𝓝 (γ x), ∃ V ∈ 𝓝 (γ x), ∃ W : Set ℂ, IsPreconnected W ∧ W ⊆ N ∧
      (∀ w ∈ W, ∀ x', γ x' ≠ w) ∧ V ∩ Ω ⊆ W := by
    intro x N hN
    have hx0 : γ x - z0 ≠ 0 := sub_ne_zero.2 (γz0 x)
    have hTx : T (γ x) ≠ 0 := inv_ne_zero hx0
    have hN' : S ⁻¹' N ∈ 𝓝 (T (γ x)) := by
      have : ContinuousAt S (T (γ x)) := (continuousAt_inv₀ hTx).add continuousAt_const
      exact this.preimage_mem_nhds (by rw [ST]; exact hN)
    obtain ⟨V', hV', W', hW'c, hW'sub, hVW, -⟩ :=
      side_locConn hΓ hE1 (p := T (γ x)) (Or.inr ⟨x, rfl⟩) hN'
    have hE1Γ : E1 ⊆ Γᶜ := by
      rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]
      rcases hE1 with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    have hW'0 : ∀ w ∈ W', w ≠ 0 := fun w hw h => hE1Γ (hW'sub hw).1 (h ▸ mem_insert _ _)
    have hTc : ContinuousAt T (γ x) := (continuousAt_id.sub continuousAt_const).inv₀ hx0
    refine ⟨T ⁻¹' V', hTc.preimage_mem_nhds hV', S '' W', ?_, ?_, ?_, ?_⟩
    · exact hW'c.image S fun w hw =>
        ((continuousAt_inv₀ (hW'0 w hw)).add continuousAt_const).continuousWithinAt
    · rintro _ ⟨w, hw, rfl⟩
      exact (hW'sub hw).2
    · rintro _ ⟨w, hw, rfl⟩ x' h
      refine hE1Γ (hW'sub hw).1 (Or.inr ⟨x', ?_⟩)
      show (γ x' - z0)⁻¹ = w
      rw [h]; simp [hS]
    · rintro z ⟨hzV, hzΩ⟩
      exact ⟨T z, hVW ⟨hzV, hTE1 ⟨z, hzΩ, rfl⟩⟩, ST z⟩
  have sec1 : ∀ v ∈ uIcc ua ub, v ≠ ua → v ≠ ub →
      ∃ V : Set ℂ, IsOpen V ∧ B v ∈ V ∧ V ∩ closure Ω ⊆ closure (jordanIn J) := by
    intro v hv h1 h2
    have hv0 : 0 ≤ v := hI0 hv
    have hγv : γ v = B v := γB v hv0 (hIim v hv)
    have hnA : B v ∉ A '' Icc a b := by
      rintro ⟨x, hx, h⟩
      rcases hx.1.lt_or_eq with h3 | h3
      · rcases hx.2.lt_or_eq with h4 | h4
        · exact hfree x ⟨h3, h4⟩ ⟨v, hv0, h.symm⟩
        · rw [h4, hb] at h
          exact h2 (hB.inj hv0 hub h.symm)
      · rw [← h3, ha] at h
        exact h1 (hB.inj hv0 hua h.symm)
    have hAc : IsClosed (A '' Icc a b) := (isCompact_Icc.image_of_continuousOn (hA.cont.mono hsubAB)).isClosed
    obtain ⟨V, hV, W, hWc, hWN, hWγ, hVW⟩ := lineLC v _ (hγv ▸ hAc.isOpen_compl.mem_nhds hnA)
    rw [hγv] at hV
    have hWJ : W ⊆ Jᶜ := by
      rintro w hw (h | ⟨v', hv', h⟩)
      · exact hWN hw h
      · exact hWγ w hw v' ((γB v' (hI0 hv') (hIim v' hv')).trans h)
    have hpD : B v ∈ closure (jordanIn J) := by
      apply frontier_subset_closure
      rw [hfi]; exact BinJ v hv
    obtain ⟨d, hdV, hdD⟩ := mem_closure_iff_nhds.1 hpD _ hV
    have hdW : d ∈ W := hVW ⟨hdV, DΩ hdD⟩
    have hWD : W ⊆ jordanIn J :=
      (split W hWc hWJ).resolve_right fun h => disjoint_left.1 hdio hdD (h hdW)
    refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, ?_⟩
    refine (isOpen_interior.inter_closure).trans (closure_mono ?_)
    exact fun z hz => hWD (hVW ⟨interior_subset hz.1, hz.2⟩)
  -- `A` after `b` is inside the closed domain or misses it
  set P := A '' Ioo b 1 with hPdef
  have hsubP : Ioo b 1 ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨(hb0.trans hs.1).le, hs.2.le⟩
  have hPpre : IsPreconnected P := isPreconnected_Ioo.image A (hA.cont.mono hsubP)
  have hPcl : ∀ z ∈ P, z ∈ closure Ω := by
    rintro _ ⟨s, hs, rfl⟩
    exact hside s ⟨(har.trans hab.le).trans hs.1.le, hs.2.le⟩
  have hPnA : ∀ z ∈ P, z ∉ A '' Icc a b := by
    rintro _ ⟨s, hs, rfl⟩ ⟨x, hx, h⟩
    have := hA.inj (hsubAB hx) (hsubP hs) h
    linarith [hx.2, hs.1]
  have PnJ : ∀ z ∈ P, z ∈ closure (jordanIn J) → z ∈ J → ∃ v ∈ uIcc ua ub, v ≠ ua ∧ v ≠ ub ∧ B v = z := by
    rintro z hz - (h | ⟨v, hv, rfl⟩)
    · exact absurd h (hPnA z hz)
    · refine ⟨v, hv, ?_, ?_, rfl⟩
      · rintro rfl
        exact hPnA _ hz ⟨a, left_mem_Icc.2 hab.le, ha⟩
      · rintro rfl
        exact hPnA _ hz ⟨b, right_mem_Icc.2 hab.le, hb⟩
  have dich : P ⊆ closure (jordanIn J) ∨ Disjoint P (closure (jordanIn J)) := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    set O1 := interior ((closure Ω)ᶜ ∪ closure (jordanIn J)) with hO1
    have key : ∀ z ∈ P, z ∈ closure (jordanIn J) → z ∈ O1 := by
      intro z hz hzD
      by_cases hzJ : z ∈ J
      · obtain ⟨v, hv, h3, h4, rfl⟩ := PnJ z hz hzD hzJ
        obtain ⟨V, hVo, hpV, hVsub⟩ := sec1 v hv h3 h4
        refine interior_maximal (fun w hw => ?_) hVo hpV
        by_cases hwc : w ∈ closure Ω
        · exact Or.inr (hVsub ⟨hw, hwc⟩)
        · exact Or.inl hwc
      · have : z ∈ jordanIn J := by
          rcases (hcompl ▸ hzJ : z ∈ jordanIn J ∪ jordanOut J) with h | h
          · exact h
          · exact absurd hzD (disjoint_left.1 (hdio.closure_left hoo).symm h)
        exact interior_maximal (fun w hw => Or.inr (subset_closure hw)) hio this
    obtain ⟨z2, hz2P, hz2⟩ := not_subset.1 h1
    obtain ⟨z3, hz3P, hz3⟩ := not_disjoint_iff.1 h2
    have hcov : P ⊆ O1 ∪ (closure (jordanIn J))ᶜ := fun z hz => by
      by_cases h : z ∈ closure (jordanIn J)
      · exact Or.inl (key z hz h)
      · exact Or.inr h
    obtain ⟨w, hwP, hw1, hw2⟩ := hPpre O1 _ isOpen_interior isClosed_closure.isOpen_compl hcov
      ⟨z3, hz3P, key z3 hz3P hz3⟩ ⟨z2, hz2P, hz2⟩
    rcases interior_subset hw1 with h | h
    · exact h (hPcl w hwP)
    · exact hw2 h
  -- the end point
  have hyim : (A 1).im = 0 := hend ▸ hy
  have hyP : A 1 ∈ closure P := by
    have h1 : (1 : ℝ) ∈ closure (Ioo b 1) := by
      rw [closure_Ioo hb1.ne]; exact right_mem_Icc.2 hb1.le
    have h2 : ContinuousWithinAt A (Ioo b 1) 1 := (hA.cont 1 ⟨zero_le_one, le_rfl⟩).mono hsubP
    exact h2.mem_closure_image h1
  have hynA : A 1 ∉ A '' Icc a b := by
    rintro ⟨x, hx, h⟩
    have := hA.inj (hsubAB hx) ⟨zero_le_one, le_rfl⟩ h
    linarith [hx.2]
  -- `GoesAlong` at `b`
  set δ := |ua - ub| with hδ
  have hδ0 : 0 < δ := abs_pos.2 (sub_ne_zero.2 hne)
  set N0 := (A '' Icc 0 a ∪ B '' (Ici 0 \ Ioo (ub - δ) (ub + δ)))ᶜ with hN0
  have hN0o : IsOpen N0 := by
    refine (IsClosed.union ?_ ?_).isOpen_compl
    · exact (isCompact_Icc.image_of_continuousOn
        (hA.cont.mono (Icc_subset_Icc le_rfl haI.2))).isClosed
    · exact isClosed_image hB (isClosed_Ici.sdiff isOpen_Ioo) sdiff_subset
  have hpN0 : A b ∈ N0 := by
    rintro (⟨x, hx, h⟩ | ⟨v, ⟨hv0, hv⟩, h⟩)
    · have := hA.inj ⟨hx.1, hx.2.trans haI.2⟩ hbI h
      linarith [hx.2]
    · rw [hb] at h
      have := hB.inj hv0 hub h
      exact hv ⟨by linarith, by linarith⟩
  have hfc : FirstContact A B ((a + b) / 2) b := by
    have hm1 : a < (a + b) / 2 := by linarith
    have hm2 : (a + b) / 2 < b := by linarith
    refine ⟨hfree _ ⟨hm1, hm2⟩, hm2, ⟨ub, hub, hb.symm⟩, fun v hv => ?_⟩
    exact hfree v ⟨hm1.trans_le hv.1, hv.2⟩
  obtain ⟨N, hN, hev⟩ := hdir _ b ub (by linarith) hb1 hub hfc hb b hb0
  have hpJ : A b ∈ J := Or.inl ⟨b, right_mem_Icc.2 hab.le, rfl⟩
  have ubpos : 0 < ub := by
    rcases hub.lt_or_eq with h | h
    · exact h
    · rw [← h, hB.start] at imub; exact absurd imub (lt_irrefl _)
  have pick : ∀ V ∈ 𝓝 (A b), ∃ r1 r2 : ℝ, b < r1 ∧ r1 < 1 ∧ r2 < ub ∧ 0 ≤ r2 ∧ ub - δ < r2 ∧
      A r1 ∈ V ∧ B r2 ∈ V ∧ ∀ C ⊆ N, IsPreconnected C →
        A r1 ∈ C → B r2 ∈ C → (C ∩ (A '' Icc (b - b) b ∪ B '' Icc ub (ub + b))).Nonempty := by
    intro V hV
    have hAc : ContinuousAt A b := hA.cont.continuousAt (Icc_mem_nhds hb0 hb1)
    have hBc : ContinuousAt B ub := hB.cont.continuousAt (Ici_mem_nhds ubpos)
    have e1 : ∀ᶠ r1 in 𝓝[>] b, b < r1 ∧ r1 < 1 ∧ A r1 ∈ V := by
      refine eventually_mem_nhdsWithin.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
      exact (eventually_lt_nhds hb1).and (hAc.tendsto.eventually_mem hV)
    have e2 : ∀ᶠ r2 in 𝓝[<] ub, r2 < ub ∧ 0 ≤ r2 ∧ ub - δ < r2 ∧ B r2 ∈ V := by
      refine eventually_mem_nhdsWithin.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
      refine ((eventually_gt_nhds ubpos).mono fun x hx => hx.le).and
        ((eventually_gt_nhds (by linarith)).and ?_)
      exact hBc.tendsto.eventually_mem (hb ▸ hV)
    obtain ⟨⟨r1, r2⟩, h1, h2, h3⟩ := (hev.and (e1.prod_mk e2)).exists
    exact ⟨r1, r2, h2.1, h2.2.1, h3.1, h3.2.1, h3.2.2.1, h2.2.2, h3.2.2.2, h1⟩
  have hAt : ∀ τ ∈ Icc (b - b) b, A τ ∈ N0 → A τ ∈ J := by
    intro τ hτ hN
    rw [sub_self] at hτ
    rcases le_or_gt τ a with h | h
    · exact absurd (Or.inl ⟨τ, ⟨hτ.1, h⟩, rfl⟩) hN
    · exact Or.inl ⟨τ, ⟨h.le, hτ.2⟩, rfl⟩
  have hBt : ∀ v ∈ Icc ub (ub + b), B v ∈ N0 → v < ub + δ := by
    intro v hv hN
    by_contra hcon
    exact hN (Or.inr ⟨v, ⟨hub.trans hv.1, fun h => hcon h.2⟩, rfl⟩)
  constructor
  · intro hlt
    have hδ' : δ = ua - ub := abs_of_pos (by linarith)
    have hPD : P ⊆ closure (jordanIn J) := by
      refine dich.resolve_right fun hdisj => ?_
      obtain ⟨V, hV, W, hWc, hWsub, hVW, -⟩ :=
        side_locConn hJ (Or.inr rfl) hpJ (inter_mem (hN0o.mem_nhds hpN0) hN)
      obtain ⟨r1, r2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := pick V hV
      have hr1P : A r1 ∈ P := ⟨r1, ⟨h1, h2⟩, rfl⟩
      have hr1E : A r1 ∈ jordanOut J := by
        have hr1D : A r1 ∉ closure (jordanIn J) := disjoint_left.1 hdisj hr1P
        have hr1J : A r1 ∉ J := fun h => hr1D (frontier_subset_closure (hfi.symm ▸ h))
        exact (hcompl ▸ hr1J : A r1 ∈ jordanIn J ∪ jordanOut J).resolve_left fun h => hr1D (subset_closure h)
      have hr2E : B r2 ∈ jordanOut J := by
        refine BE r2 h4 fun h => ?_
        rw [uIcc_of_ge hlt.le] at h
        exact absurd h.1 (not_le.2 h3)
      obtain ⟨z, hzW, hz⟩ := h8 W (fun w hw => (hWsub hw).2.2) hWc (hVW ⟨h6, hr1E⟩) (hVW ⟨h7, hr2E⟩)
      have hzJ : z ∈ Jᶜ := outJ (hWsub hzW).1
      have hzN : z ∈ N0 := (hWsub hzW).2.1
      rcases hz with ⟨τ, hτ, rfl⟩ | ⟨v, hv, rfl⟩
      · exact hzJ (hAt τ hτ hzN)
      · refine hzJ (BinJ v ?_)
        rw [uIcc_of_ge hlt.le]
        exact ⟨hv.1, by linarith [hBt v hv hzN]⟩
    have hyD : A 1 ∈ closure (jordanIn J) := closure_minimal hPD isClosed_closure hyP
    have hyJ : A 1 ∈ J := by
      rw [← hfi]
      refine ⟨hyD, fun h => ?_⟩
      rw [hio.interior_eq] at h
      have h' : 0 < (A 1).im := Dup h
      linarith
    rcases hyJ with h | ⟨v, hv, h⟩
    · exact absurd h hynA
    · have hvt : v = t0 := hB.inj (hI0 hv) ht0 (h.trans hend)
      subst hvt
      rw [uIcc_of_ge hlt.le] at hv
      refine ⟨lt_of_le_of_ne hv.1 fun e => ?_, lt_of_le_of_ne hv.2 fun e => ?_⟩
      · exact hynA ⟨b, right_mem_Icc.2 hab.le, by rw [hb, ← h, e]⟩
      · exact hynA ⟨a, left_mem_Icc.2 hab.le, by rw [ha, ← h, e]⟩
  · intro hlt hmem
    have hδ' : δ = ub - ua := by rw [hδ, abs_sub_comm]; exact abs_of_pos (by linarith)
    have hPD : Disjoint P (closure (jordanIn J)) := by
      refine dich.resolve_left fun hsub => ?_
      obtain ⟨V, hV, W, hWc, hWsub, hVW, hVcl⟩ :=
        side_locConn hJ (Or.inl rfl) hpJ (inter_mem (hN0o.mem_nhds hpN0) hN)
      obtain ⟨r1, r2, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        pick (V ∩ (N0 ∩ N)) (inter_mem hV (inter_mem (hN0o.mem_nhds hpN0) hN))
      have hr1P : A r1 ∈ P := ⟨r1, ⟨h1, h2⟩, rfl⟩
      have hr2I : r2 ∈ uIcc ua ub := by
        rw [uIcc_of_le hlt.le]; exact ⟨by linarith, h3.le⟩
      have hr1W : A r1 ∈ closure W := by
        by_cases h : A r1 ∈ J
        · exact hVcl ⟨h6.1, h⟩
        · refine subset_closure (hVW ⟨h6.1, ?_⟩)
          exact (hcompl ▸ h : A r1 ∈ jordanIn J ∪ jordanOut J).resolve_right fun h' =>
            disjoint_left.1 (hdio.closure_left hoo).symm h' (hsub hr1P)
      have hr2W : B r2 ∈ closure W := hVcl ⟨h7.1, BinJ r2 hr2I⟩
      set C := W ∪ {A r1, B r2} with hC
      have hCpre : IsPreconnected C :=
        hWc.subset_closure subset_union_left
          (union_subset subset_closure (insert_subset hr1W (singleton_subset_iff.2 hr2W)))
      have hCN : C ⊆ N := by
        rintro w (hw | rfl | rfl)
        · exact (hWsub hw).2.2
        · exact h6.2.2
        · exact h7.2.2
      obtain ⟨z, hzC, hz⟩ := h8 C hCN hCpre (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      have hr1b : r1 ∈ Icc (0 : ℝ) 1 := ⟨(hb0.trans h1).le, h2.le⟩
      rcases hzC with hzW | rfl | rfl
      · have hzD : z ∈ jordanIn J := (hWsub hzW).1
        have hzN : z ∈ N0 := (hWsub hzW).2.1
        rcases hz with ⟨τ, hτ, rfl⟩ | ⟨v, hv, rfl⟩
        · exact inJ hzD (hAt τ hτ hzN)
        · have hv0 : 0 ≤ v := hub.trans hv.1
          exact BD v hv0 hzD
      · rcases hz with ⟨τ, hτ, h⟩ | ⟨v, hv, h⟩
        · rw [sub_self] at hτ
          have := hA.inj ⟨hτ.1, hτ.2.trans hb1.le⟩ hr1b h
          linarith [hτ.2]
        · have hv0 : 0 ≤ v := hub.trans hv.1
          rcases hv.1.lt_or_eq with hv1 | hv1
          · have hvE : B v ∈ jordanOut J := by
              refine BE v hv0 fun h' => ?_
              rw [uIcc_of_le hlt.le] at h'
              exact absurd h'.2 (not_le.2 hv1)
            exact disjoint_left.1 (hdio.closure_left hoo).symm (h ▸ hvE) (hsub hr1P)
          · rw [← hv1, ← hb] at h
            have := hA.inj hbI hr1b h
            linarith
      · rcases hz with ⟨τ, hτ, h⟩ | ⟨v, hv, h⟩
        · rw [sub_self] at hτ
          rcases le_or_gt τ a with hτa | hτa
          · exact h7.2.1 (Or.inl ⟨τ, ⟨hτ.1, hτa⟩, h⟩)
          · rcases hτ.2.lt_or_eq with hτb | hτb
            · exact hfree τ ⟨hτa, hτb⟩ ⟨r2, h4, h.symm⟩
            · rw [hτb, hb] at h
              have := hB.inj hub h4 h
              linarith
        · have := hB.inj (hub.trans hv.1 : (0 : ℝ) ≤ v) h4 h
          linarith [hv.1]
    have h1 : t0 ≠ ua := by
      intro h
      exact hynA ⟨a, left_mem_Icc.2 hab.le, by rw [ha, hend, h]⟩
    have h2 : t0 ≠ ub := by
      intro h
      exact hynA ⟨b, right_mem_Icc.2 hab.le, by rw [hb, hend, h]⟩
    have h3 : t0 ∈ uIcc ua ub := by rw [uIcc_of_le hlt.le]; exact hmem
    obtain ⟨V, hVo, hpV, hVsub⟩ := sec1 t0 h3 h1 h2
    rw [← hend] at hpV
    obtain ⟨z, hzV, hzP⟩ := mem_closure_iff_nhds.1 hyP V (hVo.mem_nhds hpV)
    exact disjoint_left.1 hPD hzP (hVsub ⟨hzV, hPcl z hzP⟩)

/-! ## Order along the set of contact times -/

/-- A continuous function on a compact set of times which goes from above a level it never takes to below it
jumps over the level across a gap of the set. -/
theorem exists_jump {M : Set ℝ} {f : ℝ → ℝ} {s1 s2 c : ℝ} (hM : IsCompact M) (hsub : M ⊆ Icc s1 s2)
    (hf : ContinuousOn f M) (h1 : s1 ∈ M) (h2 : s2 ∈ M) (hc : ∀ x ∈ M, f x ≠ c) (hf1 : c < f s1)
    (hf2 : f s2 < c) :
    ∃ g ∈ M, ∃ h ∈ M, g < h ∧ (∀ x ∈ Ioo g h, x ∉ M) ∧ c < f g ∧ f h < c := by
  have hcl : IsClosed (M ∩ f ⁻¹' Ici c) := hf.preimage_isClosed_of_isClosed hM.isClosed isClosed_Ici
  have hk : IsCompact (M ∩ f ⁻¹' Ici c) := hM.of_isClosed_subset hcl inter_subset_left
  obtain ⟨g, ⟨hgM, hgc⟩, hgmax⟩ := hk.exists_isGreatest ⟨s1, h1, hf1.le⟩
  have hgc' : c < f g := lt_of_le_of_ne hgc (hc g hgM).symm
  have hgs : g < s2 := by
    refine lt_of_le_of_ne (hsub hgM).2 fun h => ?_
    rw [h] at hgc'; linarith
  have above : ∀ x ∈ M, g < x → f x < c := fun x hx hgx => by
    by_contra hcon
    exact not_lt.2 (hgmax ⟨hx, not_lt.1 hcon⟩) hgx
  set R := M ∩ Ioi g with hR
  have hRne : R.Nonempty := ⟨s2, h2, hgs⟩
  have hRb : BddBelow R := ⟨g, fun x hx => hx.2.le⟩
  have hgR : g ∉ closure R := by
    intro h
    have hcl2 : IsClosed (M ∩ f ⁻¹' Iic c) := hf.preimage_isClosed_of_isClosed hM.isClosed isClosed_Iic
    have hRsub : R ⊆ M ∩ f ⁻¹' Iic c := fun x hx => ⟨hx.1, (above x hx.1 hx.2).le⟩
    have : g ∈ M ∩ f ⁻¹' Iic c := closure_minimal hRsub hcl2 h
    exact not_lt.2 this.2 hgc'
  have hh := csInf_mem_closure hRne hRb
  have hge : g ≤ sInf R := le_csInf hRne fun x hx => hx.2.le
  have hgh : g < sInf R := lt_of_le_of_ne hge fun h => hgR (h ▸ hh)
  have hhM : sInf R ∈ M := hM.isClosed.closure_subset_iff.2 inter_subset_left hh
  refine ⟨g, hgM, _, hhM, hgh, fun x hx hxM => ?_, hgc', above _ hhM hgh⟩
  exact not_lt.2 (csInf_le hRb ⟨hxM, hx.1⟩) hx.2

/-- Near the corner the contacts are before the corner and in the order of `B`. -/
theorem contacts_ordered {A B : ℝ → ℂ} {Ω : Set ℂ} {r t0 : ℝ}
    (hB : BoundaryCurve B) (hA : InnerCurve A) (ht0 : 0 ≤ t0) (hy : (B t0).im = 0)
    (hend : A 1 = B t0) (hr : r ∈ Ico (0 : ℝ) 1) (hΩ : IsSide B Ω)
    (hside : ∀ s ∈ Icc r 1, A s ∈ closure Ω)
    (hnorun : ∀ a b : ℝ, r ≤ a → a < b → b < 1 → ¬ A '' Icc a b ⊆ B '' Ici 0)
    (hdir : ∀ q s u : ℝ, r ≤ q → s < 1 → 0 ≤ u → FirstContact A B q s → A s = B u → GoesAlong A B s u) :
    ∃ T ∈ Ico r 1, ∀ s1 ∈ Ico T 1, ∀ s2 ∈ Ico T 1, ∀ u1 u2 : ℝ, s1 ≤ s2 → 0 ≤ u1 → 0 ≤ u2 →
      A s1 = B u1 → A s2 = B u2 → u1 ≤ u2 ∧ u2 < t0 := by
  set K : Set ℝ := {s | s ∈ Ico r 1 ∧ A s ∈ B '' Ici 0} with hK
  set U : ℝ → ℝ := fun s => Function.invFunOn B (Ici 0) (A s) with hUdef
  have hU : ∀ s ∈ K, 0 ≤ U s ∧ B (U s) = A s := fun s hs =>
    ⟨Function.invFunOn_mem hs.2, Function.invFunOn_eq hs.2⟩
  have Ueq : ∀ s u, s ∈ Ico r 1 → 0 ≤ u → A s = B u → s ∈ K ∧ U s = u := by
    intro s u hs hu h
    have hsK : s ∈ K := ⟨hs, u, hu, h.symm⟩
    exact ⟨hsK, hB.inj (hU s hsK).1 hu ((hU s hsK).2.trans h)⟩
  by_cases hacc : ∃ T ∈ Ico r 1, ∀ s ∈ K, s < T
  · obtain ⟨T, hT, hTK⟩ := hacc
    refine ⟨T, hT, fun s1 hs1 s2 _ u1 _ _ hu1 _ h1 _ => ?_⟩
    exact absurd (hTK s1 (Ueq s1 u1 ⟨hT.1.trans hs1.1, hs1.2⟩ hu1 h1).1) (not_lt.2 hs1.1)
  have h01 : ∀ x ∈ Ico r 1, x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨hr.1.trans hx.1, hx.2.le⟩
  have Uc : ContinuousOn U K := by
    intro s hs O hO
    obtain ⟨O', hO'O, hO'o, hsO⟩ := _root_.mem_nhds_iff.1 hO
    have hC : IsClosed (B '' (Ici 0 \ O')) := isClosed_image hB (isClosed_Ici.sdiff hO'o) sdiff_subset
    have h1 : A s ∉ B '' (Ici 0 \ O') := by
      rintro ⟨v, ⟨hv, hvO⟩, h⟩
      exact hvO ((hB.inj hv (hU s hs).1 (h.trans (hU s hs).2.symm)) ▸ hsO)
    have h2 : ContinuousWithinAt A K s := (hA.cont s (h01 s hs.1)).mono fun x hx => h01 x hx.1
    have h3 : ∀ᶠ x in 𝓝[K] s, A x ∈ (B '' (Ici 0 \ O'))ᶜ := h2.eventually_mem (hC.isOpen_compl.mem_nhds h1)
    rw [mem_map]
    filter_upwards [h3, self_mem_nhdsWithin] with x hx hxK
    refine hO'O ?_
    by_contra hcon
    exact hx ⟨U x, ⟨(hU x hxK).1, hcon⟩, (hU x hxK).2⟩
  have Mc : ∀ s1 s2, r ≤ s1 → s2 < 1 → IsCompact (K ∩ Icc s1 s2) := by
    intro s1 s2 h1 h2
    have hsub : Icc s1 s2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (hr.1.trans h1) h2.le
    have he : K ∩ Icc s1 s2 = Icc s1 s2 ∩ A ⁻¹' (B '' Ici 0) := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩; exact ⟨hx', hx.2⟩
      · rintro ⟨hx, hx'⟩; exact ⟨⟨⟨h1.trans hx.1, hx.2.trans_lt h2⟩, hx'⟩, hx⟩
    rw [he]
    exact isCompact_Icc.of_isClosed_subset
      ((hA.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_image hB isClosed_Ici Subset.rfl)) inter_subset_left
  have gap : ∀ a ∈ K, ∀ b ∈ K, a < b → (∀ x ∈ Ioo a b, A x ∉ B '' Ici 0) →
      (U b < U a → t0 ∈ Ioo (U b) (U a)) ∧ (U a < U b → t0 ∉ Icc (U a) (U b)) := by
    intro a ha b hb hab hfree
    exact gap_facts hB hA ht0 hy hend hr hΩ hside hdir ha.1.1 hab hb.1.2 (hU a ha).1 (hU b hb).1
      (hU a ha).2.symm (hU b hb).2.symm hfree
  have Ut : ∀ s ∈ K, U s ≠ t0 := by
    intro s hs h
    have h1 : A s = A 1 := by rw [hend, ← (hU s hs).2, h]
    have := hA.inj (h01 s hs.1) ⟨zero_le_one, le_rfl⟩ h1
    exact absurd this hs.1.2.ne
  have gapfree : ∀ s1 s2, r ≤ s1 → s2 < 1 → ∀ g ∈ K ∩ Icc s1 s2, ∀ h ∈ K ∩ Icc s1 s2,
      (∀ x ∈ Ioo g h, x ∉ K ∩ Icc s1 s2) → ∀ x ∈ Ioo g h, A x ∉ B '' Ici 0 := by
    intro s1 s2 h1 h2 g hg h hh hgap x hx hxB
    exact hgap x hx ⟨⟨⟨hg.1.1.1.trans hx.1.le, hx.2.trans hh.1.1.2⟩, hxB⟩,
      hg.2.1.trans hx.1.le, hx.2.le.trans hh.2.2⟩
  have mono : ∀ s1 ∈ K, ∀ s2 ∈ K, s1 < s2 →
      (∀ g ∈ K, ∀ h ∈ K, s1 ≤ g → g < h → (∀ x ∈ Ioo g h, A x ∉ B '' Ici 0) → U g < U h) → U s1 ≤ U s2 := by
    intro s1 hs1 s2 hs2 h12 hup
    by_contra hcon
    have hlt : U s2 < U s1 := not_le.1 hcon
    set M := K ∩ Icc s1 s2 with hM
    have hMc : IsCompact M := Mc s1 s2 hs1.1.1 hs2.1.2
    have m1 : s1 ∈ M := ⟨hs1, le_rfl, h12.le⟩
    have m2 : s2 ∈ M := ⟨hs2, h12.le, le_rfl⟩
    obtain ⟨c, hc, hcM⟩ : ∃ c ∈ Ioo (U s2) (U s1), ∀ x ∈ M, U x ≠ c := by
      by_contra hno
      have hsub : Icc s1 s2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (hr.1.trans hs1.1.1) hs2.1.2.le
      have hIoo : ∀ v ∈ Icc (U s2) (U s1), B v ∈ A '' M := by
        intro v hv
        rcases hv.1.lt_or_eq with h | h
        · rcases hv.2.lt_or_eq with h' | h'
          · have : ∃ x ∈ M, U x = v := by
              by_contra h''
              exact hno ⟨v, ⟨h, h'⟩, fun x hx e => h'' ⟨x, hx, e⟩⟩
            obtain ⟨x, hx, e⟩ := this
            exact ⟨x, hx, e ▸ (hU x hx.1).2.symm⟩
          · exact ⟨s1, m1, h' ▸ (hU s1 hs1).2.symm⟩
        · exact ⟨s2, m2, h ▸ (hU s2 hs2).2.symm⟩
      have hV0 : Icc (U s2) (U s1) ⊆ Ici 0 := fun v hv => (hU s2 hs2).1.trans hv.1
      set g : ℝ → ℝ := fun v => Function.invFunOn A (Icc 0 1) (B v) with hg
      have hgspec : ∀ v ∈ Icc (U s2) (U s1), g v ∈ M ∧ A (g v) = B v := by
        intro v hv
        obtain ⟨x, hx, e⟩ := hIoo v hv
        have hex : ∃ a ∈ Icc (0 : ℝ) 1, A a = B v := ⟨x, hsub hx.2, e⟩
        have h1 := Function.invFunOn_mem hex
        have h2 := Function.invFunOn_eq hex
        have : g v = x := hA.inj h1 (hsub hx.2) (h2.trans e.symm)
        exact ⟨this ▸ hx, h2⟩
      have hgc : ContinuousOn g (Icc (U s2) (U s1)) := by
        intro v hv O hO
        obtain ⟨O', hO'O, hO'o, hvO⟩ := _root_.mem_nhds_iff.1 hO
        have hC : IsClosed (A '' (Icc 0 1 \ O')) :=
          ((isCompact_Icc.diff hO'o).image_of_continuousOn (hA.cont.mono sdiff_subset)).isClosed
        have h1 : B v ∉ A '' (Icc 0 1 \ O') := by
          rintro ⟨x, ⟨hx, hxO⟩, e⟩
          have : x = g v := hA.inj hx (hsub (hgspec v hv).1.2) (e.trans (hgspec v hv).2.symm)
          exact hxO (this ▸ hvO)
        have h2 : ContinuousWithinAt B (Icc (U s2) (U s1)) v := (hB.cont v (hV0 hv)).mono hV0
        have h3 : ∀ᶠ w in 𝓝[Icc (U s2) (U s1)] v, B w ∈ (A '' (Icc 0 1 \ O'))ᶜ :=
          h2.eventually_mem (hC.isOpen_compl.mem_nhds h1)
        rw [mem_map]
        filter_upwards [h3, self_mem_nhdsWithin] with w hw hwI
        refine hO'O ?_
        by_contra hcon'
        exact hw ⟨g w, ⟨hsub (hgspec w hwI).1.2, hcon'⟩, (hgspec w hwI).2⟩
      have gval : ∀ s ∈ M, U s ∈ Icc (U s2) (U s1) → g (U s) = s := by
        intro s hs h
        exact hA.inj (hsub (hgspec _ h).1.2) (hsub hs.2) ((hgspec _ h).2.trans (hU s hs.1).2)
      have hpre : IsPreconnected (g '' Icc (U s2) (U s1)) := isPreconnected_Icc.image g hgc
      have g1 : s1 ∈ g '' Icc (U s2) (U s1) :=
        ⟨U s1, right_mem_Icc.2 hlt.le, gval s1 m1 (right_mem_Icc.2 hlt.le)⟩
      have g2 : s2 ∈ g '' Icc (U s2) (U s1) :=
        ⟨U s2, left_mem_Icc.2 hlt.le, gval s2 m2 (left_mem_Icc.2 hlt.le)⟩
      have hI := hpre.Icc_subset g1 g2
      refine hnorun s1 s2 hs1.1.1 h12 hs2.1.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hv, e⟩ := hI hx
      exact (e ▸ (hgspec v hv).1).1.2
    obtain ⟨g, hg, h, hh, hgh, hfree, h1, h2⟩ :=
      exists_jump (f := U) hMc inter_subset_right (Uc.mono inter_subset_left) m1 m2 hcM hc.2 hc.1
    have := hup g hg.1 h hh.1 hg.2.1 hgh (gapfree s1 s2 hs1.1.1 hs2.1.2 g hg h hh hfree)
    linarith
  have concl : ∀ T ∈ Ico r 1, (∀ g ∈ K, ∀ h ∈ K, T ≤ g → g < h → (∀ x ∈ Ioo g h, A x ∉ B '' Ici 0) →
      U g < U h) → (∀ s ∈ K, T ≤ s → U s < t0) →
      ∃ T ∈ Ico r 1, ∀ s1 ∈ Ico T 1, ∀ s2 ∈ Ico T 1, ∀ u1 u2 : ℝ, s1 ≤ s2 → 0 ≤ u1 → 0 ≤ u2 →
        A s1 = B u1 → A s2 = B u2 → u1 ≤ u2 ∧ u2 < t0 := by
    intro T hT hup hlt
    refine ⟨T, hT, fun s1 hs1 s2 hs2 u1 u2 h12 hu1 hu2 e1 e2 => ?_⟩
    obtain ⟨k1, rfl⟩ := Ueq s1 u1 ⟨hT.1.trans hs1.1, hs1.2⟩ hu1 e1
    obtain ⟨k2, rfl⟩ := Ueq s2 u2 ⟨hT.1.trans hs2.1, hs2.2⟩ hu2 e2
    refine ⟨?_, hlt s2 k2 hs2.1⟩
    rcases h12.lt_or_eq with h | h
    · exact mono s1 k1 s2 k2 h fun g hg h' hh hsg => hup g hg h' hh (hs1.1.trans hsg)
    · rw [h]
  by_cases hdown : ∃ a ∈ K, ∃ b ∈ K, a < b ∧ (∀ x ∈ Ioo a b, A x ∉ B '' Ici 0) ∧ U b < U a
  · obtain ⟨a, ha, b, hb, hab, hfree, hlt⟩ := hdown
    have ht := (gap a ha b hb hab hfree).1 hlt
    have below : ∀ s ∈ K, b ≤ s → U s < t0 := by
      intro s hs hbs
      by_contra hcon
      have hts : t0 < U s := lt_of_le_of_ne (not_lt.1 hcon) (Ut s hs).symm
      have h' : b < s := by
        refine lt_of_le_of_ne hbs fun e => ?_
        rw [← e] at hts; linarith [ht.1]
      set M := K ∩ Icc b s with hM
      obtain ⟨g, hg, h, hh, hgh, hfr, h1, h2⟩ := exists_jump (M := M) (f := fun x => -U x) (c := -t0)
        (Mc b s hb.1.1 hs.1.2) inter_subset_right (Uc.mono inter_subset_left).neg ⟨hb, le_rfl, hbs⟩
        ⟨hs, hbs, le_rfl⟩ (fun x hx e => Ut x hx.1 (neg_injective e)) (neg_lt_neg ht.1) (neg_lt_neg hts)
      have h3 : U g < t0 := neg_lt_neg_iff.1 h1
      have h4 : t0 < U h := neg_lt_neg_iff.1 h2
      exact (gap g hg.1 h hh.1 hgh (gapfree b s hb.1.1 hs.1.2 g hg h hh hfr)).2 (h3.trans h4) ⟨h3.le, h4.le⟩
    refine concl b hb.1 (fun g hg h hh hbg hgh hfr => ?_) below
    rcases lt_trichotomy (U g) (U h) with e | e | e
    · exact e
    · have h1 : A g = A h := by rw [← (hU g hg).2, ← (hU h hh).2, e]
      exact absurd (hA.inj (h01 g hg.1) (h01 h hh.1) h1) hgh.ne
    · exact absurd ((gap g hg h hh hgh hfr).1 e).2 (not_lt.2 (below g hg hbg).le)
  · have hup : ∀ g ∈ K, ∀ h ∈ K, r ≤ g → g < h → (∀ x ∈ Ioo g h, A x ∉ B '' Ici 0) → U g < U h := by
      intro g hg h hh _ hgh hfr
      rcases lt_trichotomy (U g) (U h) with e | e | e
      · exact e
      · have h1 : A g = A h := by rw [← (hU g hg).2, ← (hU h hh).2, e]
        exact absurd (hA.inj (h01 g hg.1) (h01 h hh.1) h1) hgh.ne
      · exact absurd ⟨g, hg, h, hh, hgh, hfr, e⟩ hdown
    refine concl r ⟨le_rfl, hr.2⟩ hup fun s hs _ => ?_
    by_contra hcon
    have hts : t0 < U s := lt_of_le_of_ne (not_lt.1 hcon) (Ut s hs).symm
    set ε := U s - t0 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hC : IsClosed (B '' (Ici 0 \ Ioo (t0 - ε) (t0 + ε))) :=
      isClosed_image hB (isClosed_Ici.sdiff isOpen_Ioo) sdiff_subset
    have h1 : A 1 ∉ B '' (Ici 0 \ Ioo (t0 - ε) (t0 + ε)) := by
      rintro ⟨v, ⟨hv, hvO⟩, e⟩
      have : v = t0 := hB.inj hv ht0 (e.trans hend)
      exact hvO (this ▸ ⟨by linarith, by linarith⟩)
    have h2 : ContinuousWithinAt A (Iio 1) 1 := by
      have h3 : ContinuousWithinAt A (Ioo 0 1) 1 :=
        (hA.cont 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self
      rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h3
    have h4 : ∀ᶠ x in 𝓝[<] (1 : ℝ), A x ∈ (B '' (Ici 0 \ Ioo (t0 - ε) (t0 + ε)))ᶜ :=
      h2.eventually_mem (hC.isOpen_compl.mem_nhds h1)
    obtain ⟨l, hl, hlA⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h4
    have hT : max r (max ((l + 1) / 2) ((s + 1) / 2)) ∈ Ico r 1 :=
      ⟨le_max_left _ _, max_lt hr.2 (max_lt (by linarith [show l < 1 from hl]) (by linarith [hs.1.2]))⟩
    have : ∃ x ∈ K, max r (max ((l + 1) / 2) ((s + 1) / 2)) ≤ x := by
      by_contra hno
      exact hacc ⟨_, hT, fun x hx => not_le.1 fun h => hno ⟨x, hx, h⟩⟩
    obtain ⟨x, hx, hTx⟩ := this
    have hlx : (l + 1) / 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTx
    have hsx : (s + 1) / 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTx
    have hsx' : s < x := by linarith [hs.1.2]
    have h5 := hlA ⟨by linarith [show l < 1 from hl], hx.1.2⟩
    have h6 : U x ∈ Ioo (t0 - ε) (t0 + ε) := by
      by_contra h7
      exact h5 ⟨U x, ⟨(hU x hx).1, h7⟩, (hU x hx).2⟩
    have h8 := mono s hs x hx hsx' fun g hg h hh hsg => hup g hg h hh (hs.1.1.trans hsg)
    have := h6.2
    rw [hε] at this
    linarith

end CornerOrderStop

