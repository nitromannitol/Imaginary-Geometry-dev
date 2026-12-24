import IGBlueprint.Lib.N78_OlfFinArg
import IGBlueprint.Lib.N29_5FinLog

/-!
# Order of lifts (78.1): sides of two lines under a univalent map

`compare`: let `Λ` be univalent in the connected open set `S`, and let the line `g` be the image of the line `f` there. Then `Λ` takes the upper side of `f` in `S` to the
upper side of `g`, if it does so at one point. Near a point of `f` this is the index of the line about two near points; the rest is connectedness.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {f g : ℝ → ℂ} {S : Set ℂ} {Λ : ℂ → ℂ}

/-- A continuous strictly increasing function on an interval is there an order isomorphism of the line. -/
theorem exists_iso_ext {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn σ (Icc a b)) (hm : StrictMonoOn σ (Icc a b)) :
    ∃ φ : ℝ ≃o ℝ, EqOn φ σ (Icc a b) ∧ (∀ t ≤ a, φ t = σ a + (t - a)) ∧ ∀ t ≥ b, φ t = σ b + (t - b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  set P : ℝ → ℝ := fun t => max a (min b t) with hP
  have hPm : ∀ t, P t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hPc : Continuous P := continuous_const.max (continuous_const.min continuous_id)
  have hPe : ∀ t ∈ Icc a b, P t = t := fun t ht => by simp only [hP]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hPmono : Monotone P := fun s t h => max_le_max le_rfl (min_le_min le_rfl h)
  have hPs : Monotone fun t => t - P t := fun s t h => by
    simp only [hP]
    rcases le_total b s with h1 | h1 <;> rcases le_total b t with h2 | h2 <;> rcases le_total a s with h3 | h3 <;> rcases le_total a t with h4 | h4 <;>
      simp only [h1, h2, h3, h4, min_eq_left, min_eq_right, max_eq_left, max_eq_right, hab.le] <;> linarith
  set F : ℝ → ℝ := fun t => σ (P t) + (t - P t) with hF
  have hFc : Continuous F := (hc.comp_continuous hPc hPm).add (continuous_id.sub hPc)
  have hFm : StrictMono F := fun s t h => by
    rcases (hPmono h.le).eq_or_lt with h1 | h1
    · simp only [hF]; rw [h1]; linarith
    · exact add_lt_add_of_lt_of_le (hm (hPm s) (hPm t) h1) (hPs h.le)
  have hb1 : ∀ t, σ a ≤ σ (P t) ∧ σ (P t) ≤ σ b := fun t => ⟨hm.monotoneOn ha (hPm t) (hPm t).1, hm.monotoneOn (hPm t) hb (hPm t).2⟩
  have hFs : Function.Surjective F := by
    refine hFc.surjective (tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (σ a - b) tendsto_id))
      (tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_right _ (σ b - a) tendsto_id))
    · have := (hb1 t).1; have := (hPm t).2; simp only [hF, id]; linarith
    · have := (hb1 t).2; have := (hPm t).1; simp only [hF, id]; linarith
  exact ⟨StrictMono.orderIsoOfSurjective F hFm hFs, fun t ht => by
    show F t = σ t; simp only [hF]; rw [hPe t ht]; ring, fun t ht => by
    show σ (P t) + (t - P t) = _; rw [show P t = a by simp only [hP]; rw [min_eq_right (ht.trans hab.le), max_eq_left ht]], fun t ht => by
    show σ (P t) + (t - P t) = _; rw [show P t = b by simp only [hP]; rw [min_eq_left ht, max_eq_right hab.le]]⟩

theorem proper_map (hf : ProperLine f) : IsClosedMap f := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩).isClosedMap
  rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact]
  exact tendsto_sup.2 ⟨tendsto_norm_atTop_iff_cobounded.1 hf.tendsto_norm_atBot, tendsto_norm_atTop_iff_cobounded.1 hf.tendsto_norm_atTop⟩

/-- Away from the time `t₀` the quotient is close to 1. -/
theorem far_quot (hf : ProperLine f) {t₀ δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (f t₀, f t₀), ∀ t ∉ Ioo (t₀ - δ) (t₀ + δ), ‖(f t - v.1) / (f t - v.2) - 1‖ < 1 / 8 := by
  have h1 : IsClosed (f '' (Ioo (t₀ - δ) (t₀ + δ))ᶜ) := proper_map hf _ isOpen_Ioo.isClosed_compl
  have h2 : f t₀ ∉ f '' (Ioo (t₀ - δ) (t₀ + δ))ᶜ := by
    rintro ⟨t, ht, e⟩
    rw [hf.inj e] at ht
    exact ht ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 h1.isOpen_compl _ h2
  have hB : ball (f t₀) (η / 32) ×ˢ ball (f t₀) (η / 32) ∈ 𝓝 (f t₀, f t₀) := prod_mem_nhds (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ (by positivity))
  filter_upwards [hB] with v hv t ht
  have k1 : η ≤ ‖f t - f t₀‖ := by
    by_contra h3
    exact hb (mem_ball_iff_norm.2 (not_le.1 h3)) ⟨t, ht, rfl⟩
  have k2 := mem_ball_iff_norm.1 hv.1
  have k3 := mem_ball_iff_norm.1 hv.2
  have k4 : η * (31 / 32) ≤ ‖f t - v.2‖ := by
    have : ‖f t - f t₀‖ ≤ ‖f t - v.2‖ + ‖v.2 - f t₀‖ := by
      calc _ = ‖(f t - v.2) + (v.2 - f t₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have k5 : ‖v.2 - v.1‖ ≤ η / 16 := by
    calc _ = ‖(v.2 - f t₀) - (v.1 - f t₀)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have k6 : 0 < ‖f t - v.2‖ := by nlinarith
  have k7 : f t - v.2 ≠ 0 := norm_pos_iff.1 k6
  have e : (f t - v.1) / (f t - v.2) - 1 = (v.2 - v.1) / (f t - v.2) := by field_simp; ring
  rw [e, norm_div, div_lt_iff₀ k6]
  nlinarith

/-- Near the time `t₀` the two quotients are close to each other. -/
theorem near_quot (hS : IsOpen S) (hd : DifferentiableOn ℂ Λ S) (hi : InjOn Λ S) (hf : ProperLine f) {J : Set ℝ} (hJ : IsCompact J) (hJS : ∀ t ∈ J, f t ∈ S) {p : ℂ} (hp : p ∈ S) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (p, p), ∀ t ∈ J, v.1 ∉ range f → v.2 ∉ range f →
      ‖((Λ (f t) - Λ v.1) / (Λ (f t) - Λ v.2)) / ((f t - v.1) / (f t - v.2)) - 1‖ < 1 := by
  have h1 : ∀ t ∈ J, ∀ᶠ z : ℝ × (ℂ × ℂ) in 𝓝 (t, (p, p)), ‖dslope Λ (f z.1) z.2.1 / dslope Λ (f z.1) z.2.2 - 1‖ < 1 := fun t ht => by
    have hc := continuousOn_dslope hS hd
    have c0 : ContinuousAt (fun q : ℂ × ℂ => dslope Λ q.1 q.2) (f t, p) := hc.continuousAt (prod_mem_nhds (hS.mem_nhds (hJS t ht)) (hS.mem_nhds hp))
    have c1 : ContinuousAt (fun z : ℝ × (ℂ × ℂ) => dslope Λ (f z.1) z.2.1) (t, (p, p)) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ => dslope Λ q.1 q.2) (f := fun z : ℝ × (ℂ × ℂ) => (f z.1, z.2.1)) c0
        ((hf.cont.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).continuousAt
    have c2 : ContinuousAt (fun z : ℝ × (ℂ × ℂ) => dslope Λ (f z.1) z.2.2) (t, (p, p)) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ => dslope Λ q.1 q.2) (f := fun z : ℝ × (ℂ × ℂ) => (f z.1, z.2.2)) c0
        ((hf.cont.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).continuousAt
    have hne := dslope_ne_zero hS hd hi (hJS t ht) hp
    have c3 := ((c1.div c2 hne).sub (continuousAt_const (y := (1:ℂ)))).norm
    have e0 : ‖dslope Λ (f t) p / dslope Λ (f t) p - 1‖ < 1 := by rw [div_self hne]; simp
    exact c3.eventually (gt_mem_nhds e0)
  have h2 : ∀ᶠ v : ℂ × ℂ in 𝓝 (p, p), ∀ t ∈ J, ‖dslope Λ (f t) v.1 / dslope Λ (f t) v.2 - 1‖ < 1 := by
    refine hJ.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (continuous_swap.tendsto ((p, p), t)).eventually (h1 t ht)
  filter_upwards [h2] with v hv t ht n1 n2
  have e1 : v.1 ≠ f t := fun e => n1 ⟨t, e.symm⟩
  have e2 : v.2 ≠ f t := fun e => n2 ⟨t, e.symm⟩
  have h3 := hv t ht
  rw [dslope_of_ne _ e1, dslope_of_ne _ e2, slope_def_field, slope_def_field] at h3
  convert h3 using 3
  rw [← neg_sub (Λ (f t)) (Λ v.1), ← neg_sub (Λ (f t)) (Λ v.2), ← neg_sub (f t) v.1, ← neg_sub (f t) v.2, neg_div_neg_eq, neg_div_neg_eq]
  rw [div_div_div_comm]

/-- The two lines are the same curve near the time `t` of `f`, read by `Λ`. -/
def Same (Λ : ℂ → ℂ) (f g : ℝ → ℂ) (t : ℝ) : Prop := ∃ φ : ℝ ≃o ℝ, ∀ᶠ s in 𝓝 t, g (φ s) = Λ (f s)

/-- **Near a point of the line the sides agree.** -/
theorem sides_near (hS : IsOpen S) (hd : DifferentiableOn ℂ Λ S) (hi : InjOn Λ S) (hf : ProperLine f) (hg : ProperLine g)
    (off : ∀ w ∈ S, w ∉ range f → Λ w ∉ range g) {t₀ : ℝ} (ht : f t₀ ∈ S) (h : Same Λ f g t₀) :
    ∀ᶠ w in 𝓝 (f t₀), w ∉ range f → (w ∈ upSet f ↔ Λ w ∈ upSet g) := by
  obtain ⟨φ, hφ⟩ := h
  have hG : ProperLine (g ∘ φ) := N77_2Fin.proper_time hg φ
  have eU : upSet (g ∘ φ) = upSet g := N77_2Fin.up_congr (N77_2Fin.range_time g φ)
  have eD : downSet (g ∘ φ) = downSet g := N77_2Fin.down_congr (N77_2Fin.range_time g φ)
  have eR : range (g ∘ φ) = range g := N77_2Fin.range_time g φ
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.and (hf.cont.continuousAt.eventually (hS.mem_nhds ht)))
  have hin : ∀ t ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2), g (φ t) = Λ (f t) ∧ f t ∈ S := fun t h => hb t (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  have h0 := (hin t₀ ⟨by linarith, by linarith⟩).1
  have hΛc : ContinuousAt Λ (f t₀) := (hd.differentiableAt (hS.mem_nhds ht)).continuousAt
  have k1 := near_quot hS hd hi hf (isCompact_Icc (a := t₀ - ε / 2) (b := t₀ + ε / 2)) (fun t h => (hin t h).2) ht
  have k2 := far_quot hf (t₀ := t₀) (half_pos hε)
  have k3 := far_quot hG (t₀ := t₀) (half_pos hε)
  have hL : Tendsto (fun v : ℂ × ℂ => (Λ v.1, Λ v.2)) (𝓝 (f t₀, f t₀)) (𝓝 ((g ∘ φ) t₀, (g ∘ φ) t₀)) := by
    show Tendsto _ _ (𝓝 (g (φ t₀), g (φ t₀)))
    rw [h0, nhds_prod_eq, nhds_prod_eq]
    exact hΛc.tendsto.prodMap hΛc.tendsto
  have k4 := hL.eventually k3
  have key : ∀ᶠ v : ℂ × ℂ in 𝓝 (f t₀, f t₀), v.1 ∈ upSet f → v.2 ∈ downSet f → Λ v.1 ∈ upSet g ∧ Λ v.2 ∈ downSet g := by
    have hSS : S ×ˢ S ∈ 𝓝 (f t₀, f t₀) := prod_mem_nhds (hS.mem_nhds ht) (hS.mem_nhds ht)
    filter_upwards [k1, k2, k4, hSS] with v a1 a2 a3 a4 u1 u2
    have n1 := not_range_up hf u1
    have n2 := not_range_down hf u2
    have m1 := off _ a4.1 n1
    have m2 := off _ a4.2 n2
    rw [← eR] at m1 m2
    have hI := (ind_up_down hf u1 u2).close hf hG n1 n2 m1 m2 fun t => ?_
    · have := up_down_of_ind hG m1 m2 hI
      rwa [eU, eD] at this
    by_cases hJ : t ∈ Ioo (t₀ - ε / 2) (t₀ + ε / 2)
    · have hJ' := Ioo_subset_Icc_self hJ
      show ‖(g (φ t) - _) / (g (φ t) - _) / _ - 1‖ < 1
      rw [(hin t hJ').1]
      exact a1 t hJ' n1 n2
    · have b1 := a2 t hJ
      have b2 := a3 t hJ
      set X := (f t - v.1) / (f t - v.2)
      set Y := ((g ∘ φ) t - Λ v.1) / ((g ∘ φ) t - Λ v.2)
      have c1 : 7 / 8 < ‖X‖ := by
        have : ‖(1:ℂ)‖ ≤ ‖X‖ + ‖X - 1‖ := by
          calc ‖(1:ℂ)‖ = ‖X - (X - 1)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        rw [norm_one] at this; linarith
      have c2 : X ≠ 0 := norm_pos_iff.1 (by linarith)
      have c3 : ‖Y - X‖ < 1 / 4 := by
        calc ‖Y - X‖ = ‖(Y - 1) - (X - 1)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
          _ < _ := by linarith
      rw [show Y / X - 1 = (Y - X) / X by field_simp, norm_div, div_lt_one (by linarith)]
      linarith
  -- one good point on each side is enough
  obtain ⟨N, hN, hK⟩ : ∃ N ∈ 𝓝 (f t₀), ∀ a ∈ N, ∀ b ∈ N, a ∈ upSet f → b ∈ downSet f → Λ a ∈ upSet g ∧ Λ b ∈ downSet g := by
    rw [nhds_prod_eq] at key
    obtain ⟨N, hN, h1⟩ := Filter.mem_prod_self_iff.1 key
    exact ⟨N, hN, fun a ha b hb => h1 (show (a, b) ∈ N ×ˢ N from ⟨ha, hb⟩)⟩
  have hcl := hf.subset_closure_sides ⟨t₀, rfl⟩
  obtain ⟨a, haN, ha⟩ := mem_closure_iff_nhds.1 hcl.1 N hN
  obtain ⟨b, hbN, hb'⟩ := mem_closure_iff_nhds.1 hcl.2 N hN
  filter_upwards [hN] with w hw hwf
  have hc : w ∈ upSet f ∪ downSet f := by rw [hf.sides.2.2.2.1]; exact hwf
  rcases hc with hc | hc
  · exact iff_of_true hc (hK w hw b hbN hc hb').1
  · exact iff_of_false (fun h => disjoint_left.1 hf.sides.2.2.1 h hc) fun h => disjoint_left.1 hg.sides.2.2.1 h (hK a haN w hw ha hc).2

/-- **Comparison of the sides.** -/
theorem compare (hS : IsOpen S) (hSc : IsPreconnected S) (hd : DifferentiableOn ℂ Λ S) (hi : InjOn Λ S) (hf : ProperLine f) (hg : ProperLine g)
    (off : ∀ w ∈ S, w ∉ range f → Λ w ∉ range g) (loc : ∀ t, f t ∈ S → Same Λ f g t) {w₀ : ℂ} (h0 : w₀ ∈ S) (h0f : w₀ ∉ range f)
    (h : w₀ ∈ upSet f ↔ Λ w₀ ∈ upSet g) {w : ℂ} (hw : w ∈ S) (hwf : w ∉ range f) : w ∈ upSet f ↔ Λ w ∈ upSet g := by
  have side : ∀ z ∈ S, z ∉ range f → ∀ᶠ v in 𝓝 z, v ∉ range f ∧ (v ∈ upSet f ↔ z ∈ upSet f) ∧ (Λ v ∈ upSet g ↔ Λ z ∈ upSet g) := fun z hz hzf => by
    have hΛc : ContinuousAt Λ z := (hd.differentiableAt (hS.mem_nhds hz)).continuousAt
    have aux : ∀ k : ℝ → ℂ, ProperLine k → ∀ y, y ∉ range k → ∀ᶠ v in 𝓝 y, (v ∈ upSet k ↔ y ∈ upSet k) := fun k hk y hy => by
      obtain ⟨o1, o2, dj, cv, -⟩ := hk.sides
      have hc : y ∈ upSet k ∪ downSet k := by rw [cv]; exact hy
      rcases hc with hc | hc
      · filter_upwards [o1.mem_nhds hc] with v hv; exact iff_of_true hv hc
      · filter_upwards [o2.mem_nhds hc] with v hv
        exact iff_of_false (fun h => disjoint_left.1 dj h hv) fun h => disjoint_left.1 dj h hc
    filter_upwards [(isClosed_range hf).isOpen_compl.mem_nhds hzf, aux f hf z hzf, hΛc.eventually (aux g hg (Λ z) (off z hz hzf))] with v a b c
    exact ⟨a, b, c⟩
  set E : Set ℂ := {z | z ∈ S ∧ ∀ᶠ v in 𝓝 z, v ∉ range f → (v ∈ upSet f ↔ Λ v ∈ upSet g)} with hE
  set E' : Set ℂ := {z | z ∈ S ∧ z ∉ range f ∧ ¬ (z ∈ upSet f ↔ Λ z ∈ upSet g)} with hE'
  have oE : IsOpen E := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [hS.mem_nhds hz.1, hz.2.eventually_nhds] with v h1 h2; exact ⟨h1, h2⟩
  have oE' : IsOpen E' := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [hS.mem_nhds hz.1, side z hz.1 hz.2.1] with v h1 h2
    exact ⟨h1, h2.1, by rw [h2.2.1, h2.2.2]; exact hz.2.2⟩
  have hcov : S ⊆ E ∪ E' := fun z hz => by
    by_cases hzf : z ∈ range f
    · obtain ⟨t, rfl⟩ := hzf
      exact Or.inl ⟨hz, sides_near hS hd hi hf hg off hz (loc t hz)⟩
    · by_cases h1 : z ∈ upSet f ↔ Λ z ∈ upSet g
      · refine Or.inl ⟨hz, (side z hz hzf).mono fun v hv _ => ?_⟩
        rw [hv.2.1, hv.2.2]; exact h1
      · exact Or.inr ⟨hz, hzf, h1⟩
  have hsub := hSc.subset_left_of_subset_union oE oE' (disjoint_left.2 fun z a b => b.2.2 (a.2.self_of_nhds b.2.1)) hcov
    ⟨w₀, h0, h0, (side w₀ h0 h0f).mono fun v hv _ => by rw [hv.2.1, hv.2.2]; exact h⟩
  exact (hsub hw).2.self_of_nhds hwf

end IGBlueprint.Lib.N78_OlfFin
