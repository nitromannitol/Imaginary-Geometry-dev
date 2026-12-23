import IGBlueprint.Lib.N79_1RulPstPts

/-!
# `PastRun`: times of the path and places on the line

`Walk L F X c f r₀ ρ`: from the place `f` on up to the place `r₀`, the curve `L` is the image under `F` of the half path `X` up to the time `c`,
and `ρ s` is the place of the time `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr run_cont)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open N40_4Fin (hcf hcf_cont)

/-- A change of time does not change the curve. -/
theorem ofFun_time {G : ℝ → Sph} (hG : ContinuousOn G (Icc 0 1)) {σ : ℝ → ℝ} (hc : ContinuousOn σ (Icc 0 1)) (hm : MonotoneOn σ (Icc 0 1))
    (h0 : σ 0 = 0) (h1 : σ 1 = 1) : Curve.ofFun (fun s => G (σ s)) = Curve.ofFun G := by
  have hmaps : MapsTo σ (Icc 0 1) (Icc 0 1) := fun s hs => ⟨h0 ▸ hm i0 hs hs.1, h1 ▸ hm hs i1 hs.2⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hG
  have h2 := N47_2Fin.part_of (d := Curve.ofFun G) (G := fun s => G (σ s)) (σ := φ ∘ σ) zero_le_one (hφ.cont.comp hc hmaps)
    (hφ.mono.comp hm hmaps) fun t ht => hφ.run _ (hmaps ht)
  simp only [Function.comp_apply, h0, h1, hφ.zero, hφ.one, part_all, sub_zero, one_mul, zero_add] at h2
  exact h2.symm

/-- **Two parametrizations of one simple piece.** -/
theorem match_times {L : Curve} (hL : L.Simple) {f r₀ : ℝ} (h0 : 0 ≤ f) (hf : f < r₀) (h1 : r₀ ≤ 1) {E : ℝ → Sph} (hE : ContinuousOn E (Icc 0 1))
    (hi : InjOn E (Icc 0 1)) (e : L.part f r₀ = Curve.ofFun E) : ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Icc 0 1) ∧ ρ 0 = f ∧ ρ 1 = r₀ ∧
      SurjOn ρ (Icc 0 1) (Icc f r₀) ∧ ∀ u ∈ Icc (0 : ℝ) 1, L.part f (ρ u) = Curve.ofFun fun s => E (u * s) := by
  have hd : 0 < r₀ - f := sub_pos.2 hf
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, f + (r₀ - f) * s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hE
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (F := fun s => L.run (f + (r₀ - f) * s)) ((run_cont L).comp (by fun_prop)).continuousOn
  have sφ : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb =>
    ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' (hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)⟩
  have sψ : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun a b ha hab hb => by
    refine ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' ?_⟩
    have := hL (hin b ⟨ha.trans hab.le, hb⟩) (hin a ⟨ha, hab.le.trans hb⟩) h
    have h3 : (r₀ - f) * b = (r₀ - f) * a := by linarith
    exact mul_left_cancel₀ hd.ne' h3
  choose! χ χ1 χ2 using fun t (ht : t ∈ Icc (0 : ℝ) 1) => hψ.surj ht
  have hχ : ∀ s ∈ Icc (0 : ℝ) 1, χ (ψ s) = s := fun s hs => sψ.injOn (χ1 _ (hψ.maps hs)) hs (χ2 _ (hψ.maps hs))
  have mφ := hφ.maps
  have key : ∀ u ∈ Icc (0 : ℝ) 1, L.part f (f + (r₀ - f) * χ (φ u)) = Curve.ofFun fun s => E (u * s) := fun u hu => by
    have hs := χ1 _ (mφ hu)
    have a1 := N47_2Fin.part_of (d := L.part f r₀) (G := fun s => L.run (f + (r₀ - f) * s)) (σ := ψ) hs.1
      (hψ.cont.mono (Icc_subset_Icc le_rfl hs.2)) (hψ.mono.mono (Icc_subset_Icc le_rfl hs.2)) fun t ht => hψ.run t ⟨ht.1, ht.2.trans hs.2⟩
    have a2 := N47_2Fin.part_of (d := L.part f r₀) (G := E) (σ := φ) hu.1
      (hφ.cont.mono (Icc_subset_Icc le_rfl hu.2)) (hφ.mono.mono (Icc_subset_Icc le_rfl hu.2)) fun t ht => by
        rw [e]; exact hφ.run t ⟨ht.1, ht.2.trans hu.2⟩
    rw [hψ.zero, χ2 _ (mφ hu)] at a1
    rw [hφ.zero, a1] at a2
    simp only [sub_zero, zero_add] at a2
    rw [← a2]
    exact congrArg Curve.ofFun (funext fun s => by congr 1; ring)
  refine ⟨fun u => f + (r₀ - f) * χ (φ u), fun a ha b hb hab => ?_, ?_, ?_, fun r hr => ?_, key⟩
  · have h3 : χ (φ a) < χ (φ b) := by
      by_contra h4
      have h5 := hψ.mono (χ1 _ (mφ hb)) (χ1 _ (mφ ha)) (not_lt.1 h4)
      rw [χ2 _ (mφ hb), χ2 _ (mφ ha)] at h5
      exact absurd (sφ ha hb hab) (not_lt.2 h5)
    show f + _ < f + _
    nlinarith
  · show f + (r₀ - f) * χ (φ 0) = f
    have := hχ 0 i0
    rw [hψ.zero] at this
    rw [hφ.zero, this]; ring
  · show f + (r₀ - f) * χ (φ 1) = r₀
    have := hχ 1 i1
    rw [hψ.one] at this
    rw [hφ.one, this]; ring
  · have hs : (r - f) / (r₀ - f) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hr.1) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩
    obtain ⟨u, hu, hu'⟩ := hφ.surj (hψ.maps hs)
    refine ⟨u, hu, ?_⟩
    show f + (r₀ - f) * χ (φ u) = r
    rw [hu', hχ _ hs, mul_div_cancel₀ _ hd.ne']; ring

/-- Times of the path and places on the line. -/
structure Walk (L : Curve) (F : SphereMap) (X : HalfPath) (c : ℝ≥0∞) (f r₀ : ℝ) (ρ : ℝ≥0 → ℝ) : Prop where
  nonneg : 0 ≤ f
  lt : f < r₀
  le : r₀ ≤ 1
  zero : ρ 0 = f
  mono : ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ c → ρ s < ρ t
  upper : ∀ s : ℝ≥0, (s : ℝ≥0∞) < c → ρ s < r₀
  surj : ∀ r ∈ Ico f r₀, ∃ s : ℝ≥0, (s : ℝ≥0∞) < c ∧ ρ s = r
  part : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ c → L.part f (ρ s) = (runTo X s).map F
  last : ∀ s : ℝ≥0, c = s → ρ s = r₀
  top : c = ⊤ → L.run r₀ = F pole

/-- The time at the place `u`, for a path which is run through completely. -/
def tm (u : ℝ) : ℝ := u / (1 - u)

theorem tm_mono : StrictMonoOn tm (Ico 0 1) := fun a ha b hb hab => by
  unfold tm
  rw [div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])]; nlinarith

theorem pt_half {X : HalfPath} (hX : X.valid) (t : ℝ≥0) : pt (X.η t) ∈ closure half := N59_2Fin.pt_mem_closure (hX.2.2.1 _)

theorem hcf_half {X : HalfPath} (hX : X.valid) (u : ℝ) : hcf X u ∈ closure half := by
  unfold hcf; split_ifs
  · exact pt_half hX _
  · exact N1_1.pole_mem_closure_half

theorem hcf_inj {X : HalfPath} (hi : Function.Injective X.η) : InjOn (hcf X) (Icc 0 1) := by
  intro a ha b hb h
  unfold hcf at h
  split_ifs at h with h1 h2 h2
  · have h3 := hi (OnePoint.coe_injective h)
    have h4 := (Real.toNNReal_eq_toNNReal_iff (div_nonneg ha.1 (by linarith)) (div_nonneg hb.1 (by linarith))).1 h3
    exact tm_mono.injOn ⟨ha.1, h1⟩ ⟨hb.1, h2⟩ h4
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact (ha.2.antisymm (not_lt.1 h1)).trans (hb.2.antisymm (not_lt.1 h2)).symm

theorem runTo_coe (X : HalfPath) (s : ℝ≥0) : runTo X s = Curve.ofFun fun u => pt (X.η (s * u).toNNReal) := by
  unfold runTo; rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.coe_toReal]

theorem runTo_cont {X : HalfPath} (hX : X.valid) (s : ℝ≥0) : Continuous fun u : ℝ => pt (X.η (s * u).toNNReal) :=
  OnePoint.continuous_coe.comp (hX.1.comp (by fun_prop))

/-- An initial piece of the whole path is a path up to a time. -/
theorem whole_part {X : HalfPath} (hX : X.valid) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    Curve.ofFun (fun s => hcf X (u * s)) = runTo X (tm u).toNNReal := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - u * s := fun s hs => by nlinarith [hs.2, hu.1, hu.2]
  have ht : 0 ≤ tm u := div_nonneg hu.1 h1.le
  rw [runTo_coe, ← ofFun_time (runTo_cont hX _).continuousOn (σ := fun s => s * (1 - u) / (1 - u * s)) ?_ ?_ (by simp) (by simp [h1.ne'])]
  · refine N1_2.ofFun_congr fun s hs => ?_
    unfold hcf
    rw [ite_eq_left (by linarith [hlt s hs]), Real.coe_toNNReal _ ht]
    congr 3
    unfold tm
    have := (hlt s hs).ne'
    field_simp
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (hlt s hs).ne'
  · intro a ha b hb hab
    show _ / _ ≤ _ / _
    rw [div_le_div_iff₀ (hlt a ha) (hlt b hb)]
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 hab)]

end IGBlueprint.Lib.N79_1RulPst
