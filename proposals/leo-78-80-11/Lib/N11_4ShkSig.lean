import IGBlueprint.Lib.N11_4SdmDefs

/-! # Node 11.4, `KerStep`: the points of the flank at which a stroke may stop

`low_closed`: the points with reading `≤ -2` are a countable union of closed sets. (The wall is a step function, and `value` is continuous off the pole.) -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem gd_real (u : Wall) (P : ℝ → Prop) : IsGδ {r : ℝ | P (u.val r)} := by
  have e : {r : ℝ | P (u.val r)} = ⋃ T ∈ {T : Finset u.Idx | P (u.bottom + ∑ i ∈ T, u.diff i)}, ⋂ i : u.Idx, {r | u.pos i ≤ r ↔ i ∈ T} := by
    ext r
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    have hv : u.val r = u.bottom + ∑ i ∈ Finset.univ.filter (fun i => u.pos i ≤ r), u.diff i := by
      rw [Finset.sum_filter]; rfl
    constructor
    · intro h
      exact ⟨Finset.univ.filter (fun i => u.pos i ≤ r), hv ▸ h, fun i => by simp⟩
    · rintro ⟨T, h, hT⟩
      have : Finset.univ.filter (fun i => u.pos i ≤ r) = T := by ext i; simp [hT i]
      rw [hv, this]; exact h
  rw [e]
  refine IsGδ.biUnion (Set.toFinite _) fun T _ => IsGδ.iInter fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, iff_true]; exact isClosed_Ici.isGδ
  · simp only [hi, iff_false, not_le]; exact isOpen_Iio.isGδ

theorem gd_prior (u : Wall) (P : ℝ → Prop) : IsGδ {r : ℝ | P (u.prior r)} := by
  have e : {r : ℝ | P (u.prior r)} = ⋃ T ∈ {T : Finset u.Idx | P (u.bottom + ∑ i ∈ T, u.diff i)}, ⋂ i : u.Idx, {r | u.pos i < r ↔ i ∈ T} := by
    ext r
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    have hv : u.prior r = u.bottom + ∑ i ∈ Finset.univ.filter (fun i => u.pos i < r), u.diff i := by
      rw [Finset.sum_filter]; rfl
    constructor
    · intro h
      exact ⟨Finset.univ.filter (fun i => u.pos i < r), hv ▸ h, fun i => by simp⟩
    · rintro ⟨T, h, hT⟩
      have : Finset.univ.filter (fun i => u.pos i < r) = T := by ext i; simp [hT i]
      rw [hv, this]; exact h
  rw [e]
  refine IsGδ.biUnion (Set.toFinite _) fun T _ => IsGδ.iInter fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, iff_true]; exact isOpen_Ioi.isGδ
  · simp only [hi, iff_false, not_lt]; exact isClosed_Iic.isGδ

theorem gd_pull {g : ℝ → ℝ} {P : ℝ → Prop} (hg : IsGδ {r : ℝ | P (g r)}) : IsGδ {q : Sph | P (g ‖value q‖)} := by
  obtain ⟨f, hf, e⟩ := hg.eq_iInter_nat
  have ho : IsOpen {q : Sph | q ≠ pole} := isOpen_ne
  have hc : ContinuousOn (fun q : Sph => ‖value q‖) {q : Sph | q ≠ pole} := fun q hq => by
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe z => exact (N8_2Arc.continuousAt_value z).norm.continuousWithinAt
  have h1 : IsGδ ({q : Sph | q ≠ pole} ∩ {q | P (g ‖value q‖)}) := by
    have e1 : {q : Sph | q ≠ pole} ∩ {q | P (g ‖value q‖)} = ⋂ n, {q : Sph | q ≠ pole} ∩ (fun q : Sph => ‖value q‖) ⁻¹' f n := by
      ext q
      have h2 := Set.ext_iff.1 e ‖value q‖
      simp only [mem_iInter, mem_ofPred_eq, mem_inter_iff, mem_preimage] at h2 ⊢
      rw [h2]
      exact ⟨fun h n => ⟨h.1, h.2 n⟩, fun h => ⟨(h 0).1, fun n => (h n).2⟩⟩
    rw [e1]
    exact IsGδ.iInter_of_isOpen fun n => hc.isOpen_inter_preimage ho (hf n)
  by_cases hp : P (g ‖value pole‖)
  · have e2 : {q : Sph | P (g ‖value q‖)} = ({q : Sph | q ≠ pole} ∩ {q | P (g ‖value q‖)}) ∪ {pole} := by
      ext q
      by_cases h : q = pole
      · subst h; simp [hp]
      · simp [h]
    rw [e2]; exact h1.union isClosed_singleton.isGδ
  · have e2 : {q : Sph | P (g ‖value q‖)} = {q : Sph | q ≠ pole} ∩ {q | P (g ‖value q‖)} := by
      ext q
      by_cases h : q = pole
      · subst h; simp [hp]
      · simp [h]
    rw [e2]; exact h1

theorem gd_sph (u : Wall) (P : ℝ → Prop) : IsGδ {q : Sph | P (u.val ‖value q‖)} := gd_pull (gd_real u P)

variable {A : Scheme} (Φ : Strand A)

/-- **The points with reading `≤ -2`.** -/
theorem low_closed : ∃ K : ℕ → Set Sph, (∀ n, IsClosed (K n)) ∧ {q | N11_4Sdm.rdg Φ q ≤ -2} = ⋃ n, K n := by
  have h : IsGδ {q | N11_4Sdm.rdg Φ q ≤ -2}ᶜ := by
    unfold N11_4Sdm.rdg
    by_cases hi : Φ.i = true
    · have e : {q : Sph | (if Φ.i then -2 + Φ.u.val ‖value q‖ else if q ∈ closure Φ.s.physicalRay then -2 + max 0 (-Φ.u.val ‖value q‖) else -2) ≤ -2}ᶜ =
          {q | 0 < Φ.u.val ‖value q‖} := by
        ext q; simp [hi]
      rw [e]; exact gd_sph Φ.u fun r => 0 < r
    · have e : {q : Sph | (if Φ.i then -2 + Φ.u.val ‖value q‖ else if q ∈ closure Φ.s.physicalRay then -2 + max 0 (-Φ.u.val ‖value q‖) else -2) ≤ -2}ᶜ =
          closure Φ.s.physicalRay ∩ {q | Φ.u.val ‖value q‖ < 0} := by
        ext q
        by_cases hq : q ∈ closure Φ.s.physicalRay <;> simp [hi, hq]
      rw [e]; exact isClosed_closure.isGδ.inter (gd_sph Φ.u fun r => r < 0)
  obtain ⟨f, hf, e⟩ := h.eq_iInter_nat
  refine ⟨fun n => (f n)ᶜ, fun n => (hf n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← e, compl_compl]

end IGBlueprint.Lib.N11_4Shk
