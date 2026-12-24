import IGBlueprint.Lib.N11_4AvgCap
import IGBlueprint.Lib.N11_4Transfer

/-!
# Node 11.4, the arrival gates: the partition with two caps

`part_of`: two disc charts give a valid partition of a chord into the core (the half plane without the caps) and two gates
(half annuli about the half circles of radius `ρ i`). In the disc `i` the fit domain is what lies beyond the circle of radius `inr`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open Lib.N11_4 Lib.N11_4FrG Lib.N11_4Rga

/-- The inner radius of a gate. -/
def inr (ρ a : ℝ) : ℝ := ρ * Real.exp (-(4 * Real.pi * a))

variable {L : Fin 2 → ℂ → ℂ} {ρ a : Fin 2 → ℝ} {δ : ℝ} {d : ChordData}

theorem inr_lt {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) : inr ρ a < ρ := by
  have : Real.exp (-(4 * Real.pi * a)) < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos Real.pi_pos ha; linarith)
  exact mul_lt_of_lt_one_right hρ this

theorem rgate_mem {L : ℂ → ℂ} {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hout : ρ * Real.exp (4 * Real.pi * a) < 1) {z : ℂ} (hz : z ∈ withRails) :
    ∃ w : ℂ, rgate L ρ a z = lsph L w ∧ 0 ≤ w.im ∧ inr ρ a < ‖w‖ ∧ ‖w‖ < 1 := by
  have h := norm_gpt_mem (ρ := ρ) hρ ha (flip_rails.2 hz)
  exact ⟨_, rfl, im_gpt_nonneg hρ (flip_rails.2 hz), h.1, h.2.trans hout⟩

/-- The gate takes all points between the inner radius and the wall. -/
theorem rgate_onto {L : ℂ → ℂ} {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) {w : ℂ} (hi : 0 ≤ w.im) (h1 : inr ρ a < ‖w‖) (h2 : ‖w‖ ≤ ρ) :
    lsph L w ∈ rgate L ρ a '' withRails := by
  have hpi := Real.pi_pos
  have hw : 0 < ‖w‖ := (mul_pos hρ (Real.exp_pos _)).trans h1
  set t : ℝ := Real.log (‖w‖ / ρ) / (Real.pi * a) with ht
  have hpa : 0 < Real.pi * a := mul_pos hpi ha
  have hq : 0 < ‖w‖ / ρ := div_pos hw hρ
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hq.le ((div_le_one hρ).2 h2)) hpa.le
  have ht4 : -4 < t := by
    rw [ht, lt_div_iff₀ hpa, Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hρ]
    unfold inr at h1
    rw [show -4 * (Real.pi * a) = -(4 * Real.pi * a) by ring]
    linarith
  have h0 : 0 ≤ arg w / Real.pi := div_nonneg (arg_nonneg_iff.2 hi) hpi.le
  have h3 : arg w / Real.pi ≤ 1 := (div_le_one hpi).2 (arg_le_pi _)
  have hz : (⟨t, arg w / Real.pi⟩ : ℂ) ∈ withRails := ⟨abs_lt.2 ⟨ht4, by show t < 4; linarith⟩, h0, h3⟩
  refine ⟨I - ⟨t, arg w / Real.pi⟩, flip_rails.2 hz, ?_⟩
  show lsph L (semiPt 0 ρ 1 a (I - (I - ⟨t, arg w / Real.pi⟩))) = _
  rw [sub_sub_cancel]
  refine congrArg (lsph L) ?_
  have e1 : Real.pi * (a * t) = Real.log (‖w‖ / ρ) := by rw [ht]; field_simp
  have e2 : ((1 * Real.pi : ℝ) : ℂ) * (((a * t : ℝ) : ℂ) + ((arg w / Real.pi : ℝ) : ℂ) * I) = (Real.log (‖w‖ / ρ) : ℂ) + (arg w : ℂ) * I := by
    rw [← e1]
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
  rw [semiPt]
  show ((0 : ℝ) : ℂ) + ((1 * ρ : ℝ) : ℂ) * Complex.exp (((1 * Real.pi : ℝ) : ℂ) * (((a * t : ℝ) : ℂ) + ((arg w / Real.pi : ℝ) : ℂ) * I)) = w
  rw [e2, Complex.exp_add, ← ofReal_exp, Real.exp_log hq, ofReal_zero, zero_add, one_mul, ← mul_assoc, ← ofReal_mul,
    mul_div_cancel₀ _ hρ.ne']
  exact norm_mul_exp_arg_mul_I w

theorem rwall_eq {L : ℂ → ℂ} {ρ a : ℝ} (hρ : 0 < ρ) : rgate L ρ a '' transverse = lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ} := by
  rw [← lwall_eq (L := L) (a := a) hρ]
  refine flip_image (g := lgate L ρ a) fun z => ?_
  show I - z ∈ withRails ∧ (I - z).re = 0 ↔ z ∈ withRails ∧ z.re = 0
  rw [flip_rails, flip_re, neg_eq_zero]

/-- **The partition with two caps.** -/
theorem part_of (C : Caps L ρ) (ha : ∀ i, 0 < a i) (ha1 : ∀ i, a i ≤ 1) (hout : ∀ i, ρ i * Real.exp (4 * Real.pi * a i) < 1)
    (hd : d.good) (hm : ∀ i, ∀ w : ℂ, 0 ≤ w.im → inr (ρ i) (a i) < ‖w‖ → ‖w‖ < 1 → ∀ x : ℝ, L i w = x → x ∉ d.w.marks) (hδ : ∀ i, min δ 1 ≤ a i)
    (hδ' : ∀ i, δ ≤ ‖deriv (localCoord d.f) (L i (ρ i * I))‖ * (‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) /
      ‖localCoord d.f (L i (ρ i * I))‖) :
    ∃ (core : SphereMap) (gate : Fin 2 → Gate), let Q : Partition 2 := ⟨d, core, gate⟩
      (∀ N B, d.bounded N B → Partition.validW Q N B δ) ∧ Q.common = dom L ρ ∧
      (∀ p ∈ closure half, (∀ i, p ∉ lsph (L i) '' ho) → p ∈ fitDom Q ∧ p ∈ closure Q.common ∧ p ∉ Q.excluded) ∧
      (∀ i, ∀ w ∈ ho, lsph (L i) w ∈ fitDom Q ↔ inr (ρ i) (a i) < ‖w‖) ∧
      ∀ i, gate i rCenter = lsph (L i) (ρ i * I) := by
  obtain ⟨f, hf⟩ := C.exists_core
  refine ⟨f, fun i => rgate (L i) (ρ i) (a i), ?_⟩
  intro Q
  have hcom : Q.common = dom L ρ := hf.1.1.1.2.2.1.image_eq
  have hg : ∀ i, ∀ z ∈ withRails, Q.gate i z ∈ lsph (L i) '' ho := fun i z hz => by
    obtain ⟨w, e, h1, -, h3⟩ := rgate_mem (L := L i) (C.pos i) (ha i) (hout i) hz
    exact ⟨w, ⟨h1, h3⟩, e.symm⟩
  have hwall : Q.wall = ⋃ i, lsph (L i) '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ i} := iUnion_congr fun i => rwall_eq (C.pos i)
  have hexc : ∀ i, ∀ w ∈ ho, lsph (L i) w ∈ Q.excluded → inr (ρ i) (a i) < ‖w‖ := by
    intro i w hw h
    obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · subst hij
      obtain ⟨v, e', -, h2, h3⟩ := rgate_mem (L := L i) (C.pos i) (ha i) (hout i) hz
      rwa [(C.dsc i).sinj h3 hw.2 (e'.symm.trans e)] at h2
    · exact absurd (e ▸ hg j z hz) (disjoint_left.1 (C.dis i j hij) ⟨w, hw, rfl⟩)
  refine ⟨fun N B hb => ⟨hd, hb, fun i => ?_, fun i j hij => ?_, ?_, ?_, fun i z hz => ?_⟩, hcom, fun p hp hn => ?_, fun i w hw => ?_,
    fun i => rgate_center⟩
  · exact clear_flip ((C.dsc i).clear (C.pos i) (C.lt i) (ha i) (ha1 i) (hout i) hd (C.zero i) (hm i) (hδ i) (hδ' i))
  · refine (C.dis i j hij).mono ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hg i z hz
    · rintro _ ⟨z, hz, rfl⟩; exact hg j z hz
  · rw [hcom]
    show StripChart f (dom L ρ) (pt 0) (f pole)
    rw [hf.1.2.2]
    exact hf
  · rw [hcom, hwall]
    have h := N77_3Fin.isComp_of_frontier (F := halfᶜ ∪ ⋃ i, lsph (L i) '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ i}) C.dom_open C.dom_conn
      (disjoint_left.2 fun p hp h => ?_) fun p hp => ?_
    · rwa [compl_union, compl_compl, ← sdiff_eq] at h
    · rcases h with h | h
      · exact h hp.1
      · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h
        exact hp.2 (mem_iUnion.2 ⟨i, w, ⟨hw.1, hw.2.le⟩, e⟩)
    · by_cases h1 : p ∈ half
      · by_cases h2 : p ∈ ⋃ i, lsph (L i) '' N11_4Avg.hd (ρ i)
        · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h2
          exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw.1, le_antisymm hw.2 (not_lt.1 fun k => C.closure_off i k hp)⟩, rfl⟩))
        · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl h1)
  · rw [hcom]
    obtain ⟨w, e, h1, -, h3⟩ := rgate_eq (L := L i) (a := a i) (C.pos i) z
    have hzr : z ∈ withRails := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    have hw1 : ‖w‖ < 1 := by
      obtain ⟨v, e', -, -, h5⟩ := rgate_mem (L := L i) (C.pos i) (ha i) (hout i) hzr
      have hb : ‖w‖ < ρ i * Real.exp (4 * Real.pi * a i) := by
        rw [h1]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (C.pos i)
        have := mul_pos Real.pi_pos (ha i)
        nlinarith [(abs_lt.1 hz.1).1]
      exact hb.trans (hout i)
    show rgate (L i) (ρ i) (a i) z ∈ dom L ρ ↔ _
    rw [e, C.mem_dom i hw1, h1, lt_mul_iff_one_lt_right (C.pos i), Real.one_lt_exp_iff]
    have hk := mul_pos Real.pi_pos (ha i)
    constructor
    · intro h
      by_contra k
      nlinarith [h.2, mul_nonneg hk.le (not_lt.1 k)]
    · intro h
      exact ⟨h3 hz, by nlinarith [mul_pos hk (neg_pos.2 h)]⟩
  · have h1 : p ∈ closure Q.common := by
      rw [hcom]
      exact C.mem_closure hp fun i h => hn i (image_mono (C.sub i) h)
    refine ⟨Or.inl h1, h1, fun h => ?_⟩
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 h
    exact hn i (e ▸ hg i z hz)
  · constructor
    · rintro (h | h)
      · rw [hcom] at h
        exact (inr_lt (C.pos i) (ha i)).trans_le (not_lt.1 fun k => C.closure_off i k h)
      · exact hexc i w hw h
    · intro h
      by_cases k : ‖w‖ ≤ ρ i
      · exact Or.inr (mem_iUnion.2 ⟨i, rgate_onto (C.pos i) (ha i) hw.1 h k⟩)
      · refine Or.inl ?_
        rw [hcom]
        refine C.mem_closure ((C.dsc i).scl hw.2 hw.1) fun j hj => ?_
        by_cases hij : i = j
        · subst hij
          obtain ⟨v, hv, e⟩ := hj
          rw [(C.dsc i).sinj (C.sub i hv).2 hw.2 e] at hv
          exact k hv.2
        · exact disjoint_left.1 (C.dis i j hij) ⟨w, hw, rfl⟩ (image_mono (C.sub j) hj)

end IGBlueprint.Lib.N11_4Avg
