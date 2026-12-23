import IGBlueprint.Lib.N56_4FinDefs
import IGBlueprint.Lib.N55_1FinAsm
import IGBlueprint.Lib.N38_6FinDC
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N45_1FinDisk
import IGBlueprint.Lib.N56_1FinTrn
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# Node 56.4: the disk statement: numbers, turns, and the clauses for one path

`dim_anti`, `dim_pos`: the numbers `d_j`. `dl_inv`: the disk statement is invariant. `dl_inward`: from the lifted path to the reciprocal path of the
ray. `exact_dim`: the exact levels. `lev_one`: all clauses of the node for one path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis le_visits_disk cis_mul)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv)
open IGBlueprint.Lib.N56_1Fin (Col cis_ne)

variable {K ρ : ℝ}

/-! ### The numbers -/

theorem lt_J (hr : crit K < ρ) (hK : 4 < K) {j : ℕ} : j < bankJ K ρ ↔ (j : ℝ) * (ρ + 2) < K / 2 := by
  have : 0 < ρ + 2 := by unfold crit at hr; linarith
  unfold bankJ
  rw [Nat.lt_ceil, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem two_le_J (hr : crit K < ρ) (hK : 4 < K) (h0 : ρ < 0) : 2 ≤ bankJ K ρ := by
  have := (lt_J (j := 1) hr hK).2 (by push_cast; linarith)
  omega

theorem dim_pos (hr : crit K < ρ) (hK : 4 < K) {j : ℕ} (h1 : 1 ≤ j) (hj : j < bankJ K ρ) : 0 < circleDimension K ρ j := by
  have h2 := (lt_J hr hK).1 hj
  have h3 : 0 < ρ + 2 := by unfold crit at hr; linarith
  have h4 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h5 : ρ + 2 ≤ j * (ρ + 2) := le_mul_of_one_le_left h3.le h4
  unfold crit at hr
  unfold circleDimension
  rw [sub_pos, div_lt_one (by linarith)]
  nlinarith

theorem dim_anti (hr : crit K < ρ) (hK : 4 < K) {i j : ℕ} (h1 : 1 ≤ i) (hij : i < j) :
    circleDimension K ρ j < circleDimension K ρ i := by
  have h3 : 0 < ρ + 2 := by unfold crit at hr; linarith
  have h4 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have h5 : ρ + 2 ≤ i * (ρ + 2) := le_mul_of_one_le_left h3.le h4
  have h6 : (i : ℝ) * (ρ + 2) < j * (ρ + 2) := mul_lt_mul_of_pos_right (by exact_mod_cast hij) h3
  unfold crit at hr
  unfold circleDimension
  rw [sub_lt_sub_iff_left]
  refine div_lt_div_of_pos_right ?_ (by linarith)
  nlinarith

theorem dim_forced (K ρ : ℝ) : forcedDim K ρ = circleDimension K ρ 1 := by
  unfold forcedDim circleDimension; push_cast; ring

/-! ### Levels -/

theorem vis_mono {W : Angle} {k m : ℕ} (h : k ≤ m) {z : ℂ} (hv : Vis W m z) : Vis W k z := by
  obtain ⟨t, ht, h1⟩ := hv
  exact ⟨fun i => t (Fin.castLE h i), fun i j hij => ht (by exact hij), fun i => h1 _⟩

theorem lv_mono {W : Angle} {k m : ℕ} (h : k ≤ m) : Lv W m ⊆ Lv W k := fun _ hz => ⟨hz.1, hz.2.1, vis_mono h hz.2.2⟩

theorem lv_open {W : Angle} {j : ℕ} {z : ℂ} : z ∈ Lv W j ↔ z ∈ circle ∧ z ≠ cis (W 0) ∧ Vis W j z := Iff.rfl

theorem circle_ne {z : ℂ} (hz : z ∈ circle) : z ≠ 0 := fun h => by
  have := mem_sphere_zero_iff_norm.1 hz
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- A turn carries the levels. -/
theorem lv_turn {W W' : Angle} {c : ℝ} (hA : AllGen W) (hA' : AllGen W') (hW : W' = fun t => c + W t) (j : ℕ) (z : ℂ) :
    z ∈ Lv W j ↔ cis c * z ∈ Lv W' j := by
  have hB : AllGen fun t => c + W t := hW ▸ hA'
  have htip : ∀ t, radialTip W' t = cis c * radialTip W t := fun t => by
    rw [hW]; exact N20_1.radialTip_rotate hA.cont (hA.gen0 _) c (hB.gen0 _)
  have hc := cis_ne c
  refine and_congr ?_ (and_congr ?_ (exists_congr fun t => and_congr Iff.rfl (forall_congr' fun i => ?_)))
  · rw [circle, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_mul, norm_cis, one_mul]
  · rw [hW, cis_mul]; exact (mul_right_injective₀ hc).ne_iff.symm
  · rw [htip]; exact (mul_right_injective₀ hc).eq_iff.symm

theorem dl_inv : Inv (Dl K ρ) := by
  intro r s c hA hA' hW hV h
  have hl := fun j z => lv_turn hA hA' hW j z
  have htip : ∀ t, s.tip t = cis c * r.tip t := fun t => by
    show radialTip s.W t = cis c * radialTip r.W t
    have hB : AllGen fun t => c + r.W t := hW ▸ hA'
    rw [hW]; exact N20_1.radialTip_rotate hA.cont (hA.gen0 _) c (hB.gen0 _)
  refine ⟨fun t ht => ?_, fun j h1 h2 U hU hne => ?_⟩
  · have h1 := h.col t (by rw [htip]; exact (hl 2 _).1 ht)
    unfold Col at h1 ⊢
    rw [hV, hW, cis_mul] at h1
    exact mul_left_cancel₀ (cis_ne c) h1
  · set e : ℂ ≃ᵢ ℂ := IsometryEquiv.mk' (fun z => cis c * z) (fun z => cis (-c) * z) (fun z => by
      rw [← mul_assoc, ← cis_mul, add_neg_cancel, N56_1Fin.cis_zero', one_mul])
      (Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_cis, one_mul]) with he
    have h3 : e '' (Lv r.W j ∩ U) = Lv s.W j ∩ e '' U := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hU⟩, rfl⟩; exact ⟨(hl j x).1 hx, x, hU, rfl⟩
      · rintro ⟨hy, x, hx, rfl⟩; exact ⟨x, ⟨(hl j x).2 hy, hx⟩, rfl⟩
    have h4 := h.dim j h1 h2 (e '' U) (e.toHomeomorph.isOpenMap U hU) (h3 ▸ hne.image e)
    rw [← h3, e.isometry.dimH_image] at h4
    exact h4

theorem empty_inv (m : ℕ) : Inv fun r => Lv r.W m = ∅ := fun r s c hA hA' hW _ h =>
  eq_empty_iff_forall_notMem.2 fun z hz => by
    have := (lv_turn hA hA' hW m z).1 hz
    rw [h] at this; exact this

/-- **The exact levels.** The next level is smaller. -/
theorem exact_dim (hr : crit K < ρ) (hK : 4 < K) {r : Radial} (h : Dl K ρ r) (hJ : Lv r.W (bankJ K ρ) = ∅) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j < bankJ K ρ) {A : Set ℂ} (hA : dimH A = ENNReal.ofReal (circleDimension K ρ j)) :
    dimH (A \ Lv r.W (j+1)) = ENNReal.ofReal (circleDimension K ρ j) := by
  have hp := dim_pos hr hK h1 hj
  have h2 : dimH (Lv r.W (j+1)) < ENNReal.ofReal (circleDimension K ρ j) := by
    rcases (Lv r.W (j+1)).eq_empty_or_nonempty with h0 | h0
    · rw [h0, dimH_empty]; exact ENNReal.ofReal_pos.2 hp
    · have h3 : j + 1 < bankJ K ρ := lt_of_le_of_ne hj fun e => by rw [e, hJ] at h0; exact not_nonempty_empty h0
      have h4 := h.dim (j+1) (by omega) h3 univ isOpen_univ (by simpa using h0)
      rw [inter_univ] at h4
      rw [h4]
      exact (ENNReal.ofReal_lt_ofReal_iff hp).2 (dim_anti hr hK h1 (Nat.lt_succ_self j))
  refine le_antisymm (hA ▸ dimH_mono sdiff_subset) ?_
  have h3 : dimH A ≤ max (dimH (A \ Lv r.W (j+1))) (dimH (Lv r.W (j+1))) := by
    rw [← dimH_union]; exact dimH_mono fun z hz => by
      by_cases h : z ∈ Lv r.W (j+1)
      exacts [.inr h, .inl ⟨hz, h⟩]
  rw [hA] at h3
  exact (le_max_iff.1 h3).resolve_right (not_le.2 h2)

/-- The clauses of the node which hold almost surely, for one path. -/
def Alm (K ρ : ℝ) (a : Radial) : Prop :=
  a.firstCircle false = a.typeLevel false 1 ∧
  dimH (a.firstCircle false) = ENNReal.ofReal (2-8/K) ∧
  dimH (a.typeLevel true 1) = ENNReal.ofReal (circleDimension K ρ 1) ∧
  a.circleBound (bankJ K ρ-1) ∧ ∀ j, 2 ≤ j → j < bankJ K ρ →
    a.originalLevel j = a.typeLevel true j ∧ a.originalDimension K ρ j

section
variable {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0))
include hA hl

theorem mem_level {z : ℂ} (hz : z ∈ r.original) (j : ℕ) : r.path.visits (pt z) = j ↔ (Vis r.W j z ∧ ¬ Vis r.W (j+1) z) := by
  have h := fun k => le_visits_disk hA hl (circle_ne hz.1) k
  rw [← h, ← h]
  constructor
  · intro e; rw [e]; exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self j⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ h1
    have := Order.le_of_lt_add_one (not_le.1 (by push_cast at h2; exact h2))
    exact this

theorem original_eq (j : ℕ) : r.originalLevel j = Lv r.W j \ Lv r.W (j+1) := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    obtain ⟨h1, h2⟩ := (mem_level hA hl hz j).1 h
    exact ⟨⟨hz.1, hz.2, h1⟩, fun h3 => h2 h3.2.2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h2⟩, (mem_level hA hl ⟨h1, h2⟩ j).2 ⟨h3, fun h => h4 ⟨h1, h2, h⟩⟩⟩

omit hA hl in
theorem gap_of_col {t : ℝ≥0} (hI : r.oneGap t ∈ Icc 0 fullTurn) : Col r t ↔ r.oneGap t = 0 ∨ r.oneGap t = fullTurn := by
  constructor
  · intro h
    have h1 : cis (r.oneGap t) = 1 := by
      have h2 : r.V 0 t = r.W t + r.oneGap t := by unfold Radial.oneGap; ring
      unfold Col at h
      rw [h2, cis_mul] at h
      exact mul_left_cancel₀ (cis_ne _) (h.trans (mul_one _).symm)
    by_contra hn
    push Not at hn
    have h2 := N45_1Fin.cis_re (r.oneGap t)
    rw [h1, Complex.one_re] at h2
    have h3 := (Real.cos_eq_one_iff_of_lt_of_lt (by unfold fullTurn at hI; linarith [hI.1, Real.pi_pos])
      (lt_of_le_of_ne hI.2 hn.2)).1 h2.symm
    exact hn.1 h3
  · rintro (h | h)
    · exact congrArg cis (sub_eq_zero.1 h)
    · have : r.V 0 t = r.W t + fullTurn * ((1 : ℤ) : ℝ) := by
        have h : r.V 0 t - r.W t = fullTurn := h
        push_cast; linarith
      unfold Col; rw [this]; exact N45_1Fin.cis_turn _ 1

omit hl in
/-- The first visit of a point with two visits. -/
theorem forced_of (hI : ∀ t, r.oneGap t ∈ Icc 0 fullTurn) (h : Dl K ρ r) {z : ℂ} (hz : z ∈ Lv r.W 2) :
    z ∈ r.firstCircle true ∧ z ∉ r.firstCircle false := by
  obtain ⟨t, -, ht⟩ := hz.2.2
  have hcl : IsClosed {s : ℝ≥0 | r.tip s = z} := isClosed_singleton.preimage hA.tip0
  have hmem : sInf {s : ℝ≥0 | r.tip s = z} ∈ {s : ℝ≥0 | r.tip s = z} := hcl.csInf_mem ⟨_, ht 0⟩ (OrderBot.bddBelow _)
  have hcol : ∀ s, r.tip s = z → r.oneGap s = 0 ∨ r.oneGap s = fullTurn := fun s hs =>
    (gap_of_col (hI s)).1 (h.col s (hs ▸ hz))
  refine ⟨⟨hz.1, hz.2.1, _, hmem, fun s hs h1 => notMem_of_lt_csInf hs (OrderBot.bddBelow _) h1, by simp [hcol _ hmem]⟩, ?_⟩
  rintro ⟨-, -, s, hs, -, h2⟩
  exact absurd (h2.2 (hcol s hs)) (by simp)

theorem alm_of (hr : crit K < ρ) (hK : 4 < K) (h0 : ρ < 0) (hI : ∀ t, r.oneGap t ∈ Icc 0 fullTurn) (h : Dl K ρ r)
    (hM : diskMultiplicity r (bankJ K ρ)) (hf : dimH (r.firstCircle true) = ENNReal.ofReal (forcedDim K ρ))
    (hu : dimH (r.firstCircle false) = ENNReal.ofReal (2-8/K)) : Alm K ρ r := by
  have hJ2 := two_le_J hr hK h0
  have hJ : Lv r.W (bankJ K ρ) = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => by
    have h1 := hM.2 (pt z) ⟨z, hz.1, rfl⟩ fun e => hz.2.1 (OnePoint.coe_injective e)
    have h2 := ((le_visits_disk hA hl (circle_ne hz.1) _).2 hz.2.2).trans h1
    have : bankJ K ρ ≤ bankJ K ρ - 1 := by exact_mod_cast h2
    omega
  have hone : ∀ {b : Bool} {z : ℂ}, z ∈ r.firstCircle b → Vis r.W 1 z := fun {b z} hz => by
    obtain ⟨-, -, t, h2, -⟩ := hz
    exact ⟨fun _ => t, fun i j hij => absurd hij (by omega), fun _ => h2⟩
  have hty : ∀ (b : Bool) (j : ℕ), r.typeLevel b j = r.firstCircle b ∩ (Lv r.W j \ Lv r.W (j+1)) := fun b j => by
    rw [← original_eq hA hl]
    ext z
    exact ⟨fun hz => ⟨hz.1, ⟨hz.1.1, hz.1.2.1⟩, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
  refine ⟨?_, hu, ?_, fun z hz => hM.2 (pt z) ⟨z, hz.1, rfl⟩ fun e => hz.2 (OnePoint.coe_injective e), fun j h1 h2 => ⟨?_, fun hne => ?_⟩⟩
  · rw [hty]
    refine Subset.antisymm (fun z hz => ⟨hz, ⟨hz.1, hz.2.1, hone hz⟩, fun h2 => (forced_of hA hI h h2).2 hz⟩) inter_subset_left
  · have e : r.typeLevel true 1 = r.firstCircle true \ Lv r.W (1+1) := by
      rw [hty]
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, ⟨hz.1.1, hz.1.2.1, hone hz.1⟩, hz.2⟩⟩
    rw [e]
    exact exact_dim hr hK h hJ le_rfl (by omega) (by rw [hf, dim_forced])
  · rw [hty, original_eq hA hl]
    exact (inter_eq_right.2 fun z hz => (forced_of hA hI h (lv_mono h1 hz.1)).1).symm
  · rw [original_eq hA hl] at hne ⊢
    have h3 := h.dim j h1 h2 univ isOpen_univ (by simpa using hne.mono sdiff_subset)
    exact exact_dim hr hK h hJ (by omega) h2 (by simpa using h3)

/-- If the exact level is empty, then so are all higher levels. -/
theorem empty_of (hr : crit K < ρ) (hK : 4 < K) (h : Dl K ρ r) (hJ : Lv r.W (bankJ K ρ) = ∅) {j : ℕ} (h1 : 2 ≤ j) (h2 : j < bankJ K ρ)
    (he : r.originalLevel j = ∅) : Lv r.W j = ∅ := by
  by_contra hne
  have h3 := h.dim j h1 h2 univ isOpen_univ (by simpa using nonempty_iff_ne_empty.2 hne)
  have h4 := exact_dim hr hK h hJ (by omega) h2 (A := Lv r.W j) (by simpa using h3)
  rw [← original_eq hA hl, he, dimH_empty] at h4
  exact (ENNReal.ofReal_pos.2 (dim_pos hr hK (by omega) h2)).ne h4
end

end IGBlueprint.Lib.N56_4Fin
