import IGBlueprint.Lib.N8_4FinDn
import IGBlueprint.Lib.N8_4FinTurn
import IGBlueprint.Lib.N8_4FinSpc

/-!
# Node 8.4: the start of the second pass

`dr_flip`: when the remaining walls have short neutral intervals at the bottom, the flipped walls are
neutral beyond remote points, and the starts of the second passes are related by `Dr`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq passWord_heights sign_ne change_steps passWord_ordered)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {σ : Side}

theorem pass_side {u : Wall} (hu : u.valid) : (passWord k σ u).atSide σ =
    (0, -2 + u.bottom) :: u.steps.map fun m => (σ.sign * m.1, m.2) := by
  unfold passWord
  rw [change_steps hu]
  cases σ <;> rfl

theorem pass_sit {u : Wall} (hu : u.valid) {z : ℝ} :
    z ∈ sit σ (passWord k σ u) ↔ ∃ m ∈ u.steps, z = σ.sign * m.1 := by
  have hv := (valid_iff u).1 hu
  constructor
  · rintro ⟨⟨b, hb⟩, h2⟩
    have h2' : 0 < σ.sign * z := h2
    rw [pass_side hu] at hb
    rcases List.mem_cons.1 hb with h | h
    · rw [show z = 0 from congrArg Prod.fst h] at h2'
      simp at h2'
    · obtain ⟨m, hm, e⟩ := List.mem_map.1 h
      exact ⟨m, hm, (congrArg Prod.fst e).symm⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨m.2, ?_⟩, ?_⟩
    · rw [pass_side hu]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, hm, rfl⟩)
    · show 0 < σ.sign * (σ.sign * m.1)
      rw [ss]
      exact hv.2 m hm

/-- The flip of a wall with a neutral interval at the bottom. -/
theorem flip_ins {α : ℝ} {r : Wall} (hr : r.valid) (h0 : 0 < α) (h : ∀ m ∈ r.steps, α < m.1) :
    (ins0 α r).flip = ⟨r.flip.bottom, r.flip.steps ++ [(α⁻¹, r.bottom)]⟩ ∧
      ∀ m ∈ r.flip.steps, m.1 < α⁻¹ := by
  have hv := ins0_valid hr h0 h
  rw [flip_eq hv, flip_eq hr]
  refine ⟨?_, fun m hm => ?_⟩
  · congr 1
    · rw [top_eq, top_eq]
      simp [ins0]
    · simp [ins0]
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    exact inv_strictAnti₀ h0 (h n (List.mem_reverse.1 hn))

/-- The flip beyond its last step. -/
theorem flip_val {r : Wall} (hr : r.valid) {x : ℝ} (h : ∀ m ∈ r.flip.steps, m.1 ≤ x) :
    r.flip.val x = -r.bottom := by
  rw [val_eq]
  have : (r.flip.steps.map fun m => if m.1 ≤ x then m.2 else 0) = r.flip.steps.map Prod.snd :=
    List.map_congr_left fun m hm => ite_eq_left (h m hm)
  rw [this, flip_eq hr, top_eq]
  simp only [List.map_map, Function.comp_def, List.map_reverse, List.sum_reverse]
  ring

/-- The heights of the flipped wall with a neutral interval. -/
theorem flip_heights {α : ℝ} {r : Wall} (hr : r.valid) (h0 : 0 < α) (h : ∀ m ∈ r.steps, α < m.1) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ q ∉ S,
      (α⁻¹ ≤ σ.sign * q → (passWord k σ (ins0 α r).flip).heights k q = -(σ.sign * lam k)) ∧
      (σ.sign * q < α⁻¹ → (passWord k σ (ins0 α r).flip).heights k q =
        (passWord k σ r.flip).heights k q) := by
  obtain ⟨he, hlt⟩ := flip_ins hr h0 h
  have hv := flip_valid (ins0_valid hr h0 h)
  have hv' := flip_valid hr
  have hf : ∀ l : Marks, {q : ℝ | |q| ∈ l.map Prod.fst}.Finite := fun l => by
    refine ((List.finite_toSet (l.map Prod.fst)).union ((List.finite_toSet (l.map Prod.fst)).preimage
      neg_injective.injOn)).subset fun q hq => ?_
    rcases abs_choice q with e | e
    · left; rw [← e]; exact hq
    · right; show -q ∈ l.map Prod.fst; rw [← e]; exact hq
  refine ⟨insert 0 ({q | |q| ∈ (ins0 α r).flip.steps.map Prod.fst} ∪
    {q | |q| ∈ r.flip.steps.map Prod.fst}), ((hf _).union (hf _)).insert 0, fun q hq => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or, mem_ofPred_eq] at hq
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have g1 := passWord_heights (k := k) (s := σ) hv hq0 fun m hm e => hq1 (List.mem_map.2 ⟨m, hm, e⟩)
  have g2 := passWord_heights (k := k) (s := σ) hv' hq0 fun m hm e => hq2 (List.mem_map.2 ⟨m, hm, e⟩)
  have hval : (ins0 α r).flip.val |q| = r.flip.val |q| + if α⁻¹ ≤ |q| then r.bottom else 0 := by
    rw [he, val_eq, val_eq, List.map_append, List.sum_append]
    simp [add_assoc]
  have hi := inv_pos.2 h0
  constructor
  · intro h1
    have h2 : 0 < σ.sign * q := hi.trans_le h1
    rw [g1.1 h2, hval]
    rw [← abs_of_side h2.le] at h1
    rw [ite_eq_left h1, flip_val hr fun m hm => (hlt m hm).le.trans h1]
    ring
  · intro h1
    rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne σ) hq0) with h2 | h2
    · rw [g1.2 h2, g2.2 h2]
    · rw [← abs_of_side h2.le] at h1
      rw [g1.1 h2, g2.1 h2, hval, ite_eq_right (not_le.2 h1), add_zero]

/-- **The second passes start from related states.** -/
theorem dr_flip (hk : ordinary k) {r : Wall} (hr : r.valid) {T : ℕ → ℝ ≃o ℝ} (hT : Near T) {α : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0)) {rem : ℕ → Wall} (hrem : ∀ᶠ j in atTop, 0 < α j ∧
      (∀ m ∈ (mvU (T j) r).steps, α j < m.1) ∧ rem j = ins0 (α j) (mvU (T j) r)) :
    Dr k σ (-2 - r.bottom) (fun j => ini k σ (rem j).flip) (ini k σ r.flip) := by
  have hv' := flip_valid hr
  have hmv : Mov r fun j => mvU (T j) r := mov_mvU hr hT.1 hT.2 (.of_forall fun _ => rfl)
  obtain ⟨T', hT', hw⟩ := hmv.flip.word k σ
  have hLt : Tendsto (fun j => (α j)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hα, hrem.mono fun j hj => hj.1⟩)
  have hio : (passWord k σ r.flip).ordered := passWord_ordered hv'
  -- the words
  have hH : ∀ᶠ j in atTop, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
      ((α j)⁻¹ ≤ σ.sign * T' j z → (passWord k σ (rem j).flip).heights k (T' j z) = -(σ.sign * lam k)) ∧
      (¬ (α j)⁻¹ ≤ σ.sign * T' j z → (passWord k σ (rem j).flip).heights k (T' j z) =
        (passWord k σ r.flip).heights k z) := by
    filter_upwards [hrem, hw, hT.2, hT'.2] with j ⟨h1, h2, h3⟩ h4 h5 h6
    obtain ⟨S, hS, h7⟩ := flip_heights (k := k) (σ := σ) (mvU_valid h5 hr) h1 h2
    refine ⟨T' j ⁻¹' S, hS.preimage (T' j).injective.injOn, fun z hz => ?_⟩
    have h8 := h7 _ hz
    rw [h4, heights_mv h6, ← h3] at h8
    exact ⟨h8.1, fun h => h8.2 (not_le.1 h)⟩
  have hsit : ∀ᶠ j in atTop, ∀ z, z ∈ sit σ (passWord k σ (rem j).flip) ↔
      z ∈ sit σ (mvW (T' j) (passWord k σ r.flip)) ∨ z = σ.sign * (α j)⁻¹ := by
    filter_upwards [hrem, hw, hT.2] with j ⟨h1, h2, h3⟩ h4 h5 z
    have h6 := mvU_valid h5 hr
    rw [← h4, h3, pass_sit (flip_valid (ins0_valid h6 h1 h2)), pass_sit (flip_valid h6), (flip_ins h6 h1 h2).1]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨m, hm | rfl, rfl⟩
      exacts [.inl ⟨m, hm, rfl⟩, .inr rfl]
    · rintro (⟨m, hm, rfl⟩ | rfl)
      exacts [⟨m, .inl hm, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  have hlt : ∀ᶠ j in atTop, ∀ z ∈ sit σ (mvW (T' j) (passWord k σ r.flip)), σ.sign * z < (α j)⁻¹ := by
    filter_upwards [hrem, hw, hT.2] with j ⟨h1, h2, h3⟩ h4 h5 z hz
    have h6 := mvU_valid h5 hr
    rw [← h4, pass_sit (flip_valid h6)] at hz
    obtain ⟨m, hm, rfl⟩ := hz
    rw [ss]
    exact (flip_ins h6 h1 h2).2 m hm
  have hremv : ∀ᶠ j in atTop, (rem j).valid := by
    filter_upwards [hrem, hT.2] with j ⟨h1, h2, h3⟩ h5
    rw [h3]
    exact ins0_valid (mvU_valid h5 hr) h1 h2
  have hLp : ∀ᶠ j in atTop, 0 < (α j)⁻¹ := hrem.mono fun j hj => inv_pos.2 hj.1
  refine ⟨T', fun j => {r | (α j)⁻¹ ≤ σ.sign * r}, fun j => (α j)⁻¹,
    ⟨tendsto_const_nhds, (CC.const continuousOn_id).congr (.of_forall fun j => ch_ini _) (ch_ini _),
      hT'.1, fun j => isClosed_le continuous_const (continuous_const.mul continuous_id), hH, ?_, ?_, ?_, ?_⟩,
    ⟨.of_forall fun _ => rfl, hLt, ?_, ?_⟩⟩
  · filter_upwards [hsit, hT'.2] with j h1 h2 z hz
    show T' j z ∈ sit σ (passWord k σ (rem j).flip) ↔ z ∈ sit σ (passWord k σ r.flip)
    rw [h1, sit_mv h2, (T' j).injective.mem_set_image]
    refine or_iff_left fun e => hz ?_
    show _ ≤ σ.sign * T' j z
    rw [e, ss]
  · filter_upwards [hH, hremv, hT'.2, hLp] with j ⟨S, hS, h1⟩ h2 h3 h4
    show (passWord k σ (rem j).flip).ready ↔ (passWord k σ r.flip).ready
    refine ready_move hk hio (passWord_ordered (flip_valid h2)) h3 ?_
    have h5 : ∀ᶠ z in 𝓝 (0 : ℝ), σ.sign * T' j z < (α j)⁻¹ := by
      have h6 : Tendsto (fun z => σ.sign * T' j z) (𝓝 0) (𝓝 (σ.sign * T' j 0)) :=
        (continuous_const.mul (T' j).continuous).tendsto 0
      rw [h3, mul_zero] at h6
      exact h6.eventually (gt_mem_nhds h4)
    filter_upwards [off_finite hS 0, h5] with z h6 h7 h8
    exact (h1 z (h6 h8)).2 (not_le.2 h7)
  · intro _
    filter_upwards [hT'.2, hLp] with j h1 h2
    refine ⟨h1, fun h => ?_⟩
    have h : (α j)⁻¹ ≤ σ.sign * 0 := h
    rw [mul_zero] at h
    linarith
  · intro p
    filter_upwards [hLt.eventually_gt_atTop p] with j h1 r hr' _
    exact h1.trans_le hr'
  · filter_upwards [hsit, hlt] with j h1 h2 m hm
    have hm' : m ∈ sit σ (passWord k σ (rem j).flip) := hm
    rcases (h1 m).1 hm' with h | rfl
    · exact (h2 m h).le
    · rw [ss]
  · have h1 : ∀ m ∈ r.flip.steps, ∀ᶠ z : ℝ in atTop, m.1 < z := fun m _ => eventually_gt_atTop _
    filter_upwards [(List.finite_toSet r.flip.steps).eventually_all.2 h1, eventually_gt_atTop 0] with z h2 h3
    show (passWord k σ r.flip).heights k (σ.sign * z) = _
    have h4 : 0 < σ.sign * (σ.sign * z) := by rw [ss]; exact h3
    have h5 : |σ.sign * z| = z := by rw [abs_of_side h4.le, ss]
    rw [(passWord_heights (k := k) (s := σ) hv' (fun e => by rw [e] at h4; simp at h4) (by
      rw [h5]; exact fun m hm => (h2 m hm).ne)).1 h4, h5, flip_val hr fun m hm => (h2 m hm).le]
    ring

end IGBlueprint.Lib.N8_4Fin
