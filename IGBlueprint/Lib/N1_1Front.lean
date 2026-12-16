import IGBlueprint.Lib.N1_1Mark
import InteractingSLE.Spec.Sec4.Aux25Real
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Foundations.Loewner.YuanShift

/-!
# Node 1.1, step 3: the alive frontier is a visit (IG.tex 268-283)

"Let `m_t` be the maximum of `x` and the nonnegative real visits through `t`." For a continuous
Loewner trace `η` of `w`, the alive frontier `front w x u` (the infimum of the points `y > x` alive at
`u`) is either `x` or a real point of `η([0, u])` (`front_mem_trace`):

* the frontier point `y₀ > x` is not alive at `u` (`alive_sub`: alive points form an open set);
* so the mark started at `y₀` meets the driver at a first time `τ ≤ u`, with no excess before
  (`y₀` is alive before `τ`);
* Leo's `exists_tip_real_of_collision_right` makes the tip `η(τ)` a real point `≥ y₀`, and a real
  point `> y₀` is alive at `u`, hence not on `η([0, u])` (`ofReal_not_mem_image_of_isForwardSol`).

For the stage of a good chord the real points of the trace lie on the null real trace of the
chord, so the frontier has a null range (`volume_front_stageE`), and the mark of the stage solves
`V = x + ∫ 2/(V − W)` (`mark_fields_stageE`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
  InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

section Flow

variable {w : ℝ → ℝ} (hw : Continuous w)
include hw

/-- **Alive points form an open set**: an alive point can be moved down a little. -/
theorem alive_sub {y t : ℝ} (ht : 0 ≤ t) (h : Alive w y t) : ∃ δ > 0, Alive w (y - δ) t := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨c, hc, hcX⟩ := hX.exists_pos_le ht
  set ε := c / 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have heq := hX.eqOn_regFlow hw hε0 ht fun s hs => by linarith [hcX s hs]
  set E := Real.exp (2 / ε ^ 2 * t) with hEdef
  have hE : 0 < E := Real.exp_pos _
  refine ⟨ε / (2 * E), by positivity, ⟨_, isPosSol_regFlow hw hε0 fun s hs => ?_⟩⟩
  have h1 := abs_regFlow_sub_le hw hε0 y (y - ε / (2 * E)) hs.1
  rw [heq hs] at h1
  have h2 : |y - ε / (2 * E) - y| = ε / (2 * E) := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
  rw [h2] at h1
  have hEs : Real.exp (2 / ε ^ 2 * s) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have h3 : ε / (2 * E) * Real.exp (2 / ε ^ 2 * s) ≤ ε / 2 := by
    calc ε / (2 * E) * Real.exp (2 / ε ^ 2 * s) ≤ ε / (2 * E) * E := by gcongr
      _ = ε / 2 := by field_simp
  have h4 := (abs_le.1 (h1.trans h3)).1
  have := hcX s hs
  linarith

/-- The frontier point beyond the mark is not alive. -/
theorem not_alive_front {x u : ℝ} (hu : 0 ≤ u) (hxf : x < front w x u) :
    ¬ Alive w (front w x u) u := by
  intro h
  obtain ⟨δ, hδ, hal⟩ := alive_sub hw hu h
  set δ' := min δ ((front w x u - x) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have h1 : Alive w (front w x u - δ') u := hal.of_le hw (by linarith [min_le_left δ ((front w x u - x) / 2)]) hu
  have h2 : x < front w x u - δ' := by linarith [min_le_right δ ((front w x u - x) / 2)]
  have := front_le h2 h1
  linarith

/-- A point whose mark stays away from the driver on `[0, s]` is alive at `s`. -/
theorem alive_of_gap {y s : ℝ} (hs : 0 ≤ s) (hy : w 0 < y)
    (hgap : ∀ r ∈ Icc 0 s, rightImg w y r ≠ w r) : Alive w y s := by
  have hc : ContinuousOn (fun r => rightImg w y r - w r) (Icc 0 s) :=
    ((continuousOn_rightImg hw y).mono Icc_subset_Ici_self).sub hw.continuousOn
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs) hc
  have hpos : 0 < rightImg w y r₀ - w r₀ :=
    sub_pos.2 (lt_of_le_of_ne (le_rightImg hw y hr₀.1) (Ne.symm (hgap r₀ hr₀)))
  refine (alive_zero_iff.2 (by linarith)).of_forall_le_cflow hw le_rfl hpos fun r hr hal => ?_
  have h1 := rightImg_eq_gImg hw hr.1 hal
  have h2 := hmin hr
  simp only [mem_setOf_eq] at h2
  simp only [gImg] at h1
  linarith

/-- **No excess before the first contact.** -/
theorem rightImg_eq_before {y τ : ℝ} (hτ : 0 ≤ τ) (hy : w 0 < y) (hy0 : 0 ≤ y) (hw0 : w 0 = 0)
    (hgap : ∀ r ∈ Ico 0 τ, rightImg w y r ≠ w r) {r : ℝ} (hr : r ∈ Icc 0 τ) :
    rightImg w y r = y + ∫ s in (0 : ℝ)..r, 2 / (rightImg w y s - w s) := by
  have hlt : ∀ r ∈ Ico 0 τ,
      rightImg w y r = y + ∫ s in (0 : ℝ)..r, 2 / (rightImg w y s - w s) := by
    intro r hr
    have hal := alive_of_gap hw hr.1 hy fun s hs => hgap s ⟨hs.1, hs.2.trans_lt hr.2⟩
    rw [rightImg_eq_gImg hw hr.1 hal, hal.gImg_eq hw ⟨hr.1, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1] at hs
    have h1 := rightImg_eq_gImg hw hs.1 (hal.mono hs.2)
    simp only [gImg] at h1
    show 2 / cflow w y s = 2 / (rightImg w y s - w s)
    rw [h1]
    ring_nf
  rcases hr.2.lt_or_eq with h | h
  · exact hlt r ⟨hr.1, h⟩
  · subst h
    rcases hτ.lt_or_eq with hτ0 | hτ0
    · have hF : ContinuousOn (fun r => rightImg w y r -
          ∫ s in (0 : ℝ)..r, 2 / (rightImg w y s - w s)) (Icc 0 r) := by
        have h := intervalIntegral.continuousOn_primitive_interval'
          (gap_intervalIntegrable hw y le_rfl hτ) (left_mem_uIcc (a := (0 : ℝ)) (b := r))
        rw [uIcc_of_le hτ] at h
        exact ((continuousOn_rightImg hw y).mono Icc_subset_Ici_self).sub h
      have hlim : Tendsto (fun r => rightImg w y r -
          ∫ s in (0 : ℝ)..r, 2 / (rightImg w y s - w s)) (𝓝[<] r)
          (𝓝 (rightImg w y r - ∫ s in (0 : ℝ)..r, 2 / (rightImg w y s - w s))) :=
        ((hF r ⟨hτ, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLT hτ0)).tendsto
      have hconst : ∀ᶠ s in 𝓝[<] r, rightImg w y s -
          ∫ u in (0 : ℝ)..s, 2 / (rightImg w y u - w u) = y := by
        filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
        rw [hlt s ⟨hs.1.le, hs.2⟩]
        ring
      have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun s hs => hs.symm))
      linarith
    · subst hτ0
      simp only [intervalIntegral.integral_same, add_zero]
      exact rightImg_zero hw hw0 hy0

/-- **The frontier beyond the mark is a real point of the trace.** -/
theorem front_mem_trace (hw0 : w 0 = 0) {η : ℝ → ℂ} (hη : IsLoewnerTrace w η) {x u : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hxf : x < front w x u) :
    ∃ τ ∈ Icc 0 u, η τ = (front w x u : ℂ) := by
  set y₀ := front w x u with hy₀
  have hy₀0 : 0 < y₀ := hx.trans_lt hxf
  have hwy : w 0 < y₀ := by rw [hw0]; exact hy₀0
  set U : ℝ → ℝ := fun s => rightImg w y₀ s - w s with hU
  have hUc : ContinuousOn U (Icc 0 u) :=
    ((continuousOn_rightImg hw y₀).mono Icc_subset_Ici_self).sub hw.continuousOn
  -- a contact on `[0, u]`
  set Z := {s | s ∈ Icc 0 u ∧ U s = 0} with hZ
  have hZne : Z.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hal := alive_of_gap hw hu hwy fun r hr h => by
      have : r ∈ Z := ⟨hr, by simp only [hU, h, sub_self]⟩
      rw [hne] at this
      exact this
    exact not_alive_front hw hu hxf hal
  have hZc : IsClosed Z := by
    have := hUc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    simpa [hZ, Set.preimage, Set.inter_def] using this
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf Z with hτdef
  have hτZ : τ ∈ Z := hZc.csInf_mem hZne hZb
  have hτ0 : 0 ≤ τ := hτZ.1.1
  have hgap : ∀ r ∈ Ico 0 τ, rightImg w y₀ r ≠ w r := fun r hr h => by
    have : τ ≤ r := csInf_le hZb ⟨⟨hr.1, hr.2.le.trans hτZ.1.2⟩, by simp only [hU, h, sub_self]⟩
    linarith [hr.2]
  -- the tip at the contact
  have hηLT := CfNoReturn.isLoewnerTraceLT_of_isLoewnerTrace hη (τ + 1)
  have hueq : ∀ s₁ ∈ Icc (0 : ℝ) τ, ∀ s₂ ∈ Icc (0 : ℝ) τ, s₁ ≤ s₂ →
      U s₂ - U s₁ = -(w s₂ - w s₁) + ∫ s in s₁..s₂, 2 / U s := by
    intro s₁ hs₁ s₂ hs₂ h12
    have e1 := rightImg_eq_before hw hτ0 hwy hy₀0.le hw0 hgap hs₁
    have e2 := rightImg_eq_before hw hτ0 hwy hy₀0.le hw0 hgap hs₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (gap_intervalIntegrable hw y₀ le_rfl hs₁.1) (gap_intervalIntegrable hw y₀ hs₁.1 h12)
    simp only [hU]
    linarith
  have hnull : volume {s | s ∈ Icc (0 : ℝ) τ ∧ U s = 0} = 0 := by
    refine measure_mono_null ?_ (volume_rightImg_eq_zero hw y₀)
    intro s hs
    exact ⟨hs.1.1, sub_eq_zero.1 hs.2⟩
  obtain ⟨x₁, hx₁, hux₁, -⟩ := hηLT.exists_tip_real_of_collision_right hw hw0 hτ0
    (by linarith) (hUc.mono (Icc_subset_Icc_right hτZ.1.2))
    (fun s hs => sub_nonneg.2 (le_rightImg hw y₀ hs.1)) hueq
    (gap_intervalIntegrable hw y₀ le_rfl hτ0) hnull hτZ.2
  have hU0 : U 0 = y₀ := by simp only [hU, rightImg_zero hw hw0 hy₀0.le, hw0, sub_zero]
  rw [hU0] at hux₁
  refine ⟨τ, hτZ.1, ?_⟩
  rw [hx₁]
  congr 1
  refine le_antisymm (not_lt.1 fun hlt => ?_) hux₁
  obtain ⟨-, hal⟩ := alive_of_front_lt hw (x := x) hu hlt
  have hfs := WangWu.isForwardSol_of_alive hw hal
  have hηLT' := CfNoReturn.isLoewnerTraceLT_of_isLoewnerTrace hη (u + 1)
  exact absurd (⟨τ, hτZ.1, hx₁⟩ : (x₁ : ℂ) ∈ η '' Icc 0 u)
    (hηLT'.ofReal_not_mem_image_of_isForwardSol hw hw0 hu (by linarith) hfs)

end Flow

/-! ### The stage of a good chord -/

/-- A real point of the capacity trace of a chord is on its real trace. -/
theorem mem_realTrace_of_capTrace {c : Curve} (hg : Good c) {s : ℝ≥0} {y : ℝ}
    (h : capTrace (cf c) s = (y : ℂ)) : y ∈ c.realTrace := by
  have hs := stretch_mem (capInv_nonneg (cf c) s)
  have e := pt_value_run hg.2.2 hs
  show realPt y ∈ c.run '' unitInterval
  refine ⟨_, ⟨hs.1, hs.2.le⟩, ?_⟩
  rw [← e]
  show pt (cf c (capInv (cf c) s)) = pt (y : ℂ)
  rw [← h]
  rfl

/-- **The alive frontier of the stage driver has a null range.** -/
theorem volume_front_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hg : Good c)
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) {x : ℝ} (hx : 0 ≤ x) (T : ℝ) :
    volume (front (wR (WE E c)) x '' Icc 0 T) = 0 := by
  have hw : Continuous (wR (WE E c)) := (continuous_WE E c).comp continuous_real_toNNReal
  have hw0 : wR (WE E c) 0 = 0 := by simp [wR, WE_zero hcE hd hL]
  have hgen : IsGeneratingTrace (WE E c) ⊤ (capTrace (cf c)) := by
    rw [WE_eq hcE hd hL]
    exact Sec7.R7Aux131.isGeneratingTrace_top_of_capLife_eq_top hd hL
  have hη := isLoewnerTrace_of_isGeneratingTrace hgen
  refine measure_mono_null (t := insert x c.realTrace) ?_
    (measure_union_null (measure_singleton x) hg.2.1)
  rintro _ ⟨u, hu, rfl⟩
  rcases (le_front hw x hu.1).lt_or_eq with hlt | heq
  · right
    obtain ⟨τ, -, hτ⟩ := front_mem_trace hw hw0 hη hx hu.1 hlt
    exact mem_realTrace_of_capTrace hg hτ
  · left
    exact heq.symm

/-- **The mark of the stage of a good chord** solves `V = x + ∫ 2/(V − W)`, with the other mark
fields of `OneRightPath`. -/
theorem mark_fields_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hg : Good c)
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) {x : ℝ} (hx : 0 ≤ x) :
    let W := WE E c
    let V : ℝ≥0 → ℝ := VE E x c
    Continuous V ∧ V 0 = x ∧ (∀ t, W t ≤ V t) ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => (V s.toNNReal - W s.toNNReal)⁻¹) volume 0 t) ∧
      (∀ t : ℝ≥0, V t = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal)) ∧
      volume {s : ℝ | 0 ≤ s ∧ W s.toNNReal = V s.toNNReal} = 0 :=
  mark_fields (continuous_WE E c) (WE_zero hcE hd hL) hx fun T _ =>
    volume_front_stageE hcE hg hd hL hx T

end IGBlueprint.Lib.N1_1
