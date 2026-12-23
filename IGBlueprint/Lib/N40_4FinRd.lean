import IGBlueprint.Lib.N40_4FinEnd

/-!
# Node 40.4: a Borel description of the contacts of two lines

`Rd ψ`: the pairs of coded rays whose lines have a common point `z` with `ψ z ≤ 0`, read at rational times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

/-- The logarithm of the tip at the time `t`, read in a Borel way. -/
def tl (t : ℝ) : PlaneRay → ℂ := Classical.choose (N29_2.exists_measurable_tipLog_at t)

theorem measurable_tl (t : ℝ) : Measurable (tl t) := (Classical.choose_spec (N29_2.exists_measurable_tipLog_at t)).1

theorem tl_eq {e : PlaneRay} (h : Fine e) (t : ℝ) : tl t e = e.tipLog t :=
  (Classical.choose_spec (N29_2.exists_measurable_tipLog_at t)).2 e h.gen (h.ne t)

/-- Contacts with `ψ ≤ 0`, read at rational times. -/
def Rd (ψ : ℂ → ℝ) : Set (RayPath × RayPath) :=
  {z | ∃ N : ℕ, ∀ m : ℕ, ∃ q : ℚ × ℚ, (|(q.1 : ℝ)| ≤ N ∧ |(q.2 : ℝ)| ≤ N) ∧
    ‖tl q.2 (rayDecode z.2) - tl q.1 (rayDecode z.1)‖ < 1 / ((m : ℝ) + 1) ∧ ψ (tl q.1 (rayDecode z.1)) < 1 / ((m : ℝ) + 1)}

theorem measurable_Rd {ψ : ℂ → ℝ} (hψ : Continuous ψ) : MeasurableSet (Rd ψ) := by
  have hd := N22_1Fin.measurable_rayDecode
  refine measurableSet_setOfPred.2 (.exists fun N => .forall fun m => .exists fun q => measurable_const.and (.and ?_ ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_lt ((((measurable_tl q.2).comp (hd.comp measurable_snd)).sub
      ((measurable_tl q.1).comp (hd.comp measurable_fst))).norm) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt (hψ.measurable.comp ((measurable_tl q.1).comp (hd.comp measurable_fst)))
      measurable_const)

theorem rat_near {x : ℝ} {N : ℕ} (hx : |x| < (N : ℝ)) {P : ℝ → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ q : ℚ, |(q : ℝ)| ≤ N ∧ P q := by
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, |y| < (N : ℝ) := (continuous_abs.tendsto x).eventually (gt_mem_nhds hx)
  obtain ⟨q, h2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (s := interior {y : ℝ | |y| < (N : ℝ) ∧ P y}) isOpen_interior
    ⟨x, mem_interior_iff_mem_nhds.2 (h1.and hP)⟩
  exact ⟨q, (interior_subset h2).1.le, (interior_subset h2).2⟩

/-- **For good rays `Rd ψ` says that the lines have a common point with `ψ ≤ 0`.** -/
theorem mem_Rd {ψ : ℂ → ℝ} (hψ : Continuous ψ) {z : RayPath × RayPath} (ha : Fine (rayDecode z.1)) (hb : Fine (rayDecode z.2)) :
    z ∈ Rd ψ ↔ ∃ s u : ℝ, (rayDecode z.2).tipLog u = (rayDecode z.1).tipLog s ∧ ψ ((rayDecode z.1).tipLog s) ≤ 0 := by
  set A := (rayDecode z.1).tipLog with hA
  set B := (rayDecode z.2).tipLog with hB
  have hAc : Continuous A := ha.cont
  have hBc : Continuous B := hb.cont
  constructor
  · rintro ⟨N, h⟩
    set f : ℝ × ℝ → ℝ := fun q => max ‖B q.2 - A q.1‖ (ψ (A q.1)) with hf
    have hfc : Continuous f := by fun_prop
    have hK : IsCompact (Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N) := isCompact_Icc.prod isCompact_Icc
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    obtain ⟨⟨s, u⟩, -, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), ⟨by constructor <;> simp, by constructor <;> simp⟩⟩ hfc.continuousOn
    have h0 : f (s, u) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := h m
      rw [tl_eq ha, tl_eq hb] at h3
      rw [tl_eq ha] at h4
      have h5 : f (s, u) ≤ f ((q.1 : ℝ), (q.2 : ℝ)) := hmin (mk_mem_prod (abs_le.1 h1) (abs_le.1 h2))
      have h6 : f ((q.1 : ℝ), (q.2 : ℝ)) < 1 / ((m : ℝ) + 1) := max_lt h3 h4
      linarith
    have h1 := (le_max_left _ _).trans h0
    exact ⟨s, u, sub_eq_zero.1 (norm_le_zero_iff.1 h1), (le_max_right _ _).trans h0⟩
  · rintro ⟨s, u, h1, h2⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max |s| |u|)
    refine ⟨N, fun m => ?_⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have e1 : ∀ᶠ y in 𝓝 s, ‖A y - A s‖ < 1 / ((m : ℝ) + 1) / 2 ∧ ψ (A y) < 1 / ((m : ℝ) + 1) := by
      refine (((hAc.sub (continuous_const (y := A s))).norm.tendsto s).eventually (gt_mem_nhds (by simp only [Pi.sub_apply, sub_self, norm_zero]; positivity))).and
        (((hψ.comp hAc).tendsto s).eventually (gt_mem_nhds (h2.trans_lt hm)))
    have e2 : ∀ᶠ y in 𝓝 u, ‖B y - B u‖ < 1 / ((m : ℝ) + 1) / 2 :=
      ((hBc.sub (continuous_const (y := B u))).norm.tendsto u).eventually (gt_mem_nhds (by simp only [Pi.sub_apply, sub_self, norm_zero]; positivity))
    obtain ⟨q, q1, q2⟩ := rat_near ((le_max_left _ _).trans_lt hN) e1
    obtain ⟨r, r1, r2⟩ := rat_near ((le_max_right _ _).trans_lt hN) e2
    refine ⟨(q, r), ⟨q1, r1⟩, ?_, ?_⟩
    · rw [tl_eq ha, tl_eq hb]
      calc ‖B r - A q‖ = ‖(B r - B u) - (A q - A s)‖ := by rw [h1]; congr 1; ring
        _ ≤ ‖B r - B u‖ + ‖A q - A s‖ := norm_sub_le _ _
        _ < _ := by linarith [q2.1]
    · rw [tl_eq ha]; exact q2.2

end IGBlueprint.Lib.N40_4Fin
