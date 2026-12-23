import IGBlueprint.Lib.Stm31_5
import IGBlueprint.Lib.N31_5FinDefs

/-!
# Node 31.5: the steps for short secants, and the frozen statement from them

The frozen secant argument of a passage contains `expTurn`, which is a continuous argument only for short secants: it
jumps by a whole turn when a secant of the logarithmic path is long. So the step `Turn` of `N31_5FinDefs`, which speaks of all
secants of a common arc, is not the right one. `TurnNear` is the same statement for the secants near each visit, with one
constant for the arc. `CommonNear` is the step `Common` with the two visits in a given neighbourhood of the visit `i`.
`n31_5_of_near`: the frozen statement from the steps in this form. The other three steps are not changed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- Step 1. The short secants of the two rays along the common arc differ by one constant. -/
def TurnNear : Prop :=
  ∀ {U U' : Window} {z z' : ℂ} {γ γ' : Ray} (k θ θ' : ℝ), Fine (around U z) γ → Fine (around U' z') γ' →
    let a := Passage.ray U z γ k θ
    let b := Passage.ray U' z' γ' k θ'
    ∀ s t u v, a.along b s t u v → ∃ n : ℤ, ∀ i ∈ Ioo s t, ∃ N ∈ 𝓝 i, ∀ i₁ ∈ N, ∀ i₂ ∈ N, i₁ ∈ Ioo s t → i₂ ∈ Ioo s t →
      ∀ j₁ ∈ uIoo u v, ∀ j₂ ∈ uIoo u v, i₁ < i₂ → a.pos i₁ = b.pos j₁ → a.pos i₂ = b.pos j₂ →
      a.arg i₁ i₂ - b.arg (min j₁ j₂) (max j₁ j₂) = if u < v then n * fullTurn else n * fullTurn - π

/-- Step 5. At a common isolated visit the two fields are read through one chart, near this visit. -/
def CommonNear : Prop :=
  ∀ {U U' : Window} {z z' : ℂ} {γ γ' : Ray} {h : Fld U} {h' : Fld U'} (k θ θ' : ℝ),
    Readable k U z θ h γ → Readable k U' z' θ' h' γ' →
    let a := Passage.ray U z γ k θ
    let b := Passage.ray U' z' γ' k θ'
    let V := U ⊓ U'
    ∀ s t u v, a.along b s t u v → ∀ i ∈ Ioo s t, ∀ j ∈ uIoo u v, a.pos i = b.pos j →
      (∃ q : ℚ, (q : ℝ) ∈ a.I ∧ i < q ∧ a.isolatedIn (a.I ∩ Iic (q : ℝ)) i) →
      (∃ q : ℚ, (q : ℝ) ∈ b.I ∧ j < q ∧ b.isolatedIn (b.I ∩ Iic (q : ℝ)) j) →
      ∀ (e : Side) (F : Flattening), F.straight a i → ∀ R : ℝ, 0 < R → incidentSide F e R ⊆ points V →
        ∀ y : ℝ, Represents (restrictField V h - restrictField V h') (incidentSide F e R) (fun _ => y) →
        ∀ N ∈ 𝓝 i, ∃ i₁ ∈ N, ∃ i₂ ∈ N, i₁ ∈ Ioo s t ∧ i₂ ∈ Ioo s t ∧ ∃ j₁ ∈ uIoo u v, ∃ j₂ ∈ uIoo u v,
          i₁ < i₂ ∧ a.pos i₁ = b.pos j₁ ∧ a.pos i₂ = b.pos j₂ ∧
          y = straightValue k e a.offset (a.arg i₁ i₂) -
            straightValue k (if u < v then e else e.opp) b.offset (b.arg (min j₁ j₂) (max j₁ j₂))

/-- **The frozen statement from the steps.** -/
theorem n31_5_of_near (h1 : TurnNear) (h2 : Dense) (h3 : Share) (h4 : ReadAll) (h5 : CommonNear) :
    IGBlueprint.Lib.Stm.n31_5 := by
  intro Ω _ P hp k θ φ hk b c z w h g a f hs₁ hs₂
  filter_upwards [h4 P k θ hk b z h a hs₁, h4 P k φ hk c w g f hs₂] with x r₁ r₂
  intro A B V F
  have key : A.bankDeltas B F k θ φ := by
    intro s t u v hal
    obtain ⟨n, hn⟩ := h1 k θ φ r₁.1 r₂.1 s t u v hal
    have hval : ∀ i ∈ Ioo s t, ∃ N ∈ 𝓝 i, ∀ (e : Side) (i₁ i₂ j₁ j₂ : ℝ), i₁ ∈ N → i₂ ∈ N → i₁ ∈ Ioo s t → i₂ ∈ Ioo s t →
        j₁ ∈ uIoo u v → j₂ ∈ uIoo u v → i₁ < i₂ → A.pos i₁ = B.pos j₁ → A.pos i₂ = B.pos j₂ →
        straightValue k e A.offset (A.arg i₁ i₂) -
          straightValue k (if u < v then e else e.opp) B.offset (B.arg (min j₁ j₂) (max j₁ j₂)) =
          interfaceValue k (chi k * (φ - θ) + n * period k) (u < v) e := by
      intro i hi
      obtain ⟨N, hN, hn'⟩ := hn i hi
      refine ⟨N, hN, fun e i₁ i₂ j₁ j₂ n1 n2 m1 m2 m3 m4 h12 e1 e2 => ?_⟩
      rw [show A.offset = -θ * chi k from offset_ray _ _ _ _ _,
        show B.offset = -φ * chi k from offset_ray _ _ _ _ _]
      exact value_diff (hn' i₁ n1 i₂ n2 m1 m2 j₁ m3 j₂ m4 h12 e1 e2)
    refine ⟨n, ?_⟩
    intro c' i hi j hj hij e e' d
    have he' : e' = if u < v then e else e.opp := by simp only [e']
    refine ⟨?_, ?_⟩
    · obtain ⟨N, hN, hv⟩ := hval i hi
      have h6 : ∀ᶠ q : ℝ × ℝ in 𝓝 (i, j), q.1 ∈ N := continuous_fst.continuousAt.eventually hN
      filter_upwards [h6] with q q0 q1 q2 q3 q4
      rw [he']
      exact hv e i q.1 j q.2 (mem_of_mem_nhds hN) q0 hi ⟨hi.1.trans q1, q2⟩ hj q3 q1 hij q4
    intro G hG R hR hsub y hy
    obtain ⟨hl, h0, N, hN, hm, hr⟩ := hG
    have hacont : ContinuousAt A.pos i :=
      N27_3Fin.localArc_continuousAt (r₁.1.isPath.arc i (hal.2.2.1 (Ioo_subset_Icc_self hi)))
    have hN' : N ∩ {t | ‖G.F (A.pos t)‖ < R / 2} ∈ 𝓝 i := by
      refine inter_mem hN ?_
      have h6 : ContinuousAt (fun t => ‖G.F (A.pos t)‖) i :=
        (G.F.continuous.continuousAt.comp hacont).norm
      refine h6.eventually (gt_mem_nhds ?_)
      show ‖G.F (A.pos i)‖ < R / 2
      rw [h0, norm_zero]; linarith
    obtain ⟨i', hi', hi's, hNi, j', hj', hpos, hq, hq'⟩ := h2 k θ φ r₁.1 r₂.1 s t u v hal i hi _ hN'
    have hst := slide_straight (F := G) (a := A) (i := i') hl (mem_of_superset hNi inter_subset_left) hm hr
    have hsub' : incidentSide (slide G (G.F (A.pos i')).re) e (R / 2) ⊆ incidentSide G e R := by
      rintro v' ⟨hv1, hv2⟩
      rw [slide_apply] at hv1 hv2
      refine ⟨?_, by simpa using hv2⟩
      have h7 : ‖((G.F (A.pos i')).re : ℂ)‖ < R / 2 := by
        rw [Complex.norm_real]
        exact (Complex.abs_re_le_norm _).trans_lt hi'.2
      calc ‖G.F v'‖ = ‖(G.F v' - ((G.F (A.pos i')).re : ℂ)) + ((G.F (A.pos i')).re : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < R := by linarith
    obtain ⟨M, hM, hv⟩ := hval i' hi's
    obtain ⟨i₁, n1, i₂, n2, m1, m2, j₁, m3, j₂, m4, h12, e1, e2, hy'⟩ := h5 k θ φ r₁ r₂ s t u v hal i' hi's j' hj' hpos
      hq hq' e _ hst (R / 2) (by linarith) (hsub'.trans hsub) y (fun ψ hψ => hy ψ (hψ.trans hsub')) M hM
    rw [hy']
    exact hv e i₁ i₂ j₁ j₂ n1 n2 m1 m2 m3 m4 h12 e1 e2
  refine ⟨key, fun hF hdiff hsh => ?_⟩
  obtain ⟨s, t, u, v, hal, i, hi, j, hj, hij⟩ := h3 k θ φ r₁.1 r₂.1 hsh
  obtain ⟨n, hn⟩ := key s t u v hal
  have hil : A.localArc i := r₁.1.isPath.arc i (hal.2.2.1 (Ioo_subset_Icc_self hi))
  obtain ⟨G, hG⟩ := N27_3Fin.exists_straight hil
  have hV : A.pos i ∈ points V := by
    refine ⟨N27_3K13.ray_inside r₁.1 (hal.2.2.1 (Ioo_subset_Icc_self hi)), ?_⟩
    show A.pos i ∈ points c.U
    rw [hij]
    exact N27_3K13.ray_inside r₂.1 (hal.2.2.2.1 ⟨hj.1.le, hj.2.le⟩)
  obtain ⟨R, hR, hsub⟩ : ∃ R : ℝ, 0 < R ∧ ∀ e, incidentSide G e R ⊆ points V := by
    have h6 : {v | G.F.symm v ∈ points V} ∈ 𝓝 (0 : ℂ) := by
      refine (V.isOpen.preimage G.F.symm.continuous).mem_nhds ?_
      show G.F.symm 0 ∈ points V
      rw [← hG.2.1, G.F.symm_apply_apply]; exact hV
    obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.1 h6
    refine ⟨R, hR, fun e v' hv => ?_⟩
    have := hb (mem_ball_zero_iff.2 hv.1)
    rwa [mem_ofPred_eq, G.F.symm_apply_apply] at this
  have hzero : ∀ e : Side, 0 = interfaceValue k (chi k * (φ - θ) + n * period k) (u < v) e := fun e =>
    (hn i hi j hj hij e).2 G hG R hR (hsub e) 0 fun ψ _ => by rw [hF]; simp
  have hχ : 0 < chi k := chi_pos hk
  by_cases huv : u < v
  · have h6 := hzero .left
    rw [interfaceValue, ite_eq_left huv] at h6
    refine hdiff ⟨-n, ?_⟩
    have h7 : chi k * (φ - θ + n * fullTurn) = 0 := by rw [h6]; unfold period fullTurn; ring
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd h8 hχ.ne'
    · push_cast; linarith
  · have h6 := hzero .left
    have h7 := hzero .right
    rw [interfaceValue, ite_eq_right huv] at h6 h7
    simp only [Side.select, reduceCtorEq, ite_true, ite_false] at h6 h7
    linarith [four_lam hk]

end IGBlueprint.Lib.N31_5Fin
