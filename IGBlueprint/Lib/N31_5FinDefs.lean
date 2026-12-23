import IGBlueprint.Lib.Stm31_5
import IGBlueprint.S31BanksData
import IGBlueprint.Lib.N27_5FinHRChart
import IGBlueprint.Lib.N27_5FinHRBank
import IGBlueprint.Lib.N27_1FinDsD
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.N27_3K13

/-!
# Node 31.5: the steps, and the frozen statement from them

`Turn`, `Dense`, `Share`: facts on two rays which run along a common arc (no probability).
`ReadAll`: almost surely, at an isolated visit before a rational live time, the field of the ray has the height
of the bank through each canonical chart of a rational disc which is flat over the bank.
`Common`: at a common isolated visit the two fields are read through one canonical chart, so a constant value of the
difference of the fields on one side is the difference of the two heights.
`n31_5_of_steps`: the frozen statement from these five steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N27_1Fin (Bank Reads FlatAt)
open IGBlueprint.Lib.N27_3Fin (DiskMap Mb)
open IGBlueprint.Lib.N27_5FinHR (Pq Val)
open IGBlueprint.Lib.N30_2Fin (cell)
open IGBlueprint.Lib.N24_3Fin (E)

/-! ### Two rays along a common arc -/

/-- Step 1. The secants of the two rays along the common arc differ by one constant. -/
def Turn : Prop :=
  ∀ {U U' : Window} {z z' : ℂ} {γ γ' : Ray} (k θ θ' : ℝ), Fine (around U z) γ → Fine (around U' z') γ' →
    let a := Passage.ray U z γ k θ
    let b := Passage.ray U' z' γ' k θ'
    ∀ s t u v, a.along b s t u v → ∃ n : ℤ, ∀ i₁ ∈ Ioo s t, ∀ i₂ ∈ Ioo s t, ∀ j₁ ∈ uIoo u v, ∀ j₂ ∈ uIoo u v,
      i₁ < i₂ → a.pos i₁ = b.pos j₁ → a.pos i₂ = b.pos j₂ →
      a.arg i₁ i₂ - b.arg (min j₁ j₂) (max j₁ j₂) = if u < v then n * fullTurn else n * fullTurn - π

/-- Step 2. Common visits which are isolated for both rays, before rational live times, are dense in the arc. -/
def Dense : Prop :=
  ∀ {U U' : Window} {z z' : ℂ} {γ γ' : Ray} (k θ θ' : ℝ), Fine (around U z) γ → Fine (around U' z') γ' →
    let a := Passage.ray U z γ k θ
    let b := Passage.ray U' z' γ' k θ'
    ∀ s t u v, a.along b s t u v → ∀ i ∈ Ioo s t, ∀ N ∈ 𝓝 i,
      ∃ i' ∈ N, i' ∈ Ioo s t ∧ N ∈ 𝓝 i' ∧ ∃ j' ∈ uIoo u v, a.pos i' = b.pos j' ∧
        (∃ q : ℚ, (q : ℝ) ∈ a.I ∧ i' < q ∧ a.isolatedIn (a.I ∩ Iic (q : ℝ)) i') ∧
        ∃ q : ℚ, (q : ℝ) ∈ b.I ∧ j' < q ∧ b.isolatedIn (b.I ∩ Iic (q : ℝ)) j'

/-- Step 3. A shared stretch contains a simple common arc. -/
def Share : Prop :=
  ∀ {U U' : Window} {z z' : ℂ} {γ γ' : Ray} (k θ θ' : ℝ), Fine (around U z) γ → Fine (around U' z') γ' →
    let a := Passage.ray U z γ k θ
    let b := Passage.ray U' z' γ' k θ'
    a.sharedAny b → ∃ s t u v, a.along b s t u v ∧ ∃ i ∈ Ioo s t, ∃ j ∈ uIoo u v, a.pos i = b.pos j

/-! ### The heights read from the field -/

/-- A rational point. -/
def rp (c : ℚ × ℚ) : ℂ := ⟨(c.1 : ℝ), (c.2 : ℝ)⟩

/-- The canonical chart of the half-plane onto the component at `w` of the disc `ball c ρ` cut along `K`: the normalized
disk map after the Möbius map which sends the origin to the point of the circle with the angle `β`. -/
def CellChart (K : Set ℂ) (c : ℂ) (ρ : ℝ) (w : ℂ) (β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ F φ, DiskMap (cell c ρ w K) F φ ∧ F 0 = w ∧ 0 < (deriv F 0).re ∧ (deriv F 0).im = 0 ∧
    EqOn f (F ∘ Mb (Pq (E β))) H

/-- The field `h` has the height of the bank with the chart `φ` through each canonical chart which is flat over
this bank. -/
def Heights (k : ℝ) {U : Window} (z : ℂ) (θ : ℝ) (h : Fld U) (K : Set ℂ) (d : Side) (r : ℝ) (φ : ℂ → ℂ)
    (A : ℂ → ℂ → ℝ) (O : Set ℂ) : Prop :=
  ∀ (c w : ℚ × ℚ) (ρ β : ℚ), ball (rp c) ρ ⊆ O → ∀ f, CellChart K (rp c) ρ (rp w) β f →
    ∀ (G : ℂ → ℂ) (δ x : ℝ), 0 < δ → FlatAt G 0 δ → G 0 = x → MapsTo G (ball 0 δ) (ball 0 r) →
      (∀ u ∈ H ∩ ball 0 δ, f u = φ (G u) + z) →
      ∀ τ, Lift H f τ → (∀ u ∈ H ∩ ball 0 δ, τ u = A (G u) (G u) + (deriv G u).arg) →
        Val (coordField hWin f τ (chi k) h) (d.sign * lam k - chi k * θ)

/-- The ray is fine, and its field has the height of the bank at each isolated visit before a rational live time. -/
def Readable (k : ℝ) (U : Window) (z : ℂ) (θ : ℝ) (h : Fld U) (γ : Ray) : Prop :=
  Fine (around U z) γ ∧ ∀ q : ℚ, Ray.live (around U z) γ q →
    ∃ e : PlaneRay, N29_7Fin.Fine e ∧ Reads U z γ e q ∧
      let a := Passage.ray U z γ k θ
      ∀ s < (q : ℝ), a.isolatedIn (a.I ∩ Iic (q : ℝ)) s → ∀ F : Flattening, F.straight a s → ∀ d : Side,
        ∃ (r : ℝ) (φ : ℂ → ℂ) (A : ℂ → ℂ → ℝ) (T : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ball (a.pos s) ε ⊆ points U ∧
          Bank d e ((Homeomorph.addRight z).trans F.F) (fun v w => F.L (v + z) (w + z)) q s r φ A T ∧
          Heights k z θ h (a.earlier q) d r φ A (ball (a.pos s) ε)

/-- Step 4. Every ordinary ray is readable. -/
def ReadAll : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k θ : ℝ), flowing k →
    ∀ (b : Background) (z : ℂ) (h : Ω → Fld b.U) (γ : Ω → Ray), ordinarySample P b k z θ h γ →
      ∀ᵐ x ∂P, Readable k b.U z θ (h x) (γ x)

/-- Step 5. At a common isolated visit the two fields are read through one chart. -/
def Common : Prop :=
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
        ∃ i₁ ∈ Ioo s t, ∃ i₂ ∈ Ioo s t, ∃ j₁ ∈ uIoo u v, ∃ j₂ ∈ uIoo u v, i₁ < i₂ ∧ a.pos i₁ = b.pos j₁ ∧
          a.pos i₂ = b.pos j₂ ∧
          y = straightValue k e a.offset (a.arg i₁ i₂) -
            straightValue k (if u < v then e else e.opp) b.offset (b.arg (min j₁ j₂) (max j₁ j₂))

/-! ### The frozen statement from the steps -/

theorem offset_ray (U : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) :
    (Passage.ray U z γ k θ).offset = -θ * chi k := by
  show -θ * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = _
  rw [show (Seed.flow k 0 0).σ = chi k from rfl]
  simp

/-- The difference of the two heights is the frozen interface value. -/
theorem value_diff {k θ φ α β : ℝ} {n : ℤ} {same : Prop} [Decidable same] {e : Side}
    (h : α - β = if same then (n : ℝ) * fullTurn else n * fullTurn - π) :
    straightValue k e (-θ * chi k) α - straightValue k (if same then e else e.opp) (-φ * chi k) β =
      interfaceValue k (chi k * (φ - θ) + n * period k) same e := by
  have hα : α = β + if same then (n : ℝ) * fullTurn else n * fullTurn - π := by linarith
  subst hα
  unfold straightValue interfaceValue period fullTurn
  by_cases hs : same
  · simp only [hs, ite_true]; ring
  · cases e <;> simp only [hs, ite_false, Side.select, Side.opp, reduceCtorEq, ite_true] <;> ring

theorem chi_pos {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h1 := Real.sqrt_pos.2 hk.1
  have h2 : √k < 2 := by rw [Real.sqrt_lt' two_pos]; linarith [hk.2]
  show 0 < 2 / √k - √k / 2
  rw [sub_pos, div_lt_div_iff₀ (by norm_num) h1]
  nlinarith

theorem four_lam {k : ℝ} (hk : flowing k) : period k < 4 * lam k := by
  have h1 : 0 < √k := Real.sqrt_pos.2 hk.1
  have h2 : 4 * (π / √k) - 2 * π * (2 / √k - √k / 2) = π * √k := by field_simp; ring
  have h3 : 0 < π * √k := by positivity
  show 2 * π * (2 / √k - √k / 2) < 4 * (π / √k)
  linarith

/-- A straightening moved along the real axis. -/
def slide (F : Flattening) (x : ℝ) : Flattening := ⟨F.F.trans (Homeomorph.addRight (-(x : ℂ))), F.L⟩

theorem slide_apply (F : Flattening) (x : ℝ) (w : ℂ) : (slide F x).F w = F.F w - x := by
  show F.F w + -(x : ℂ) = _; ring

theorem slide_straight {F : Flattening} {a : Passage} {N : Set ℝ} {i : ℝ} (hl : PairLift univ F.F F.L)
    (hN : N ∈ 𝓝 i) (hm : StrictMonoOn (fun t => (F.F (a.pos t)).re) N) (h0 : ∀ t ∈ N, (F.F (a.pos t)).im = 0) :
    (slide F (F.F (a.pos i)).re).straight a i := by
  refine ⟨⟨hl.1, fun v hv w hw hvw => ?_⟩, ?_, N, hN, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
  · have := hl.2 v hv w hw hvw
    rw [slide_apply, slide_apply, sub_sub_sub_cancel_right]
    exact this
  · rw [slide_apply]
    exact Complex.ext (by simp) (by simpa using h0 i (mem_of_mem_nhds hN))
  · simp only [slide_apply, Complex.sub_re, Complex.ofReal_re]
    exact sub_lt_sub_right (hm hx hy hxy) _
  · simp [slide_apply, h0 t ht]

/-- **The frozen statement from the steps.** -/
theorem n31_5_of_steps (h1 : Turn) (h2 : Dense) (h3 : Share) (h4 : ReadAll) (h5 : Common) :
    IGBlueprint.Lib.Stm.n31_5 := by
  intro Ω _ P hp k θ φ hk b c z w h g a f hs₁ hs₂
  filter_upwards [h4 P k θ hk b z h a hs₁, h4 P k φ hk c w g f hs₂] with x r₁ r₂
  intro A B V F
  have key : A.bankDeltas B F k θ φ := by
    intro s t u v hal
    obtain ⟨n, hn⟩ := h1 k θ φ r₁.1 r₂.1 s t u v hal
    have hval : ∀ (e : Side) (i₁ i₂ j₁ j₂ : ℝ), i₁ ∈ Ioo s t → i₂ ∈ Ioo s t → j₁ ∈ uIoo u v → j₂ ∈ uIoo u v →
        i₁ < i₂ → A.pos i₁ = B.pos j₁ → A.pos i₂ = B.pos j₂ →
        straightValue k e A.offset (A.arg i₁ i₂) -
          straightValue k (if u < v then e else e.opp) B.offset (B.arg (min j₁ j₂) (max j₁ j₂)) =
          interfaceValue k (chi k * (φ - θ) + n * period k) (u < v) e := by
      intro e i₁ i₂ j₁ j₂ m1 m2 m3 m4 h12 e1 e2
      rw [show A.offset = -θ * chi k from offset_ray _ _ _ _ _,
        show B.offset = -φ * chi k from offset_ray _ _ _ _ _]
      exact value_diff (hn i₁ m1 i₂ m2 j₁ m3 j₂ m4 h12 e1 e2)
    refine ⟨n, ?_⟩
    intro c' i hi j hj hij e e' d
    have he' : e' = if u < v then e else e.opp := by simp only [e']
    refine ⟨Eventually.of_forall fun q q1 q2 q3 q4 => ?_, ?_⟩
    · rw [he']
      exact hval e i q.1 j q.2 hi ⟨hi.1.trans q1, q2⟩ hj q3 q1 hij q4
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
    obtain ⟨i₁, m1, i₂, m2, j₁, m3, j₂, m4, h12, e1, e2, hy'⟩ := h5 k θ φ r₁ r₂ s t u v hal i' hi's j' hj' hpos hq hq'
      e _ hst (R / 2) (by linarith) (hsub'.trans hsub) y fun ψ hψ => hy ψ (hψ.trans hsub')
    rw [hy']
    exact hval e i₁ i₂ j₁ j₂ m1 m2 m3 m4 h12 e1 e2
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
