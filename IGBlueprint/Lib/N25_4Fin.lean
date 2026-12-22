import IGBlueprint.S25FieldsData
import IGBlueprint.Lib.N25_3FinUnion
import IGBlueprint.Lib.N25_4FinEnd

/-!
# Node 25.4: which extra set must be avoided

Let `W` be the plane minus two walls and `W₂` the plane minus the second wall `F₂`. The difference
of the local means `M` (for `W`) and `M₂` (for `W₂`) is the difference of the two grounded
residuals. Near a point of `F₂` that is not in the closure of `F₁ \ F₂` the two windows agree, so
both residuals pair with the same smooth compactly supported correction of a small bump. The
corrected pairings have conditional variance `O(θ^n)` at distance `2^{-n}` from `F₂`
(`N25_4FinDecay`), and exponential moments with Borel-Cantelli give the uniform limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3

theorem known_mk {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Window}
    (hA : Recorded P G A) (B : Set Window) (hB : MeasurableSet B) :
    Known P G (hA.1.mk A ⁻¹' B) := by
  obtain ⟨S, hS, h1⟩ := hA.2 B hB
  refine ⟨S, hS, ?_⟩
  filter_upwards [h1, hA.1.ae_eq_mk] with x h2 h3
  rw [← h2]
  show hA.1.mk A x ∈ B ↔ A x ∈ B
  rw [h3]

theorem green_congr {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fld ⊤} {V V' : Ω → Window} (hV : V =ᵐ[P] V')
    (hN : GreenGiven P G X (fun _ => 0) (points ∘ V)) :
    GreenGiven P G X (fun _ => 0) (points ∘ V') :=
  ⟨hN.1, hN.2.1, fun φ => (hN.2.2 φ).trans (hV.mono fun x hx => by
    simp only [Function.comp_apply, hx])⟩

theorem sub_measurable {Ω : Type} [MeasurableSpace Ω] {T T' : Ω → Fld ⊤} (h : Measurable T) (h' : Measurable T') :
    Measurable fun x => T x - T' x :=
  measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp h).sub ((measurable_distOn_apply φ).comp h')

/-- The statement on the plane, with the walls written as complements. -/
theorem plane_case {Ω : Type} {G G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    (hG₂ : G₂ ≤ mΩ) {h M M₂ : Ω → Fld ⊤} {A A₂ : Ω → Window} (hh : AEMeasurable h P)
    (hM : AEMeasurable M P) (hM₂ : AEMeasurable M₂ P) (hA : Recorded P G A)
    (hA₂ : Recorded P G₂ A₂) (hMh : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)))
    (hM₂h : ∀ᵐ x ∂P, HarmonicDist (M₂ x) (points (A₂ x)))
    (hX : GreenGiven P G (fun x => h x - M x) (fun _ => 0) (points ∘ A))
    (hX₂ : GreenGiven P G₂ (fun x => h x - M₂ x) (fun _ => 0) (points ∘ A₂))
    (hgeo : ∀ᵐ x ∂P, ZBAdmissible (A₂ x) ∧ A x ≤ A₂ x ∧ IsConnected (points (A₂ x))ᶜ) :
    ∀ᵐ x ∂P, ∀ z ∈ (points (A₂ x))ᶜ, (∃ w ∈ (points (A₂ x))ᶜ, w ≠ z) →
      (∃ ε > 0, ∀ v, dist v z < ε → v ∈ points (A₂ x) → v ∈ points (A x)) →
        Tendsto (hvalue (M x - M₂ x)) (𝓝[points (A x)] z) (𝓝 0) := by
  obtain ⟨C, θ, b, hC, hθ, hθ1, hsc⟩ := scale_bound
  have hAe := hA.1.ae_eq_mk
  have hA₂e := hA₂.1.ae_eq_mk
  set B := hA.1.mk A
  set B₂ := hA₂.1.mk A₂
  set T : Ω → Fld ⊤ := fun x => hM.mk M x - hM₂.mk M₂ x with hTdef
  have hT : Measurable T := sub_measurable hM.measurable_mk hM₂.measurable_mk
  have hTe : ∀ᵐ x ∂P, T x = M x - M₂ x := by
    filter_upwards [hM.ae_eq_mk, hM₂.ae_eq_mk] with x h1 h2
    show hM.mk M x - hM₂.mk M₂ x = _
    rw [← h1, ← h2]
  have hres : ∀ {N : Ω → Fld ⊤}, AEMeasurable N P → AEMeasurable (fun x => h x - N x) P :=
    fun {N} hN => ⟨fun x => hh.mk h x - hN.mk N x, sub_measurable hh.measurable_mk hN.measurable_mk,
      by filter_upwards [hh.ae_eq_mk, hN.ae_eq_mk] with x h1 h2; rw [← h1, ← h2]⟩
  have hgeoB : ∀ᵐ x ∂P, ZBAdmissible (B₂ x) ∧ B x ≤ B₂ x ∧ IsConnected (points (B₂ x))ᶜ := by
    filter_upwards [hgeo, hAe, hA₂e] with x h1 h2 h3
    rw [← h2, ← h3]; exact h1
  have hCG := cg_local hG (hres hM) (hgeoB.mono fun x hx =>
    InteractingSLE.GFF.zbAdmissible_mono hx.2.1 hx.1) (green_congr hAe hX)
  have hCG₂ := cg_local hG₂ (hres hM₂) (hgeoB.mono fun x hx => hx.1) (green_congr hA₂e hX₂)
  have hTX : ∀ᵐ x ∂P, ∀ ψ : TestC, T x ψ = (h x - M₂ x) ψ - (h x - M x) ψ := by
    filter_upwards [hTe] with x hx ψ
    rw [hx]
    show M x ψ - M₂ x ψ = (h x ψ - M₂ x ψ) - (h x ψ - M x ψ)
    ring
  have hT0 : ∀ᵐ x ∂P, ∀ n, kSet (ix n).1 ⊆ points (B x) → T x (lapT n) = 0 := by
    filter_upwards [hTe, hMh, hM₂h, hgeoB, hAe, hA₂e] with x h1 h2 h3 h4 h5 h6 n hn
    rw [h5] at h2
    rw [h6] at h3
    rw [h1]
    show M x (lapT n) - M₂ x (lapT n) = 0
    rw [harm_kills h2 hn, harm_kills h3 (hn.trans h4.2.1), sub_zero]
  have hall : ∀ᵐ x ∂P, ∀ (i j k : ℕ) (R ρ : ℚ) (m : ℕ),
      4 * (ρ : ℝ) ≤ dist (denseSeq ℂ j) (denseSeq ℂ k) → 4 * (1 / 2 : ℝ) ^ m ≤ ρ →
      7 * (1 / 2 : ℝ) ^ m ≤ 2 * R →
      x ∈ Ev B B₂ (denseSeq ℂ i) R (denseSeq ℂ j) (denseSeq ℂ k) ρ → ∀ᶠ n : ℕ in atTop,
        ∫⁻ y in closedBall (denseSeq ℂ i) (2 * R),
          ENNReal.ofReal (Real.exp |FF B₂ T (denseSeq ℂ i) R m (fun n => √(4 * (C * θ ^ n))) n
            (x, y)|) < ENNReal.ofReal (Real.exp ((0 + 1) * n + b)) := by
    simp only [ae_all_iff]
    intro i j k R ρ m h1 h2 h3
    exact hsc hG hG₂ hA.1.measurable_mk hA₂.1.measurable_mk (known_mk hA) (known_mk hA₂) hCG hCG₂
      hT hTX hT0 hgeoB _ _ _ _ _ h1 m h2 h3
  filter_upwards [hall, hTe, hMh, hM₂h, hgeoB, hAe, hA₂e] with x hx hTx hMx hM₂x hgx hAx hA₂x
  rintro z hz ⟨w, hw, hwz⟩ ⟨ε, hε, hεA⟩
  rw [hA₂x] at hz hw hM₂x
  rw [hAx] at hMx
  rw [hAx, hA₂x] at hεA
  rw [hAx, ← hTx]
  obtain ⟨g, hg, hrep⟩ := harm_diff hgx.2.1 hMx hM₂x
  rw [← hTx] at hrep
  -- the rational data
  obtain ⟨R, hR0, hR1⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 5 by positivity)
  have hwz' : 0 < dist w z := dist_pos.2 hwz
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_rat_btwn (show (0 : ℝ) < dist w z / 6 by positivity)
  obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hR0
  obtain ⟨j, hj⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hρ0
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℂ).exists_dist_lt w hρ0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < min ((ρ : ℝ) / 4) (2 * (R : ℝ) / 7) from
    lt_min (by linarith) (by linarith)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hm1 := hm.trans_le (min_le_left _ _)
  have hm2 := hm.trans_le (min_le_right _ _)
  have hjk : 4 * (ρ : ℝ) ≤ dist (denseSeq ℂ j) (denseSeq ℂ k) := by
    have h1 := dist_triangle4 z (denseSeq ℂ j) (denseSeq ℂ k) w
    rw [dist_comm (denseSeq ℂ k) w, dist_comm z w] at h1
    linarith
  have hag : B x ⊓ bW (denseSeq ℂ i) (4 * R) = B₂ x ⊓ bW (denseSeq ℂ i) (4 * R) := by
    refine le_antisymm (inf_le_inf_right _ hgx.2.1) fun v hv => ⟨?_, hv.2⟩
    have h1 : dist v (denseSeq ℂ i) < 4 * R := hv.2
    have h2 := dist_triangle v (denseSeq ℂ i) z
    rw [dist_comm (denseSeq ℂ i) z] at h2
    exact hεA v (by linarith) hv.1
  have hEv : x ∈ Ev B B₂ (denseSeq ℂ i) R (denseSeq ℂ j) (denseSeq ℂ k) ρ :=
    ⟨hag, ⟨z, hj, hz⟩, ⟨w, hk, hw⟩⟩
  have hI := hx i j k R ρ m hjk (by linarith) (by linarith) hEv
  exact det_limit hgx.2.1 hg hrep (by linarith) hag (fun n => by positivity)
    (sigma_limit hC hθ hθ1 _ _) hI hz hi

/-- **Node 25.4.** The difference of the two local means tends to zero at the points of the second
wall outside the closure of `F₁ \ F₂`. -/
theorem n25_4 {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (A : Ω → Fin 2 → Window) (M M₂ : Ω → Fld b.U)
    (hb : b.valid) (hU : b.U = ⊤) (hp : IsProbabilityMeasure P)
    (hh : HasLawOn P h b.law) (hi : IndependentOver P h A)
    (hs : ∀ i, ∀ᵐ x ∂P, singleWall b (A x i))
    (hl : ∀ i, LocalExperiment b P h (fun x => A x i))
    (hm : LocalMean b P h (fun x => leaveOpen b.U (A x)) M)
    (hm₂ : LocalMean b P h (fun x => A x 1) M₂) :
    ∀ᵐ x ∂P, ∀ z ∈ b.wall (A x 1),
      z ∉ closure (b.wall (A x 0) \ b.wall (A x 1)) →
        Tendsto (hvalue (M x - M₂ x)) (𝓝[points (leaveOpen b.U (A x))] z) (𝓝 0) := by
  obtain ⟨U, μ, γ⟩ := b
  change U = ⊤ at hU
  subst hU
  have hwall : ∀ V : Window, Background.wall ⟨⊤, μ, γ⟩ V = (points V)ᶜ := fun V =>
    (compl_eq_univ_sdiff _).symm
  have hle : ∀ x i, leaveOpen ⊤ (A x) ≤ A x i := fun x i v hv => by
    have h1 : v ∈ points (leaveOpen ⊤ (A x)) := hv
    rw [coe_leaveOpen] at h1
    exact mem_iInter.1 h1.2 i
  have hgeo : ∀ᵐ x ∂P, ZBAdmissible (A x 1) ∧ leaveOpen ⊤ (A x) ≤ A x 1 ∧
      IsConnected (points (A x 1))ᶜ := by
    filter_upwards [hs 1] with x hx
    refine ⟨hx.1.2 rfl, hle x 1, ?_⟩
    rw [← hwall]; exact hx.2.1
  obtain ⟨hA, hM, -, hMh, hX⟩ := hm
  obtain ⟨hA₂, hM₂, -, hM₂h, hX₂⟩ := hm₂
  have key := plane_case (N21_3.readSigma_le P _) (N21_3.readSigma_le P _) hh.1 hM hM₂ hA hA₂ hMh
    hM₂h hX hX₂ hgeo
  filter_upwards [key, hs 1] with x hx hsx z hz hzc
  rw [hwall] at hz
  refine hx z hz ?_ ?_
  · have h1 := hsx.2.2
    rw [hwall] at h1
    exact h1.exists_ne z
  · rw [Metric.mem_closure_iff] at hzc
    push Not at hzc
    obtain ⟨ε, hε, h1⟩ := hzc
    refine ⟨ε, hε, fun v hv hv1 => ?_⟩
    rw [coe_leaveOpen]
    refine ⟨mem_univ _, mem_iInter.2 fun i => ?_⟩
    fin_cases i
    · by_contra h0
      have h2 := h1 v ⟨by rw [hwall]; exact h0, by rw [hwall]; exact fun h => h hv1⟩
      rw [dist_comm] at h2
      linarith
    · exact hv1

end IGBlueprint.Lib.N25_4Fin
