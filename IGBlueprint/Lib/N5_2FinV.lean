import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N5_2S
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.PocketExist
import InteractingSLE.Spec.Supplement.G12Low

/-!
# Node 5.2, final assembly, part V: the first clause

* `ae_avoid`: a legal flow line misses every given real point other than its root;
* `time_run_lt`: earlier times are earlier run times;
* `off_ray`: a real first contact is beyond the first root, seen from the second root;
* `clause1`: the first clause of node 5.2 from the local comparison 4.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

/-- Earlier times are earlier run times. -/
theorem time_run_lt {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : 0 < a.life)
    {t t' : ℝ≥0} (htt : t < t') (ht' : (t' : ℝ≥0∞) < a.life) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (he : a.path.run τ = pt (a.η t')) : ∃ r ∈ Ico (0 : ℝ) τ, a.path.run r = pt (a.η t) := by
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := path_clock hg hs hl
  have ht : (t : ℝ≥0∞) < a.life := lt_trans (by exact_mod_cast htt) ht'
  obtain ⟨u, hu⟩ := hsurj ⟨τ, hτ.1, hτ.2.le⟩
  have hu' : (φ u : ℝ) = τ := congrArg Subtype.val hu
  obtain ⟨h1, h2⟩ := hlife u (by rw [hu']; exact hτ.2)
  have h3 : pt (a.η ((u : ℝ) / (1 - u)).toNNReal) = pt (a.η t') := by
    rw [← he, ← hu', hrun, Stage.fromTime, ite_eq_left h1]
  have h4 : ((u : ℝ) / (1 - u)).toNNReal = t' := hs.1 h2 ht' (OnePoint.coe_injective h3)
  obtain ⟨hv, hev⟩ := clock_time t
  set v : I := ⟨(t : ℝ) / (1 + t), hv.1, hv.2.le⟩ with hvdef
  have hvu : v ≤ u := by
    by_contra hlt
    push Not at hlt
    have h5 := N4_5I.tau_lt u.2.1 hlt hv.2
    rw [hev, h4] at h5
    exact absurd htt h5.not_gt
  have h6 : a.path.run (φ v) = pt (a.η t) := by
    rw [hrun, Stage.fromTime, ite_eq_left hv.2]
    exact congrArg (fun s => pt (a.η s)) hev
  have h7 : (φ v : ℝ) ≤ φ u := hm hvu
  refine ⟨φ v, ⟨(φ v).2.1, lt_of_le_of_ne (by rw [← hu']; exact h7) fun h => ?_⟩, h6⟩
  rw [h, he] at h6
  exact htt.ne' (hs.1 ht' ht (OnePoint.coe_injective h6))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ}
  {b : Steps} {h : Ω → HField}

/-- **A legal flow line misses every given real point other than its root.** -/
theorem ae_avoid (hk : flowing k) {x θ y : ℝ} (hy : y ≠ 0) (hleg : (b.word k x θ).legal)
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t - x ≠ (y : ℂ) := by
  obtain ⟨h', F, W, VL, VR, B, -, hC, hgen⟩ := hF
  have hE : Evolves k (b.word k x θ) P F (N5_2.flowDrive W VL VR ζ) B := N5_2.evolves_flow hC.1
  have hk2 := hk.2
  rcases hy.lt_or_gt with hneg | hpos
  · refine InteractingSLE.Supp7.G12Low.ae_trace_ne_left_of_exists hk.1 hk.2 hleg.1 hE.2 hgen hneg
      ?_ ?_
    · obtain ⟨q, hq⟩ := mem_sites_word.2 (Or.inl rfl) |> fun h : (0 : ℝ) ∈ (b.word k x θ).sites .left => h
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show ((0 : ℝ), q) ∈ (b.word k x θ).left from hq)
      exact ⟨i, by rw [show (b.word k x θ).xL i = 0 from congrArg Prod.fst hi]; exact hneg⟩
    · have h1 := hleg.2 .left |y| (abs_nonneg y)
      rw [N5_1End.cum_left_eq _ hleg.1 hneg] at h1
      have h2 : (Finset.univ.filter fun j => (-(b.word k x θ).xL) j ≤ -y) =
          Finset.univ.filter fun j => y ≤ (b.word k x θ).xL j := by
        ext j; simp
      rw [h2] at h1
      linarith
  · refine InteractingSLE.Supp7.G12Low.ae_trace_ne_right_of_exists hk.1 hk.2 hleg.1 hE.2 hgen hpos
      ?_ ?_
    · obtain ⟨q, hq⟩ := mem_sites_word.2 (Or.inl rfl) |> fun h : (0 : ℝ) ∈ (b.word k x θ).sites .right => h
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show ((0 : ℝ), q) ∈ (b.word k x θ).right from hq)
      exact ⟨i, by rw [show (b.word k x θ).xR i = 0 from congrArg Prod.fst hi]; exact hpos⟩
    · have h1 := hleg.2 .right y hpos.le
      rw [N5_1End.cum_right_eq _ hleg.1] at h1
      linarith

/-- **A real first contact is beyond the first root**, seen from the second root. -/
theorem off_ray (hk : flowing k) (h41 : Local41 k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {u v θ : ℝ} (huv : u ≠ v)
    (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (h₁ : InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, ∀ s₀ t₀ : ℝ≥0, InteractingSLE.IsFirstContact (η₁ ω) ⊤ (η₂ ω) ⊤ s₀ t₀ →
      ∀ z : ℝ, η₁ ω s₀ = (z : ℂ) → (v - u) * (z - u) < 0 := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hwu := N5_2.ready_of_legal hu
  have hwv := N5_2.ready_of_legal hv
  have eA : ∀ᵐ ω ∂P, completedTrace (η₁ ω) (ζ₁ ω) = completedTrace (η₁ ω) (ζ₁ ω) :=
    Eventually.of_forall fun _ => rfl
  have eB : ∀ᵐ ω ∂P, completedTrace (η₂ ω) (ζ₂ ω) = completedTrace (η₂ ω) (ζ₂ ω) :=
    Eventually.of_forall fun _ => rfl
  obtain ⟨h', -, -, hpA⟩ := flow_path (A := fun ω => completedTrace (η₁ ω) (ζ₁ ω)) hk.1 h₁ eA
  have hC3 := N4_5I.C3 k (b.word k u θ) hko hwu hu
  rw [← N15_6.paired_fst hk.1 hwu.1, ← hpA.2] at hC3
  have hC3' := ae_of_ae_map hpA.1 (ae_of_ae_map measurable_fst.aemeasurable hC3)
  filter_upwards [ae_line hk hb hh h₁ eA hwu, ae_line hk hb hh h₂ eB hwv,
    ae_hits_flow hk h41 hb hh h₁ h₂ eA eB hwu, hC3', ae_avoid hk (sub_ne_zero.2 huv.symm) hu h₁,
    N5_2.ae_life_top hk.1 hu h₁, N5_2.ae_life_top hk.1 hv h₂]
    with ω hX hY hhit hcomp hav htop₁ htop₂
  obtain ⟨X, hXg, hXs, -, hXl, hXζ, hXη, hXp, -, -⟩ := hX
  obtain ⟨Y, hYg, hYs, -, hYl, hYζ, hYη, hYp, -, -⟩ := hY
  intro s₀ t₀ hfc z hz
  have hXtop : X.life = ⊤ := hXζ.trans htop₁
  have hYtop : Y.life = ⊤ := hYζ.trans htop₂
  have hXe : ∀ t : ℝ≥0, X.η t = η₁ ω t - u := fun t => hXη t (by rw [htop₁]; exact le_top)
  have hYe : ∀ t : ℝ≥0, Y.η t = η₂ ω t - v := fun t => hYη t (by rw [htop₂]; exact le_top)
  have hend : ∀ a : Stage, a.generated → SimpleStage a → 0 < a.life → a.life = ⊤ →
      a.path.run 1 = pole := by
    intro a hg hs hl ht
    obtain ⟨φ', -, -, -, hφ1', hφr', -⟩ := path_clock hg hs hl
    have h1 := hφr' 1
    rw [hφ1'] at h1
    simpa [Stage.fromTime, Stage.endPoint, ht] using h1
  have hX1 := hend X hXg hXs hXl hXtop
  have hY1 := hend Y hYg hYs hYl hYtop
  have hXlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < X.life := fun t => by rw [hXtop]; exact ENNReal.coe_lt_top
  have hYlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Y.life := fun t => by rw [hYtop]; exact ENNReal.coe_lt_top
  change ∀ E, IsComp (H \ ((completedTrace (η₁ ω) (ζ₁ ω)).map (translate (-u))).finiteTrace) E → _ at hcomp
  rw [← hXp] at hcomp
  rw [← hXp, ← hYp] at hhit
  -- the second root is off the first line
  have hyoff : realPt (v - u) ∉ X.path.trace := by
    rintro ⟨τ, hτ, he⟩
    rcases hτ.2.lt_or_eq with h1 | h1
    · obtain ⟨t, -, ht⟩ := run_time hXg hXs hXl ⟨hτ.1, h1⟩
      rw [ht] at he
      refine hav t (by rw [htop₁]; exact le_top) ?_
      rw [← hXe t]
      exact OnePoint.coe_injective he
    · rw [h1, hX1] at he
      exact OnePoint.coe_ne_infty _ he.symm
  -- its pocket
  obtain ⟨E, hE, hEad⟩ := PocketExist.exists_comp_at (c := X.path) (x := v - u) hyoff
  obtain ⟨p, hp, rfl⟩ := hcomp E hE
  have hcl : realPt (v - u) ∈ closure (onSphere p.dom) := by
    have h1 : ((v - u : ℝ) : ℂ) ∈ closure (points p.dom) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨w, hw, -, hwE⟩ := hEad ε hε
      exact ⟨w, hwE, by rw [dist_comm]; exact hw⟩
    have h2 : pt '' closure (points p.dom) ⊆ closure (pt '' points p.dom) :=
      image_closure_subset_closure_image OnePoint.continuous_coe
    exact h2 (mem_image_of_mem pt h1)
  have hbase : realPt (v - u) ∈ p.base := by
    rcases N6_6Region.closed_cases hp hcl with h | h | ⟨t, -, he⟩
    · exact absurd (N6_6Region.dom_in hp h).1 (N4_5B.realPt_mem_frontier _).2
    · exact h
    · exact absurd (he ▸ N9_8.run_mem_trace X.path t) hyoff
  have hypos : 0 < p.side.sign * (v - u) := first_real hp hcl hyoff
  obtain ⟨j, hjc, hjF, hjb⟩ := hhit p ⟨hp, Or.inr (Or.inl hu)⟩ (Or.inr hX1) hbase
    fun s x _ _ => hv.2 s |x| (abs_nonneg x)
  rw [← N17_2Chart.run_coe] at hjc hjF
  have htr : ∀ q, q ∈ range X.path.rep ↔ q ∈ X.path.trace := by
    intro q
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, N17_2Chart.run_coe _ t⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe _ ⟨t, ht⟩).symm⟩
  rw [htr] at hjc
  have hj1 : (j : ℝ) < 1 := by
    refine lt_of_le_of_ne j.2.2 fun h => hjF ?_
    rw [h, hY1]
    exact mem_insert _ _
  obtain ⟨t, -, ht⟩ := run_time hYg hYs hYl ⟨j.2.1, hj1⟩
  have hpt : ∀ t : ℝ≥0, translate ((v - u : ℝ) : ℂ) (pt (Y.η t)) = pt (η₂ ω t - u) := by
    intro t
    show pt (Y.η t + ((v - u : ℝ) : ℂ)) = _
    rw [hYe]
    congr 1
    push_cast
    ring
  rw [ht, hpt] at hjc hjF
  -- the contact
  obtain ⟨τ, hτ, hτe⟩ := hjc
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτ.2 fun h => ?_
    rw [h, hX1] at hτe
    exact OnePoint.coe_ne_infty _ hτe.symm
  obtain ⟨s, -, hs⟩ := run_time hXg hXs hXl ⟨hτ.1, hτ1⟩
  have hst : η₁ ω s = η₂ ω t := by
    rw [hs, hXe] at hτe
    exact sub_left_injective (OnePoint.coe_injective hτe)
  obtain ⟨-, -, h0, hmin⟩ := hfc
  obtain ⟨-, htt⟩ := hmin s t le_top le_top hst
  have htt' : t₀ = t := by
    refine htt.eq_or_lt.resolve_right fun hlt => ?_
    obtain ⟨r, hr, hre⟩ := time_run_lt hYg hYs hYl hlt (hYlt t) ⟨j.2.1, hj1⟩ ht
    refine hjb ⟨r, hr.1, hr.2.le.trans j.2.2⟩ hr.2 ?_
    rw [htr, ← N17_2Chart.run_coe]
    show translate ((v - u : ℝ) : ℂ) (Y.path.run r) ∈ _
    rw [hre, hpt, ← h0, ← hXe]
    obtain ⟨r', hr', he⟩ := time_run hXg hXs hXl (hXlt s₀)
    exact ⟨r', ⟨hr'.1, hr'.2.le⟩, he⟩
  rw [← htt', ← h0, hz, show pt ((z : ℂ) - (u : ℂ)) = realPt (z - u) by
    show pt _ = pt _; push_cast; rfl, realPt_mem_flk] at hjF
  push Not at hjF
  revert hypos hjF
  cases p.side <;> simp only [Side.sign] <;> intro h1 h2 <;> nlinarith

/-- **The first clause of node 5.2**, from the local comparison 4.1. -/
theorem clause1 (hk : flowing k) (h41 : Local41 k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {u v θ : ℝ} (huv : u ≠ v)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B)
    (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal) :
    ∀ᵐ ω ∂P, NoMeeting (A ω) (B ω) ∨ FirstJoin (A ω) (B ω) := by
  refine N5_2.clause1_of hk hb hh hu hv hA hB fun η₁ η₂ ζ₁ ζ₂ h₁ h₂ => ?_
  have eA : ∀ᵐ ω ∂P, completedTrace (η₁ ω) (ζ₁ ω) = completedTrace (η₁ ω) (ζ₁ ω) :=
    Eventually.of_forall fun _ => rfl
  filter_upwards [off_ray hk h41 hb hh huv hu hv h₁ h₂, off_ray hk h41 hb hh huv.symm hv hu h₂ h₁,
    ae_line hk hb hh h₁ eA (N5_2.ready_of_legal hu), N5_2.ae_life_top hk.1 hu h₁]
    with ω h1 h2 hX htop
  obtain ⟨X, hXg, -, -, -, hXζ, hXη, -, -, -⟩ := hX
  intro s₀ t₀ hfc
  have h3 : 0 ≤ (X.η s₀).im := hXg.2.1 s₀ (by rw [hXζ, htop]; exact le_top)
  rw [hXη s₀ (by rw [htop]; exact le_top)] at h3
  have h4 : 0 ≤ (η₁ ω s₀).im := by simpa using h3
  refine h4.lt_or_eq.elim id fun h5 => ?_
  exfalso
  have hz : η₁ ω s₀ = ((η₁ ω s₀).re : ℂ) := Complex.ext (by simp) (by simp [← h5])
  obtain ⟨-, -, h0, hmin⟩ := hfc
  have h6 := h1 s₀ t₀ ⟨le_top, le_top, h0, hmin⟩ _ hz
  have h7 := h2 t₀ s₀ ⟨le_top, le_top, h0.symm, fun s t hs ht hst =>
    ⟨(hmin t s ht hs hst.symm).2, (hmin t s ht hs hst.symm).1⟩⟩ _ (h0.symm.trans hz)
  nlinarith [sq_nonneg (v - u)]

end IGBlueprint.Lib.N5_2Fin
