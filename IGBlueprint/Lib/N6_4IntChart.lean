import IGBlueprint.Lib.N6_4IntBridge
import IGBlueprint.Lib.N4_6Zip

/-! Node 6.4, interior tips. Two-chart comparison data from two stages.
If the first stage trace up to an interior stop lies in the domain of a
matched chart, the chart carries it onto the second stage trace up to its
stop, and a positive anchor in the real set of the chart is live for the
first trace with a live image for the second, the stage drivers and traces
with the chart form a `TwoChart`. With the bridge this gives the comparison
hypotheses of the interior piece comparison directly from stage data. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull IsForwardSol)

/-- The real-time image of a stage trace on a closed time interval. -/
theorem image_toNNReal_Icc (η : ℝ≥0 → ℂ) (t : ℝ≥0) :
    (fun s : ℝ => η s.toNNReal) '' Icc 0 (t : ℝ) = η '' Iic t := by
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s.toNNReal,Real.toNNReal_le_iff_le_coe.2 hs.2,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu⟩,by simp only [Real.toNNReal_coe]⟩

/-- **Two-chart data from two stages.** Before their lifetimes the stages
agree with global Loewner traces, which with the matched chart form a
`TwoChart`. -/
theorem exists_int_twoChart {v w : Word} (M : MatchChart v w) {a b : Stage}
    (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    {t q : ℝ≥0} (ht0 : 0 < t) (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hsub : ∀ u ≤ t, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I)
    (heq : M.f '' (a.η '' Iic t) = b.η '' Iic q)
    {y : ℝ} (hy : 0 < y) (hyI : Ioc 0 y ⊆ M.I)
    (hya : ∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) t u)
    (hyb : ∃ u, IsForwardSol b.toDrive.realDriver (M.f y) q u) :
    ∃ T : TwoChart, EqOn T.W₁ a.toDrive.realDriver (Icc 0 T.t) ∧
      EqOn T.W₂ b.toDrive.realDriver (Icc 0 T.q) ∧
      T.t = t ∧ T.q = q ∧ T.f = M.f ∧ T.a = M.a ∧ T.D = points M.W ∧
      EqOn T.η₁ (fun s : ℝ => a.η s.toNNReal) (Icc 0 T.t) ∧
      EqOn T.η₂ (fun s : ℝ => b.η s.toNNReal) (Icc 0 T.q) := by
  obtain ⟨vy,hvy⟩ := hya
  obtain ⟨wy,hwy⟩ := hyb
  obtain ⟨r₁,V₁,γ₁,hr₁,hV₁,hV₁0,hγ₁,hVE₁,hγE₁⟩ := N4_6Zip.exists_global_prefix hga hWa ha0 htL
  obtain ⟨r₂,V₂,γ₂,hr₂,hV₂,hV₂0,hγ₂,hVE₂,hγE₂⟩ := N4_6Zip.exists_global_prefix hgb hWb hb0 hqL
  have hE1 : EqOn V₁ a.toDrive.realDriver (Icc 0 (t : ℝ)) := hVE₁.mono (Icc_subset_Icc_right hr₁.le)
  have hE2 : EqOn V₂ b.toDrive.realDriver (Icc 0 (q : ℝ)) := hVE₂.mono (Icc_subset_Icc_right hr₂.le)
  have hG1 : EqOn γ₁ (fun s : ℝ => a.η s.toNNReal) (Icc 0 (t : ℝ)) :=
    hγE₁.mono (Icc_subset_Icc_right hr₁.le)
  have hG2 : EqOn γ₂ (fun s : ℝ => b.η s.toNNReal) (Icc 0 (q : ℝ)) :=
    hγE₂.mono (Icc_subset_Icc_right hr₂.le)
  have hts : γ₁ '' Icc 0 (t : ℝ) ⊆ points M.W ∪ Complex.ofReal '' M.I := by
    rw [hG1.image_eq]
    rintro _ ⟨s,hs,rfl⟩
    exact hsub _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hte : M.f '' (γ₁ '' Icc 0 (t : ℝ)) = γ₂ '' Icc 0 (q : ℝ) := by
    rw [hG1.image_eq,hG2.image_eq,image_toNNReal_Icc,image_toNNReal_Icc]
    exact heq
  exact ⟨
    { W₁ := V₁, W₂ := V₂, η₁ := γ₁, η₂ := γ₂,
      t := t, q := q, f := M.f, a := M.a, D := points M.W, J := M.I, y := y, vy := vy, wy := wy,
      hW₁ := hV₁, hW₁0 := hV₁0, hη₁ := hγ₁, ht := by exact_mod_cast ht0,
      hW₂ := hV₂, hW₂0 := hV₂0, hη₂ := hγ₂, hq := q.coe_nonneg,
      D_open := M.W.isOpen, D_sub := M.W_sub, J_open := M.I_open, collar := M.collar,
      cont := M.cont, inj := M.inj, diff := M.diff, maps := M.maps, real := M.real,
      lift := M.lift, arg_lim := M.arg_lim, trace_sub := hts, trace_eq := hte,
      y_pos := hy, y_sub := hyI,
      vy_sol := (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hE1 vy).2 hvy,
      wy_sol := (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hE2 wy).2 hwy },
    hE1,hE2,rfl,rfl,rfl,rfl,rfl,hG1,hG2⟩

/-- **Interior comparison hypotheses from stage data.** For two stages read
through a matched chart up to fresh interior stops before their lifetimes,
with a live anchor, there is a comparison map `χ` satisfying the comparison
hypotheses of `compare_interior_pieces` for bank views over an affine image
of a valid cap. -/
theorem int_stage_bridge {v w : Word} (hv : v.ordered) (hvr : v.ready) (hw : w.ready)
    {M : MatchChart v w} {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ} (hfit : CapFitsOn M s C x ρ)
    {a b : Stage} (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q) (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hsub : ∀ u ≤ t, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I)
    (heq : M.f '' (a.η '' Iic t) = b.η '' Iic q)
    {y : ℝ} (hy : 0 < y) (hyI : Ioc 0 y ⊆ M.I)
    (hya : ∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) t u)
    (hyb : ∃ u, IsForwardSol b.toDrive.realDriver (M.f y) q u)
    (htips : M.f (a.η t) = b.η q) (hH : b.η q ∈ QuantumZipper.H) (hfresh : b.η q ∉ b.η '' Iio q)
    {p₀ : ℂ} (hp₀ : p₀ ∈ points C.inside) (htip : pt (a.η t) = (bankA v x ρ).f (pt p₀)) :
    ∃ χ : ℂ → ℂ, Tendsto χ (𝓝[QuantumZipper.H] 0) (𝓝[QuantumZipper.H] 0) ∧
      (∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ),
        postPhys C (bankA v x ρ) a t z = postPhys C (bankB M x ρ) b q (χ z)) ∧
      Tendsto (fun z => (bankB M x ρ).a (postPhys C (bankA v x ρ) a t z) -
          (bankA v x ρ).a (postPhys C (bankA v x ρ) a t z) +
        (N37_3.logTerm b.toDrive.realDriver q
            (postForward (bankB M x ρ) b q (postPhys C (bankA v x ρ) a t z)) -
          N37_3.logTerm a.toDrive.realDriver t
            (postForward (bankA v x ρ) a t (postPhys C (bankA v x ρ) a t z))))
        (𝓝[QuantumZipper.H] 0) (𝓝 0) := by
  obtain ⟨T,hE1,hE2,hTt,hTq,hTf,hTa,hTD,hG1,hG2⟩ :=
    exists_int_twoChart M hga hWa ha0 hgb hWb hb0 ht0 htL hqL hsub heq hy hyI hya hyb
  have hη1t : T.η₁ T.t = a.η t := by
    rw [hG1 ⟨T.ht.le,le_rfl⟩]
    simp only [hTt,Real.toNNReal_coe]
  have hη2q : T.η₂ T.q = b.η q := by
    rw [hG2 ⟨T.hq,le_rfl⟩]
    simp only [hTq,Real.toNNReal_coe]
  have htipT : T.f (T.η₁ T.t) = T.η₂ T.q := by rw [hη1t,hη2q,hTf,htips]
  have hHT : T.η₂ T.q ∈ QuantumZipper.H := by rw [hη2q]; exact hH
  have hfreshT : T.η₂ T.q ∉ T.η₂ '' Ico 0 T.q := by
    rintro ⟨u,hu,he⟩
    rw [hG2 ⟨hu.1,hu.2.le⟩,hη2q] at he
    rw [hTq] at hu
    exact hfresh ⟨u.toNNReal,(Real.toNNReal_lt_iff_lt_coe hu.1).2 hu.2,he⟩
  exact ⟨T.ψ,int_bridge hv hvr hw hC hfit T hga hWa ha0 hgb hWb hb0 ht0 hq0 htL hqL
    hE1 hE2 hTt hTq hTf hTa hTD htipT hHT hfreshT hp₀ htip⟩

end IGBlueprint.Lib.N6_4
