import IGBlueprint.Lib.N6_4IntBridge
import IGBlueprint.Lib.StrongMarkovRestart

/-! Node 6.4, interior tips. Two-chart comparison data from two good stages.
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

/-- **Two-chart data from two good stages.** -/
theorem exists_int_twoChart {v w : Word} (M : MatchChart v w) {a b : Stage}
    (ha : a ∈ StrongMarkov.GoodSt) (hb : b ∈ StrongMarkov.GoodSt) {t q : ℝ≥0} (ht0 : 0 < t)
    (hsub : ∀ u ≤ t, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I)
    (heq : M.f '' (a.η '' Iic t) = b.η '' Iic q)
    {y : ℝ} (hy : 0 < y) (hyI : Ioc 0 y ⊆ M.I)
    (hya : ∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) t u)
    (hyb : ∃ u, IsForwardSol b.toDrive.realDriver (M.f y) q u) :
    ∃ T : TwoChart, T.W₁ = a.toDrive.realDriver ∧ T.W₂ = b.toDrive.realDriver ∧
      T.t = t ∧ T.q = q ∧ T.f = M.f ∧ T.a = M.a ∧ T.D = points M.W ∧
      T.η₁ = (fun s : ℝ => a.η s.toNNReal) ∧ T.η₂ = (fun s : ℝ => b.η s.toNNReal) := by
  obtain ⟨vy,hvy⟩ := hya
  obtain ⟨wy,hwy⟩ := hyb
  have hg1 : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := ha.2.1 ▸ ha.1.1
  have hg2 : InteractingSLE.IsGeneratingTrace b.W ⊤ b.η := hb.2.1 ▸ hb.1.1
  have hη1 := InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hg1
  have hη2 := InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hg2
  have hts : (fun s : ℝ => a.η s.toNNReal) '' Icc 0 (t : ℝ) ⊆ points M.W ∪ Complex.ofReal '' M.I := by
    rintro _ ⟨s,hs,rfl⟩
    exact hsub _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hte : M.f '' ((fun s : ℝ => a.η s.toNNReal) '' Icc 0 (t : ℝ)) =
      (fun s : ℝ => b.η s.toNNReal) '' Icc 0 (q : ℝ) := by
    rw [image_toNNReal_Icc,image_toNNReal_Icc]
    exact heq
  exact ⟨
    { W₁ := a.toDrive.realDriver, W₂ := b.toDrive.realDriver,
      η₁ := fun s : ℝ => a.η s.toNNReal, η₂ := fun s : ℝ => b.η s.toNNReal,
      t := t, q := q, f := M.f, a := M.a, D := points M.W, J := M.I, y := y, vy := vy, wy := wy,
      hW₁ := StrongMarkov.continuous_realDriver ha, hW₁0 := StrongMarkov.realDriver_zero ha,
      hη₁ := hη1, ht := by exact_mod_cast ht0,
      hW₂ := StrongMarkov.continuous_realDriver hb, hW₂0 := StrongMarkov.realDriver_zero hb,
      hη₂ := hη2, hq := q.coe_nonneg,
      D_open := M.W.isOpen, D_sub := M.W_sub, J_open := M.I_open, collar := M.collar,
      cont := M.cont, inj := M.inj, diff := M.diff, maps := M.maps, real := M.real,
      lift := M.lift, arg_lim := M.arg_lim, trace_sub := hts, trace_eq := hte,
      y_pos := hy, y_sub := hyI, vy_sol := hvy, wy_sol := hwy },
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- **Interior comparison hypotheses from stage data.** For two good stages
read through a matched chart up to fresh interior stops, with a live anchor,
there is a comparison map `χ` satisfying the comparison hypotheses of
`compare_interior_pieces` for bank views over an affine image of a valid cap. -/
theorem int_stage_bridge {v w : Word} (hv : v.ordered) (hvr : v.ready) (hw : w.ready)
    {M : MatchChart v w} {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ} (hfit : CapFitsOn M s C x ρ)
    {a b : Stage} (ha : a ∈ StrongMarkov.GoodSt) (hb : b ∈ StrongMarkov.GoodSt)
    {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q)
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
  obtain ⟨T,hT1,hT2,hTt,hTq,hTf,hTa,hTD,hTη1,hTη2⟩ :=
    exists_int_twoChart M ha hb ht0 hsub heq hy hyI hya hyb
  have hcW (c : Stage) (hc : c ∈ StrongMarkov.GoodSt) : Continuous c.W := hc.2.2.1.1
  have hE1 : EqOn T.W₁ a.toDrive.realDriver (Icc 0 T.t) := fun u _ => by rw [hT1]
  have hE2 : EqOn T.W₂ b.toDrive.realDriver (Icc 0 T.q) := fun u _ => by rw [hT2]
  have hη1t : T.η₁ T.t = a.η t := by rw [hTη1,hTt]; simp only [Real.toNNReal_coe]
  have hη2q : T.η₂ T.q = b.η q := by rw [hTη2,hTq]; simp only [Real.toNNReal_coe]
  have htipT : T.f (T.η₁ T.t) = T.η₂ T.q := by rw [hη1t,hη2q,hTf,htips]
  have hHT : T.η₂ T.q ∈ QuantumZipper.H := by rw [hη2q]; exact hH
  have hfreshT : T.η₂ T.q ∉ T.η₂ '' Ico 0 T.q := by
    rintro ⟨u,hu,he⟩
    rw [hη2q,hTη2] at he
    rw [hTq] at hu
    exact hfresh ⟨u.toNNReal,(Real.toNNReal_lt_iff_lt_coe hu.1).2 hu.2,he⟩
  refine ⟨T.ψ,int_bridge hv hvr hw hC hfit T ha.1 (hcW a ha) ha.2.2.2 hb.1 (hcW b hb) hb.2.2.2
    ht0 hq0 (by rw [ha.2.1]; exact ENNReal.coe_lt_top) (by rw [hb.2.1]; exact ENNReal.coe_lt_top)
    hE1 hE2 hTt hTq hTf hTa hTD htipT hHT hfreshT hp₀ htip⟩

end IGBlueprint.Lib.N6_4
