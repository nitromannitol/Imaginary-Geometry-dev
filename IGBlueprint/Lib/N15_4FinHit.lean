import IGBlueprint.Lib.N15_4FinNear

/-!
# Node 15.4: positive conditional probability of a low contact near the opening

**`pocket_near`**: given a pocket of the holder `c` on the left side with the real point `y` in its
base, whose opening is before the time `T`, the line from `y` meets `c` before the time `T` with
positive conditional probability, its part up to the contact having imaginary part `< H₀`. The proof
is that of `N6_3Fin.pocket_hit`, with a landing just beyond the pocket origin in a thin corridor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
  IGBlueprint.Lib.N6_3Fin

local notation "I" => unitInterval

/-- The finite points of imaginary part `< H₀`. -/
def low (H₀ : ℝ) : Set Sph := pt '' {z : ℂ | z.im < H₀}

theorem isOpen_low (H₀ : ℝ) : IsOpen (low H₀) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)

/-- A right neighborhood without marks. -/
theorem exists_free {S : Set ℝ} (hS : S.Finite) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, δ' ≤ δ ∧ Disjoint (Ioo a (a + δ')) S := by
  have h1 : (S \ {a})ᶜ ∈ 𝓝 a :=
    (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _, disjoint_left.2 fun x hx hxS => ?_⟩
  refine hb (a := x) ?_ ⟨hxS, hx.1.ne'⟩
  rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]
  linarith [hx.2, min_le_left ε δ]

/-- **A low contact near the opening has positive conditional probability.** -/
theorem pocket_near {k : ℝ} (hk : flowing k) (h41 : Local41 k) {b : Steps}
    (hb : b.valid) {y T H₀ : ℝ} (hH : 0 < H₀) (hr : ∀ s, -2 < (b.word k y 0).cum s 0)
    (Φ : Fam k (b.word k y 0)) {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .left) (hy : realPt y ∈ p.base) (hT : T ∈ I) (hfT : p.first < T)
    (hlow : ∀ t ∈ Icc 0 T, c.run t ∈ low H₀)
    {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights (b.word k 0 0) k)
      (p.changes (b.word k 0 0)))
    (hgood : ∀ᵐ h ∂μ, Φ.good (shiftField y h)) {A : HField → Prop} (hA : ∀ᵐ h ∂μ, A h) :
    ∃ h, A h ∧ ∃ τ ∈ I, ∃ σ ∈ Ioo p.first T, c.run σ = (rootLine k b y h).run τ ∧
      ∀ r ∈ Icc 0 τ, (rootLine k b y h).run r ∈ low H₀ := by
  have hk0 := hk.1
  obtain ⟨hcont, -, hmaps, -, hreal⟩ := N5_2L.pocket_chart hp
  -- the root in the pocket coordinate
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hρe⟩ := hy
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = -x₀ := ⟨_, rfl⟩
  have hx₀e : x₀ = -ρ := by linarith
  have hρ : 0 < ρ := by
    rw [hs] at hx₀
    have : 0 < (-1 : ℝ) * x₀ := hx₀
    linarith
  have hsρ : p.side.sign * ρ = -ρ := by rw [hs]; simp [Side.sign]
  have hyρ : p.atReal (p.side.sign * ρ) = y - 0 := by
    rw [hsρ, sub_zero, ← hx₀e]
    exact Complex.ofReal_injective (OnePoint.coe_injective ((hreal x₀ hx₀).symm.trans hρe))
  have hwr := pword_ready hp hk0 hb hρ hyρ hr
  set wh := pword hp (b.word k 0 0) k ρ with hwh
  -- the interval just beyond the pocket origin
  obtain ⟨δ, hδ, hnear⟩ := near_arc hp hc hT hfT
  obtain ⟨δ', hδ', hδδ, hfree⟩ := exists_free (N7_1H.finite_marks wh) ρ hδ
  have hJread : OpenReading wh .right (Ioo ρ (ρ + δ')) (-2) := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < Side.right.sign * x
      simp only [Side.sign]; linarith [hx.1]
    · have h1 : 0 < x := hρ.trans hx.1
      rw [abs_of_pos h1]
      exact pword_right hp hk0 _ hs hx.1.le h1.le
  have hrange : (-2 : ℝ) ∈ Ioo (crit k) (avoid k) := by
    constructor
    · unfold crit; linarith [hk.2]
    · unfold avoid; linarith [hk.1]
  -- the change of coordinate
  set Ψ : Sph → Sph := fun q => p.chart (translate ((p.side.sign * ρ : ℝ) : ℂ) q) with hΨ
  have htr : MapsTo (translate ((p.side.sign * ρ : ℝ) : ℂ)) (closure half) (closure half) :=
    N5_2L.translate_closure (Complex.ofReal_im _)
  have hΨc : ContinuousOn Ψ (closure half) :=
    hcont.comp (N5_2.continuous_translate _).continuousOn htr
  have hΨx : ∀ x : ℝ, Ψ (realPt x) = p.chart (realPt (x - ρ)) := by
    intro x
    show p.chart (pt ((x : ℂ) + ((p.side.sign * ρ : ℝ) : ℂ))) = p.chart (pt ((x - ρ : ℝ) : ℂ))
    rw [hsρ]; push_cast; rfl
  have hΨJ : ∀ x ∈ Ioo ρ (ρ + δ'), ∃ σ ∈ Ioo p.first T, Ψ (realPt x) = c.run σ := by
    intro x hx
    rw [hΨx]
    refine hnear _ ?_ ?_
    · rw [hs]; simp only [Side.opp, Side.sign]; linarith [hx.1]
    · rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
  set ζ := ρ + δ' / 2 with hζ
  have hζJ : ζ ∈ Ioo ρ (ρ + δ') := ⟨by linarith, by linarith⟩
  have hlowseg : ∀ x ∈ Icc 0 ζ, Ψ (realPt x) ∈ low H₀ := by
    intro x hx
    rcases lt_trichotomy x ρ with h | h | h
    · rw [hΨx, hreal (x - ρ) (by
        rw [hs]; show 0 < (-1 : ℝ) * (x - ρ); linarith)]
      exact ⟨((p.atReal (x - ρ) : ℝ) : ℂ), by simpa using hH, rfl⟩
    · rw [hΨx, h, sub_self, show realPt 0 = pt 0 by simp [realPt],
        show p.chart (pt 0) = c.run p.first from hp.2.2.2.2.1.1.2.1]
      exact hlow _ ⟨hp.1, hfT.le⟩
    · obtain ⟨σ, hσ, he⟩ := hΨJ x ⟨h, by linarith [hx.2]⟩
      rw [he]
      exact hlow σ ⟨hp.1.trans hσ.1.le, hσ.2.le⟩
  set Tr : Region := (closure half ∩ Ψ ⁻¹' (low H₀)ᶜ)ᶜ with hTr
  have hTo : IsOpen Tr := (hΨc.preimage_isClosed_of_isClosed isClosed_closure
    (isOpen_low H₀).isClosed_compl).isOpen_compl
  -- the thin crosscut
  have hKc : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc 0 ζ) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨ε, hε, hth⟩ := hKc.exists_thickening_subset_open
    (hTo.preimage OnePoint.continuous_coe) (by
      rintro _ ⟨x, hx, rfl⟩ h
      exact h.2 (hlowseg x hx))
  obtain ⟨a, ha, ha0, ha1, hacases⟩ := exists_thin_cut (ζ := ζ) (ε := ε / 2)
    (hρ.trans hζJ.1) (by linarith)
  have haT : a.trace ⊆ Tr := fun q hq => by
    obtain ⟨z, rfl, x, hx, hzx⟩ := hacases q hq
    exact hth (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx, by linarith⟩)
  have hU : pt '' ball (0 : ℂ) ρ ∈ 𝓝 (pt 0) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hρ, rfl⟩
  obtain ⟨B, hBm, hBsub, hBpos⟩ := N5_4Fin.n5_4 k wh hk hwr .right (Ioo ρ (ρ + δ')) (-2) hJread
    hfree hrange a ha ha0 ⟨_, hζJ, ha1.symm⟩ Tr _ hTo haT hU
  -- the laws
  obtain ⟨hHm, hlaw⟩ := pocket_law hp hk0 (b.word k 0 0) ρ hG
  have hHa : AEMeasurable (fun h => shiftField (p.side.sign * ρ) (p.inPocket k h)) μ :=
    ((measurable_shiftField _).comp hHm).aemeasurable
  have hvr : (b.word k y 0).ready :=
    IGBlueprint.Lib.N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) hr
  have hfol := follow_kernel hp hk0 h41 hb (u := 0) (v := y) (θ := 0) hρ hyρ hvr hwr Φ hG
    (by rw [sub_zero]; exact hgood)
  have hex : ∃ᵐ h ∂μ, graphPath k wh (shiftField (p.side.sign * ρ) (p.inPocket k h)) ∈ B := by
    intro h1
    have h2 := N15_6.hasLawOn_graphPath hk0 hwr.1
    have h3 : ∀ᵐ g ∂wh.field k, graphPath k wh g ∉ B := by
      rw [← hlaw]
      exact (ae_map_iff hHa ((N15_6.fieldGraph_graphPath hk0 hwr.1).1 hBm.compl)).2 h1
    have h4 : chordal k wh B = 0 := by
      rw [← h2.2, Measure.map_apply_of_aemeasurable h2.1 hBm]
      exact measure_eq_zero_iff_ae_notMem.2 h3
    exact hBpos.ne' h4
  obtain ⟨h, hBh, hAh, he0, he, hfl⟩ := (hex.and_eventually (hA.and hfol)).exists
  refine ⟨h, hAh, ?_⟩
  set e := graphPath k wh (shiftField (p.side.sign * ρ) (p.inPocket k h)) with hedef
  obtain ⟨t', ht', hland, hin, hnr, -⟩ := hBsub hBh
  have ht'I : t' ∈ I := ⟨ht'.1.le, ht'.2⟩
  obtain ⟨s', hs', hse, hsb⟩ := reach_point hp hρ (rad_mono one_pos) (fun x hx => rad_exists hx)
    he ht'.1 ht'I (fun u hu => by
      have huI : u ∈ I := ⟨hu.1, hu.2.le.trans ht'.2⟩
      refine in_koebe_side p.side hρ he huI ?_
      by_cases h1 : e.run u ∈ half
      · exact Or.inl h1
      · rcases hu.1.eq_or_lt with h2 | h2
        · rw [← h2, he0]
          exact Or.inr ⟨0, mem_ball_self hρ, rfl⟩
        · exact Or.inr (hnr u ⟨h2, hu.2⟩ h1)) hfl
  -- the root line is the moved curve
  set d := graphPath k (b.word k y 0) (shiftField (y - 0) h) with hddef
  have hroot : rootLine k b y h = d.map (translate (y : ℂ)) := by
    rw [hddef, sub_zero]; rfl
  have htry : ContinuousOn (translate (y : ℂ) ∘ d.run) I :=
    (N5_2.continuous_translate _).continuousOn.comp (continuousOn_run d) (mapsTo_univ _ _)
  obtain ⟨τ, hτ, hτe, hτb⟩ := (fol_run htry).1 s' hs'
  have hrun : ∀ r, (rootLine k b y h).run r = (Curve.ofFun (translate (y : ℂ) ∘ d.run)).run r :=
    fun r => by rw [hroot]; rfl
  have e0 : translate (((y - 0 : ℝ)) : ℂ) = translate (y : ℂ) := by rw [sub_zero]
  obtain ⟨x, hx, hxe⟩ := hland
  obtain ⟨σ, hσ, hσe⟩ := hΨJ x hx
  refine ⟨τ, hτ, σ, hσ, ?_, fun r hr' => ?_⟩
  · rw [hrun, hτe, ← hσe, hxe]
    show _ = translate (y : ℂ) (d.run s')
    rw [← e0]
    exact hse.symm
  · rw [hrun]
    obtain ⟨r', hr'', h1⟩ := hτb r hr'
    rw [h1]
    show translate (y : ℂ) (d.run r') ∈ low H₀
    have hall : ∃ u' ∈ Icc 0 t', translate (y : ℂ) (d.run r') = Ψ (e.run u') := by
      rcases hr''.2.eq_or_lt with h2 | h2
      · refine ⟨t', ⟨ht'.1.le, le_rfl⟩, ?_⟩
        rw [h2, ← e0]
        exact hse
      · obtain ⟨u', hu', h3⟩ := hsb r' ⟨hr''.1, h2⟩
        refine ⟨u', ⟨hu'.1, hu'.2.le⟩, ?_⟩
        rw [← e0]
        exact h3
    obtain ⟨u', hu', h3⟩ := hall
    rw [h3]
    by_contra h4
    exact hin (mem_image_of_mem _ hu') ⟨he ⟨u', ⟨hu'.1, hu'.2.trans ht'.2⟩, rfl⟩, h4⟩

end IGBlueprint.Lib.N15_4Fin
