import IGBlueprint.Lib.N79_1HitOneRoot
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N62_6FinGlu
/-! # Node 79.1: `ContactGeom`, root over three stated lemmas (igx-s4)
`LineOneArc` (one line): line 1 meets the old edge after time 0 only on the arc beyond the force mark, in the first
turn, and only if `r < 2λ`. Proof route: the edge clause of `follows`, avoidance of the edge lines, and line 1 does not
cross its translate.
`TouchOrder` (two lines): line 2 does not cross line 1, so it passes through the contacts of line 1 before a common
contact point.
`ForceImage` (no chance): the force mark of the grown cut `J` reads in `I` as the highest contact of line 1 with that
arc, and line 1 reaches it before the growth time.
Test at `8/3 < q < 4`, `r < qλ/2`, weight near `-2`: the contacts are a perfect set; all three statements hold there. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace IGBlueprint.Root79Line2
open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- **Stated lemma 1** (line 1 alone). -/
def LineOneArc (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h false A →
    ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base →
      p.r < 2*lam p.q ∧ ∃ y ∈ Ioo I.force (I.driver+fullTurn), A.run t = pt ((y:ℂ)*Complex.I)

/-- **Stated lemma 2** (line 2 does not cross line 1). -/
def TouchOrder (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
    I.lineBefore p h false A → I.lineBefore p h true B →
      ∀ t ∈ Ioo (0:ℝ) 1, ∀ T₀ ∈ Ioo (0:ℝ) 1, ∀ tp ∈ Ioo I.force (I.driver+fullTurn),
        A.run t = pt ((tp:ℂ)*Complex.I) → B.run T₀ = pt ((tp:ℂ)*Complex.I) → Contacts A t tp → Contacts B T₀ tp

/-- **Stated lemma 3** (the boundary of the grown cut; no chance). -/
def ForceImage (p : PairParameters) : Prop :=
  ∀ I J : AnnularCut, Good p I → J.marked → J.separated → ∀ (A : Curve) (T : ℝ), A.Simple → A.start = I.start false →
    A.trace ⊆ I.strip ∪ I.base →
    (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → ∃ y ∈ Ioo I.force (I.driver+fullTurn), A.run t = pt ((y:ℂ)*Complex.I)) →
    GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ → ∀ Φc, Closes I J Φ Φc →
      Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
        ∃ tp ∈ Ioo I.force (I.driver+fullTurn), Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧
          (∃ s ∈ Ioo 0 T, A.run s = pt ((tp:ℂ)*Complex.I)) ∧
          ∀ u ∈ Icc 0 T, ∀ y : ℝ, A.run u = pt ((y:ℂ)*Complex.I) → y ≤ tp

theorem value_pt_hit (z : ℂ) : value (pt z) = z := rfl

theorem pt_mul_I_inj {a b : ℝ} (h : pt ((a:ℂ)*Complex.I) = pt ((b:ℂ)*Complex.I)) : a = b := by
  have h1 := OnePoint.coe_injective h
  simpa using congrArg Complex.im h1

/-- The mapped tail starts at the image of the force mark of `J`. -/
theorem tail_start (I J : AnnularCut) (hJ : 0 < J.modulus) {Φ Φc : ℂ → ℂ} (hc : Closes I J Φ Φc) (C : Curve)
    (hC : C.trace ⊆ J.strip ∪ J.base) (h0 : C.start = J.start true) :
    (C.map (fun q => pt (Φc (value q)))).run 0 = pt (Φc ((J.force:ℂ)*Complex.I)) := by
  have hcs : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ J.modulus → w ∈ closedStrip J.modulus := fun w h1 h2 => ⟨h1, h2⟩
  have hsub : C.trace ⊆ pt '' closedStrip J.modulus := by
    intro x hx
    rcases hC hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨z, hcs z hz.1.le hz.2.le, rfl⟩
    · exact ⟨z, hcs z (le_of_eq (Eq.symm hz)) (le_of_eq_of_le hz hJ.le), rfl⟩
  have hcont : ContinuousOn (fun q => pt (Φc (value q))) C.trace := by
    refine ContinuousOn.mono ?_ hsub
    have hind : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
    rw [hind.continuousOn_image_iff]
    exact (OnePoint.continuous_coe.comp_continuousOn hc.cont).congr fun w _ => rfl
  have h1 := N62_6Fin.start_map' hcont
  change (C.map (fun q => pt (Φc (value q)))).run 0 = pt (Φc (value C.start)) at h1
  rw [h1, h0]
  rfl

theorem contactGeom_of (p : PairParameters) (h1 : LineOneArc p) (h2 : TouchOrder p) (h3 : ForceImage p) :
    ContactGeom p := by
  intro I hI s hs K hK
  have e1 := ae_ae_of_given hK (h1 I hI)
  have e2 := ae_ae_of_given hK (h2 I hI)
  filter_upwards [e1, e2] with J g1 g2
  intro hm hs' hlaw hsep
  filter_upwards [g1, g2] with h k1 k2
  intro A T hA hG Φ hR _ _ Φc hc hne hre hct B hB C hC
  have hTI : T ∈ Ioo (0:ℝ) 1 := hG.1
  obtain ⟨tp, htp, hΦ, ⟨s0, hs0, hAs0⟩, hmax⟩ := h3 I J hI hm hsep A T hA.1 hA.2.1 hA.2.2.2.1
    (fun t ht hb => (k1 A hA t ht hb).2) hG Φ hR Φc hc hne hre
  obtain ⟨t, ht, k, hAt, hlim⟩ := hct
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt hTI.2⟩
  have hsepI : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hbase : A.run t ∈ I.base := by
    refine ⟨_, ?_, hAt.symm⟩
    show (Φc ((J.force:ℂ)*Complex.I) + (k:ℂ)*((fullTurn:ℂ)*Complex.I)).re = 0
    simp [hre]
  obtain ⟨hr2, y, hy, hAy⟩ := k1 A hA t htI hbase
  have hyk : y = tp + k*fullTurn := by
    have h4 : pt ((y:ℂ)*Complex.I) = pt (((tp + k*fullTurn : ℝ) : ℂ)*Complex.I) := by
      rw [← hAy, hAt, hΦ]; push_cast; ring_nf
    exact pt_mul_I_inj h4
  have hft : (0:ℝ) < fullTurn := by
    have := hsepI.1
    linarith [hsepI.2]
  have hk0 : k = 0 := by
    have h4 : |(k:ℝ)*fullTurn| < fullTurn := by
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2, htp.1, htp.2, hsepI.1]
    rw [abs_mul, abs_of_pos hft] at h4
    have h5 : |(k:ℝ)| < 1 := by
      by_contra h6
      exact absurd h4 (not_lt.2 (le_mul_of_one_le_left hft.le (not_lt.1 h6)))
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  have hAtp : A.run t = pt ((tp:ℂ)*Complex.I) := by
    rw [hAy, hyk, hk0]; simp
  have hts : t = s0 :=
    hA.1 ⟨htI.1.le, htI.2.le⟩ ⟨hs0.1.le, hs0.2.le.trans hTI.2.le⟩ (hAtp.trans hAs0.symm)
  have htT : t < T := hts ▸ hs0.2
  -- the earlier contacts are below `tp`
  have hcA : Contacts A t tp := by
    intro δ hδ
    have hcont : ContinuousAt (fun u => value (A.run u)) t := by
      have h4 : ContinuousAt value (A.run t) := by rw [hAtp]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
      exact h4.comp (N17_2Window.continuous_run A).continuousAt
    obtain ⟨δ1, hδ1, hd⟩ := Metric.continuousAt_iff.1 hcont δ hδ
    have hm0 : max (t - min δ δ1) 0 < t :=
      max_lt (by have := lt_min hδ hδ1; linarith) htI.1
    obtain ⟨t', ht', hb⟩ := hlim _ hm0
    have ht'0 : 0 < t' := (le_max_right _ _).trans_lt ht'.1
    have ht'm : t - min δ δ1 < t' := (le_max_left _ _).trans_lt ht'.1
    have ht'I : t' ∈ Ioo (0:ℝ) 1 := ⟨ht'0, ht'.2.trans htI.2⟩
    obtain ⟨-, y', -, hAy'⟩ := k1 A hA t' ht'I hb
    have hd' : dist t' t < δ1 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht'.2])]
      linarith [min_le_right δ δ1]
    have h5 := hd hd'
    rw [hAy', hAtp, value_pt_hit, value_pt_hit, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h5
    have hle : y' ≤ tp := hmax t' ⟨ht'0.le, (ht'.2.trans htT).le⟩ y' hAy'
    have hne' : y' ≠ tp := by
      intro e
      have h6 : t' = t := hA.1 ⟨ht'0.le, ht'I.2.le⟩ ⟨htI.1.le, htI.2.le⟩ (by rw [hAy', hAtp, e])
      exact ht'.2.ne h6
    exact ⟨t', ⟨by linarith [min_le_left δ δ1], ht'.2⟩, y', ⟨by linarith [h5.1], lt_of_le_of_ne hle hne'⟩, hAy'⟩
  -- line 2 passes through `i tp`
  obtain ⟨⟨T₀, hT₀, hpart⟩, -, hCs, -, hCt⟩ := hC
  have hmodJ : 0 < J.modulus := hm.2.2.2.1
  have hBrun : ∀ T' ∈ Ico (0:ℝ) 1, B.part T' 1 = C.map (fun q => pt (Φc (value q))) →
      B.run T' = pt ((tp:ℂ)*Complex.I) := by
    intro T' _ hp'
    have h4 : (B.part T' 1).run 0 = B.run T' := IGBlueprint.Lib.N1_1J.part_start B T' 1
    rw [← h4, hp', tail_start I J hmodJ hc C hCt hCs, hΦ]
  have hBt := hBrun T₀ hT₀ hpart
  have hT₀0 : 0 < T₀ := by
    rcases hT₀.1.lt_or_eq with h4 | h4
    · exact h4
    have h5 : B.run 0 = pt ((I.force:ℂ)*Complex.I) := hB.2.1
    rw [← h4, h5] at hBt
    exact absurd (pt_mul_I_inj hBt) htp.1.ne
  have hT₀I : T₀ ∈ Ioo (0:ℝ) 1 := ⟨hT₀0, hT₀.2⟩
  have hcB : Contacts B T₀ tp := k2 A B hA hB t htI T₀ hT₀I tp htp hAtp hBt hcA
  refine ⟨hr2, t, T₀, tp, hΦ, htp, htI, hAtp, hcA, hT₀I, hBt, hcB, ?_, tp+1, by linarith,
    min t (T - t), lt_min htI.1 (by linarith), ?_⟩
  · intro T' hT' hp'
    exact hB.1 ⟨hT'.1, hT'.2.le⟩ ⟨hT₀.1, hT₀.2.le⟩ ((hBrun T' hT' hp').trans hBt.symm)
  · intro t' ht' y' hy' e
    have h4 := min_le_left t (T - t)
    have h5 := min_le_right t (T - t)
    exact absurd (hmax t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ y' e) (not_le.2 hy'.1)

/-- `LemmaO` over the three stated lemmas. -/
theorem lemmaO_of_three (p : PairParameters) (hp : p.good) (h1 : LineOneArc p) (h2 : TouchOrder p) (h3 : ForceImage p) :
    LemmaO p :=
  lemmaO p hp (contactGeom_of p h1 h2 h3)

end IGBlueprint.Root79Line2
