import IGBlueprint.Lib.N79_1CmnInnPts
import IGBlueprint.Lib.N79_1CmnInnEdg
import IGBlueprint.Lib.N80_3FinGrwCom
import IGBlueprint.Lib.N21_1PairWindowRestart

/-!
# Node 79.1, `InnerEdge`: the assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_1Cmn

variable {p : PairParameters} {I : AnnularCut}

/-- A cut grown along a prefix of the line of the reference lies on the glued ray. -/
theorem onRay_of (hI : I.marked) {x : ℝ} {r : Radial} {A₀ : Curve} (hg : (gluedRay I r).generated)
    (hst : I.stub = (gluedRay I r).prefixTo I.time) (h₀ : RefLine I x r A₀) {A : Curve} (hA : A.Prefix A₀)
    (hAs : A.Simple) (hAf : A.finish ∈ I.strip) {J : AnnularCut} (hJ : I.growthCut A J.modulus J)
    (hlev : ∀ w : ℂ, pt w ∈ A.trace → w.re ≤ x) : OnRay I x r J := by
  obtain ⟨-, a1, -, a3, -, -, ⟨e, heU, heg, -, t, -, hj⟩, -⟩ := h₀
  have hAst : A.start = I.start false := by
    obtain ⟨u, -, rfl⟩ := hA
    exact (N60_4Fin.part_start A₀ 0 u).trans a1
  have hAt : A.trace ⊆ I.strip ∪ I.base := by
    obtain ⟨u, hu, rfl⟩ := hA
    rw [N60_4Fin.part_tr _ le_rfl hu.1 hu.2]
    exact (image_mono (Icc_subset_Icc_right hu.2)).trans a3
  refine ⟨A, hAs, hAst, hAf, hAt, hlev, hJ, hg, hst, ?_⟩
  obtain ⟨-, m1, -, -, -, T, hT, st1, -⟩ := hJ
  obtain ⟨e1, g1, s1, -⟩ := m1.2.2.2.2.2.2.2.1
  have hT1 := Ioo_subset_Icc_self hT
  have hsub : (A.part 0 T).Prefix A₀ := by
    obtain ⟨u, hu, rfl⟩ := hA
    exact ⟨u * T, unitInterval.mul_mem hu hT1, (N1_1.part_part A₀ hu hT1).symm⟩
  have hfin : I.stub.finish = (I.logPoint ∘ value) A₀.start := by
    show _ = I.logPoint (value A₀.start)
    rw [a1, ← hI.2.2.2.2.2.1]
    simp [AnnularCut.start]
  have h1 := N80_3Fin.Grw.join_nest hsub (N80_3Fin.Grw.cont_read hI a3) hfin
  rw [← st1, hj, s1] at h1
  have h2 := (N80_3Fin.Grw.sub_ray g1 heg h1).2
  have h3 : e.η = (gluedRay I r).η := by
    rw [← N20_0.exteriorTipM_eq_generated heg, heU]; rfl
  rw [s1, h2]
  unfold PlaneRay.prefixTo
  rw [h3]

/-- The weak boundary values of a mean are read on the window only. -/
theorem sees_congr {U W : Window} {d : ℂ → ℂ} {h : Fld U} {c c' : ℂ → ℝ} (hs : Sees h W d c)
    (he : ∀ z ∈ points W, c z = c' z) : Sees h W d c' := by
  intro n b
  refine (hs n b).congr fun k => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show c z * _ = c' z * _
  by_cases hz : z ∈ points W
  · rw [he z hz]
  · unfold pull; rw [indicator_of_notMem hz, mul_zero, mul_zero]

/-- the event of the assembly: a line to the level `x` such that all cuts of modulus `s` along its prefixes, not later than `N`, are
good -/
def Near (p : PairParameters) (I : AnnularCut) (s x : ℝ) (N : ℕ) (h : Fld I.window) : Prop :=
  ∃ A₀ : Curve, I.lineBefore p h false A₀ ∧ A₀.finish ∈ QLines.level x ∧ ∀ (A : Curve) (J : AnnularCut), A.Prefix A₀ → A.Simple →
    A.finish ∈ I.strip → (∀ w : ℂ, pt w ∈ A.trace → w.re ≤ x) → I.growthCut A s J → J.time ≤ I.time + N →
    Sees h J.window (N79_1Cmn.inChart J) (J.physicalMean p)

/-- The radial reference is not killed at the start; its paths are continuous. -/
theorem ref_cont (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ r ∂radial p.q 0 (refWord p I), Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
  have hk : ¬(refWord p I).killed := by
    have hr : 0 < p.r := hp.2.1.trans hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have hρ : -2 < p.ρ := by
      have := div_pos hr hl
      have e : p.ρ = p.r / lam p.q - 2 := by
        unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
      rw [e]; linarith
    have hz : ∀ z, -2 < (refWord p I).atGap z := fun z => by
      have e : (refWord p I).atGap z = if (refWord p I).gap (0 : Fin 1) = z then p.ρ else 0 := Fin.sum_univ_one _
      rw [e]; split_ifs
      · exact hρ
      · norm_num
    rintro (h | h) <;> exact absurd h (not_le.2 (hz _))
  exact (N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 (ref_ordered p I hp hI hs ht) hk).mono fun y hy => hy.1

/-- **At each level almost every field is good.** -/
theorem near_ae (hStop : StopStep) (hLaw : StopLaw) (hPull : PullStep) (hShift : ShiftStep) (hMean : MeanStep) (hFol : RefFollows)
    (hp : p.good) (hI : I.marked) (hs : I.separated) {s x : ℝ} (hsm : s ∈ Ioo 0 I.modulus) (hx : x ∈ Ioo 0 I.modulus) (N : ℕ) :
    ∀ᵐ h ∂I.gaussian p, Near p I s x N h := by
  have ht : TipRead I := tipRead hI
  have hx' : mid I x ∈ Ioo 0 I.modulus := by
    unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := N21_1Final.n21_1 p.q 0 (refC p) hp.1.1
  have ha := ref_ordered p I hp hI hs ht
  obtain ⟨hc, -⟩ := hL.2 (refWord p I) ha
  have hprob : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ ha
  have h1 : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by simpa only [zero_div] using hc.1
  have h2 : (L (refWord p I)).map Prod.snd = refLaw p I := hc.2
  have hfst : ∀ {Q : Radial → Prop}, (∀ᵐ r ∂radial p.q 0 (refWord p I), Q r) → ∀ᵐ y ∂L (refWord p I), Q y.1 := fun h => by
    rw [← h1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I (mid I x)) := N27_1.measurable_pullAdd_fixed hd hi hm hb
  obtain ⟨G, -, hline⟩ := ref_line p I hp hI hs ht x hx
  obtain ⟨τ, hτ, hτJ⟩ := hStop p I s N hp hI hs hsm
  obtain ⟨-, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
  have key : ∀ᵐ k ∂(L (refWord p I)).map fun y : DiskPair => toCollar p I (mid I x) y.2,
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = k → Near p I s x N h := by
    refine ae_map_pair (hT.comp measurable_snd) (hfst (ref_cont hp hI hs ht)) ?_
    filter_upwards [hfst hline, hfst (ref_glue p I hp hI hs ht), hfst hτJ, hfst (hPull p I x hp hI hs hx),
      hfst (hShift p I x hp hI hs hx), hLaw p I L τ hp hI hs hL hτ, hFol p I hp hI hs ht x hx L hL] with y q1 q2 q3 q4 q5 q6 q7
    intro h hh
    refine ⟨G y.1, ⟨q1.1, q1.2.1, q1.2.2.1, q1.2.2.2.1, q7 _ q1 h hh⟩, q1.2.2.2.2.1, ?_⟩
    intro A J hA hAs hAf hAx hJ hJN
    have hmod : J.modulus = s := hJ.2.2.1
    have hJm : J.marked := hJ.2.1
    have hR : OnRay I x y.1 J := onRay_of hI q2.1 q2.2 q1 hA hAs hAf (hmod.symm ▸ hJ) hAx
    have hlag := q3 x J hx.2 hR hmod hJN
    rw [← hlag] at q6
    have r1 := q4 J hR y.2 h _ (N21_1.harmonic_harmonic _ p.q (refC p)) hh q6
    have r2 := sees_congr r1 (q5 J hR)
    obtain ⟨m1, m2⟩ := hMean p J hp hJm
    exact sees_edge (chart_in hJm) m1 (harmonic_continuousOn (physicalMean_harmonic p hJm)) r2 m2
  have hmap : (L (refWord p I)).map (fun y : DiskPair => toCollar p I (mid I x) y.2) = (refLaw p I).map (toCollar p I (mid I x)) := by
    rw [← h2, Measure.map_map hT measurable_snd]; rfl
  rw [hmap] at key
  have h3 := ae_of_ae_map (N25_2.measurable_restrictField hle).aemeasurable (hac.ae_le key)
  exact h3.mono fun h hh => hh h rfl

/-- **`InnerEdge` from its parts.** -/
theorem innerEdge_of_parts (hStop : StopStep) (hLaw : StopLaw) (hPull : PullStep) (hShift : ShiftStep) (hMean : MeanStep)
    (hNest : NestedLines) (hFol : RefFollows) : ∀ p : PairParameters, p.good → InnerEdge p := by
  intro p hp I s F hG
  obtain ⟨hI, hs, hsm, -, hgr⟩ := hG
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hx : ∀ n : ℕ, I.modulus - I.modulus / ((n : ℝ) + 2) ∈ Ioo 0 I.modulus := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self hm h2
    have h4 : 0 < I.modulus / ((n : ℝ) + 2) := div_pos hm (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hall := ae_all_iff.2 fun n => ae_all_iff.2 fun N =>
    near_ae hStop hLaw hPull hShift hMean hFol hp hI hs hsm (hx n) N
  filter_upwards [hgr, hNest p I hp hI hs false, hall] with h ⟨A, hA, hJ⟩ hn hF
  obtain ⟨M, hM, hb⟩ := trace_bound I hm A hA.2.2.2.1
  obtain ⟨n, hn'⟩ := exists_nat_gt (I.modulus / (I.modulus - M))
  have hxn : M < I.modulus - I.modulus / ((n : ℝ) + 2) := by
    have h1 : 0 < I.modulus - M := by linarith
    have h2 : I.modulus / ((n : ℝ) + 2) < I.modulus - M := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn'
      nlinarith
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((F h).time - I.time)
  obtain ⟨A₀, hA₀, hf, hgood⟩ := hF n N
  have hpre : A.Prefix A₀ := by
    rcases hn A A₀ hA hA₀ with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨w, hw, hwf⟩ := hf
      have h2 : pt w ∈ A.trace := by
        obtain ⟨u, hu, rfl⟩ := h1
        rw [hwf]
        have h3 : (A.part 0 u).finish ∈ (A.part 0 u).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        rw [N60_4Fin.part_tr _ le_rfl hu.1 hu.2] at h3
        exact image_mono (Icc_subset_Icc_right hu.2) h3
      have h4 := hb w h2
      have h5 : w.re = _ := hw
      linarith
  exact hgood A (F h) hpre hA.1 hA.2.2.1 (fun w hw => (hb w hw).trans hxn.le) hJ (by linarith)

end IGBlueprint.Lib.N79_1CmnInn
