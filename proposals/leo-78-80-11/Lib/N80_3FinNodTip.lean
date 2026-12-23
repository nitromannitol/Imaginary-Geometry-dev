import IGBlueprint.Lib.N80_3FinFolDefs
import IGBlueprint.Lib.N79_1CmnInnPts
import IGBlueprint.Lib.N79_1DrivenPrefix
import IGBlueprint.Lib.N79_1FedRepCol
import IGBlueprint.Lib.N79_1FedLast
import IGBlueprint.Lib.N79_1RulWllCrv
import IGBlueprint.Lib.N11_1FinFin

/-!
# Node 80.3: the reference line, from `disk_followed` and `follows_edge` of 79.1

`refFollows_of`: the curve `RefLine` satisfies `follows` (the text `ref_follows` of `GaLines79`). `tipLine_of`: `TipLine` (the text `tip_lineBefore` of the
other group) from it. The proofs of `ofFun_facts`, `driven_prefix`, `tipLine_of` are the ones of the other group (`Lines79`), with
`N79_1Driven.prefix_driven` (proved) and with `line_part` in place of their `follows_initial`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Nod

open IGBlueprint IGBlueprint.QLines

/-- What the normalized run of a curve keeps from an injective parametrization. -/
theorem ofFun_facts {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φ s = t) ∧
      (∀ s ∈ unitInterval, (Curve.ofFun F).run (φ s) = F s) ∧ (Curve.ofFun F).Simple ∧
      (Curve.ofFun F).start = F 0 ∧ (Curve.ofFun F).finish = F 1 ∧ (Curve.ofFun F).trace = F '' unitInterval := by
  obtain ⟨φ, hm, hc, hI, h0, h1, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hF
  have hinj : InjOn φ unitInterval := fun a ha b hb e => hFi ha hb (by rw [← hrun a ha, ← hrun b hb, e])
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨φ, fun a ha b hb hab => (hm ha hb hab.le).lt_of_ne fun e => hab.ne (hinj ha hb e), hc, hI, h0, h1, hs,
    hrun, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    obtain ⟨a', ha', rfl⟩ := hs a ha
    obtain ⟨b', hb', rfl⟩ := hs b hb
    rw [hrun _ ha', hrun _ hb'] at e
    rw [hFi ha' hb' e]
  · change (Curve.ofFun F).run 0 = F 0
    have := hrun 0 z; rwa [h0] at this
  · change (Curve.ofFun F).run 1 = F 1
    have := hrun 1 o; rwa [h1] at this
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs', rfl⟩ := hs t ht
      exact ⟨s, hs', (hrun s hs').symm⟩
    · rintro _ ⟨s, hs', rfl⟩
      exact ⟨φ s, hI hs', hrun s hs'⟩

/-- A prefix of a driven line which reaches into the strip is driven. -/
theorem driven_prefix (I : AnnularCut) (hI : I.marked) (A B : Curve) (h : A.Prefix B)
    (hBs : B.start = I.start false)
    (hT : B.trace ⊆ I.strip ∪ I.base) (hB : Driven I B) (hA : A.finish ∈ I.strip) : Driven I A := by
  obtain ⟨e, hg, hst, t, ht, hP⟩ := hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hE : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hL : I.logPoint (I.driver*Complex.I) = I.stub.finish := hI.2.2.2.2.2.1
  have hring : ∀ z : ℂ, z.re ∈ Ioo 0 I.modulus → Complex.exp (z - I.modulus) ∈ AnnularCut.ring I.modulus := by
    intro z hz
    constructor
    · rw [Complex.norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hz.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]; simp; linarith [hz.2]
  have hcl : ∀ z : ℂ, z.re ∈ Ico 0 I.modulus →
      pt (Complex.exp (z - I.modulus)) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
    intro z hz
    have hc : Tendsto (fun ε : ℝ => pt (Complex.exp (z + ε - I.modulus))) (𝓝[>] 0)
        (𝓝 (pt (Complex.exp (z - I.modulus)))) := by
      have : Continuous fun ε : ℝ => pt (Complex.exp (z + ε - I.modulus)) :=
        OnePoint.continuous_coe.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < I.modulus - z.re by linarith [hz.2])] with ε hε
    refine ⟨_, hring _ ⟨?_, ?_⟩, rfl⟩
    · simp; linarith [hz.1, hε.1]
    · simp; linarith [hε.2]
  have hfin : ∀ x ∈ B.trace, ∃ z : ℂ, x = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro x hx
    rcases hT hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨z, rfl, hz.1.le, hz.2⟩
    · exact ⟨z, rfl, by rw [show z.re = 0 from hz]; exact ⟨le_rfl, hm⟩⟩
  have hΦ : ContinuousOn (I.logPoint ∘ value) B.trace := by
    intro x hx
    obtain ⟨z, rfl, _⟩ := hfin x hx
    have hmt : MapsTo (fun y : Sph => pt (Complex.exp (value y - I.modulus))) B.trace
        (closure (pt '' AnnularCut.ring I.modulus)) := fun y hy => by
      obtain ⟨w, rfl, hw⟩ := hfin y hy
      exact hcl w hw
    have hg' : ContinuousAt (fun y : Sph => pt (Complex.exp (value y - I.modulus))) (pt z) :=
      OnePoint.continuous_coe.continuousAt.comp
        (Complex.continuous_exp.continuousAt.comp ((show ContinuousAt value (pt z) from OnePoint.continuousAt_coe.2 continuousAt_id).sub
          continuousAt_const))
    have hc := ContinuousWithinAt.comp (f := fun y : Sph => pt (Complex.exp (value y - I.modulus))) (x := pt z)
      (hE.2 _ (hmt hx)) hg'.continuousWithinAt hmt
    exact hc
  have hS : (e.prefixTo I.time).finish = (I.logPoint ∘ value) B.start := by
    rw [← hst, ← hL, hBs]; rfl
  have hAf : (I.logPoint ∘ value) A.finish ∉ (e.prefixTo I.time).trace := by
    obtain ⟨z, hz, hzA⟩ := hA
    rw [← hst, ← hzA]
    have h1 : I.logPoint z ∈ I.region := hE.1.2.2.1.mapsTo ⟨_, hring z hz, rfl⟩
    exact fun h2 => h1.2 fun h3 => connectedComponentIn_subset _ _ h3 h2
  obtain ⟨t', ht', h'⟩ := N79_1Driven.prefix_driven (T := I.time) (t := t) hg h hΦ hS (by rw [← hst]; exact hP) hAf
  exact ⟨e, hg, hst, t', ht', by rw [hst]; exact h'⟩

/-- **`ref_follows`** from the followed line in a disk and the line at the edge. -/
theorem refFollows_of (hD : N79_1Fed.DiskFollowStep) (hE : type_of% @QLines.follows_edge) : N79_1CmnInn.RefFollows := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [N79_1Fed.follows_collar_of hD N79_1Fed.transportStep p I hp hI hs ht x hx L hL, hE p I hp hI hs ht x hx L hL] with y hin hed
  intro A hA h hh
  refine ⟨fun t h1 h2 => ?_, by simpa using hed A hA h hh⟩
  obtain ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hin A hA h hh t h1 h2
  have hU : points (win (Metric.ball c (ε : ℝ))) = Metric.ball c ε := Metric.isOpen_ball.interior_eq
  have hV : points (win (Metric.ball c (δ : ℝ))) = Metric.ball c δ := Metric.isOpen_ball.interior_eq
  refine ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, hV.symm ▸ g6, ?_, g8⟩
  rintro _ ⟨w, hw, rfl⟩
  have h3 := g7 (Metric.ball_subset_closedBall (hU ▸ hw))
  exact ⟨w, ⟨h3.1, h3.2.trans (by unfold mid; linarith [hx.2])⟩, rfl⟩

/-- An initial piece of a line which ends in the open strip is a line. -/
theorem line_prefix {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A B : Curve} (hB : I.lineBefore p h s B) (hA : A.Prefix B)
    (hf : A.finish ∈ I.strip) : I.lineBefore p h s A := by
  obtain ⟨u, hu, rfl⟩ := hA
  rw [N60_4Fin.part_finish] at hf
  rcases hu.1.eq_or_lt with h0 | h0
  · exfalso
    obtain ⟨w, hw, e⟩ := hf
    rw [← h0, show B.run 0 = I.start s from hB.2.1] at e
    have h1 : w = (if s then I.force else I.driver) * Complex.I := OnePoint.coe_injective e
    have h2 : 0 < w.re := hw.1
    rw [h1] at h2
    simp at h2
  · rcases hu.2.eq_or_lt with h1 | h1
    · rwa [h1, N60_4Fin.part_all]
    · exact N79_1RulWll.line_part hB ⟨h0, h1⟩ hf

/-- **`TipLine`** (`tip_lineBefore`) from `ref_follows`. -/
theorem tipLine_of (hR : N79_1CmnInn.RefFollows) : Fol.TipLine := by
  intro p I hp hI hs ht x hx L hL
  have ha := ref_ordered p I hp hI hs ht
  obtain ⟨hc, -⟩ := hL.2 (refWord p I) ha
  have h1 : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by
    simpa only [zero_div] using hc.1
  obtain ⟨G, hG, hline⟩ := ref_line p I hp hI hs ht x hx
  have hline' : ∀ᵐ y ∂L (refWord p I), RefLine I x y.1 (G y.1) := by
    refine ae_of_ae_map (p := fun r => RefLine I x r (G r)) measurable_fst.aemeasurable ?_
    rw [h1]; exact hline
  filter_upwards [hline', hR p I hp hI hs ht x hx L hL] with y hy hf
  have hl0 := hf (G y.1) hy
  have hl1 : ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → I.lineBefore p h false (G y.1) := fun h hh =>
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hl0 h hh⟩
  obtain ⟨-, h0, -, h4, h5, -, ⟨e, -, hg, hst, t, htt, hj⟩, τ, hτ, Pt, hPc, hPi, hPu, htip, -, hAe⟩ := hy
  set F : ℝ → Sph := fun s => pt (Pt (s.toNNReal * τ)) with hF
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hmulτ : ∀ v ∈ unitInterval, v.toNNReal * τ ≤ τ := fun v hv =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)
  have hFc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (hPc.comp
      (continuous_real_toNNReal.mul continuous_const).continuousOn fun v hv => ⟨zero_le, hmulτ v hv⟩)
  have hFi : InjOn F unitInterval := by
    intro a ha' b hb' e'
    have h2 := hPi ⟨zero_le, hmulτ a ha'⟩ ⟨zero_le, hmulτ b hb'⟩ (OnePoint.coe_injective e')
    have h3 := congrArg NNReal.toReal (mul_right_cancel₀ hτ.ne' h2)
    rwa [Real.coe_toNNReal _ ha'.1, Real.coe_toNNReal _ hb'.1] at h3
  obtain ⟨φ, hm, hc', hI', hφ0, -, -, hrun, -, hstart, hfin, htr⟩ := ofFun_facts hFc hFi
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hre : (Pt τ).re = x := by
    rw [hAe, hfin] at h5
    obtain ⟨w, hw, e'⟩ := h5
    have h2 : w = Pt τ := OnePoint.coe_injective (by
      rw [show Pt τ = Pt ((1 : ℝ).toNNReal * τ) by rw [Real.toNNReal_one, one_mul]]; exact e')
    exact h2 ▸ hw
  refine ⟨τ, hτ, Pt, hPc, fun u hu => ⟨(hPu u hu).1, fun h => ⟨((hPu u hu).2 h).1, ((hPu u hu).2 h).2.1⟩⟩, htip,
    hre, fun h hh u hu hu0 hpos => ?_⟩
  set σ : ℝ := (u : ℝ) / τ with hσd
  have hσ : σ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hu0) hτ', (div_le_one hτ').2 (by exact_mod_cast hu)⟩
  have eA : (Curve.ofFun fun s => pt (Pt (s.toNNReal * u))) = Curve.ofFun fun s => F (σ * s) := by
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun s hs' => ?_
    have h2 : (σ * s).toNNReal * τ = s.toNNReal * u := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hσ.1.le hs'.1),
        Real.coe_toNNReal _ hs'.1, hσd]
      field_simp
    simp only [F, h2]
  have hmul : ∀ s ∈ unitInterval, σ * s ∈ unitInterval := fun s hs' =>
    ⟨mul_nonneg hσ.1.le hs'.1, (mul_le_mul hσ.2 hs'.2 hs'.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hGc : ContinuousOn (fun s => F (σ * s)) unitInterval := hFc.comp (continuous_const_mul σ).continuousOn hmul
  have hGi : InjOn (fun s => F (σ * s)) unitInterval := fun a ha' b hb' e' =>
    mul_left_cancel₀ hσ.1.ne' (hFi (hmul a ha') (hmul b hb') e')
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfin', -⟩ := ofFun_facts hGc hGi
  have hfinS : (Curve.ofFun fun s => F (σ * s)).finish ∈ I.strip := by
    rw [hfin', mul_one]
    have e' : F σ = pt (Pt u) := by
      have h2 : σ.toNNReal * τ = u := by
        apply NNReal.eq
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hσ.1.le, hσd, div_mul_cancel₀ _ hτ'.ne']
      simp only [F, h2]
    rw [e']
    exact ⟨Pt u, ((hPu u hu).2 hpos).1, rfl⟩
  have hpre : (Curve.ofFun fun s => F (σ * s)).Prefix (G y.1) := by
    refine ⟨φ σ, hI' ⟨hσ.1.le, hσ.2⟩, ?_⟩
    have h2 := part_clock hFc hm.monotoneOn hc' hI' hrun z (s2 := σ) ⟨hσ.1.le, hσ.2⟩ hσ.1.le
    rw [hφ0] at h2
    rw [hAe, h2]
    exact IGBlueprint.Lib.N46_1.ofFun_congr fun s _ => by rw [zero_add, sub_zero]
  rw [eA]
  exact ⟨line_prefix (hl1 h hh) hpre hfinS, driven_prefix I hI _ _ hpre h0 h4 ⟨e, hg, hst, t, htt, hj⟩ hfinS⟩

end IGBlueprint.Lib.N80_3Fin.Nod
