import IGBlueprint.QScratch.Sep80Free
import IGBlueprint.QScratch.RefS4
import IGBlueprint.Lib.N21_1PairCode
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # 80.1: `RefCoupling` from the reference line

Taken from the file `RefS4`: `ref_line_runs` (the line in the reference run, with the clock at every time of it). `ref_follows`
is a hypothesis here, so that this part has only the standard axioms; the last theorem puts the proved one in. The lemma
`collar_equivalent` moves the coupling to the Gaussian law. -/

namespace IGBlueprint.QSep80
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QRoot80 IGBlueprint.QLines IGBlueprint.Lib.N21_1Pair
local notation "𝕀" => unitInterval

theorem coupling_of (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (fol : TipRead I → ∀ L : CircleWord → Measure DiskPair,
      IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
      ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → I.follows p h false A) :
    RefCoupling p I x := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  set m := mid I x with hmid
  have hx' : m ∈ Ioo 0 I.modulus := by
    rw [hmid]
    unfold mid
    exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := IGBlueprint.Lib.N21_1Final.n21_1 p.q 0 (refC p) hp.1.1
  have ha := ref_ordered p I hp hI hs ht
  obtain ⟨hc, -⟩ := hL.2 (refWord p I) ha
  have hprob : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ ha
  have h1 : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by
    simpa only [zero_div] using hc.1
  have h2 : (L (refWord p I)).map Prod.snd = refLaw p I := hc.2
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I m) := IGBlueprint.Lib.N27_1.measurable_pullAdd_fixed hd hi hm hb
  obtain ⟨hgp, hle, hac⟩ := collar_equivalent p I hp hI hs ht m hx'
  obtain ⟨G, hG, hline0⟩ := ref_line_runs p I hp hI hs ht x hx
  have hline : ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r) ∧ (gluedRay I r).generated ∧
      RefRuns I x r (G r) := by
    filter_upwards [hline0, ref_glue p I hp hI hs ht] with r h hg
    exact ⟨h.1, hg.1, h.2⟩
  have hline' : ∀ᵐ y ∂L (refWord p I), RefLine I x y.1 (G y.1) ∧ (gluedRay I y.1).generated ∧
      RefRuns I x y.1 (G y.1) := by
    rw [← h1] at hline
    exact ae_of_ae_map measurable_fst.aemeasurable hline
  have hfol := fol ht L hL
  have hk : ¬(refWord p I).killed := by
    have hr : 0 < p.r := hp.2.1.trans hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have hρ : -2 < p.ρ := by
      have := div_pos hr hl
      have e : p.ρ = p.r / lam p.q - 2 := by
        unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
      rw [e]; linarith
    have hz : ∀ z, -2 < (refWord p I).atGap z := fun z => by
      have e : (refWord p I).atGap z =
          if (refWord p I).gap (0 : Fin 1) = z then p.ρ else 0 := Fin.sum_univ_one _
      rw [e]; split_ifs
      · exact hρ
      · norm_num
    rintro (h | h) <;> exact absurd h (not_le.2 (hz _))
  have hcont : ∀ᵐ y ∂L (refWord p I), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
    have h := IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 ha hk
    rw [← h1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun y hy => hy.1
  have : StandardBorelSpace (Fld (collar I m)) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty RadialCode := ⟨encodeRadial ⟨fun _ => 0, fun _ _ => 0, 0⟩⟩
  set Ψ : DiskPair → Fld (collar I m) × RadialCode := fun y => (toCollar p I m y.2, encodeRadial y.1) with hΨdef
  have hΨ : Measurable Ψ := (hT.comp measurable_snd).prodMk (measurable_encodeRadial.comp measurable_fst)
  set ν := (L (refWord p I)).map Ψ with hν
  have : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.map_apply hΨ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst : ν.fst = (refLaw p I).map (toCollar p I m) := by
    change ((L (refWord p I)).map Ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΨ, ← h2, Measure.map_map hT measurable_snd]
    rfl
  have hrs : Measurable (restrictField (collar I m) : Fld I.window → Fld (collar I m)) := IGBlueprint.Lib.N2_3R.measurable_restrictField hle
  set κ : Kernel (Fld I.window) RadialCode := ν.condKernel.comap (restrictField (collar I m)) hrs with hκ
  have : IsProbabilityMeasure (I.gaussian p) := hgp
  set Φ : Fld I.window × RadialCode → Fld (collar I m) × RadialCode := fun ω => (restrictField (collar I m) ω.1, ω.2) with hΦdef
  have hΦ : Measurable Φ := (hrs.comp measurable_fst).prodMk measurable_snd
  have hmap : (I.gaussian p ⊗ₘ κ).map Φ = (I.gaussian p).map (restrictField (collar I m)) ⊗ₘ ν.condKernel := by
    refine Measure.ext fun s hs' => ?_
    rw [Measure.map_apply hΦ hs', Measure.compProd_apply (hΦ hs'), Measure.compProd_apply hs',
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs') hrs]
    rfl
  have hacΦ : (I.gaussian p ⊗ₘ κ).map Φ ≪ ν := by
    rw [hmap]
    have h : (I.gaussian p).map (restrictField (collar I m)) ≪ ν.fst := hfst ▸ hac
    have h' := h.compProd_left ν.condKernel
    rwa [ν.disintegrate ν.condKernel] at h'
  have hrun : Measurable fun ω : Fld I.window × RadialCode => decodeRadial ω.2 := measurable_decodeRadial.comp measurable_snd
  have hsnd : Measurable fun z : Fld (collar I m) × RadialCode => decodeRadial z.2 :=
    measurable_decodeRadial.comp measurable_snd
  have hlaw : (I.gaussian p ⊗ₘ κ).map (fun ω => decodeRadial ω.2) ≪ radial p.q 0 (refWord p I) := by
    have e1 : (I.gaussian p ⊗ₘ κ).map (fun ω => decodeRadial ω.2)
        = ((I.gaussian p ⊗ₘ κ).map Φ).map (fun z => decodeRadial z.2) := by
      rw [Measure.map_map hsnd hΦ]
      rfl
    have e2 : ν.map (fun z => decodeRadial z.2) = radial p.q 0 (refWord p I) := by
      rw [hν, Measure.map_map hsnd hΨ, ← h1]
      refine Measure.map_congr (hcont.mono fun y hy => ?_)
      exact IGBlueprint.Lib.N21_1Pair.decodeRadial_encode hy
    rw [e1, ← e2]
    exact hacΦ.map hsnd
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := ha.2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hper : ∀ (z : ℂ) (k : ℤ), stubMap I (z + (fullTurn : ℂ) * k * Complex.I) = stubMap I z := by
    intro z k
    have e : I.logPoint (z + (fullTurn : ℂ) * k * Complex.I) = I.logPoint z := by
      unfold AnnularCut.logPoint
      have h : Complex.exp (z + (fullTurn : ℂ) * k * Complex.I - (I.modulus : ℂ))
          = Complex.exp (z - (I.modulus : ℂ)) := by
        rw [show z + (fullTurn : ℂ) * k * Complex.I - (I.modulus : ℂ)
          = (z - (I.modulus : ℂ)) + (k : ℂ) * (2 * (π : ℂ) * Complex.I) by
            unfold fullTurn; push_cast; ring]
        exact Complex.exp_periodic.int_mul k _
      rw [h]
    unfold stubMap
    rw [e]
  have key : ∀ᵐ z ∂ν, ∀ h : Fld I.window, restrictField (collar I m) h = z.1 →
      ∃ (e : PlaneRay) (B : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ) (φ : ℂ → ℂ),
        e.generated ∧ I.lineBefore p h false B ∧ (∃ w : ℂ, B.finish = pt w ∧ w.re = x) ∧ 0 < τ ∧
        ContinuousOn Pt (Icc 0 τ) ∧ B = Curve.ofFun (fun s => pt (Pt (s.toNNReal * τ))) ∧
        (∀ (w : ℂ) (k : ℤ), φ (w + (fullTurn : ℂ) * k * Complex.I) = φ w) ∧
        (∀ u ∈ Ioc 0 τ, 0 < (Pt u).re → φ (Pt u) = (decodeRadial z.2).tip u) ∧
        (∀ u ∈ Ioc 0 τ, ‖(decodeRadial z.2).tip u‖ < 1 → 0 < (Pt u).re) ∧
        ∀ u ∈ Ioc 0 τ, I.stub.join ((Curve.ofFun (fun s => pt (Pt (s.toNNReal * u)))).map (I.logPoint ∘ value))
          = e.prefixTo (I.time + u) := by
    refine ae_map_pair hΨ hcont (q := fun z => ∀ h : Fld I.window, restrictField (collar I m) h = z.1 → _) ?_
    filter_upwards [hline', hfol, hcont] with y hy hf hcy h hh
    obtain ⟨hR, hg, τ, hτ, Pt, hPt, -, hPu, hP2, -, hGe, hclock⟩ := hy
    have hfl := hf (G y.1) hR h hh
    obtain ⟨hS, h0, h3, h4, h5, -, -, -⟩ := hR
    have hrc : decodeRadial (Ψ y).2 = y.1 := IGBlueprint.Lib.N21_1Pair.decodeRadial_encode hcy
    refine ⟨gluedRay I y.1, G y.1, τ, Pt, stubMap I, hg, ⟨hS, h0, h3, h4, hfl⟩, ?_, hτ, hPt, hGe, hper, ?_, ?_, hclock⟩
    · obtain ⟨w, hw, he⟩ := h5
      exact ⟨w, he.symm, hw⟩
    · intro u hu hpos
      rw [hrc]
      exact ((hPu u hu.2).2 hpos).2.1
    · intro u hu hlt
      rw [hrc] at hlt
      exact hP2 u hu.2 hlt
  refine ⟨RadialCode, inferInstance, κ, by rw [hκ]; infer_instance, decodeRadial, (refRay I).w I.time, refForce I, 0,
    measurable_decodeRadial, hxw, hlaw, ?_⟩
  have h := ae_of_ae_map hΦ.aemeasurable (hacΦ.ae_le key)
  filter_upwards [h] with ω hω
  exact hω ω.1 rfl

/-- `RefCoupling` with `ref_follows` put in (it has the open pieces of the lines under it). -/
theorem coupling (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) : RefCoupling p I x :=
  coupling_of p hp I hI hs x hx fun ht L hL => ref_follows p I hp hI hs ht x hx L hL

end IGBlueprint.QSep80

#print axioms IGBlueprint.QSep80.coupling_of
#print axioms IGBlueprint.QSep80.coupling
#print axioms IGBlueprint.QLines.ref_line_runs
#print axioms IGBlueprint.QLines.ref_glue
#print axioms IGBlueprint.QLines.ref_chart
#print axioms IGBlueprint.QLines.collar_equivalent
