import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.N80_5FinJnRay1
import IGBlueprint.Lib.N80_5FinLvlExt
import IGBlueprint.Lib.N80_5FinJnRay2
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Pass
import LQGMetric.Field.StandardBorelDistOn
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Node 80.5: `DriftRead` (1 of 2)

Taken over from the other group, `80.5/P20_driftRead.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

noncomputable section

namespace IGBlueprint.Piece

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

/-- Node 79.1, word for word the statement of the block. -/
def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → I.outer.matched p →
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

/-- `J` is grown from `I` along some simple line of the strip of `I`, at its own level. -/
def Grown (I J : AnnularCut) : Prop :=
  ∃ A : Curve, (A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base) ∧
    I.growthCut A J.modulus J

/-- PIECE `GrowthRelNull`: the growth relation is measurable for every finite joint law. -/
def GrowthRelNull : Prop :=
  ∀ lam : Measure (AnnularCut × AnnularCut), IsFiniteMeasure lam →
    ∀ M : OuterObservation, (∀ᵐ z ∂lam, z.1.marked ∧ z.1.outer = M) →
      NullMeasurableSet {z : AnnularCut × AnnularCut | Grown z.1 z.2} lam

/-- PIECE `BackDet`: the grown cut and the earlier level fix the stub and the driver of the earlier cut. -/
def BackDet : Prop :=
  ∀ I I' J : AnnularCut, I.marked → I'.marked → I.outer = I'.outer → I.modulus = I'.modulus →
    Grown I J → Grown I' J → I.stub = I'.stub ∧ I.driver = I'.driver

/-- A property of `f x` that holds almost surely holds almost surely for the law of `f`, between standard
Borel spaces, with no measurability of the property: the image of a conull Borel set is analytic. -/
theorem ae_map_of_standard {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : AEMeasurable f μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : ∀ᵐ x ∂μ, P (g x) := by
    filter_upwards [h, hf.ae_eq_mk] with x hx e
    rwa [hg, ← e]
  set s := (toMeasurable μ {x | ¬ P (g x)})ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hs0 : μ sᶜ = 0 := by
    rw [hs, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h'
  have hsub : ∀ y ∈ g '' s, P y := by
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.1 fun hn => hx (subset_toMeasurable _ _ hn)
  have hnull : NullMeasurableSet (g '' s) (μ.map g) := by
    obtain ⟨tα, hbα, hpα⟩ := StandardBorelSpace.polish (α := α)
    obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
    letI := tα
    letI := tβ
    exact InteractingSLE.analyticSet_nullMeasurableSet (hsm.analyticSet_image hgm) _
  have h0 : μ.map g (g '' s)ᶜ = 0 := by
    rw [Measure.map_apply₀ hgm.aemeasurable hnull.compl]
    exact measure_mono_null (fun x (hx : g x ∉ g '' s) hxs => hx ⟨x, hxs, rfl⟩) hs0
  rw [Measure.map_congr hf.ae_eq_mk, ← hg]
  exact ae_iff.2 (measure_mono_null (fun y (hy : ¬ P y) hmem => hy (hsub y hmem)) h0)

/-- Two cuts with the same outer lines, stub, level and driver have slopes that differ by a bounded amount
divided by the level: only the force mark is left, and it moves one step of the left height. -/
theorem slope_close (p : PairParameters) (I I' : AnnularCut) (ho : I.outer = I'.outer)
    (hs : I.stub = I'.stub) (hm : I.modulus = I'.modulus) (hd : I.driver = I'.driver) (hpos : 0 < I.modulus) :
    |I.slope p - I'.slope p| ≤ |2 * lam p.q - p.r| / I.modulus := by
  obtain ⟨o, st, t, md, d, f⟩ := I
  obtain ⟨o', st', t', md', d', f'⟩ := I'
  dsimp only at ho hs hm hd hpos
  subst ho hs hm hd
  set I : AnnularCut := ⟨o, st, t, md, d, f⟩ with hI
  set I' : AnnularCut := ⟨o, st, t', md, d, f'⟩ with hI'
  have hR : (fun y => AnnularCut.rightHeight p I y + AnnularCut.γ p * y)
      = fun y => AnnularCut.rightHeight p I' y + AnnularCut.γ p * y := rfl
  have h2 : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  have hL : |AnnularCut.bankMean (fun y => AnnularCut.leftHeight p I y + AnnularCut.γ p * y) -
      AnnularCut.bankMean (fun y => AnnularCut.leftHeight p I' y + AnnularCut.γ p * y)|
        ≤ |2 * lam p.q - p.r| := by
    set g := fun y => AnnularCut.leftHeight p I y + AnnularCut.γ p * y with hg
    set g' := fun y => AnnularCut.leftHeight p I' y + AnnularCut.γ p * y with hg'
    set e := fun y => g y - g' y with he
    have hfl : Measurable (fun y : ℝ => ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ)) :=
      (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
        (Int.measurable_floor.comp ((measurable_id.sub_const d).div_const _))
    have hem : Measurable e := by
      have : e = fun y =>
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f then -lam p.q else lam p.q - p.r) -
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f' then -lam p.q else lam p.q - p.r) := by
        funext y
        simp only [he, hg, hg', AnnularCut.leftHeight, hI, hI']
        ring
      rw [this]
      have hw : Measurable (fun y : ℝ => y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ)) :=
        measurable_id.sub (measurable_const.mul hfl)
      exact (Measurable.ite (measurableSet_lt hw measurable_const) measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_lt hw measurable_const) measurable_const measurable_const)
    have heb : ∀ y, ‖e y‖ ≤ |2 * lam p.q - p.r| := by
      intro y
      have : e y =
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f then -lam p.q else lam p.q - p.r) -
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f' then -lam p.q else lam p.q - p.r) := by
        simp only [he, hg, hg', AnnularCut.leftHeight, hI, hI']
        ring
      rw [this, Real.norm_eq_abs]
      split_ifs
      · rw [sub_self, abs_zero]; exact abs_nonneg _
      · rw [show -lam p.q - (lam p.q - p.r) = -(2 * lam p.q - p.r) by ring, abs_neg]
      · rw [show lam p.q - p.r - -lam p.q = 2 * lam p.q - p.r by ring]
      · rw [sub_self, abs_zero]; exact abs_nonneg _
    have hei : IntervalIntegrable e volume 0 fullTurn := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2.le]
      exact Integrable.of_bound hem.aestronglyMeasurable _ (ae_of_all _ heb)
    have hint : |(∫ y in (0:ℝ)..fullTurn, g y) - ∫ y in (0:ℝ)..fullTurn, g' y|
        ≤ |2 * lam p.q - p.r| * fullTurn := by
      have hg'e : g' = fun y => g y - e y := by funext y; simp [he]
      have hge : g = fun y => g' y + e y := by funext y; simp [he]
      by_cases hgi : IntervalIntegrable g volume 0 fullTurn
      · have hgi' : IntervalIntegrable g' volume 0 fullTurn := by rw [hg'e]; exact hgi.sub hei
        rw [← intervalIntegral.integral_sub hgi hgi']
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := fullTurn)
          (f := e) (C := |2 * lam p.q - p.r|) (fun y _ => heb y)
        rwa [sub_zero, abs_of_pos h2, Real.norm_eq_abs] at this
      · have hgi' : ¬ IntervalIntegrable g' volume 0 fullTurn := fun h => hgi (by
          rw [hge]; exact h.add hei)
        rw [intervalIntegral.integral_undef hgi, intervalIntegral.integral_undef hgi', sub_self, abs_zero]
        positivity
    unfold AnnularCut.bankMean
    rw [div_sub_div_same, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    exact hint
  have hmd : I'.modulus = I.modulus := rfl
  unfold AnnularCut.slope
  rw [hR, hmd, div_sub_div_same, abs_div, abs_of_pos (show 0 < I.modulus from hpos)]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [sub_sub_sub_cancel_right]
  exact hL

/-- One level: the slope at the shorter cut `x m` is read from the cut `x n` grown from it, up to a bounded
amount divided by the level of `x m`. -/
theorem driftLevel (p : PairParameters) (hp : p.good) (h79 : N79_1) (hE : Root80_5.EdgeAngleBorel)
    (hN : GrowthRelNull) (hB : BackDet) (M : OuterObservation) (hmatch : M.matched p) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hsel : selectedTransitions p M s μ) (R : Measure (markedHistory M))
    (hR : unselectedEntrance p M s μ R) (n m : ℕ) (hnm : n < m) :
    ∃ φ : AnnularCut → ℝ, Measurable φ ∧
      ∀ᵐ x ∂ R, |(x.1 m).slope p - φ (x.1 n)| ≤ |2 * lam p.q - p.r| / s m := by
  haveI : StandardBorelSpace AnnularCut := Root80_5.cut_standard
  obtain ⟨hmono, -, hμ, -⟩ := hsel
  obtain ⟨h1, h2, -, h4⟩ := hR
  set ν : Measure AnnularCut := removeSelection p (μ m) with hν
  have hxm : Measurable (fun x : markedHistory M => x.1 m) := (measurable_pi_apply m).comp measurable_fst
  have hxn : Measurable (fun x : markedHistory M => x.1 n) := (measurable_pi_apply n) |>.comp measurable_fst
  have hlawm : R.map (fun x => x.1 m) = ν := (h1 m).1
  have hμm : (R.withDensity (fun x => (x.1 m).successProbability p)).map (fun x => x.1 m) = μ m := h4 m
  haveI : IsProbabilityMeasure (μ m) := (hμ m).1
  haveI : IsProbabilityMeasure (μ n) := (hμ n).1
  have hνμ : ν ≪ μ m := withDensity_absolutelyContinuous _ _
  have hμν : μ m ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun N hNm hN0 => ?_
    rw [← hlawm, Measure.map_apply hxm hNm] at hN0
    rw [← hμm, Measure.map_apply hxm hNm]
    exact withDensity_absolutelyContinuous _ _ hN0
  have hsn : 0 < s n := by
    obtain ⟨I, hI⟩ := (hμ n).2.exists
    rw [← hI.2.2.2.1]
    exact hI.1.2.2.2.1
  have hsm : 0 < s m := hsn.trans (hmono hnm)
  have hGiven : Given R (fun x => x.1 m) (fun x => x.1 n) (fun J => J.growthLaw p (s n)) := h2 n m hnm
  obtain ⟨-, -, hKm, hKp, hrect⟩ := hGiven
  rw [hlawm] at hKm hKp
  have hKm' : AEMeasurable (fun I : AnnularCut => I.growthLaw p (s n)) (μ m) := hKm.mono_ac hμν
  haveI : Nonempty AnnularCut := (μ m).nonempty_of_neZero
  set L := hKm'.mk _ with hL
  have hLm : Measurable L := hKm'.measurable_mk
  have hSm : MeasurableSet {I | L I univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ).comp hLm (measurableSet_singleton 1)
  set κ : Kernel AnnularCut AnnularCut :=
    ⟨fun I => if L I univ = 1 then L I else Measure.dirac I,
      Measurable.ite hSm hLm Measure.measurable_dirac⟩ with hκ
  haveI : IsMarkovKernel κ := ⟨fun I => by
    by_cases h : L I univ = 1
    · exact ⟨show (if L I univ = 1 then L I else Measure.dirac I) univ = 1 by rw [if_pos h]; exact h⟩
    · refine ⟨show (if L I univ = 1 then L I else Measure.dirac I) univ = 1 by rw [if_neg h]; simp⟩⟩
  have hκK : ∀ᵐ I ∂μ m, κ I = I.growthLaw p (s n) := by
    filter_upwards [hKm'.ae_eq_mk, hμν.ae_le hKp] with I hI hP
    have hLI : L I = I.growthLaw p (s n) := hI.symm
    have : L I univ = 1 := by rw [hLI]; exact measure_univ
    show (if L I univ = 1 then L I else Measure.dirac I) = _
    rw [if_pos this, hLI]
  -- the fibres lie in the growth relation
  have hfib : ∀ᵐ I ∂μ m, ∀ᵐ J ∂κ I, Grown I J ∧ J.modulus = s n := by
    filter_upwards [hκK, (hμ m).2, hμν.ae_le hKp] with I hI hg hP
    have houter : I.outer.matched p := hg.2.2.1 ▸ hmatch
    have hn : s n ∈ Ioo 0 I.modulus := ⟨hsn, hg.2.2.2.1.symm ▸ hmono hnm⟩
    obtain ⟨-, -, -, -, -, -, -, hgrow⟩ := h79 p I hp hg.1 hg.2.1 houter
    obtain ⟨hF, hae, -⟩ := (hgrow (s n) hn).1
    haveI : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
    have hfin : IsFiniteMeasure (I.gaussian p) := by
      refine ⟨?_⟩
      have h1' : (I.gaussian p).map (I.unselectedGrowth p (s n)) univ = 1 := hP.measure_univ
      rw [Measure.map_apply_of_aemeasurable hF MeasurableSet.univ, preimage_univ] at h1'
      rw [h1']
      exact ENNReal.one_lt_top
    rw [hI]
    refine ae_map_of_standard hF (P := fun J => Grown I J ∧ J.modulus = s n) (hae.mono fun h hh => ?_)
    obtain ⟨A, hA, hc⟩ := hh
    have hmod : (I.unselectedGrowth p (s n) h).modulus = s n := hc.2.2.1
    exact ⟨⟨A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hmod.symm ▸ hc⟩, hmod⟩
  set lam' : Measure (AnnularCut × AnnularCut) := μ m ⊗ₘ κ with hlam'
  have hfst : lam'.map Prod.fst = μ m := Measure.fst_compProd (μ m) κ
  have up : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ m, P I) → ∀ᵐ z ∂lam', P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact h)
  have h1good : ∀ᵐ z ∂lam', z.1.marked ∧ z.1.outer = M :=
    up (P := fun I => I.marked ∧ I.outer = M) ((hμ m).2.mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hnull := hN lam' inferInstance M h1good
  have hrel : ∀ᵐ z ∂lam', Grown z.1 z.2 := by
    obtain ⟨T, hTsub, hTm, hTae⟩ := hnull.compl.exists_measurable_subset_ae_eq
    have hT0 : lam' T = 0 := by
      rw [hlam', Measure.compProd_apply hTm]
      refine lintegral_eq_zero_of_ae_eq_zero (hfib.mono fun I hI => ?_)
      exact measure_mono_null (t := {J | ¬ (Grown I J ∧ J.modulus = s n)})
        (fun J (hJ : (I, J) ∈ T) (hG : Grown I J ∧ J.modulus = s n) => hTsub hJ hG.1) (ae_iff.1 hI)
    exact ae_iff.2 ((measure_congr hTae).symm.trans hT0)
  obtain ⟨sl, hslm, hsl⟩ := Root80_5.slope_aemeasurable hE p M (μ m)
    ((hμ m).2.mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hmodm : ∀ᵐ I ∂μ m, I.modulus = s m := (hμ m).2.mono fun I h => h.2.2.2.1
  set C : ℝ := |2 * lam p.q - p.r| / s m with hC
  set Good : Set (AnnularCut × AnnularCut) :=
    {z | Grown z.1 z.2 ∧ z.1.marked ∧ z.1.outer = M ∧ z.1.modulus = s m ∧ z.1.slope p = sl z.1} with hGood
  have hGoodae : ∀ᵐ z ∂lam', z ∈ Good := by
    filter_upwards [hrel, h1good, up (P := fun I => I.modulus = s m) hmodm,
      up (P := fun I => I.slope p = sl I) hsl] with z a b c d
    exact ⟨a, b.1, b.2, c, d⟩
  obtain ⟨G0, hG0sub, hG0m, hG0ae⟩ : ∃ G0 ⊆ Good, MeasurableSet G0 ∧ ∀ᵐ z ∂lam', z ∈ G0 := by
    refine ⟨(toMeasurable lam' Goodᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro z hz
      by_contra h
      exact hz (subset_toMeasurable _ _ h)
    · refine ae_iff.2 ?_
      have : {z | ¬ z ∈ (toMeasurable lam' Goodᶜ)ᶜ} = toMeasurable lam' Goodᶜ := by
        ext z; simp
      rw [this, measure_toMeasurable]
      exact ae_iff.1 hGoodae
  have hclose : ∀ z ∈ G0, ∀ z' ∈ G0, z'.2 = z.2 → |sl z'.1 - sl z.1| ≤ C := by
    intro z hz z' hz' e
    obtain ⟨a, b, c, d, f⟩ := hG0sub hz
    obtain ⟨a', b', c', d', f'⟩ := hG0sub hz'
    have hdet := hB z'.1 z.1 z.2 b' b (c'.trans c.symm) (d'.trans d.symm) (e ▸ a') a
    rw [← f, ← f']
    have := slope_close p z'.1 z.1 (c'.trans c.symm) hdet.1 (d'.trans d.symm) hdet.2 (d'.symm ▸ hsm)
    rwa [d'] at this
  set κb := condDistrib (Prod.fst : AnnularCut × AnnularCut → AnnularCut) Prod.snd lam' with hκb
  set φ : AnnularCut → ℝ := fun J => ∫ I, sl I ∂κb J with hφ
  have hφm : Measurable φ := (hslm.stronglyMeasurable.integral_kernel (κ := κb)).measurable
  have hdis : (lam'.map Prod.snd) ⊗ₘ κb = lam'.map (fun z => (z.2, z.1)) :=
    compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hsw : Measurable (fun z : AnnularCut × AnnularCut => (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  have hfull : ∀ᵐ J ∂lam'.map Prod.snd, ∀ᵐ I ∂κb J, (I, J) ∈ G0 := by
    have hm : MeasurableSet {w : AnnularCut × AnnularCut | (w.2, w.1) ∈ G0} := hsw hG0m
    have : ∀ᵐ w ∂(lam'.map Prod.snd) ⊗ₘ κb, (w.2, w.1) ∈ G0 := by
      rw [hdis]
      exact (ae_map_iff hsw.aemeasurable hm).2 hG0ae
    exact Measure.ae_ae_of_ae_compProd this
  set Q : Set (AnnularCut × AnnularCut) := {z | |sl z.1 - φ z.2| ≤ C} with hQ
  have hQm : MeasurableSet Q :=
    measurableSet_le (((hslm.comp measurable_fst).sub (hφm.comp measurable_snd)).abs) measurable_const
  have hQae : ∀ᵐ z ∂lam', z ∈ Q := by
    filter_upwards [hG0ae, ae_of_ae_map measurable_snd.aemeasurable hfull] with z hz hfz
    have hint : ∀ᵐ I ∂κb z.2, ‖sl I - sl z.1‖ ≤ C := hfz.mono fun I hI => by
      rw [Real.norm_eq_abs]
      exact hclose z hz (I, z.2) hI rfl
    have hi : Integrable (fun I => sl I - sl z.1) (κb z.2) :=
      Integrable.of_bound (hslm.sub_const _).aestronglyMeasurable C hint
    have hi' : Integrable sl (κb z.2) := by
      have := hi.add (integrable_const (sl z.1))
      refine this.congr (ae_of_all _ fun I => ?_)
      simp
    have := norm_integral_le_of_norm_le_const hint
    rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul, mul_one,
      Real.norm_eq_abs, abs_sub_comm] at this
    exact this
  -- back to the history
  have hQ0 : ∀ᵐ I ∂μ m, κ I (Prod.mk I ⁻¹' Qᶜ) = 0 := by
    have : ∀ᵐ z ∂μ m ⊗ₘ κ, z ∈ Q := hQae
    exact (Measure.ae_ae_of_ae_compProd this).mono fun I hI => ae_iff.1 hI
  have hpair : Measurable (fun x : markedHistory M => (x.1 m, x.1 n)) := hxm.prodMk hxn
  have hslν : ∀ᵐ I ∂ν, I.slope p = sl I := hνμ.ae_le hsl
  set A : ℕ → Set AnnularCut := fun k => {I | |sl I| ≤ k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le hslm.abs measurable_const
  have hAfin : ∀ k : ℕ, ν (A k) < ⊤ := by
    intro k
    have : ν (A k) = ν {J | |J.slope p| ≤ (k:ℝ)} := by
      refine measure_congr (hslν.mono fun I hI => ?_)
      change (|sl I| ≤ (k:ℝ)) = (|I.slope p| ≤ (k:ℝ))
      rw [hI]
    rw [this]
    exact (h1 m).2.1 k
  have hback : ∀ k : ℕ, R ((fun x => (x.1 m, x.1 n)) ⁻¹' Qᶜ ∩ (fun x => x.1 m) ⁻¹' A k) = 0 := by
    intro k
    have hfinR : IsFiniteMeasure (R.restrict ((fun x : markedHistory M => x.1 m) ⁻¹' A k)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, ← Measure.map_apply hxm (hAm k), hlawm]
      exact hAfin k
    haveI : IsFiniteMeasure (ν.restrict (A k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hAfin k⟩
    have heq : (R.restrict ((fun x : markedHistory M => x.1 m) ⁻¹' A k)).map (fun x => (x.1 m, x.1 n))
        = ν.restrict (A k) ⊗ₘ κ := by
      refine (Measure.ext_prod fun {S T} hS hT => ?_)
      rw [Measure.map_apply hpair (hS.prod hT), Measure.restrict_apply (hpair (hS.prod hT)),
        Measure.compProd_apply_prod hS hT, Measure.restrict_restrict hS]
      have e : (fun x : markedHistory M => (x.1 m, x.1 n)) ⁻¹' S ×ˢ T ∩ (fun x => x.1 m) ⁻¹' A k
          = {x | x.1 m ∈ S ∩ A k ∧ x.1 n ∈ T} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_setOf_eq]
        tauto
      rw [e, hrect (S ∩ A k) T (hS.inter (hAm k)) hT]
      have hae : (fun I : AnnularCut => I.growthLaw p (s n) T) =ᵐ[ν] fun I => κ I T :=
        Filter.Eventually.mono (hνμ.ae_le hκK) fun I hI => by simp only [hI]
      have hae' : (fun x : markedHistory M => (x.1 m).growthLaw p (s n) T) =ᵐ[R] fun x => κ (x.1 m) T :=
        ae_of_ae_map hxm.aemeasurable (p := fun I => I.growthLaw p (s n) T = κ I T)
          (by rw [hlawm]; exact hae)
      rw [lintegral_congr_ae (ae_restrict_of_ae hae'), ← hlawm,
        setLIntegral_map (hS.inter (hAm k)) (κ.measurable_coe hT) hxm]
    have h0 : (ν.restrict (A k) ⊗ₘ κ) Qᶜ = 0 := by
      rw [Measure.compProd_apply hQm.compl]
      exact lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae (hνμ.ae_le hQ0))
    rw [← heq, Measure.map_apply hpair hQm.compl, Measure.restrict_apply (hpair hQm.compl)] at h0
    exact h0
  have hQR : ∀ᵐ x ∂ R, (x.1 m, x.1 n) ∈ Q := by
    refine ae_iff.2 (measure_mono_null (t := ⋃ k : ℕ, (fun x => (x.1 m, x.1 n)) ⁻¹' Qᶜ ∩
      (fun x => x.1 m) ⁻¹' A k) (fun x hx => ?_) (measure_iUnion_null hback))
    obtain ⟨k, hk⟩ := exists_nat_ge |sl (x.1 m)|
    exact mem_iUnion.2 ⟨k, hx, hk⟩
  have hslR : ∀ᵐ x ∂ R, (x.1 m).slope p = sl (x.1 m) :=
    ae_of_ae_map hxm.aemeasurable (p := fun I => I.slope p = sl I) (by rw [hlawm]; exact hslν)
  refine ⟨φ, hφm, ?_⟩
  filter_upwards [hQR, hslR] with x hx e
  rw [e]
  exact hx

end IGBlueprint.Piece

namespace IGBlueprint.CutGeo

set_option autoImplicit false

open MeasureTheory Set Filter Topology

open scoped Real ENNReal Classical

open IGBlueprint

theorem isCompact_trace' (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)

/-- what `lineBefore` says of the curve alone -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- the cut after the piece `B` has the stub of `I` continued by `B` -/
def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he, -⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((isCompact_trace' I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace' c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

/-- The arc of the line in the strip, and the data common to the two readings. -/
theorem line_facts (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ContinuousOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      InjOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = pt (value ((A.part 0 T).run u))) ∧
      value ((A.part 0 T).run 0) = I.driver * Complex.I ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ∈ Ico 0 I.modulus) ∧
      value ((A.part 0 T).run 1) = value (A.part 0 T).finish ∧
      (A.part 0 T).start = pt (I.driver * Complex.I) ∧
      J.stub.trace = I.stub.trace ∪ (fun u => I.logPoint (value ((A.part 0 T).run u))) '' Icc 0 1 ∧
      ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace ∧
      I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
  set B := A.part 0 T with hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBstart : B.start = pt (I.driver * Complex.I) := by
    rw [hB, IGBlueprint.Lib.N31_6.start_part]
    exact hA.2.1.trans (by rfl)
  have hBt : B.trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro p hp
    rw [hBt] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have : A.run u ∈ A.trace := ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
    rcases hA.2.2.2 this with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm⟩⟩
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, B.run u = pt z ∧ z.re ∈ Ico 0 I.modulus := fun u hu =>
    hstr _ ⟨u, hu, rfl⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hrun u hu
    rw [e]; rfl
  have hfin1 : value (B.run 1) = value B.finish := rfl
  have sI := strip_facts I hI
  have hK : IsCompact B.trace := (isCompact_trace' B)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact Ico_subset_Icc_self hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hBstart]
    exact hI.2.2.2.2.2.1.symm
  refine ⟨?_, ?_, hpt, ?_, ?_, hfin1, hBstart, ?_, hfc, hjoin⟩
  · have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) := (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    intro u hu
    have h2 : ContinuousAt value (B.run u) := by
      rw [hpt u hu]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  · intro a ha b hb e
    refine hBs ha hb ?_
    rw [hpt a ha, hpt b hb]
    exact congrArg pt e
  · show value B.start = _
    rw [hBstart]; rfl
  · intro u hu
    obtain ⟨z, e, hz⟩ := hrun u hu
    rw [e]; exact hz
  · rw [hs, stubAfter, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, trace_map' B _ hfc]
    congr 1
    rw [Curve.trace, image_image]
    rfl

theorem cut_ringMap (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  have sI := strip_facts I hI
  set m := I.modulus with hmdef
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  set X := pt ⁻¹' I.fill with hX
  set R : Set ℂ := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-m)) 1 with hR
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDo' : IsOpen (D '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := IGBlueprint.Lib.RingGrowth.differentiableOn_inv isOpen_ball hDd hDb
  have hEm : MapsTo E (D '' ball 0 1) (ball 0 1) := hDb.surjOn.mapsTo_invFunOn
  have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
  have hEi : InjOn E (D '' ball 0 1) := fun x hx y hy e => by rw [← hDE x hx, ← hDE y hy, e]
  have hEimg : E '' (D '' ball 0 1) = ball 0 1 := by
    apply Subset.antisymm (image_subset_iff.2 hEm)
    intro z hz
    exact ⟨D z, mem_image_of_mem _ hz, hDb.injOn.leftInvOn_invFunOn hz⟩
  have hKball : E '' X ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hEm (hKs hx)
  set g : ℂ → Sph := fun z => I.map (pt z) with hg
  set G : ℂ → ℂ := fun z => value (g z) with hG
  have hrm : ∀ z ∈ R, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hext.1.2.2.1.mapsTo (hrm z hz)).1)
  have hgG : ∀ z ∈ R, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hgim : g '' R = pt '' (D '' ball 0 1 \ X) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, image_image]
    rfl
  have hGim : G '' R = D '' ball 0 1 \ X := by
    apply OnePoint.coe_injective.image_injective
    change _ = pt '' (D '' ball 0 1 \ X)
    rw [← hgim]
    change pt '' (G '' R) = g '' R
    rw [image_image]
    exact image_congr fun z hz => (hgG z hz).symm
  have hGi : InjOn G R := by
    intro a ha b hb e
    have h1 : g a = g b := by rw [hgG a ha, hgG b hb, e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) h1)
  have hGd : DifferentiableOn ℂ G R := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hGm : MapsTo G R (D '' ball 0 1) := fun z hz => (hGim ▸ mem_image_of_mem G hz : G z ∈ D '' ball 0 1 \ X).1
  have hFimg : (E ∘ G) '' R = ball 0 1 \ (E '' X) := by
    rw [image_comp, hGim, hEi.image_sdiff_subset hKs, hEimg]
  have hb : BijOn (E ∘ G) R (ball 0 1 \ (E '' X)) := by
    rw [← hFimg]
    exact InjOn.bijOn_image fun a ha b hb e => hGi ha hb (hEi (hGm ha) (hGm hb) e)
  have hXc : IsCompact (E '' X) := hKc.image_of_continuousOn (hEd.continuousOn.mono hKs)
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos _)
  have hw0 : (log z + m).re = 0 := by
    rw [add_re, log_re, ofReal_re, hz, Real.log_exp]
    ring
  have hfill : g z ∈ I.stub.trace := by
    have := sI.edge _ hw0
    show I.map (pt z) ∈ I.stub.trace
    rwa [AnnularCut.logPoint, ← hmdef, add_sub_cancel_right, exp_log hz0] at this
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hzc : z ∈ closure R := by
    have hw : log z + m ∈ closure (strip m) := by
      have e : strip m = re ⁻¹' Ioo 0 m := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show (log z + m).re ∈ Icc 0 m
      rw [hw0]
      exact ⟨le_rfl, hm.le⟩
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) hw)
    rw [add_sub_cancel_right, exp_log hz0] at h1
    refine closure_mono (image_subset_iff.2 fun w hw => ?_) h1
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hgc : ContinuousOn g (closure R) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (show g z ≠ pole from fun h =>
    pole_notin_outer I hI (hI.2.1 (h ▸ hsub hfill)))
  have hxX : x ∈ X := by
    show pt x ∈ I.fill
    rw [show pt x = g z from hx]
    exact hsub hfill
  have h1 : Tendsto g (𝓝[R] z) (𝓝 (pt x)) := by
    rw [show pt x = g z from hx]
    exact (hgc z hzc).mono subset_closure
  have h2 : Tendsto G (𝓝[R] z) (𝓝 x) := by
    have h3 : ContinuousAt value (pt x) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h3.tendsto.comp h1
  refine ⟨E x, mem_image_of_mem _ hxX, ?_⟩
  exact ((hEd.continuousOn.continuousAt (hDo'.mem_nhds (hKs hxX))).tendsto).comp h2

theorem time_det (e e' : PlaneRay) (s s' : ℝ) (hg : e.generated) (hg' : e'.generated)
    (heq : e.prefixTo s = e'.prefixTo s') : s = s' := by
  have htr : e.trace s = e'.trace s' := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg s), ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg' s'), heq]
  exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hg s).2.2.2 s le_rfl).2.1.1
    (htr ▸ ((hg' s').2.2.2 s' le_rfl).2.1.1)

/-- The reading of the new strip in the old one is fixed by its limit at the outer edge. -/
theorem phi_unique (I J : AnnularCut) (hI : I.marked) (hJm : 0 < J.modulus) (Φ Φ' : ℂ → ℂ)
    (hc : ContinuousOn Φ J.openStrip) (hc' : ContinuousOn Φ' J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hv' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hm' : Tendsto Φ' (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) : EqOn Φ Φ' J.openStrip := by
  have hS : IsPreconnected J.openStrip :=
    ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
    exact ⟨hJm.le, le_rfl⟩
  have hring : ∀ z ∈ I.openStrip, pt (Complex.exp (z - I.modulus)) ∈ pt '' AnnularCut.ring I.modulus := by
    intro z hz
    have h0 : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp]
      apply Real.exp_lt_exp.2
      simp; linarith [h0.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp; linarith [h0.2]
  have hg : ∀ w ∈ J.openStrip, ∃ n : ℤ, (Φ w - Φ' w).im / (2 * π) = n ∧ Φ w - Φ' w = n * (2 * π * Complex.I) := by
    intro w hw
    have h := (hv w hw).2.trans (hv' w hw).2.symm
    have h1 := hI.2.2.2.2.1.1.2.2.1.injOn (hring _ (hv w hw).1) (hring _ (hv' w hw).1) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
    have e : Φ w - Φ' w = n * (2 * π * Complex.I) := by linear_combination hn
    refine ⟨n, ?_, e⟩
    rw [e]
    simp [Real.pi_ne_zero]
  have hgc : ContinuousOn (fun w => (Φ w - Φ' w).im / (2 * π)) J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hc.sub hc')).div_const _
  have key : ∀ a ∈ J.openStrip, ∀ b ∈ J.openStrip, ¬ (Φ a - Φ' a).im / (2 * π) < (Φ b - Φ' b).im / (2 * π) := by
    intro a ha b hb hlt
    obtain ⟨na, ea, -⟩ := hg a ha
    obtain ⟨nb, eb, -⟩ := hg b hb
    have hn : na < nb := by rw [ea, eb] at hlt; exact_mod_cast hlt
    have h1 : (na : ℝ) + 1 / 2 ∈ Icc ((Φ a - Φ' a).im / (2 * π)) ((Φ b - Φ' b).im / (2 * π)) := by
      rw [ea, eb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, hc1, e⟩ := hS.intermediate_value ha hb hgc h1
    obtain ⟨n, en, -⟩ := hg c hc1
    simp only at e
    rw [en] at e
    have : (2 : ℤ) * n = 2 * na + 1 := by
      have : (2 : ℝ) * n = 2 * na + 1 := by rw [e]; ring
      exact_mod_cast this
    omega
  intro w hw
  obtain ⟨n, en, hn⟩ := hg w hw
  have hlim : Tendsto (fun z => Φ z - Φ' z) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    simpa using hm.sub hm'
  have hev : (fun z => Φ z - Φ' z) =ᶠ[𝓝[J.openStrip] (J.modulus : ℂ)] fun _ => Φ w - Φ' w := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    obtain ⟨m, em, hzm⟩ := hg z hz
    have : m = n := by
      have : (Φ z - Φ' z).im / (2 * π) = (Φ w - Φ' w).im / (2 * π) :=
        le_antisymm (not_lt.1 (key w hw z hz)) (not_lt.1 (key z hz w hw))
      rw [em, en] at this
      exact_mod_cast this
    show Φ z - Φ' z = Φ w - Φ' w
    rw [hzm, hn, this]
  exact sub_eq_zero.1 (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm

/-! ## `BackDet`: the stub and the driver of the old cut are read from the grown cut -/

theorem unit_compl_point (z : ℂ) : IsPreconnected ({pt z}ᶜ : Set Sph) := by
  have h1 : IsPreconnected ({z}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) z).isPreconnected
  have h2 : IsPreconnected (pt '' ({z}ᶜ : Set ℂ)) := h1.image _ OnePoint.continuous_coe.continuousOn
  have hd : Dense ({z}ᶜ : Set ℂ) := dense_compl_singleton z
  refine h2.subset_closure ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩ h
    exact hw (OnePoint.coe_injective h)
  · intro p hp
    have h3 : DenseRange ((↑) : ℂ → Sph) := OnePoint.denseRange_coe
    have h4 : Dense (pt '' ({z}ᶜ : Set ℂ)) :=
      h3.dense_image (show Continuous (pt : ℂ → Sph) from OnePoint.continuous_coe) hd
    exact h4 p

end IGBlueprint.CutGeo

end
