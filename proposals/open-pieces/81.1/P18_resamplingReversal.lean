import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S81Ends
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N77_5Stubs
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N3_2Closed
import IGBlueprint.Lib.N29_1SharedArc
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_5FinDisk
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N29_5FinPack
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N29_5FinCurve
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N36_2FinWidDck
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N29_8PropCross
import IGBlueprint.Lib.N29_8PropWalls
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N29_7FinScale
import IGBlueprint.Lib.N29_7FinWall
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.DefectA03Arc
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N30_1ExteriorNormalization
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N5_2













/-!
# Root of `Two common winding statistics` (node 81.1)

The node is proved from the pieces `ResamplingReversal`, `FirstEndExists`, `FirstEndCommon`,
`EndReversal`, `WindingMeasurable`, `Resample`, `CanonicalFirstEnd`.

The second statistic is the first statistic of the inverted reversed pair, so only first ends are
asked for.  Measurability of the statistic and the preservation of the two conditional laws under
disintegration are proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root811

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology


/-! ### Node text, word for word -/

def T81_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
    OrderedResampling p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧ windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

example : T81_1 := n81_1

/-! ### Pieces -/

/-- The statistic of the end at the start of the curve. -/
def firstEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

/-- The statistic of the end at infinity. -/
def lastEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r) atTop (𝓝 c)

/-- Inversion with reversal keeps the two resampling rules, with the sides exchanged. -/
def ResamplingReversal : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → OrderedResampling p.swap (P.map directedReverse)

namespace Piece

open IGBlueprint.Lib

/-- Inversion followed by reversal is continuous for the Fréchet metric, hence measurable. -/
theorem measurable_iR : Measurable invertedReverse :=
  N73_1Fin.continuous_invertedReverse.measurable

/-- Inversion followed by reversal is an involution. -/
theorem iR_iR (A : Curve) : invertedReverse (invertedReverse A) = A :=
  N77_5Stubs.invertedReverse_invol A

/-- Inversion with reversal as a measurable involution of the curve space. -/
def iRe : Curve ≃ᵐ Curve where
  toFun := invertedReverse
  invFun := invertedReverse
  left_inv := iR_iR
  right_inv := iR_iR
  measurable_toFun := measurable_iR
  measurable_invFun := measurable_iR

theorem measurable_dR : Measurable directedReverse :=
  (measurable_iR.comp measurable_fst).prodMk (measurable_iR.comp measurable_snd)

/-- The same map on pairs, as a measurable equivalence. -/
def dRe : DirectedPair ≃ᵐ DirectedPair := iRe.prodCongr iRe

theorem dRe_coe : (dRe : DirectedPair → DirectedPair) = directedReverse := by
  funext x; rfl

/-- A path on the unit interval which is constant on no subinterval. -/
def NC (F : ℝ → Sph) : Prop := ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a < b → ∃ t ∈ Icc a b, F t ≠ F a

theorem raw_iso {p : RawCurve}
    (h : ∀ a b : unitInterval, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t, (Curve.ofRaw p).run (e t) = p t := by
  obtain ⟨t, -, -, ht⟩ := h 0 1 zero_lt_one
  have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p ht
  have hm : StrictMono (N4_3Rep.Phi p) :=
    (N4_3Rep.Phi_mono p).strictMono_of_injective fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · obtain ⟨t, h1, h2, h3⟩ := h a b hl
        exact h3 (N1_1.const_of_Phi_eq hL hl.le hab ⟨h1, h2⟩)
      · obtain ⟨t, h1, h2, h3⟩ := h b a hl
        exact h3 (N1_1.const_of_Phi_eq hL hl.le hab.symm ⟨h1, h2⟩)
  refine ⟨hm.orderIsoOfSurjective _ (N4_3Rep.Phi_surj p hL), fun t => ?_⟩
  exact (N1_2.run_eq_rep _ _).trans (N1_1.rep_ofRaw_Phi hL t)

theorem exists_raw {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    ∃ p : RawCurve, (∀ t : unitInterval, p t = F t) ∧ Curve.ofFun F = Curve.ofRaw p := by
  refine ⟨⟨fun t => F t, hF.comp_continuous continuous_subtype_val fun t => t.2⟩, fun t => rfl, ?_⟩
  exact N17_2Chart.ofFun_eq fun t => rfl

theorem NC.raw {F : ℝ → Sph} (h : NC F) {p : RawCurve} (hp : ∀ t : unitInterval, p t = F t) :
    ∀ a b : unitInterval, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a := fun a b hab => by
  obtain ⟨t, ht, hne⟩ := h a a.2 b b.2 hab
  exact ⟨⟨t, a.2.1.trans ht.1, ht.2.trans b.2.2⟩, ht.1, ht.2, by rw [hp, hp]; exact hne⟩

/-- The clock of a path which is constant on no interval is an order isomorphism. -/
theorem run_iso {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (h : NC F) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t : unitInterval, (Curve.ofFun F).run (e t) = F t := by
  obtain ⟨p, hp, he⟩ := exists_raw hF
  obtain ⟨e, h1⟩ := raw_iso (h.raw hp)
  exact ⟨e, fun t => by rw [he, h1, hp]⟩

theorem rep_nc {A : Curve} (h : A.start ≠ A.finish) : NC A.run := by
  intro a ha b hb hab
  obtain ⟨t, h1, h2, h3⟩ :=
    N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne h) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  refine ⟨t, ⟨h1, h2⟩, ?_⟩
  rw [N1_2.run_eq_rep, show a = ((⟨a, ha⟩ : unitInterval) : ℝ) from rfl, N1_2.run_eq_rep]
  exact h3

theorem invert_pt' (w : ℂ) : invert (pt w) = if w = 0 then pole else pt w⁻¹ := rfl

theorem invert_ne_zero' (q : Sph) : invert q = pt 0 → q = pole := by
  intro h
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change invert (pt w) = pt 0 at h
    rw [invert_pt'] at h
    split_ifs at h with hw
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · exact absurd (OnePoint.coe_injective h) (inv_ne_zero hw)

theorem invert_zero' : invert (pt 0) = pole := by
  rw [invert_pt']
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem invert_pole' : invert pole = pt 0 := rfl

/-- The inverted reversed curve runs through the inverted points backwards. -/
theorem invertedReverse_run' {A : Curve} (h : A.start ≠ A.finish) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t : unitInterval,
      (invertedReverse A).run (e t) = invert (A.run (1 - t)) := by
  have nA := Piece.rep_nc h
  have n1 : Piece.NC fun s => A.run (1 + (0 - 1) * s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nA (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1 - a)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have h4 := hn (1 - t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    rw [show (1 : ℝ) + (0 - 1) * (1 - t) = t by ring] at h4
    rw [show (1 : ℝ) + (0 - 1) * b = 1 - b by ring] at h5
    rw [show (1 : ℝ) + (0 - 1) * a = 1 - a by ring] at h4 h5
    exact h3 (h4.trans h5.symm)
  have c1 : Continuous fun s : ℝ => A.run (1 + (0 - 1) * s) :=
    (N17_2Window.continuous_run A).comp (by fun_prop)
  obtain ⟨e₁, h1⟩ := Piece.run_iso c1.continuousOn n1
  have h1' : ∀ t : unitInterval, A.rev.run (e₁ t) = A.run (1 - t) := by
    intro t
    refine (h1 t).trans ?_
    show A.run (1 + (0 - 1) * (t : ℝ)) = A.run (1 - t)
    congr 1
    ring
  have h0 : e₁ 0 = 0 := by
    have := e₁.map_bot
    exact this
  have h11 : e₁ 1 = 1 := by
    have := e₁.map_top
    exact this
  have hrev : A.rev.start ≠ A.rev.finish := by
    intro hc
    have a0 := h1' 0
    have a1 := h1' 1
    rw [h0] at a0
    rw [h11] at a1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self] at a0 a1
    exact h (a1.symm.trans (hc.symm.trans a0))
  have nrev := Piece.rep_nc hrev
  have hinj : Function.Injective invert :=
    Function.Involutive.injective Lib.SphereTopology.invert_invert
  have n2 : Piece.NC (invert ∘ A.rev.run) := fun a ha b hb hab => by
    obtain ⟨t, t1, t2⟩ := nrev a ha b hb hab
    exact ⟨t, t1, fun e => t2 (hinj e)⟩
  have c2 : Continuous (invert ∘ A.rev.run) :=
    Lib.SphereTopology.continuous_invert.comp (N17_2Window.continuous_run _)
  obtain ⟨e₂, h2⟩ := Piece.run_iso c2.continuousOn n2
  refine ⟨e₁.trans e₂, fun t => ?_⟩
  show (invertedReverse A).run (e₂ (e₁ t)) = _
  refine (h2 (e₁ t)).trans ?_
  show invert (A.rev.run (e₁ t)) = _
  rw [h1' t]

theorem iso_mem_Ioo' (e : unitInterval ≃o unitInterval) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : ((e t : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : unitInterval) < t := ht.1
  have h1 : t < (1 : unitInterval) := ht.2
  have e0 : e 0 = 0 := e.map_bot
  have e1 : e 1 = 1 := e.map_top
  have a := e.strictMono h0
  have b := e.strictMono h1
  rw [e0] at a
  rw [e1] at b
  exact ⟨a, b⟩

/-- Inversion with reversal keeps a curve from zero to infinity avoiding both ends inside. -/
theorem proper_iR {A : Curve} (hA : A ∈ properCurves) :
    invertedReverse A ∈ properCurves := by
  have hne : A.start ≠ A.finish := by
    rw [hA.1, hA.2.1]
    exact OnePoint.coe_ne_infty 0
  obtain ⟨e, he⟩ := invertedReverse_run' hne
  have hs : (invertedReverse A).start = pt 0 := by
    have h := he 0
    rw [show e 0 = 0 from e.map_bot] at h
    simp only [Set.Icc.coe_zero, sub_zero] at h
    exact h.trans ((congrArg invert hA.2.1).trans invert_pole')
  have hf : (invertedReverse A).finish = pole := by
    have h := he 1
    rw [show e 1 = 1 from e.map_top] at h
    simp only [Set.Icc.coe_one, sub_self] at h
    exact h.trans ((congrArg invert hA.1).trans invert_zero')
  refine ⟨hs, hf, Set.disjoint_left.2 ?_⟩
  rintro q ⟨u, hu, rfl⟩ hq
  set v : unitInterval := e.symm ⟨u, hu.1.le, hu.2.le⟩ with hv
  have hvI : (v : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    iso_mem_Ioo' e.symm (t := ⟨u, hu.1.le, hu.2.le⟩) hu
  have h := he v
  rw [hv, e.apply_symm_apply] at h
  have hmem : A.run (1 - v) ∈ A.openTrace :=
    ⟨1 - v, ⟨by linarith [hvI.2], by linarith [hvI.1]⟩, rfl⟩
  refine hA.2.2.le_bot ⟨hmem, ?_⟩
  change (invertedReverse A).run u = pt 0 ∨ (invertedReverse A).run u = pole at hq
  change A.run (1 - v) = pt 0 ∨ A.run (1 - v) = pole
  have hb : (invertedReverse A).run u = invert (A.run (1 - v)) := h
  rcases hq with hq | hq
  · exact Or.inr (invert_ne_zero' _ (hb.symm.trans hq))
  · refine Or.inl ?_
    have h2 := congrArg invert (hb.symm.trans hq)
    rwa [Lib.SphereTopology.invert_invert, invert_pole'] at h2

theorem swap_swap (p : PairParameters) : p.swap.swap = p := by
  cases p
  simp [PairParameters.swap]

theorem swap_good {p : PairParameters} (hp : p.good) : p.swap.good :=
  ⟨hp.1, sub_pos.2 hp.2.2, sub_lt_self _ hp.2.1⟩

/-- A disintegration along a reading of the pair is carried to the inverted reversed pair, provided
the property of the conditional laws is carried along by inversion with reversal. -/
theorem conditional_reverse {P : Measure DirectedPair} {F G : DirectedPair → Curve}
    (hF : Measurable F) (hG : Measurable G)
    (hFd : ∀ x, F (directedReverse x) = invertedReverse (F x))
    (hGd : ∀ x, G (directedReverse x) = invertedReverse (G x))
    {R R' : Curve → Measure Curve → Prop} (h : Conditional P F G R)
    (hR : ∀ A M, IsProbabilityMeasure M → R A M →
      R' (invertedReverse A) (M.map invertedReverse)) :
    Conditional (P.map directedReverse) F G R' := by
  obtain ⟨K, hK, hRK⟩ := h
  have hK1 := N29_2.given_comp_output hK measurable_iR
  have hK2 : Given P (invertedReverse ∘ F) (invertedReverse ∘ G)
      ((fun x => (K x).map invertedReverse) ∘ invertedReverse) :=
    (N14_4.given_comp_iff measurable_iR measurable_iR iR_iR).2 hK1
  have e1 : F ∘ directedReverse = invertedReverse ∘ F := funext hFd
  have e2 : G ∘ directedReverse = invertedReverse ∘ G := funext hGd
  have hK3 : Given P (F ∘ directedReverse) (G ∘ directedReverse)
      ((fun x => (K x).map invertedReverse) ∘ invertedReverse) := by
    rw [e1, e2]; exact hK2
  refine ⟨_, N14_1.given_map measurable_dR hF hG hK3, ?_⟩
  have hm : (P.map directedReverse).map F = (P.map F).map iRe := by
    rw [Measure.map_map hF measurable_dR, Measure.map_map iRe.measurable hF, e1]
    rfl
  rw [hm, iRe.measurableEmbedding.ae_map_iff]
  filter_upwards [hRK, hK.2.2.2.1] with x hx hpx
  show R' (invertedReverse x) ((K (invertedReverse (invertedReverse x))).map invertedReverse)
  rw [iR_iR]
  exact hR _ _ hpx hx

section Lines

open Function IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-! ### The exponential chart of the packed plane -/

/-- The exponential chart sends the left end of the diamond to the origin. -/
theorem xp_neg : expPacked (pt (-1)) = pt 0 := ite_eq_left rfl

/-- The exponential chart sends the right end of the diamond to the pole. -/
theorem xp_one : expPacked (pt 1) = pole := by
  unfold expPacked
  rw [ite_eq_right (fun h => by
    have := OnePoint.coe_injective h
    norm_num at this), ite_eq_left rfl]

/-- On packed points the exponential chart is the exponential of the unpacked point. -/
theorem xp_pk (w : ℂ) : expPacked (pt (pk w)) = pt (Complex.exp w) := by
  have h1 : pt (pk w) ≠ pt (-1) := fun h => neg_one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem w)
  have h2 : pt (pk w) ≠ pt 1 := fun h => one_notMem_Diam (OnePoint.coe_injective h ▸ pk_mem w)
  unfold expPacked
  rw [ite_eq_right h1, ite_eq_right h2, unpack_pk]

theorem norm_exp_unpk' (w : ℂ) : ‖Complex.exp (unpk w)‖ = Real.exp (spread w.re) := by
  rw [Complex.norm_exp]; congr 1; simp [unpk]

theorem xp_diam {w : ℂ} (hw : w ∈ Diam) : expPacked (pt w) = pt (Complex.exp (unpk w)) := by
  conv_lhs => rw [← pk_unpk hw]
  exact xp_pk _

/-- The exponential chart is continuous on the diamond with its two ends. -/
theorem xp_cont : ContinuousOn (fun w : ℂ => expPacked (pt w)) {w | w ∈ Diam ∨ w = 1 ∨ w = -1} := by
  have e : {w : ℂ | w ∈ Diam ∨ w = 1 ∨ w = -1} = Diam ∪ ({1} ∪ {-1}) := rfl
  have hre : ∀ {w : ℂ}, w ∈ Diam → w.re ∈ Ioo (-1 : ℝ) 1 := fun hw => abs_lt.1 (diam_bounds hw).1
  have hpi := Real.pi_pos
  have key : ∀ {w₀ : ℂ} {y : Sph}, Tendsto (fun w : ℂ => pt (Complex.exp (unpk w))) (𝓝[Diam] w₀) (𝓝 y) →
      (w₀ = 1 ∨ w₀ = -1) → expPacked (pt w₀) = y →
      ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Diam ∪ ({1} ∪ {-1})) w₀ := by
    intro w₀ y h1 h2 h3
    have hfin : ∀ c : ℂ, ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) {c} w₀ := fun c => by
      by_cases hc : w₀ = c
      · rw [hc]; exact continuousWithinAt_singleton
      · exact continuousWithinAt_of_notMem_closure (by rw [closure_singleton]; exact hc)
    refine ContinuousWithinAt.union ?_ ((hfin 1).union (hfin (-1)))
    show Tendsto _ _ (𝓝 (expPacked (pt w₀)))
    rw [h3]
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun w hw => (xp_diam hw).symm)
  rw [e]
  rintro w (hw | rfl | rfl)
  · have h1 : ContinuousOn (fun w : ℂ => pt (Complex.exp (unpk w))) Diam :=
      OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn continuousOn_unpk)
    have h2 : ContinuousAt (fun w : ℂ => expPacked (pt w)) w :=
      ((h1 w hw).continuousAt (isOpen_Diam.mem_nhds hw)).congr
        (by filter_upwards [isOpen_Diam.mem_nhds hw] with v hv using (xp_diam hv).symm)
    exact h2.continuousWithinAt
  · refine key (y := pole) ?_ (Or.inl rfl) xp_one
    have h1 : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝[Diam] 1) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => ?_⟩
      · have : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝 1) (𝓝 (π / 2 * (1 : ℂ).re)) :=
          (continuous_const.mul Complex.continuous_re).tendsto _
        rw [Complex.one_re, mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · show π / 2 * w.re < π / 2
        nlinarith [(hre hw).2]
    have h2 : Tendsto (fun w : ℂ => ‖Complex.exp (unpk w)‖) (𝓝[Diam] 1) atTop := by
      simp only [norm_exp_unpk']
      exact Real.tendsto_exp_atTop.comp (Real.tendsto_tan_pi_div_two.comp h1)
    have h3 : Tendsto (fun w : ℂ => Complex.exp (unpk w)) (𝓝[Diam] 1) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 h2
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at h3
    exact tendsto_comap_iff.1 h3
  · refine key (y := pt 0) ?_ (Or.inr rfl) xp_neg
    have h1 : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝[Diam] (-1)) (𝓝[>] (-(π / 2))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => ?_⟩
      · have : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝 (-1)) (𝓝 (π / 2 * (-1 : ℂ).re)) :=
          (continuous_const.mul Complex.continuous_re).tendsto _
        rw [show (-1 : ℂ).re = -1 by simp, mul_neg_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · show -(π / 2) < π / 2 * w.re
        nlinarith [(hre hw).1]
    have h2 : Tendsto (fun w : ℂ => ‖Complex.exp (unpk w)‖) (𝓝[Diam] (-1)) (𝓝 0) := by
      simp only [norm_exp_unpk']
      exact Real.tendsto_exp_atBot.comp (Real.tendsto_tan_neg_pi_div_two.comp h1)
    exact (OnePoint.continuous_coe.tendsto _).comp (tendsto_zero_iff_norm_tendsto_zero.2 h2)

/-- Inside the open unit interval the exponential chart of a line is the exponential of the line. -/
theorem xp_arc {f : ℝ → ℂ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    expPacked (pt (lineArc f u)) = pt (Complex.exp (f (lt u))) := by
  rw [lineArc_mid hu, xp_pk]

/-! ### Images of curves -/

/-- A curve mapped by two functions which agree on its trace. -/
theorem cmap_congr {X : Curve} {f g : SphereMap} (h : ∀ x ∈ X.trace, f x = g x) : X.map f = X.map g :=
  N1_2.ofFun_congr fun s hs => h _ ⟨s, hs, rfl⟩

/-- Mapping a curve twice is mapping it by the composition, for maps continuous where they act. -/
theorem cmap_comp {X : Curve} {f g : SphereMap} (hf : ContinuousOn f X.trace) (hg : ContinuousOn g (f '' X.trace)) :
    (X.map f).map g = X.map (g ∘ f) :=
  N17_2Chart.map_map (isCompact_Icc.image (N17_2Window.continuous_run X))
    ((isCompact_Icc.image (N17_2Window.continuous_run X)).image_of_continuousOn hf) Subset.rfl hf
    (mapsTo_image _ _) hg

/-- A lens can be rescaled so that its chart has the chosen size. -/
theorem scale_exists {l : Lens} (hL : LiftOK l) : ∃ r : ℝ, 0 < r ∧ (dil l r).scaled := by
  have hd : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)
  have hne : {i | planeList i ∈ l.physical}.Nonempty := by
    obtain ⟨i, hi⟩ := hd.exists_mem_open (physical_open l)
      ⟨_, mem_image_of_mem _ (hL.maps (show Complex.I ∈ H by show 0 < Complex.I.im; simp))⟩
    exact ⟨i, hi⟩
  obtain ⟨w, hw, hwe⟩ := Nat.sInf_mem hne
  obtain ⟨z, hz, rfl⟩ := hL.surj hw
  have hz0 : z ≠ 0 := fun h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨‖z‖, hr, (‖z‖⁻¹ : ℝ) * z, ?_, ?_, ?_⟩
  · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    have : 0 < z.im := hz
    rw [Complex.im_ofReal_mul]; positivity
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · show Complex.exp ((dil l ‖z‖).liftMap _) = _
    rw [liftMap_dil, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
    exact hwe

/-! ### Lines on the log plane -/

/-- A translate of a proper line by a whole number of turns is a proper line. -/
theorem proper_deck {f : ℝ → ℂ} (hf : ProperLine f) (n : ℤ) : ProperLine (deck n ∘ f) := by
  have hre : Complex.re ∘ (deck n ∘ f) = Complex.re ∘ f := by
    funext t; simp [deck, fullTurn]
  refine ⟨?_, fun a b h => hf.inj ?_, by rw [hre]; exact hf.lo, by rw [hre]; exact hf.hi⟩
  · have := hf.cont; unfold deck; fun_prop
  · simpa [deck] using h

/-- An injective continuous time correspondence on `[0,1]` is an increasing change of time after
rescaling. -/
theorem exists_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval) (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval, R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring

/-- An arc of one line inside the other line is a common piece. -/
theorem shared_of_sub {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ)
    (hIb : b.I = univ) {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) : a.sharedAny b := by
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Injective ATime := fun u v he => mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have h1 : 0 ≤ (t-s)*u := mul_nonneg (sub_nonneg.2 hst.le) hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right (sub_nonneg.2 hst.le) hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let R := invFun b.pos ∘ a.pos ∘ ATime
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos (ATime u) :=
    invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hRc : ContinuousOn R unitInterval :=
    (continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu => hsub (mem_image_of_mem _ (hMap hu))
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    exact hAi (ha.inj (by rw [← hR u hu, ← hR v hv, he]))
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (a.pos (ATime u)), hpt.comp (ha.cont.comp (hAc.comp continuous_subtype_val))⟩
  let B : RawCurve := ⟨fun u => pt (b.pos (R 0 + (R 1 - R 0) * u)),
    hpt.comp (hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (a.pos (ATime u)) = pt (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ)))
    rw [← he u, hR u u.2]
  refine ⟨s, by rw [hIa]; trivial, t, by rw [hIa]; trivial, R 0, by rw [hIb]; trivial, R 1, by rw [hIb]; trivial, hst,
    fun h => zero_ne_one (hRi h0 h1 h), ?_⟩
  have haeq : a.piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : b.piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  rw [haeq, hbeq]
  exact Quot.sound hcost

/-- An arc of `g` inside `f` contains an arc of `f` inside `g`. -/
theorem sub_symm {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (hst : s < t)
    (hsub : g '' Icc s t ⊆ range f) : ∃ s' t', s' < t' ∧ f '' Icc s' t' ⊆ range g := by
  let R := invFun f ∘ g
  have hR : ∀ u ∈ Icc s t, f (R u) = g u := fun u hu => invFun_eq (hsub (mem_image_of_mem _ hu))
  have hRc : ContinuousOn R (Icc s t) :=
    (continuousOn_time hf).comp hg.cont.continuousOn fun u hu => hsub (mem_image_of_mem _ hu)
  have ms : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have mt : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hne : R s ≠ R t := fun e => hst.ne (hg.inj (by rw [← hR s ms, ← hR t mt, e]))
  refine ⟨min (R s) (R t), max (R s) (R t), min_lt_max.2 hne, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h1 := intermediate_value_uIcc (f := R) (a := s) (b := t) (by rwa [uIcc_of_le hst.le])
  obtain ⟨u, hu, rfl⟩ := h1 hv
  rw [uIcc_of_le hst.le] at hu
  exact ⟨u, (hR u hu).symm⟩

theorem proper_of_line {a : Passage} (h : a.line) : ProperLine a.pos ∧ a.I = univ :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.1⟩

theorem deck_comp (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ deck n ∘ f = deck (m + n) ∘ f := by
  funext t; exact deck_add _ _ _

/-! ### The primitive form of the order of two lines -/

/-- Two proper lines `f ≤ g ≤ f + 2πi` without common arcs. -/
structure Core (f g : ℝ → ℂ) : Prop where
  lf : ProperLine f
  lg : ProperLine g
  lo : Below f g
  hi : Below g (deck 1 ∘ f)
  n1 : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g
  n2 : ∀ s t : ℝ, s < t → ¬ g '' Icc s t ⊆ range (deck 1 ∘ f)

/-- Ordered lifts give the primitive form of the order. -/
theorem core_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Core a.pos b.pos := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, H⟩ := h
  obtain ⟨fa, ia⟩ := proper_of_line ha
  obtain ⟨fb, ib⟩ := proper_of_line hb
  obtain ⟨l1, l2, n1, n2, -⟩ := H 0
  have ea : (a.translate 0).pos = a.pos := deck_zero_comp _
  have eb : (b.translate 0).pos = b.pos := deck_zero_comp _
  refine ⟨fa,fb,?_,?_,fun s t hst hs => ?_,fun s t hst hs => ?_⟩
  · have : Below (a.translate 0).pos (b.translate 0).pos := ⟨l1.1, l1.2.1⟩
    rwa [ea, eb] at this
  · have : Below (b.translate 0).pos (deck 1 ∘ a.pos) := ⟨l2.1, l2.2.1⟩
    rwa [eb] at this
  · exact n1 (shared_of_sub (by rw [ea]; exact fa) (by rw [eb]; exact fb) ia ib hst (by rw [ea, eb]; exact hs))
  · exact n2 (shared_of_sub (by rw [eb]; exact fb) (proper_deck fa 1) ib ia hst (by rw [eb]; exact hs))

section CoreLemmas

variable {f g : ℝ → ℂ}

/-- Translation of two ordered lines. -/
theorem below_trans (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) :
    Below (deck n ∘ f) (deck n ∘ g) := by
  have key (z : ℂ) : deck n (deck (-n) z) = z := by simp only [deck]; push_cast; ring
  have a (z : ℂ) := side_deck hf 0 n (deck (-n) z)
  have b (z : ℂ) := side_deck hg 0 n (deck (-n) z)
  simp only [key,zero_add,deck_zero_comp] at a b
  exact ⟨fun z hz => (b z).2.2 (h.1 ((a z).2.1 hz)),fun z hz => (a z).1.2 (h.2 ((b z).1.1 hz))⟩

theorem sub_trans {S : Set ℝ} (n : ℤ) : (deck n ∘ f) '' S ⊆ range (deck n ∘ g) ↔ f '' S ⊆ range g := by
  have hi : Injective (deck n) := fun x y h => add_right_cancel h
  rw [image_comp,range_comp,image_subset_image_iff hi]

theorem Core.trans (h : Core f g) (n : ℤ) : Core (deck n ∘ f) (deck n ∘ g) := by
  have e : deck 1 ∘ deck n ∘ f = deck n ∘ deck 1 ∘ f := by rw [deck_comp,deck_comp,add_comm]
  refine ⟨proper_deck h.lf n,proper_deck h.lg n,below_trans h.lf h.lg h.lo n,?_,fun s t hst => ?_,
    fun s t hst => ?_⟩
  · rw [e]; exact below_trans h.lg (proper_deck h.lf 1) h.hi n
  · rw [sub_trans]; exact h.n1 s t hst
  · rw [e,sub_trans]; exact h.n2 s t hst

theorem proper_time (h : ProperLine f) (o : ℝ ≃o ℝ) : ProperLine (f ∘ o) :=
  ⟨h.cont.comp o.continuous,h.inj.comp o.injective,h.lo.comp o.tendsto_atBot,h.hi.comp o.tendsto_atTop⟩

theorem range_time (f : ℝ → ℂ) (o : ℝ ≃o ℝ) : range (f ∘ o) = range f := o.surjective.range_comp f

theorem up_congr (h : range f = range g) : upSet f = upSet g := by unfold upSet; rw [h]

theorem down_congr (h : range f = range g) : downSet f = downSet g := by unfold downSet; rw [h]

theorem below_congr {f' g' : ℝ → ℂ} (hf : range f = range f') (hg : range g = range g') (h : Below f g) :
    Below f' g' := by
  unfold Below at h ⊢
  rwa [up_congr hf,up_congr hg,down_congr hf,down_congr hg] at h

theorem arc_time (o : ℝ ≃o ℝ) (s t : ℝ) : (f ∘ o) '' Icc s t = f '' Icc (o s) (o t) := by
  rw [image_comp,o.image_Icc]

/-- The primitive form does not see a change of time. -/
theorem Core.time (h : Core f g) (o o' : ℝ ≃o ℝ) : Core (f ∘ o) (g ∘ o') := by
  have e : range (deck 1 ∘ f) = range (deck 1 ∘ f ∘ o) := by
    rw [←Function.comp_assoc,range_time]
  refine ⟨proper_time h.lf o,proper_time h.lg o',below_congr (range_time f o).symm (range_time g o').symm h.lo,
    below_congr (range_time g o').symm e h.hi,fun s t hst => ?_,fun s t hst => ?_⟩
  · rw [arc_time,range_time]; exact h.n1 _ _ (o.strictMono hst)
  · rw [arc_time,←e]; exact h.n2 _ _ (o'.strictMono hst)

theorem range_sub (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (h' : Below g f) :
    range f ⊆ range g := by
  rintro _ ⟨t,rfl⟩
  exact mem_range_of_notMem hg (h.down hf t) (h'.up hf t)

/-- The primitive form fixes the sheet of the second line. -/
theorem Core.sheet (h : Core f g) {n : ℤ} (h' : Core f (deck n ∘ g)) : n = 0 := by
  have hb := h.lo.trans h.hi
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have h1 := below_trans h.lg (proper_deck h.lf 1) h.hi n
    rw [deck_comp] at h1
    have h2 := h1.trans (below_deck h.lf hb (by omega : n+1 ≤ 0))
    rw [deck_zero_comp] at h2
    exact h'.n1 0 1 zero_lt_one ((image_subset_range _ _).trans (range_sub h.lf h'.lg h'.lo h2))
  · have h1 := (below_deck h.lf hb (by omega : 1 ≤ n)).trans (below_trans h.lf h.lg h.lo n)
    exact h'.n2 0 1 zero_lt_one ((image_subset_range _ _).trans (range_sub h'.lg (proper_deck h.lf 1) h'.hi h1))

/-- The half turn of a line, run backwards. -/
def ngl (f : ℝ → ℂ) (t : ℝ) : ℂ := -f (-t)

theorem ngl_ngl (f : ℝ → ℂ) : ngl (ngl f) = f := by funext t; simp [ngl]

theorem proper_ngl (h : ProperLine f) : ProperLine (ngl f) := by
  refine ⟨(h.cont.comp continuous_neg).neg,fun s t hst => neg_injective (h.inj (neg_injective hst)),?_,?_⟩
  · have := tendsto_neg_atTop_atBot.comp (h.hi.comp tendsto_neg_atBot_atTop)
    exact this
  · have := tendsto_neg_atBot_atTop.comp (h.lo.comp tendsto_neg_atTop_atBot)
    exact this

theorem range_ngl (f : ℝ → ℂ) : range (ngl f) = (Homeomorph.neg ℂ) '' range f := by
  ext z; constructor
  · rintro ⟨t,rfl⟩; exact ⟨_,⟨-t,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨-t,by simp [ngl]⟩

theorem comp_ngl (f : ℝ → ℂ) (z w : ℂ) :
    z ∈ connectedComponentIn (range (ngl f))ᶜ w ↔ -z ∈ connectedComponentIn (range f)ᶜ (-w) := by
  have h := fun (w : ℂ) (hw : w ∈ (range f)ᶜ) => (Homeomorph.neg ℂ).image_connectedComponentIn hw
  have e : (range (ngl f))ᶜ = (Homeomorph.neg ℂ) '' (range f)ᶜ := by
    rw [range_ngl,image_compl_eq (Homeomorph.neg ℂ).bijective]
  by_cases hw : -w ∈ (range f)ᶜ
  · have h1 := h _ hw
    rw [←e] at h1
    have h2 : (Homeomorph.neg ℂ) (-w) = w := neg_neg w
    rw [h2] at h1
    rw [←h1]
    constructor
    · rintro ⟨u,hu,rfl⟩; change - -u ∈ _; rwa [neg_neg]
    · exact fun hz => ⟨_,hz,neg_neg z⟩
  · have hw' : w ∉ (range (ngl f))ᶜ := by
      rw [e]; rintro ⟨u,hu,rfl⟩; exact hw (by change - -u ∈ _; rwa [neg_neg])
    rw [connectedComponentIn_eq_empty hw,connectedComponentIn_eq_empty hw']
    simp

theorem up_ngl (f : ℝ → ℂ) (z : ℂ) : z ∈ upSet (ngl f) ↔ -z ∈ downSet f := by
  unfold upSet downSet
  simp only [mem_ofPred_eq,comp_ngl]
  constructor
  · intro h
    filter_upwards [tendsto_neg_atBot_atTop.eventually h] with y hy
    simpa using hy
  · intro h
    filter_upwards [tendsto_neg_atTop_atBot.eventually h] with y hy
    simpa using hy

theorem down_ngl (f : ℝ → ℂ) (z : ℂ) : z ∈ downSet (ngl f) ↔ -z ∈ upSet f := by
  have h := up_ngl (ngl f) (-z)
  rw [ngl_ngl,neg_neg] at h
  exact h.symm

theorem below_ngl (h : Below f g) : Below (ngl g) (ngl f) :=
  ⟨fun z hz => (down_ngl f z).2 (h.2 ((down_ngl g z).1 hz)),fun z hz => (up_ngl g z).2 (h.1 ((up_ngl f z).1 hz))⟩

theorem ngl_deck (n : ℤ) (f : ℝ → ℂ) : ngl (deck n ∘ f) = deck (-n) ∘ ngl f := by
  funext t; simp only [ngl,comp_apply,deck]; push_cast; ring

theorem sub_ngl {s t : ℝ} : (ngl f) '' Icc s t ⊆ range (ngl g) ↔ f '' Icc (-t) (-s) ⊆ range g := by
  constructor
  · rintro h _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := h (mem_image_of_mem _ (show -u ∈ Icc s t from ⟨by linarith [hu.2],by linarith [hu.1]⟩))
    exact ⟨-v,neg_injective (hv.trans (by simp [ngl]))⟩
  · rintro h _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := h (mem_image_of_mem _ (show -u ∈ Icc (-t) (-s) from ⟨by linarith [hu.2],by linarith [hu.1]⟩))
    exact ⟨-v,by simp only [ngl,neg_neg]; rw [hv]⟩

/-- The half turn of an ordered pair, with the second line one sheet higher. -/
theorem Core.neg (h : Core f g) : Core (ngl f) (deck 1 ∘ ngl g) := by
  have pf := proper_ngl h.lf
  have pg := proper_ngl h.lg
  have h1 := below_ngl h.lo
  have h2 := below_ngl h.hi
  rw [ngl_deck] at h2
  have h3 := below_trans (proper_deck pf (-1)) pg h2 1
  rw [deck_comp,show (1 : ℤ) + -1 = 0 from rfl,deck_zero_comp] at h3
  refine ⟨pf,proper_deck pg 1,h3,below_trans pg pf h1 1,fun s t hst hs => ?_,fun s t hst hs => ?_⟩
  · have e : deck 1 ∘ ngl g = ngl (deck (-1) ∘ g) := by rw [ngl_deck,neg_neg]
    rw [e,sub_ngl] at hs
    have h4 : (deck 1 ∘ f) '' Icc (-t) (-s) ⊆ range g := by
      have := (sub_trans (f := f) (g := deck (-1) ∘ g) (S := Icc (-t) (-s)) 1).2 hs
      rwa [deck_comp,show (1 : ℤ) + -1 = 0 from rfl,deck_zero_comp] at this
    obtain ⟨s',t',h5,h6⟩ := sub_symm h.lg (proper_deck h.lf 1) (neg_lt_neg hst) h4
    exact h.n2 _ _ h5 h6
  · rw [sub_trans,sub_ngl] at hs
    obtain ⟨s',t',h5,h6⟩ := sub_symm h.lf h.lg (neg_lt_neg hst) hs
    exact h.n1 _ _ h5 h6

theorem sides_closure (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) :
    range f ⊆ closure (downSet g) ∧ range g ⊆ closure (upSet f) := by
  constructor
  · rintro _ ⟨t,rfl⟩; exact (mem_closure_downSet hg).2 (h.down hf t)
  · rintro _ ⟨t,rfl⟩; exact (mem_closure_upSet hf).2 (h.up hg t)

theorem not_shared {a b : Passage} (ha : Continuous a.pos) (hb : Continuous b.pos)
    (h : ∀ s t : ℝ, s < t → ¬ a.pos '' Icc s t ⊆ range b.pos) : ¬ a.sharedAny b := by
  rintro ⟨s,-,u,-,t,-,v,-,hsu,-,he⟩
  have tr (c : Passage) (hc : Continuous c.pos) (s u : ℝ) :
      (c.piece s u).trace = pt '' ((fun x => c.pos (s+(u-s)*x)) '' unitInterval) := by
    have h1 : Continuous fun x : ℝ => pt (c.pos (s+(u-s)*x)) :=
      OnePoint.continuous_coe.comp (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))
    unfold Passage.piece
    rw [N5_2.trace_ofFun h1.continuousOn,image_image]
  have h1 := tr a ha s u
  rw [he,tr b hb t v] at h1
  have h2 := (image_injective.2 (fun x y e => OnePoint.coe_injective e : Injective pt)) h1
  refine h s u hsu ?_
  rintro _ ⟨x,hx,rfl⟩
  have hx' : a.pos x ∈ (fun x => a.pos (s+(u-s)*x)) '' unitInterval := by
    refine ⟨(x-s)/(u-s),⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩,?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ (sub_pos.2 hsu).ne',add_sub_cancel]
  rw [←h2] at hx'
  obtain ⟨y,-,hy⟩ := hx'
  exact ⟨_,hy⟩

theorem noShare_of (h : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) : NoShare f g := fun x y _ _ hxy _ he =>
  h x y hxy (he ▸ image_subset_range _ _)

end CoreLemmas

/-- The primitive form gives the ordered lifts. -/
theorem ordered_of_core {a b : Passage} {A B : Curve} (ha : a.lifts A) (hb : b.lifts B) (h : Core a.pos b.pos) :
    orderedLifts a b (A,B) := by
  refine ⟨ha,hb,fun i => ?_⟩
  have hi := h.trans i
  have e : (a.translate (i+1)).pos = deck 1 ∘ (a.translate i).pos := by
    show deck (i+1) ∘ a.pos = deck 1 ∘ deck i ∘ a.pos
    rw [deck_comp,add_comm]
  have pc := proper_deck hi.lf 1
  have hH : Below (b.translate i).pos (a.translate (i+1)).pos := by rw [e]; exact hi.hi
  have pc' : ProperLine (a.translate (i+1)).pos := by rw [e]; exact pc
  have n2' : ∀ s t : ℝ, s < t → ¬ (b.translate i).pos '' Icc s t ⊆ range (a.translate (i+1)).pos := by
    rw [e]; exact hi.n2
  obtain ⟨c1,c2⟩ := sides_closure hi.lf hi.lg hi.lo
  obtain ⟨c3,c4⟩ := sides_closure hi.lg pc' hH
  refine ⟨⟨hi.lo.1,hi.lo.2,c1,c2⟩,⟨hH.1,hH.2,c3,c4⟩,not_shared hi.lf.cont hi.lg.cont hi.n1,
    not_shared hi.lg.cont pc'.cont n2',?_⟩
  exact logPartition_of hi.lf hi.lg e hi.lo hH (noShare_of hi.n1) fun x y x' y' hxy hxy' he =>
    n2' x' y' hxy' (he ▸ image_subset_range _ _)

/-! ### The lifts of one curve -/

theorem sig_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t, N74_1Ray.sig t = x := by
  refine ⟨Real.log (x/(1-x)),?_⟩
  have h1 : 0 < 1-x := sub_pos.2 hx.2
  unfold N74_1Ray.sig
  rw [Real.exp_log (div_pos hx.1 h1)]
  field_simp
  ring

/-- A strictly increasing function of the points between the ends, extended to the ends. -/
theorem exists_iso {g : ℝ → ℝ} (hg : StrictMono g) (hm : ∀ t, g t ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, g t = x) :
    ∃ E : unitInterval ≃o unitInterval, E 0 = 0 ∧ E 1 = 1 ∧
      ∀ t, (E ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : ℝ) = g t := by
  classical
  have hmid (u : unitInterval) (h0 : u ≠ 0) (h1 : u ≠ 1) : ∃ t, N74_1Ray.sig t = u := sig_onto
    ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩
  have h01 : (1 : unitInterval) ≠ 0 := one_ne_zero
  let F : unitInterval → unitInterval := fun u => if u = 0 then 0 else if u = 1 then 1 else
    ⟨g (Real.log ((u : ℝ)/(1-u))),(hm _).1.le,(hm _).2.le⟩
  have F0 : F 0 = 0 := by simp [F]
  have F1 : F 1 = 1 := by simp [F]
  have Fs (t : ℝ) : F ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ = ⟨g t,(hm t).1.le,(hm t).2.le⟩ := by
    have a0 : (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : unitInterval) ≠ 0 :=
      fun h => (N74_1Ray.sig_pos t).ne' (congrArg Subtype.val h)
    have a1 : (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : unitInterval) ≠ 1 :=
      fun h => (N74_1Ray.sig_lt_one t).ne (congrArg Subtype.val h)
    simp only [F,a0,a1,ite_false,N74_1Ray.log_sig]
  have hF : StrictMono F := by
    intro u v huv
    have hv0 : v ≠ 0 := fun h => by rw [h] at huv; exact not_lt_of_ge u.2.1 huv
    have hu1 : u ≠ 1 := fun h => by rw [h] at huv; exact not_lt_of_ge v.2.2 huv
    by_cases hu : u = 0
    · rw [hu,F0]
      by_cases hv : v = 1
      · rw [hv,F1]; exact zero_lt_one
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ from Subtype.ext ht.symm,Fs]; exact (hm t).1
    · obtain ⟨s,hs'⟩ := hmid u hu hu1
      rw [show u = ⟨N74_1Ray.sig s,N74_1Ray.sig_mem s⟩ from Subtype.ext hs'.symm,Fs]
      by_cases hv : v = 1
      · rw [hv,F1]; exact (hm s).2
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ from Subtype.ext ht.symm,Fs]
        refine hg (N74_1Ray.sig_strictMono.lt_iff_lt.1 ?_)
        rw [hs',ht]; exact huv
  have hFs : Function.Surjective F := by
    intro v
    by_cases hv0 : v = 0
    · exact ⟨0,hv0 ▸ F0⟩
    by_cases hv1 : v = 1
    · exact ⟨1,hv1 ▸ F1⟩
    obtain ⟨t,ht⟩ := hs v ⟨lt_of_le_of_ne v.2.1 fun h => hv0 (Subtype.ext h.symm),
      lt_of_le_of_ne v.2.2 fun h => hv1 (Subtype.ext h)⟩
    exact ⟨⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩,by rw [Fs]; exact Subtype.ext ht⟩
  exact ⟨hF.orderIsoOfSurjective F hFs,F0,F1,fun t => congrArg Subtype.val (Fs t)⟩

theorem arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => pt (lineArc f t)) unitInterval :=
  OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)

theorem exp_arc_cont {f : ℝ → ℂ} (hf : ProperLine f) :
    ContinuousOn (fun t => expPacked (pt (lineArc f t))) unitInterval :=
  xp_cont.comp (lineArc_continuousOn hf) fun t ht => by
    rcases Icc_cases ht with rfl | rfl | h
    · exact Or.inr (Or.inr lineArc_zero)
    · exact Or.inr (Or.inl lineArc_one)
    · exact Or.inl (lineArc_mem h)

theorem packed_fun (a : Passage) : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) :=
  N1_2.ofFun_congr fun u _ => by
    unfold lineArc
    split_ifs <;> rfl

theorem exp_fun {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun fun t => expPacked (pt (lineArc a.pos t)) := by
  rw [packed_fun,N62_7Fin.map_ofFun (arc_cont ha) (exp_arc_cont ha)]

/-- The packed line does not see a change of time. -/
theorem packed_time {a b : Passage} (ha : ProperLine a.pos) (o : ℝ ≃o ℝ) (h : b.pos = a.pos ∘ o) :
    b.packedLine = a.packedLine := by
  obtain ⟨E,E0,E1,Es⟩ := exists_iso (g := fun t => N74_1Ray.sig (o t))
    (fun s t hst => N74_1Ray.sig_strictMono (o.strictMono hst))
    (fun t => ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩) fun x hx => by
      obtain ⟨t,rfl⟩ := sig_onto hx
      exact ⟨o.symm t,by simp⟩
  have hb : ProperLine b.pos := h ▸ proper_time ha o
  let p : RawCurve := ⟨fun u => pt (lineArc a.pos u),(arc_cont ha).domRestrict⟩
  let q : RawCurve := ⟨fun u => pt (lineArc b.pos u),(arc_cont hb).domRestrict⟩
  rw [packed_fun a,packed_fun b,N1_2.ofFun_eq_ofRaw (q := q) fun _ => rfl,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  refine Quot.sound (N1_2.matchCost_eq_zero_of E fun u => ?_)
  show pt (lineArc b.pos u) = pt (lineArc a.pos (E u))
  rcases Icc_cases u.2 with h0 | h0 | h0
  · have : u = 0 := Subtype.ext h0
    rw [this,E0]; exact congrArg pt (lineArc_zero.trans lineArc_zero.symm)
  · have : u = 1 := Subtype.ext h0
    rw [this,E1]; exact congrArg pt (lineArc_one.trans lineArc_one.symm)
  · obtain ⟨t,ht⟩ := sig_onto h0
    obtain rfl : u = ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ := Subtype.ext ht.symm
    rw [Es]
    have hl (s : ℝ) : N29_5Fin.lt (N74_1Ray.sig s) = s := N74_1Ray.log_sig s
    rw [lineArc_mid h0,lineArc_mid ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,hl,hl,h]
    rfl

/-- The clock of a curve along a lift. -/
theorem line_clock {a : Passage} (ha : ProperLine a.pos) :
    ∃ E : unitInterval ≃ₜ unitInterval, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧ E 1 = 1 ∧
      ∀ t, (a.packedLine.map expPacked).run (E t) = expPacked (pt (lineArc a.pos t)) := by
  let p : RawCurve := ⟨fun u => expPacked (pt (lineArc a.pos u)),(exp_arc_cont ha).domRestrict⟩
  have e : a.packedLine.map expPacked = Curve.ofRaw p := by
    rw [exp_fun ha,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  rw [e]
  refine N30_1RawClock.exists_raw_clock fun x y hxy => ?_
  by_contra! hn
  have hxy' : (x : ℝ) < y := hxy
  obtain ⟨x',h1,h2⟩ := exists_between hxy'
  obtain ⟨y',h3,h4⟩ := exists_between h2
  have mx : x' ∈ Ioo (0 : ℝ) 1 := ⟨x.2.1.trans_lt h1,h2.trans_le y.2.2⟩
  have my : y' ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans h3,h4.trans_le y.2.2⟩
  have hl : N29_5Fin.lt x' < N29_5Fin.lt y' := lt_strictMono mx my h3
  have key (s : ℝ) (hs : s ∈ Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) :
      Complex.exp (a.pos s) = Complex.exp (a.pos (N29_5Fin.lt x')) := by
    have h5 (u : ℝ) (hu : u ∈ Icc x' y') : pt (Complex.exp (a.pos (N29_5Fin.lt u))) = p x := by
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans_le hu.1,hu.2.trans_lt my.2⟩
      rw [←xp_arc hu']
      exact hn ⟨u,Ioo_subset_Icc_self hu'⟩ ⟨(h1.trans_le hu.1).le,(hu.2.trans_lt h4).le⟩
    rw [←lt_image_Icc mx my h3.le] at hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact OnePoint.coe_injective ((h5 u hu).trans (h5 x' ⟨le_rfl,h3.le⟩).symm)
  have hc := const_of_exp_one (S := Icc (N29_5Fin.lt x') (N29_5Fin.lt y'))
    (d := fun s => a.pos s - a.pos (N29_5Fin.lt x'))
    isPreconnected_Icc (ha.cont.sub continuous_const).continuousOn
    (fun s hs => by rw [Complex.exp_sub,key s hs,div_self (Complex.exp_ne_zero _)]) ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩
  exact hl.ne (ha.inj (sub_left_injective hc))

/-- Two lifts of one curve differ by a sheet and a change of time. -/
theorem lift_unique {a b : Passage} {A : Curve} (ha : a.lifts A) (hb : b.lifts A) :
    ∃ (n : ℤ) (o : ℝ ≃o ℝ), b.pos = deck n ∘ a.pos ∘ o := by
  have pa := (proper_of_line ha.1).1
  have pb := (proper_of_line hb.1).1
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := line_clock pa
  obtain ⟨F,g1,g2,g3,g4,g5⟩ := line_clock pb
  rw [ha.2] at h5
  rw [hb.2] at g5
  let G : unitInterval ≃o unitInterval := (StrictMono.orderIsoOfSurjective (fun u => E.symm (F u))
    (h2.comp g1) (E.symm.surjective.comp F.surjective))
  have hG (u : unitInterval) : G u = E.symm (F u) := rfl
  have G0 : G 0 = 0 := by rw [hG,g3]; exact E.toEquiv.symm_apply_eq.2 h3.symm
  have G1 : G 1 = 1 := by rw [hG,g4]; exact E.toEquiv.symm_apply_eq.2 h4.symm
  have key (u : unitInterval) :
      expPacked (pt (lineArc b.pos u)) = expPacked (pt (lineArc a.pos (G u))) := by
    rw [←g5,←h5,hG,E.apply_symm_apply]
  have mid (t : ℝ) : (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have := G.strictMono (show (0 : unitInterval) < ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ from N74_1Ray.sig_pos t)
      rwa [G0] at this
    · have := G.strictMono
        (show (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : unitInterval) < 1 from N74_1Ray.sig_lt_one t)
      rwa [G1] at this
  let o' : ℝ → ℝ := fun t => N29_5Fin.lt (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩)
  have hm : StrictMono o' := fun s t hst =>
    lt_strictMono (mid s) (mid t) (G.strictMono (N74_1Ray.sig_strictMono hst))
  have hs : Surjective o' := fun y => by
    obtain ⟨u,hu,rfl⟩ := N29_5Fin.exists_lt y
    let v : unitInterval := G.symm ⟨u,Ioo_subset_Icc_self hu⟩
    have hv : G v = ⟨u,Ioo_subset_Icc_self hu⟩ := G.apply_symm_apply _
    have hv' : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne v.2.1 fun h => ?_
        have : v = 0 := Subtype.ext h.symm
        rw [this,G0] at hv
        exact hu.1.ne (congrArg Subtype.val hv)
      · refine lt_of_le_of_ne v.2.2 fun h => ?_
        have : v = 1 := Subtype.ext h
        rw [this,G1] at hv
        exact hu.2.ne' (congrArg Subtype.val hv)
    obtain ⟨t,ht⟩ := sig_onto hv'
    refine ⟨t,?_⟩
    have : (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : unitInterval) = v := Subtype.ext ht
    simp only [o',this,hv]
  let o : ℝ ≃o ℝ := hm.orderIsoOfSurjective o' hs
  have hexp (t : ℝ) : Complex.exp (b.pos t) = Complex.exp (a.pos (o t)) := by
    have h6 := key ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩
    rw [xp_arc ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,xp_arc (mid t),
      show N29_5Fin.lt (N74_1Ray.sig t) = t from N74_1Ray.log_sig t] at h6
    exact OnePoint.coe_injective h6
  obtain ⟨n,hn⟩ := exp_eq_deck (hexp 0)
  refine ⟨n,o,funext fun t => ?_⟩
  have hc := const_of_exp_one (S := univ) (d := fun s => b.pos s - a.pos (o s)) isPreconnected_univ
    (pb.cont.sub (pa.cont.comp o.continuous)).continuousOn
    (fun s _ => by rw [Complex.exp_sub,hexp,div_self (Complex.exp_ne_zero _)]) (mem_univ t) (mem_univ 0)
  rw [hn,sub_eq_iff_eq_add] at hc
  rw [hc]
  simp only [comp_apply,deck]; ring

/-- The relative lift has the packed line of any lift in the same position. -/
theorem rel_spec {a b : Passage} {A B : Curve} (h : orderedLifts a b (A,B)) :
    orderedLifts a (relativeLift a B) (A,B) ∧ (relativeLift a B).packedLine = b.packedLine := by
  have hA : a.packedLine.map expPacked = A := h.1.2
  have h1 : (relativeLift a B).lifts B ∧ orderedLifts a (relativeLift a B) (a.packedLine.map expPacked,B) :=
    Classical.epsilon_spec (p := fun b : Passage => b.lifts B ∧ orderedLifts a b (a.packedLine.map expPacked,B))
      ⟨b,h.2.1,by rw [hA]; exact h⟩
  rw [hA] at h1
  refine ⟨h1.2,?_⟩
  obtain ⟨n,o,ho⟩ := lift_unique h.2.1 h1.1
  have c := core_of_ordered h
  have c' := core_of_ordered h1.2
  have c2 := c'.time (OrderIso.refl ℝ) o.symm
  have e : (relativeLift a B).pos ∘ o.symm = deck n ∘ b.pos := by
    rw [ho]; funext t; simp
  rw [e] at c2
  have hn := c.sheet (n := n) (by simpa using c2)
  rw [hn,deck_zero_comp] at ho
  exact packed_time c.lg o ho

/-- The held lift is a lift, and it is known up to a sheet and a change of time. -/
theorem held_spec {a : Passage} {A : Curve} (ha : a.lifts A) :
    (heldLift A).lifts A ∧ ∃ (n : ℤ) (o : ℝ ≃o ℝ), (heldLift A).pos = deck n ∘ a.pos ∘ o := by
  have pa := (proper_of_line ha.1).1
  have h1 : (heldLift A).lifts A ∧
      ((heldLift A).pos (sInf {s | 0 ≤ ((heldLift A).pos s).re})).im ∈ Ico 0 fullTurn := by
    refine Classical.epsilon_spec (p := fun a : Passage => a.lifts A ∧
      (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn) ?_
    have hT : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨n,hn,-⟩ := existsUnique_add_zsmul_mem_Ico hT (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im 0
    refine ⟨a.translate n,⟨⟨ha.1.1,?_⟩,?_⟩,?_⟩
    · have := proper_deck pa n
      exact ⟨this.cont,this.inj,this.lo,this.hi⟩
    · rw [exp_fun (a := a.translate n) (proper_deck pa n),←ha.2,exp_fun pa]
      refine N1_2.ofFun_congr fun t _ => ?_
      rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := (a.translate n).pos) rfl,N36_2Fin.expPacked_dk]
    · have e (s : ℝ) : ((a.translate n).pos s).re = (a.pos s).re := by
        show (deck n (a.pos s)).re = _; simp [deck]
      simp only [e]
      have e2 (s : ℝ) : ((a.translate n).pos s).im = (a.pos s).im + n • fullTurn := by
        show (deck n (a.pos s)).im = _; simp [deck]; ring
      rw [e2]
      simpa using hn
  exact ⟨h1.1,lift_unique ha h1.1⟩

/-! ### The half turn of the log plane -/

/-- The half turn in the compactified coordinates. -/
def nS : Sph ≃ₜ Sph := (Homeomorph.neg ℂ).onePointCongr

theorem nS_pt (w : ℂ) : nS (pt w) = pt (-w) := rfl

theorem pk_neg (z : ℂ) : pk (-z) = -pk z := by
  refine Complex.ext ?_ ?_
  · rw [pk_re,Complex.neg_re,Complex.neg_re,squeeze_neg,pk_re]
  · rw [pk_im,Complex.neg_re,Complex.neg_im,Complex.neg_im,squeeze_neg,squeeze_neg,abs_neg,pk_im]; ring

theorem exp_neg {w : ℂ} (hw : w ∈ Diam ∨ w = 1 ∨ w = -1) :
    expPacked (nS (pt w)) = invert (expPacked (pt w)) := by
  rw [nS_pt]
  rcases hw with hw | rfl | rfl
  · rw [←pk_unpk hw,←pk_neg,xp_pk,xp_pk,
      SphereTopology.invert_pt_of_ne (Complex.exp_ne_zero _),Complex.exp_neg]
  · rw [xp_one,xp_neg,SphereTopology.invert_pole]
  · rw [neg_neg,xp_one,xp_neg,SphereTopology.invert_pt_zero]

theorem arc_ngl (f : ℝ → ℂ) (t : ℝ) : pt (lineArc (ngl f) t) = nS (pt (lineArc f (1-t))) := by
  rw [nS_pt]
  by_cases h0 : t ≤ 0
  · rw [lineArc,lineArc,ite_eq_left h0,ite_eq_right (by linarith),ite_eq_left (by linarith)]
  · by_cases h1 : 1 ≤ t
    · rw [lineArc,lineArc,ite_eq_right h0,ite_eq_left h1,ite_eq_left (by linarith),neg_neg]
    · have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h0,not_le.1 h1⟩
      rw [lineArc_mid ht,lineArc_mid ⟨by linarith [ht.2],by linarith [ht.1]⟩,lt_one_sub ht,←pk_neg]
      rfl

/-- The half turn of a passage, run backwards. -/
def ng (a : Passage) : Passage := ⟨univ,ngl a.pos,0,0⟩

theorem rev_fun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).rev = Curve.ofFun fun t => F (1-t) := by
  let p : RawCurve := ⟨fun u => F u,hF.domRestrict⟩
  rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl,N17_2Rev.rev_ofRaw]
  exact (N1_2.ofFun_eq_ofRaw (q := N17_2Rev.revRaw p) fun u => rfl).symm

theorem mem_arc (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lineArc f t ∈ Diam ∨ lineArc f t = 1 ∨ lineArc f t = -1 := by
  rcases Icc_cases ht with rfl | rfl | h
  · exact Or.inr (Or.inr lineArc_zero)
  · exact Or.inr (Or.inl lineArc_one)
  · exact Or.inl (lineArc_mem h)

/-- The reversed curve is lifted by the half turn of a lift. -/
theorem ng_lifts {a : Passage} {A : Curve} (ha : a.lifts A) : (ng a).lifts (invertedReverse A) := by
  have pa := (proper_of_line ha.1).1
  have pn := proper_ngl pa
  refine ⟨⟨rfl,pn.cont,pn.inj,pn.lo,pn.hi⟩,?_⟩
  have h1 : ContinuousOn (fun t => expPacked (pt (lineArc a.pos (1-t)))) unitInterval :=
    (exp_arc_cont pa).comp (continuous_const.sub continuous_id).continuousOn
      fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [exp_fun (a := ng a) pn,←ha.2,exp_fun pa]
  unfold invertedReverse
  rw [rev_fun (exp_arc_cont pa),N62_7Fin.map_ofFun h1 (SphereTopology.continuous_invert.comp_continuousOn h1)]
  refine N1_2.ofFun_congr fun t ht => ?_
  rw [show (ng a).pos = ngl a.pos from rfl,arc_ngl,exp_neg (mem_arc a.pos ⟨by linarith [ht.2],by linarith [ht.1]⟩)]

/-- A lift on another sheet is a lift. -/
theorem trans_lifts {a : Passage} {A : Curve} (ha : a.lifts A) (n : ℤ) : (a.translate n).lifts A := by
  have pa := (proper_of_line ha.1).1
  have h := proper_deck pa n
  refine ⟨⟨ha.1.1,h.cont,h.inj,h.lo,h.hi⟩,?_⟩
  rw [exp_fun (a := a.translate n) h,←ha.2,exp_fun pa]
  refine N1_2.ofFun_congr fun t _ => ?_
  rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := (a.translate n).pos) rfl,N36_2Fin.expPacked_dk]

/-! ### Lenses at another scale -/

theorem dil_entry (l : Lens) (r : ℝ) : (dil l r).entry = l.entry := by
  show (dil l r).chart (pt 0) = l.chart (pt 0)
  rw [dil_pt,mul_zero]

/-- Crossings do not see the scale. -/
theorem crosses_dil {l : Lens} {r : ℝ} {q : Curve} (h : (dil l r).crosses q) : l.crosses q := by
  unfold Lens.crosses at h ⊢
  rw [dil_entry] at h
  exact h

/-- The traversal in the chart of another scale. -/
theorem trav_dil {l : Lens} (hv : l.valid) {r : ℝ} (hr : 0 < r) {q : Curve} (hq : l.crosses q) :
    ((dil l r).traversal q).map (dilation r) = l.traversal q := by
  have hv' := valid_dil hr hv
  have htr : (q.between l.entry l.exit).trace ⊆ closure l.room := by rw [hq.2.1]; exact inter_subset_right
  have hc := N61_1.continuous_dilation hr.ne'
  have e : (dil l r).traversal q = (q.between l.entry l.exit).map (InverseOn (dil l r).chart (closure half)) := by
    unfold Lens.traversal
    rw [dil_entry]; rfl
  rw [e,cmap_comp ((N29_8Prop.continuousOn_inverse hv').mono htr) hc.continuousOn]
  refine cmap_congr fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := hv'.2.2.2.1.surjOn (show x ∈ closure (dil l r).room from htr hx)
  rw [Function.comp_apply,N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn hy]
  exact (N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn (PocketExist.mapsTo_dil_closure hr hy)).symm

/-- The chordal law with the two weights at the seed does not depend on the scale. -/
theorem adj_scale {k : ℝ} (hk : 0 < k) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    (chordal k (.adjacent a b)).map (fun A => A.map (dilation r)) = chordal k (.adjacent a b) := by
  have h1 := N61_1.chordal_wdil' (w := .adjacent a b) hk (N3_2.ordered_adj a b) hr
  have h2 : N61_1.wdil r (.adjacent a b) = .adjacent a b := by simp [N61_1.wdil,Word.adjacent]
  rw [h2] at h1
  exact h1.symm

/-- Under the component law the first path has an ordered partner. -/
theorem partner {p : PairParameters} {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M]
    (h : pairComponents p A M) : ∃ B, orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A,B) := by
  obtain ⟨B,hB,-⟩ := h.2.2.2.exists
  exact ⟨B,hB⟩

/-- The laws of the component rule hold for all incident lenses, scaled or not. -/
theorem laws_all {p : PairParameters} {A : Curve} {M : Measure Curve} (hk : 0 < p.q) [IsProbabilityMeasure M]
    (h : pairComponents p A M) :
    (∀ l : Lens, l.incident (heldLift A) ((heldLift A).translate 1) →
      HasLawOn M (fun B => l.traversal (relativeLift (heldLift A) B).packedLine) (chordal p.q p.word)) ∧
    AcrossLenses M (fun l => l.incident (heldLift A) ((heldLift A).translate 1))
      fun l B => l.traversal (relativeLift (heldLift A) B).packedLine := by
  obtain ⟨B₀,hB₀⟩ := partner h
  obtain ⟨-,h1,h2,h3⟩ := h
  set a := heldLift A
  have ha := (core_of_ordered hB₀).lf
  have ha1 := proper_deck ha 1
  have key (l : Lens) (hl : l.incident a (a.translate 1)) :
      ∃ r : ℝ, 0 < r ∧ (dil l r) ∈ {l : Lens | l.incident a (a.translate 1) ∧ l.scaled} := by
    obtain ⟨r,hr,hs⟩ := scale_exists (exists_walls (a := a) (c := a.translate 1) ha ha1 hl.1 hl.2.2).1
    exact ⟨r,hr,incident_dil hr hl,hs⟩
  have hae (l : Lens) (hl : l.incident a (a.translate 1)) {r : ℝ} (hr : 0 < r)
      (hd : (dil l r) ∈ {l : Lens | l.incident a (a.translate 1) ∧ l.scaled}) :
      (fun B => ((dil l r).traversal (relativeLift a B).packedLine).map (dilation r)) =ᵐ[M]
        fun B => l.traversal (relativeLift a B).packedLine := by
    filter_upwards [h3] with B hB
    exact trav_dil hl.1 hr (crosses_dil (hB.2.1 _ hd))
  constructor
  · intro l hl
    obtain ⟨r,hr,hd⟩ := key l hl
    obtain ⟨h4,h5⟩ := h1 _ hd
    have hm := N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')
    refine ⟨(hm.comp_aemeasurable h4).congr (hae l hl hr hd),?_⟩
    rw [←Measure.map_congr (hae l hl hr hd)]
    have h6 : M.map (fun B => ((dil l r).traversal (relativeLift a B).packedLine).map (dilation r)) =
        (M.map fun B => (dil l r).traversal (relativeLift a B).packedLine).map fun X => X.map (dilation r) :=
      (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h4).symm
    rw [h6,h5]
    exact adj_scale hk _ _ hr
  · intro n l hl hi
    choose r hr hd using fun i => key (l i) (hl i)
    have h4 := h2 n (fun i => dil (l i) (r i)) hd hi
    have h5 := h4.comp (fun i (X : Curve) => X.map (dilation (r i)))
      fun i => N61_1.measurable_cmap (N61_1.continuous_dilation (hr i).ne')
    exact h5.congr fun i => hae (l i) (hl i) (hr i) (hd i)

/-! ### A lens after the half turn -/

/-- The half turn of a lens. -/
def nl (l : Lens) : Lens :=
  ⟨⟨(Homeomorph.neg ℂ) '' points l.dom,(Homeomorph.neg ℂ).isOpenMap _ l.dom.isOpen⟩,
    fun x => nS (l.chart (exchange x)),
    fun z w => l.turn (-z⁻¹) (-w⁻¹) + (Real.pi - z.arg - w.arg)⟩

section HalfTurnLens

variable {l : Lens}

theorem room_nl (l : Lens) : (nl l).room = nS '' l.room := by
  show packed '' ((Homeomorph.neg ℂ) '' points l.dom) = nS '' (packed '' points l.dom)
  rw [image_image,image_image]
  exact image_congr fun w _ => (congrArg pt (pk_neg w))

theorem entry_nl (l : Lens) : (nl l).entry = nS l.exit := by
  show nS (l.chart (exchange (pt 0))) = _
  rw [N6_3.exchange_zero]; rfl

theorem exit_nl (l : Lens) : (nl l).exit = nS l.entry := by
  show nS (l.chart (exchange pole)) = _
  rw [N6_3.exchange_pole]; rfl

theorem inv_mem {z : ℂ} (hz : z ∈ closure H \ {0}) : -z⁻¹ ∈ closure H \ {0} := by
  have h0 : z ≠ 0 := hz.2
  refine ⟨mem_clH.2 ?_,neg_ne_zero.2 (inv_ne_zero h0)⟩
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_nonneg (mem_clH.1 hz.1) (Complex.normSq_nonneg _)

theorem inv_memH {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h1 : 0 < z.im := hz
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 h0)

theorem liftMap_nl (h : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) :
    (nl l).liftMap z = -l.liftMap (-z⁻¹) := by
  show unpack (nS (l.chart (exchange (pt z)))) = _
  rw [N6_3.exchange_pt hz.2,h.chart _ (inv_mem hz),nS_pt,←pk_neg,unpack_pk]

theorem bij_exchange {S : Set Sph} (h : MapsTo exchange S S) : BijOn exchange S S :=
  ⟨h,(show Involutive exchange from N3_2.exchange_exchange).injective.injOn,
    fun x hx => ⟨exchange x,h hx,N3_2.exchange_exchange x⟩⟩

theorem turn_nl {z w : ℂ} {t : ℝ} {f : ℂ → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w)
    (h : ArgOf t ((f (-w⁻¹) - f (-z⁻¹))/(-w⁻¹ - -z⁻¹))) :
    ArgOf (t + (Real.pi - z.arg - w.arg)) ((-f (-w⁻¹) - -f (-z⁻¹))/(w-z)) := by
  have hzw' : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
  set q := (f (-w⁻¹) - f (-z⁻¹))/(-w⁻¹ - -z⁻¹) with hq
  have e : (-f (-w⁻¹) - -f (-z⁻¹))/(w-z) = -(q*(z⁻¹*w⁻¹)) := by
    have h1 : -w⁻¹ - -z⁻¹ = (w-z)*(z⁻¹*w⁻¹) := by field_simp; ring
    have h2 : (w-z)*(z⁻¹*w⁻¹) ≠ 0 := mul_ne_zero hzw' (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hw))
    have h3 : f (-w⁻¹) - f (-z⁻¹) = q*((w-z)*(z⁻¹*w⁻¹)) := by rw [hq,h1,div_mul_cancel₀ _ h2]
    rw [show -f (-w⁻¹) - -f (-z⁻¹) = -(f (-w⁻¹) - f (-z⁻¹)) by ring,h3]
    field_simp
  obtain ⟨h1,h2⟩ := h
  have cinv (u : ℂ) (hu : u ≠ 0) : u⁻¹ = ((‖u‖⁻¹ : ℝ) : ℂ) * Complex.exp (((-u.arg : ℝ) : ℂ)*Complex.I) := by
    conv_lhs => rw [←Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_inv,←Complex.exp_neg]; push_cast; ring_nf
  rw [e]
  refine ⟨neg_ne_zero.2 (mul_ne_zero h1 (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hw))),?_⟩
  rw [norm_neg,norm_mul,norm_mul,norm_inv,norm_inv]
  conv_lhs => rw [h2,cinv z hz,cinv w hw]
  have hpi : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ)*Complex.I) := Complex.exp_pi_mul_I.symm
  have hc : cis (t + (Real.pi - z.arg - w.arg)) = cis t * (Complex.exp ((Real.pi : ℂ)*Complex.I) *
      (Complex.exp (((-z.arg : ℝ) : ℂ)*Complex.I) * Complex.exp (((-w.arg : ℝ) : ℂ)*Complex.I))) := by
    unfold cis
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1; push_cast; ring
  rw [hc,←hpi]
  push_cast; ring

theorem arg_cont : ContinuousOn Complex.arg (closure H \ {0}) := by
  intro z hz
  rcases (mem_clH.1 hz.1).eq_or_lt with h | h
  · by_cases hr : 0 < z.re
    · exact (Complex.continuousAt_arg (Or.inl hr)).continuousWithinAt
    · have hr' : z.re < 0 := lt_of_le_of_ne (not_lt.1 hr) fun h0 => hz.2 (Complex.ext h0 h.symm)
      exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hr' h.symm).mono fun w hw => mem_clH.1 hw.1
  · exact (Complex.continuousAt_arg (Or.inr h.ne')).continuousWithinAt

/-- The half turn of a lens is a lens. -/
theorem valid_nl (hv : l.valid) (h : LiftOK l) : (nl l).valid := by
  obtain ⟨⟨hH,hU,hbij,hcont,hdiff⟩,h2,h3,h4,h5⟩ := hv
  have mh := N17_2Raw.mapsTo_exchange_half
  have he : EqOn (pt ∘ unpack ∘ (nl l).chart) (nS ∘ (pt ∘ unpack ∘ l.chart) ∘ exchange) half := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := N36_2Fin.H_sub hz
    show pt ((nl l).liftMap z) = nS (pt (unpack (l.chart (exchange (pt z)))))
    rw [liftMap_nl h hz',N6_3.exchange_pt hz'.2]; rfl
  have hon : onSphere (nl l).dom = nS '' onSphere l.dom := by
    show pt '' ((Homeomorph.neg ℂ) '' points l.dom) = nS '' (pt '' points l.dom)
    rw [image_image,image_image]; rfl
  refine ⟨⟨hH,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [hon]
    exact ⟨nS.isOpenMap _ hU.1,hU.2.image _ nS.continuous.continuousOn⟩
  · rw [hon]
    exact ((nS.injective.injOn.bijOn_image).comp (hbij.comp (bij_exchange mh))).congr he.symm
  · exact (nS.continuous.comp_continuousOn (hcont.comp N17_2Rev.continuous_exchange.continuousOn mh)).congr he
  · rintro z hz -
    obtain ⟨z',hz',e⟩ := hz
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h0 := (N36_2Fin.H_sub hz').2
    have h6 : DifferentiableAt ℂ l.liftMap (-z'⁻¹) := hdiff _ ⟨_,inv_memH hz',rfl⟩ (OnePoint.coe_ne_infty _)
    have h7 : (nl l).liftMap =ᶠ[𝓝 z'] fun w => -l.liftMap (-w⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
      exact liftMap_nl h (N36_2Fin.H_sub hw)
    have h8 : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z' := (differentiableAt_inv h0).neg
    have h9 : DifferentiableAt ℂ (fun w => -l.liftMap (-w⁻¹)) z' := (h6.comp z' h8).neg
    exact h9.congr_of_eventuallyEq h7
  · intro x hx
    obtain ⟨w,hw,e⟩ := h2 (mh hx)
    refine ⟨-w,mem_image_of_mem _ hw,?_⟩
    show pt (pk (-w)) = nS (l.chart (exchange x))
    rw [pk_neg,←e]; rfl
  · exact nS.continuous.comp_continuousOn (h3.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
  · rw [room_nl,←nS.image_closure]
    exact (nS.injective.injOn.bijOn_image).comp (h4.comp (bij_exchange N3_2.mapsTo_exchange))
  · have hi : ContinuousOn (fun z : ℂ => -z⁻¹) (closure H \ {0}) :=
      fun z hz => (continuousAt_inv₀ hz.2).neg.continuousWithinAt
    have h6 : ContinuousOn (fun q : ℂ × ℂ => ((-q.1⁻¹,-q.2⁻¹) : ℂ × ℂ))
        {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} :=
      (hi.comp continuousOn_fst fun q hq => hq.1).prodMk (hi.comp continuousOn_snd fun q hq => hq.2.1)
    refine (h5.1.comp h6 fun q hq => ⟨inv_mem hq.1,inv_mem hq.2.1,
      fun e => hq.2.2 (inv_injective (neg_injective e))⟩).add
      ((continuousOn_const.sub (arg_cont.comp continuousOn_fst fun q hq => hq.1)).sub
        (arg_cont.comp continuousOn_snd fun q hq => hq.2.1))
  · intro z hz w hw hzw
    obtain ⟨h6,h7⟩ := h5.2 _ (inv_mem hz) _ (inv_mem hw) fun e => hzw (inv_injective (neg_injective e))
    refine ⟨?_,?_⟩
    · rw [liftMap_nl h hz,liftMap_nl h hw]
      exact turn_nl hz.2 hw.2 hzw h6
    · show l.turn _ _ + _ = l.turn _ _ + _
      rw [h7]; ring

theorem flip_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1-t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem arc_flip (f : ℝ → ℂ) (t : ℝ) : pt (lineArc (ngl f) (1-t)) = nS (pt (lineArc f t)) := by
  rw [arc_ngl,sub_sub_cancel]

/-- The bank on one side becomes the bank on the other side. -/
theorem bank_nl (l : Lens) (s : Side) : bank (nl l).chart s = nS '' bank l.chart s.opp := by
  unfold bank
  rw [show (nl l).chart = nS ∘ l.chart ∘ exchange from rfl,image_comp,image_comp]
  congr 2
  have h := DefectA03.image_exchange_ray s
  rw [←h,image_image]
  simp only [N3_2.exchange_exchange,image_id']

/-- One wall after the half turn. -/
theorem wall_nl (hv : l.valid) {a : Passage} (ha : ProperLine a.pos) {s : Side}
    (hp : a.packedLine.precedes l.entry l.exit)
    (hb : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    (ng a).packedLine.precedes (nl l).entry (nl l).exit ∧
      ((ng a).packedLine.between (nl l).entry (nl l).exit).openTrace = bank (nl l).chart s.opp := by
  obtain ⟨s₀,s₁,h0,h01,h1,hen,hex,hbk⟩ := wall_times ha (entry_ne_exit hv) hp hb
  have m0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0,h01.le.trans h1⟩
  have m1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le,h1⟩
  have pn : ProperLine (ng a).pos := proper_ngl ha
  have e1 : (nl l).entry = pt (lineArc (ng a).pos (1-s₁)) := by
    rw [entry_nl,hex]; exact (arc_flip a.pos s₁).symm
  have e2 : (nl l).exit = pt (lineArc (ng a).pos (1-s₀)) := by
    rw [exit_nl,hen]; exact (arc_flip a.pos s₀).symm
  have h2 : 1-s₁ < 1-s₀ := by linarith
  rw [e1,e2]
  refine ⟨(precedes_iff pn (flip_Icc m1) (flip_Icc m0)).2 h2.le,?_⟩
  rw [(between_eq pn (flip_Icc m1) (flip_Icc m0) h2).2,bank_nl,show s.opp.opp = s by cases s <;> rfl,hbk]
  ext x; constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,rfl⟩,(arc_ngl a.pos t).symm⟩
  · rintro ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,arc_flip a.pos t⟩

/-- The half turn of a lens lies between the reversed lines. -/
theorem incident_nl {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (h : l.incident a c) :
    (nl l).incident (ng c) (ng a) := by
  obtain ⟨hv,hC,hw⟩ := h
  have hok := (exists_walls ha hc hv hw).1
  obtain ⟨a1,a2⟩ := wall_nl hv ha hw.1 hw.2.2.1
  obtain ⟨c1,c2⟩ := wall_nl hv hc hw.2.1 hw.2.2.2
  refine ⟨valid_nl hv hok,?_,c1,a1,c2,a2⟩
  have hg : (ng c).gapRegion (ng a) = (Homeomorph.neg ℂ) '' a.gapRegion c := by
    ext z; constructor
    · intro hz
      exact ⟨-z,⟨(down_ngl a.pos z).1 hz.2,(up_ngl c.pos z).1 hz.1⟩,neg_neg z⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(up_ngl c.pos (-w)).2 ?_,(down_ngl a.pos (-w)).2 ?_⟩
      · rw [neg_neg]; exact hw.2
      · rw [neg_neg]; exact hw.1
  rw [hg]
  exact N30_1ExteriorNormalization.isComp_image_equiv hC (Homeomorph.neg ℂ).toEquiv
    (Homeomorph.neg ℂ).continuous.continuousOn (Homeomorph.neg ℂ).symm.continuous.continuousOn

/-- The traversal of a line on another sheet. -/
theorem trav_dl (hv : l.valid) (h : LiftOK l) {b : Passage} (hb : ProperLine b.pos) (hq : l.crosses b.packedLine)
    (j : ℤ) : (N36_2Fin.dl l j).traversal (b.translate j).packedLine = l.traversal b.packedLine := by
  obtain ⟨hp,htr,-⟩ := hq
  have hv' := N36_2Fin.valid_dl hv h j
  obtain ⟨S,hS,hSe⟩ := packed_point hb hp.1
  obtain ⟨S',hS',hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe,hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe,hSe',h])
  have pn : ProperLine (b.translate j).pos := proper_deck hb j
  have ed (t : ℝ) : pt (lineArc (b.translate j).pos t) = N36_2Fin.dk j (pt (lineArc b.pos t)) :=
    N36_2Fin.arc_deck rfl t
  obtain ⟨φ,hφ⟩ := packed_par hb
  obtain ⟨ψ,hψ⟩ := packed_par pn
  have e1 : (N36_2Fin.dl l j).entry = pt (lineArc (b.translate j).pos S) := by rw [ed,←hSe]; rfl
  have e2 : (N36_2Fin.dl l j).exit = pt (lineArc (b.translate j).pos S') := by rw [ed,←hSe']; rfl
  have hin (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc b.pos t) ∈ closure l.room := by
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hSe,hSe',(between_eq hb hS hS' hlt).1]; exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [htr] at h1; exact h1.2
  have hin' (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc (b.translate j).pos t) ∈ closure (N36_2Fin.dl l j).room := by
    rw [N36_2Fin.room_dl,←(N36_2Fin.dk j).image_closure,ed]
    exact ⟨_,hin t ht,rfl⟩
  have hc1 : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t,ht,rfl⟩; exact hin t ht)
  have hc2 : ContinuousOn (InverseOn (N36_2Fin.dl l j).chart (closure half))
      ((fun t => pt (lineArc (b.translate j).pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv').mono (by rintro _ ⟨t,ht,rfl⟩; exact hin' t ht)
  have hd := sub_pos.2 hlt
  unfold Lens.traversal
  rw [hSe,hSe',N29_8Prop.par_between_map hφ hS hS' hlt hc1,e1,e2,N29_8Prop.par_between_map hψ hS hS' hlt hc2]
  refine N1_2.ofFun_congr fun x hx => ?_
  have mx : S+(S'-S)*x ∈ Icc S S' := by
    constructor
    · have := mul_nonneg hd.le hx.1; linarith
    · have := mul_le_of_le_one_right hd.le hx.2; linarith
  obtain ⟨y,hy,hye⟩ := hv.2.2.2.1.surjOn (hin _ mx)
  rw [ed,←hye,N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hy]
  exact N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn hy

/-- The traversal of the reversed line is the reversed traversal in the exchanged chart. -/
theorem trav_nl (hv : l.valid) (h : LiftOK l) {b : Passage} (hb : ProperLine b.pos) (hq : l.crosses b.packedLine) :
    (nl l).traversal (ng b).packedLine = (l.traversal b.packedLine).rev.map exchange := by
  obtain ⟨hp,htr,-⟩ := hq
  have hv' := valid_nl hv h
  obtain ⟨S,hS,hSe⟩ := packed_point hb hp.1
  obtain ⟨S',hS',hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe,hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe,hSe',h])
  have pn : ProperLine (ng b).pos := proper_ngl hb
  obtain ⟨φ,hφ⟩ := packed_par hb
  obtain ⟨ψ,hψ⟩ := packed_par pn
  have e1 : (nl l).entry = pt (lineArc (ng b).pos (1-S')) := by
    rw [entry_nl,hSe']; exact (arc_flip b.pos S').symm
  have e2 : (nl l).exit = pt (lineArc (ng b).pos (1-S)) := by
    rw [exit_nl,hSe]; exact (arc_flip b.pos S).symm
  have hin (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc b.pos t) ∈ closure l.room := by
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hSe,hSe',(between_eq hb hS hS' hlt).1]; exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [htr] at h1; exact h1.2
  have hin' (t : ℝ) (ht : t ∈ Icc (1-S') (1-S)) : pt (lineArc (ng b).pos t) ∈ closure (nl l).room := by
    rw [room_nl,←nS.image_closure]
    exact ⟨_,hin (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩,(arc_ngl b.pos t).symm⟩
  have hc1 : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t,ht,rfl⟩; exact hin t ht)
  have hc2 : ContinuousOn (InverseOn (nl l).chart (closure half))
      ((fun t => pt (lineArc (ng b).pos t)) '' Icc (1-S') (1-S)) :=
    (N29_8Prop.continuousOn_inverse hv').mono (by rintro _ ⟨t,ht,rfl⟩; exact hin' t ht)
  have h2 : 1-S' < 1-S := by linarith
  have hd := sub_pos.2 hlt
  have mt {x : ℝ} (hx : x ∈ unitInterval) : S+(S'-S)*x ∈ Icc S S' := by
    constructor
    · have := mul_nonneg hd.le hx.1; linarith
    · have := mul_le_of_le_one_right hd.le hx.2; linarith
  have hF : ContinuousOn (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (S+(S'-S)*x))))
      unitInterval := by
    refine hc1.comp ((arc_cont hb).comp (by fun_prop) fun x hx => ?_) fun x hx => ⟨_,mt hx,rfl⟩
    exact ⟨hS.1.trans (mt hx).1,(mt hx).2.trans hS'.2⟩
  have hF' : ContinuousOn (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (S+(S'-S)*(1-x)))))
      unitInterval :=
    hF.comp (f := fun x : ℝ => 1-x) (s := unitInterval) (continuous_const.sub continuous_id).continuousOn
      fun x hx => flip_Icc hx
  unfold Lens.traversal
  rw [hSe,hSe',N29_8Prop.par_between_map hφ hS hS' hlt hc1,e1,e2,
    N29_8Prop.par_between_map hψ (flip_Icc hS') (flip_Icc hS) h2 hc2,rev_fun hF,
    N62_7Fin.map_ofFun hF' (N17_2Rev.continuous_exchange.comp_continuousOn hF')]
  refine N1_2.ofFun_congr fun x hx => ?_
  have e3 : pt (lineArc (ng b).pos (1-S'+(1-S-(1-S'))*x)) = nS (pt (lineArc b.pos (S+(S'-S)*(1-x)))) := by
    rw [show (ng b).pos = ngl b.pos from rfl,arc_ngl]
    congr 3; ring
  rw [e3]
  obtain ⟨y,hy,hye⟩ := hv.2.2.2.1.surjOn (hin _ (mt (flip_Icc hx)))
  rw [←hye,N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hy]
  have h3 : nS (l.chart y) = (nl l).chart (exchange y) := by
    show _ = nS (l.chart (exchange (exchange y))); rw [N3_2.exchange_exchange]
  rw [h3,N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn (N3_2.mapsTo_exchange hy)]

end HalfTurnLens

/-! ### Chordal reversibility in one lens -/

/-- The reversed traversal in the exchanged chart. -/
def E (X : Curve) : Curve := X.rev.map exchange

theorem meas_rev : Measurable fun X : Curve => X.rev := N17_2Rev.continuous_rev.measurable

theorem meas_E : Measurable E := (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp meas_rev

theorem E_E (X : Curve) : E (E X) = X := by
  have hi := N17_2Rev.continuous_exchange
  unfold E
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hi.continuousOn,N73_1Fin.map_map_univ _ hi hi,N14_1.rev_rev_curve,
    show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]

/-- Chordal reversibility: the reversed traversal in the exchanged chart has the chordal law with
the two weights exchanged. -/
theorem law_E {p : PairParameters} (hp : p.good) : (chordal p.q p.word).map E = chordal p.q p.swap.word := by
  have hl := N14_1.lam_pos' hp.1.1
  have h1 : -2 < p.left := by
    have : 0 < (p.r-p.d)/lam p.q := div_pos (sub_pos.2 hp.2.2) hl
    unfold PairParameters.left; linarith
  have h2 : -2 < p.right := by
    have : 0 < p.d/lam p.q := div_pos hp.2.1 hl
    unfold PairParameters.right; linarith
  have h3 := (IGBlueprint.Lib.N3_2.Closed.n3_2 p.q p.left p.right hp.1 h1 h2).1
  have me := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have h4 : p.swap.word = .adjacent p.right p.left := by
    unfold PairParameters.word PairParameters.swap PairParameters.left PairParameters.right
    congr 3; ring
  rw [h4]
  have h5 : (chordal p.q p.word).map E = (backwards (adjLaw p.q p.left p.right)).map fun c => c.map exchange :=
    (Measure.map_map me meas_rev).symm
  rw [h5,h3]
  show ((chordal p.q (.adjacent p.right p.left)).map fun c => c.map exchange).map (fun c => c.map exchange) = _
  rw [Measure.map_map me me]
  have h6 : (fun c : Curve => c.map exchange) ∘ (fun c => c.map exchange) = id := funext fun c => by
    show (c.map exchange).map exchange = c
    rw [N73_1Fin.map_map_univ _ N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]
  rw [h6,Measure.map_id]

section MatchLens

variable {l : Lens} {a b c : Passage}

theorem trans_zero (a : Passage) : a.translate 0 = a := by
  show ({a with pos := deck 0 ∘ a.pos} : Passage) = a
  rw [deck_zero_comp]

/-- The second line crosses the lenses. -/
theorem cross_of_core (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : l.crosses b.packedLine := by
  have hp := logPartition_of (a := a) (b := b) (c := a.translate 1) h.lf h.lg rfl h.lo h.hi (noShare_of h.n1)
    fun x y x' y' _ hxy' he => h.n2 x' y' hxy' (he ▸ image_subset_range _ _)
  exact hp.2.2.2.2.2.1 l hl

/-- The place of a lens only depends on the ranges and the packed lines. -/
theorem incident_time {a' c' : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (o o' : ℝ ≃o ℝ)
    (ea : a'.pos = a.pos ∘ o) (ec : c'.pos = c.pos ∘ o') (h : l.incident a c) : l.incident a' c' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1,?_,?_⟩
  · have e1 : a'.above = a.above := up_congr (by rw [ea,range_time])
    have e2 : c'.below = c.below := down_congr (by rw [ec,range_time])
    unfold Passage.gapRegion at h2 ⊢
    rwa [e1,e2]
  · rwa [packed_time ha o ea,packed_time hc o' ec]

/-- The change of time after the half turn. -/
def ot (o : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun t := -o (-t)
  invFun t := -o.symm (-t)
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' {s t} := by
    show -o (-s) ≤ -o (-t) ↔ s ≤ t
    rw [neg_le_neg_iff,o.le_iff_le,neg_le_neg_iff]

/-- The lens of the line that belongs to a lens of the reversed line. -/
def bk (n : ℤ) (l : Lens) : Lens := nl (N36_2Fin.dl l (-(n+1)))

theorem bk_dom (n : ℤ) {l j : Lens} (h : (bk n l).dom = (bk n j).dom) : l.dom = j.dom := by
  have h1 : points (bk n l).dom = points (bk n j).dom := by rw [h]
  have h2 := (Homeomorph.neg ℂ).injective.image_injective h1
  have h3 := (N36_2Fin.dH (-(n+1))).injective.image_injective h2
  exact TopologicalSpace.Opens.ext h3

/-- A lens of the reversed line is the half turn of a lens of the line, and the traversals
correspond. -/
theorem match_lens {a₁ : Passage} (ha : ProperLine a.pos) {n : ℤ} {o : ℝ ≃o ℝ} (e : a₁.pos = deck n ∘ ngl a.pos ∘ o)
    (hl : l.incident a₁ (a₁.translate 1)) : (bk n l).incident a (a.translate 1) ∧ ∀ b : Passage, Core a.pos b.pos →
      l.traversal ((ng b).translate (n+1)).packedLine = E ((bk n l).traversal b.packedLine) := by
  have pn := proper_ngl ha
  have pa₁ : ProperLine a₁.pos := by rw [e]; exact proper_deck (proper_time pn o) n
  have pc₁ : ProperLine (a₁.translate 1).pos := proper_deck pa₁ 1
  set j : ℤ := -(n+1) with hj
  set a' := a₁.translate j with ha'
  set c' := (a₁.translate 1).translate j with hc'
  have pa' : ProperLine a'.pos := proper_deck pa₁ j
  have pc' : ProperLine c'.pos := proper_deck pc₁ j
  obtain ⟨hok,h1⟩ := N36_2Fin.incident_dl (j := j) pa₁ pa' pc₁ pc' rfl rfl hl
  have hok' : LiftOK (N36_2Fin.dl l j) := (exists_walls pa' pc' h1.1 h1.2.2).1
  have h2 := incident_nl pa' pc' h1
  have ea : a'.pos = deck (-1) ∘ ngl a.pos ∘ o := by
    show deck j ∘ a₁.pos = _
    rw [e,deck_comp]; congr 2; omega
  have ec : c'.pos = ngl a.pos ∘ o := by
    show deck j ∘ deck 1 ∘ a₁.pos = _
    rw [e,deck_comp,deck_comp,show j+1+n = 0 by omega,deck_zero_comp]
  have en : ngl (ngl a.pos ∘ o) = a.pos ∘ ot o := by
    funext t
    show - -a.pos (-(o (-t))) = a.pos (-o (-t))
    rw [neg_neg]
  have ga : (ng a').pos = (a.translate 1).pos ∘ ot o := by
    show ngl a'.pos = _
    rw [ea,ngl_deck,en]; rfl
  have gc : (ng c').pos = a.pos ∘ ot o := by
    show ngl c'.pos = _
    rw [ec,en]
  constructor
  · refine incident_time (proper_ngl pc') (proper_ngl pa') (ot o).symm (ot o).symm ?_ ?_ h2
    · rw [gc]; funext t; simp
    · rw [ga]; funext t; simp
  · intro b hb
    have k1 : Core (ngl a.pos ∘ o) (deck 1 ∘ ngl b.pos) := by simpa using hb.neg.time o (OrderIso.refl ℝ)
    have k2 : Core a₁.pos ((ng b).translate (n+1)).pos := by
      have := k1.trans n
      rw [deck_comp] at this
      rw [e]; exact this
    have k3 : Core a'.pos (((ng b).translate (n+1)).translate j).pos := k2.trans j
    have eb : (((ng b).translate (n+1)).translate j).pos = ngl b.pos := by
      show deck j ∘ deck (n+1) ∘ ngl b.pos = _
      rw [deck_comp,show j+(n+1) = 0 by omega,deck_zero_comp]
    have pk : (((ng b).translate (n+1)).translate j).packedLine = (ng b).packedLine := by
      rw [packed_fun,packed_fun,eb]; rfl
    have t1 := trav_dl hl.1 hok k2.lg (cross_of_core k2 hl) j
    have c1 : (N36_2Fin.dl l j).incident a' (a'.translate 1) := by
      refine incident_time pa' pc' (OrderIso.refl ℝ) (OrderIso.refl ℝ) rfl ?_ h1
      show deck 1 ∘ deck j ∘ a₁.pos = deck j ∘ deck 1 ∘ a₁.pos
      rw [deck_comp,deck_comp,add_comm]
    have t2 := trav_nl h1.1 hok' (proper_ngl hb.lg) (b := ng b) (pk ▸ cross_of_core k3 c1)
    have eb2 : (ng (ng b)).packedLine = b.packedLine := by
      rw [packed_fun,packed_fun]
      show (Curve.ofFun fun t => pt (lineArc (ngl (ngl b.pos)) t)) = _
      rw [ngl_ngl]
    rw [eb2] at t2
    rw [←t1,pk]
    show _ = E ((nl (N36_2Fin.dl l j)).traversal b.packedLine)
    rw [t2]
    exact (E_E _).symm

end MatchLens

/-- Independence after a measurable equivalence. -/
theorem indep_map {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} (T : X ≃ᵐ X)
    {f : ι → X → Y} (h : iIndepFun (fun i x => f i (T x)) M) : iIndepFun f (M.map T) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S s hs
  simp only [T.map_apply]
  rw [preimage_iInter₂]
  exact h S hs

theorem law_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} (T : X ≃ᵐ X) {f : X → Y}
    {μ : Measure Y} (h : HasLawOn M (fun x => f (T x)) μ) : HasLawOn (M.map T) f μ := by
  have h1 : AEMeasurable f (M.map T) := T.measurableEmbedding.aemeasurable_map_iff.2 h.1
  refine ⟨h1,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h1 T.measurable.aemeasurable]
  exact h.2

/-- The geometric core: inversion with reversal carries the rule of the lens components for one
parameter set to the rule with the two sides exchanged. The half turn of the log plane carries the
lifts of a curve to lifts of the reversed curve and the lenses to lenses; in each lens chordal
reversibility exchanges the two weights. -/
theorem pairComponents_reverse {p : PairParameters} (hp : p.good) {A : Curve} {M : Measure Curve}
    [IsProbabilityMeasure M] (h : pairComponents p A M) :
    pairComponents p.swap (invertedReverse A) (M.map invertedReverse) := by
  obtain ⟨B₀,hB₀⟩ := partner h
  obtain ⟨h1,h2⟩ := laws_all hp.1.1 h
  have h4 := h.2.2.2
  set a := heldLift A with haa
  have ha : a.lifts A := hB₀.1
  have pa := (proper_of_line ha.1).1
  obtain ⟨ha₁,n,o,e⟩ := held_spec (ng_lifts ha)
  set a₁ := heldLift (invertedReverse A) with haa₁
  have e' : a₁.pos = deck n ∘ ngl a.pos ∘ o := e
  have core (B : Curve) (hB : orderedLifts a (relativeLift a B) (A,B)) :
      Core a₁.pos ((ng (relativeLift a B)).translate (n+1)).pos := by
    have k1 : Core (ngl a.pos ∘ o) (deck 1 ∘ ngl (relativeLift a B).pos) := by
      simpa using (core_of_ordered hB).neg.time o (OrderIso.refl ℝ)
    have := k1.trans n
    rw [deck_comp] at this
    rw [e']; exact this
  have pass (B : Curve) (hB : orderedLifts a (relativeLift a B) (A,B)) :
      orderedLifts a₁ (relativeLift a₁ (invertedReverse B)) (invertedReverse A,invertedReverse B) ∧
        (relativeLift a₁ (invertedReverse B)).packedLine = ((ng (relativeLift a B)).translate (n+1)).packedLine :=
    rel_spec (ordered_of_core ha₁ (trans_lifts (ng_lifts hB.2.1) (n+1)) (core B hB))
  have k₀ := core B₀ hB₀
  have hac : Below a₁.pos (a₁.translate 1).pos := k₀.lo.trans k₀.hi
  have key (l : Lens) (hl : l.incident a₁ (a₁.translate 1)) :
      (fun B => E ((bk n l).traversal (relativeLift a B).packedLine)) =ᵐ[M]
        fun B => l.traversal (relativeLift a₁ (iRe B)).packedLine := by
    filter_upwards [h4] with B hB
    show _ = l.traversal (relativeLift a₁ (invertedReverse B)).packedLine
    rw [(pass B hB.1).2,(match_lens pa e' hl).2 _ (core_of_ordered hB.1)]
  have hJ : M.map invertedReverse = M.map iRe := rfl
  rw [hJ]
  refine ⟨?_,?_,?_,?_⟩
  · rintro U ⟨z,hz,rfl⟩
    obtain ⟨l,hl,hd⟩ := exists_incident k₀.lf (c := a₁.translate 1) rfl hac hz
    obtain ⟨r,hr,hs⟩ := scale_exists (exists_walls k₀.lf (proper_deck k₀.lf 1) hl.1 hl.2.2).1
    exact ⟨dil l r,⟨incident_dil hr hl,hs⟩,hd⟩
  · rintro l ⟨hl,-⟩
    obtain ⟨h5,h6⟩ := h1 _ (match_lens pa e' hl).1
    refine law_map iRe ⟨(meas_E.comp_aemeasurable h5).congr (key l hl),?_⟩
    rw [←Measure.map_congr (key l hl)]
    have h7 : M.map (fun B => E ((bk n l).traversal (relativeLift a B).packedLine)) =
        (M.map fun B => (bk n l).traversal (relativeLift a B).packedLine).map E :=
      (AEMeasurable.map_map_of_aemeasurable meas_E.aemeasurable h5).symm
    rw [h7,h6]
    exact law_E hp
  · intro m l hl hi
    refine indep_map iRe ?_
    have h5 := h2 m (fun i => bk n (l i)) (fun i => (match_lens pa e' (hl i).1).1)
      fun i j hij => hi (bk_dom n hij)
    exact (h5.comp (fun _ => E) fun _ => meas_E).congr fun i => key (l i) (hl i).1
  · rw [iRe.measurableEmbedding.ae_map_iff]
    filter_upwards [h4] with B hB
    have h5 := (pass B hB.1).1
    have h6 := core_of_ordered h5
    refine ⟨h5,fun l hl => cross_of_core h6 hl.1,fun l j hl hj hlj => ?_⟩
    have h7 := (h5.2.2 0).2.2.2.2
    rw [trans_zero,trans_zero] at h7
    exact (h7.2.2.2.2.2.2 l j hl.1 hj.1 hlj).2

end Lines

end Piece

/-! The piece (ig-general, 23 December 2026). Replace the sorry; not a word of the statement changes. -/

theorem resamplingReversal : ResamplingReversal := by
  intro p hp P hP
  obtain ⟨hprob, hprop, h1, h2⟩ := hP
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [← Piece.dRe_coe, Piece.dRe.measurableEmbedding.ae_map_iff]
    filter_upwards [hprop] with x hx
    exact ⟨Piece.proper_iR hx.1, Piece.proper_iR hx.2⟩
  · exact Piece.conditional_reverse measurable_fst measurable_snd (fun _ => rfl) (fun _ => rfl) h1
      (fun A M hM h => Piece.pairComponents_reverse hp h)
  · have := Piece.conditional_reverse measurable_snd measurable_fst (fun _ => rfl) (fun _ => rfl) h2
      (R' := pairComponents p.swap.swap)
      (fun A M hM h => Piece.pairComponents_reverse (Piece.swap_good hp) h)
    exact this

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.resamplingReversal
