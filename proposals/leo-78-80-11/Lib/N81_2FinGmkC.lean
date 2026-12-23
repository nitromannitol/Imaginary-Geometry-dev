import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.RingGrowthAll
import IGBlueprint.Lib.GrownRing
import IGBlueprint.Lib.GrownLift
import IGBlueprint.Lib.GrownDriver
import IGBlueprint.Lib.GrownTip
import IGBlueprint.Lib.GrownRigid
import IGBlueprint.Lib.N8_2ArcCharts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.S77OrderedData

/-!
# The mark of the grown cut, 3. The grown cut keeps the force mark (the lemma under 80.4), on BlockQ.lean

`grown_stubMark`: a marked cut with `stubMark`, separated, an ordered pair of paths and a growth cut along the first
path give `stubMark` of the grown cut. Two facts about the continuation `Φ` of `grownAlong` are named hypotheses:

* `OneTurn`: one turn of the grown annulus is one turn of the old one;
* `EdgeOnce`: on each of the two halves of the inner edge of the grown cut, no point of the old strip is read twice.

Added to the words of the lemma: `I.separated`, and `pole ∉ A.1.trace` (`ordered` puts the path in the closure of the
strip in the sphere, which contains the point at infinity).
Taken over from the other group (`OP81_2_GrownMark`, 81.2), texts and names unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep

local notation "𝕀" => unitInterval

/-- The clauses of `grownAlong` for one continuation `Φ`. -/
def Lifts (I J : AnnularCut) (C : Curve) (Φ : ℂ → ℂ) : Prop :=
  ContinuousOn Φ J.openStrip ∧
    (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (value C.finish)) ∧
    (∀ y ∈ Icc J.driver J.force, ∃ z, pt z ∈ (I.pieces C true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ z, pt z ∈ (I.pieces C true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)

example (I J : AnnularCut) (C : Curve) : I.grownAlong C J ↔ ∃ Φ, Lifts I J C Φ := Iff.rfl

/-- Everything known about one growth step. -/
structure Step (I J : AnnularCut) (A : DirectedPair) (s T : ℝ) (Φ : ℂ → ℂ) : Prop where
  marked : I.marked
  separated : I.separated
  ordered : I.ordered A
  finite : pole ∉ A.1.trace
  growth : I.growthCut A.1 s J
  time : T ∈ Ioo (0 : ℝ) 1
  stub : J.stub = I.stub.join ((A.1.part 0 T).map (I.logPoint ∘ value))
  lifts : Lifts I J (A.1.part 0 T) Φ

/-- One turn of the grown annulus is one turn of the old one. -/
def OneTurn : Prop := ∀ (I J : AnnularCut) (A : DirectedPair) (s T : ℝ) (Φ : ℂ → ℂ), Step I J A s T Φ →
  ∀ w ∈ J.openStrip, Φ (w + fullTurn*Complex.I) = Φ w + fullTurn*Complex.I

/-- On each half of the inner edge of the grown cut no point of the old strip is read twice. -/
def EdgeOnce : Prop := ∀ (I J : AnnularCut) (A : DirectedPair) (s T : ℝ) (Φ : ℂ → ℂ), Step I J A s T Φ →
  ∀ a b : ℝ, (a = J.driver ∧ b = J.force) ∨ (a = J.force ∧ b = J.driver+fullTurn) →
    ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, ∀ z : ℂ, Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z) →
      Tendsto Φ (𝓝[J.openStrip] (y'*Complex.I)) (𝓝 z) → y = y'

/-! ## Curves: a representative of constant clock speed does not pause -/

theorem run_const (c : Curve) {a b : 𝕀} (hab : a < b)
    (h : ∀ t : 𝕀, a ≤ t → t ≤ b → c.run t = c.run a) : ∀ t : 𝕀, c.run t = c.run 0 := by
  have hr : Curve.ofRaw c.rep = c ∧ ∀ t, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    Classical.epsilon_spec (Lib.N4_3Rep.hasRep c)
  have hrun : ∀ u : 𝕀, c.run u = c.rep u := fun u => Lib.N1_2.run_eq_rep c u
  have h1 : Curve.clock c.rep a = Curve.clock c.rep b :=
    Lib.N1_1.clock_eq_of_const c.rep hab.le fun t ht1 ht2 => by
      rw [← hrun, ← hrun]; exact h t ht1 ht2
  rw [hr.2 a, hr.2 b] at h1
  have hL : Curve.clock c.rep 1 = 0 := by
    have hab' : (a : ℝ) < b := hab
    have : ((b : ℝ) - a) * Curve.clock c.rep 1 = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  intro t
  have h0 : c.run 0 = c.rep 0 := hrun 0
  rw [hrun, h0]
  refine (eq_of_clock_eq c.rep (a := 0) (b := t) t.2.1 ?_).symm
  rw [clock_zero, hr.2 t, hL, mul_zero]

theorem const_of_Phi {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : 𝕀} (hab : a ≤ b) (h : Phi p a = Phi p b) :
    ∀ t : 𝕀, a ≤ t → t ≤ b → p t = p a := by
  intro t hat htb
  have h' : Curve.clock p a = Curve.clock p b := by
    have := congrArg (fun x : 𝕀 => (x : ℝ)) h
    simp only [Phi_coe p hL] at this
    exact (div_left_inj' hL.ne').1 this
  have h1 : Curve.clock p a = Curve.clock p t :=
    le_antisymm (clock_mono p hat) (h' ▸ clock_mono p htb)
  exact (eq_of_clock_eq p hat h1).symm

theorem pos_clock {F : ℝ → Sph} (hF : ContinuousOn F 𝕀) (h : ∃ u : 𝕀, F u ≠ F 0) :
    0 < Curve.clock (Lib.N5_2.rawOf F) 1 := by
  rcases (clock_nonneg (Lib.N5_2.rawOf F) 1).lt_or_eq with hL | hL
  · exact hL
  obtain ⟨u, hu⟩ := h
  have hR : ∀ v : 𝕀, Lib.N5_2.rawOf F v = F v := Lib.N1_2.ofFun_spec hF
  have h0 : Curve.clock (Lib.N5_2.rawOf F) 0 = Curve.clock (Lib.N5_2.rawOf F) u := by
    refine le_antisymm (clock_mono _ u.2.1) ?_
    rw [clock_zero, hL]
    exact clock_mono _ u.2.2
  have h1 := eq_of_clock_eq (Lib.N5_2.rawOf F) (a := 0) (b := u) u.2.1 h0
  rw [hR, hR] at h1
  exact absurd h1.symm hu

theorem finish_of {F : ℝ → Sph} (hF : ContinuousOn F 𝕀) : (Curve.ofFun F).finish = F 1 := by
  show (Curve.ofRaw _).finish = F 1
  rw [finish_ofRaw]
  exact Lib.N1_2.ofFun_spec hF 1

theorem trace_join_sub {a b : Curve} (h : a.finish = b.start) : (a.join b).trace ⊆ a.trace ∪ b.trace := by
  rw [Lib.N1_1J.join_eq, Lib.N30_2Trace.trace_ofFun (Lib.N1_1J.continuous_joinF h).continuousOn]
  rintro _ ⟨t, ht, rfl⟩
  by_cases hhalf : t ≤ 1 / 2
  · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (if_pos hhalf).symm⟩
  · exact Or.inr ⟨2 * t - 1, ⟨by linarith [lt_of_not_ge hhalf], by linarith [ht.2]⟩, (if_neg hhalf).symm⟩

/-! ## The strip -/

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem continuousOn_value : ContinuousOn value {pole}ᶜ := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem closure_strip (m : ℝ) (hm : 0 < m) :
    closure {w : ℂ | w.re ∈ Ioo 0 m} = {w : ℂ | w.re ∈ Icc 0 m} := by
  have h := Complex.closure_preimage_re (Ioo (0 : ℝ) m)
  rw [closure_Ioo hm.ne] at h
  exact h

theorem logPoint_cont (I : AnnularCut) (hm : 0 < I.modulus)
    (hE : Extended I.map (pt '' ring I.modulus) I.region) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
  refine hE.2.comp hc.continuousOn fun w hw => ?_
  rw [← closure_strip _ hm] at hw
  show pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' ring I.modulus)
  refine map_mem_closure (f := fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) hc hw fun v hv => ⟨_, ?_, rfl⟩
  have h1 : ‖Complex.exp (v - (I.modulus : ℂ))‖ = Real.exp (v.re - I.modulus) := by
    rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · rw [h1]; exact Real.exp_lt_exp.2 (by linarith [hv.1])
  · rw [h1]; exact Real.exp_lt_one_iff.2 (by linarith [hv.2])

theorem logPoint_period (I : AnnularCut) (w : ℂ) : I.logPoint (w + fullTurn*Complex.I) = I.logPoint w := by
  unfold AnnularCut.logPoint
  have e : w + fullTurn*Complex.I - (I.modulus : ℂ) = (w - I.modulus) + 2*(π : ℂ)*Complex.I := by
    unfold fullTurn; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem logPoint_near (I : AnnularCut) (hE : Extended I.map (pt '' ring I.modulus) I.region) {w w' : ℂ}
    (hw : w ∈ I.openStrip) (hw' : w' ∈ I.openStrip) (hi : |w.im - w'.im| < fullTurn)
    (h : I.logPoint w = I.logPoint w') : w = w' := by
  have hmem : ∀ v ∈ I.openStrip, pt (Complex.exp (v - (I.modulus : ℂ))) ∈ pt '' ring I.modulus := by
    intro v hv
    have h1 : ‖Complex.exp (v - (I.modulus : ℂ))‖ = Real.exp (v.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [h1]; exact Real.exp_lt_exp.2 (by linarith [hv.1])
    · rw [h1]; exact Real.exp_lt_one_iff.2 (by linarith [hv.2])
  have h1 := pt_inj (hE.1.2.2.1.injOn (hmem w hw) (hmem w' hw') h)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : w = w' + n * (2 * π * Complex.I) := by linear_combination hn
  have h3 : w.im - w'.im = n * fullTurn := by
    rw [h2]; simp [fullTurn, Complex.add_im, Complex.mul_im]
  have h4 : n = 0 := by
    by_contra hne
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h6 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    rw [h3, abs_mul, abs_of_pos h6] at hi
    nlinarith
  rw [h2, h4]; simp

theorem contOn_of_inj {X : Type} [TopologicalSpace X] {Z : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hZ : ContinuousOn Z K) (hi : InjOn Z K) {f : X → ℝ} {S : Set X} (hf : MapsTo f S K)
    (h : ContinuousOn (Z ∘ f) S) : ContinuousOn f S := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.restrict Z) :=
    (continuousOn_iff_continuous_restrict.1 hZ).isClosedEmbedding hi.injective
  rw [continuousOn_iff_continuous_restrict]
  have h1 : Continuous (hf.restrict f S K) := by
    rw [he.isInducing.continuous_iff]
    exact continuousOn_iff_continuous_restrict.1 h
  exact continuous_subtype_val.comp h1

/-- One side of the slit: the piece `[force, d]` of the base and then the line, as one injective arc `Z` with the clock `a` of the joined stub.
(A step of `grown_stubMark` of the other group, as a lemma of its own, so that no larger bound for the elaborator is needed.) -/
theorem side_core (I : AnnularCut) {c' : ℝ → ℂ} {H : ℝ → Sph} {pg : ℝ → ℝ} (hc'cont : ContinuousOn c' 𝕀) (hc'inj : InjOn c' 𝕀)
    (hpgc : Continuous pg) (hpgm : Monotone pg) (hpg0 : pg 0 = 0) (hpg1 : pg 1 = 1) (hpg01 : ∀ u, pg u ∈ Icc (0 : ℝ) 1)
    (hHleft : ∀ t : ℝ, t ≤ 1/2 → H t = I.stub.run (2*t))
    (hHc : ∀ u ∈ 𝕀, H ((1 + pg u)/2) = I.logPoint (c' u)) :
    ∀ (d : ℝ) (off : ℂ) (mI : ℝ → ℝ), d ≠ I.force → off.re = 0 →
      c' 0 + off = (d : ℂ)*Complex.I →
      (∀ z, I.logPoint (z + off) = I.logPoint z) →
      (∀ t ∈ 𝕀, 0 < t → (c' t).re = 0 → (c' t).im + off.im ∈ uIcc I.force d → False) →
      ContinuousOn mI (uIcc I.force d) → mI d = 1 →
      (∀ y ∈ uIcc I.force d, mI y ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (y*Complex.I) = I.stub.run (mI y)) →
      MonotoneOn (fun τ => mI (I.force + τ*(d - I.force))) 𝕀 →
      ∃ Z a : ℝ → ℂ × ℝ, (∀ τ, (a τ).1 = 0) ∧
        (∀ τ, τ ≤ 1 → (Z τ).1 = ((I.force + τ*(d - I.force) : ℝ) : ℂ)*Complex.I ∧
          (a τ).2 = mI (I.force + τ*(d - I.force))/2) ∧
        (∀ τ, 1 < τ → (Z τ).1 = c' (τ-1) + off ∧ (a τ).2 = (1 + pg (τ-1))/2) ∧
        ContinuousOn (fun τ => (Z τ).1) (Icc 0 2) ∧ InjOn (fun τ => (Z τ).1) (Icc 0 2) ∧
        ContinuousOn (fun τ => (a τ).2) (Icc 0 2) ∧ MonotoneOn (fun τ => (a τ).2) (Icc 0 2) ∧
        (a 2).2 = 1 ∧ (∀ τ ∈ Icc (0 : ℝ) 2, (a τ).2 ∈ Icc (0 : ℝ) 1 ∧
          I.logPoint (Z τ).1 = H (a τ).2) := by
  intro d off mI hd hoff hjoin hper hfree hmc hmd hmv hmono
  set h : ℝ → ℝ := fun τ => I.force + τ*(d - I.force) with hh
  set Z : ℝ → ℂ := fun τ => if τ ≤ 1 then (h τ : ℂ)*Complex.I else c' (τ-1) + off with hZ
  set a : ℝ → ℝ := fun τ => if τ ≤ 1 then mI (h τ)/2 else (1 + pg (τ-1))/2 with ha
  have hhm : ∀ τ ∈ 𝕀, h τ ∈ uIcc I.force d := by
    intro τ hτ
    rcases le_total I.force d with hfd' | hfd'
    · rw [uIcc_of_le hfd']
      have h1 := mul_nonneg hτ.1 (sub_nonneg.2 hfd')
      have h2 := mul_le_of_le_one_left (sub_nonneg.2 hfd') hτ.2
      exact ⟨by simp only [hh]; linarith, by simp only [hh]; linarith⟩
    · rw [uIcc_of_ge hfd']
      have h1 := mul_nonneg hτ.1 (sub_nonneg.2 hfd')
      have h2 := mul_le_of_le_one_left (sub_nonneg.2 hfd') hτ.2
      exact ⟨by simp only [hh]; linarith, by simp only [hh]; linarith⟩
  have hZ1 : ∀ τ, τ ≤ 1 → Z τ = (h τ : ℂ)*Complex.I := fun τ hτ => if_pos hτ
  have hZ2 : ∀ τ, 1 < τ → Z τ = c' (τ-1) + off := fun τ hτ => if_neg (not_le.2 hτ)
  have ha1 : ∀ τ, τ ≤ 1 → a τ = mI (h τ)/2 := fun τ hτ => if_pos hτ
  have ha2 : ∀ τ, 1 < τ → a τ = (1 + pg (τ-1))/2 := fun τ hτ => if_neg (not_le.2 hτ)
  have hsh : ∀ τ ∈ Icc (0 : ℝ) 2, 1 < τ → τ - 1 ∈ 𝕀 := fun τ hτ h1 =>
    ⟨by linarith, by linarith [hτ.2]⟩
  have hfront : ∀ τ ∈ Icc (0 : ℝ) 2 ∩ frontier {τ : ℝ | τ ≤ 1}, τ = 1 := fun τ hτ => by
    have h1 : frontier {τ : ℝ | τ ≤ 1} = {1} := frontier_Iic
    rw [h1] at hτ
    exact hτ.2
  have hin : ∀ τ ∈ Icc (0 : ℝ) 2 ∩ closure {τ : ℝ | τ ≤ 1}, τ ∈ 𝕀 := fun τ hτ => by
    have h1 : closure {τ : ℝ | τ ≤ 1} = Iic 1 := closure_Iic 1
    rw [h1] at hτ
    exact ⟨hτ.1.1, hτ.2⟩
  have hout : MapsTo (fun τ : ℝ => τ - 1) (Icc 0 2 ∩ closure {τ : ℝ | ¬ τ ≤ 1}) 𝕀 := fun τ hτ => by
    have h1 : {τ : ℝ | ¬ τ ≤ 1} = Ioi 1 := by ext x; simp
    rw [h1, closure_Ioi] at hτ
    have h2 : (1 : ℝ) ≤ τ := hτ.2
    exact ⟨by linarith, by linarith [hτ.1.2]⟩
  have hhc : Continuous h := continuous_const.add (continuous_id.mul continuous_const)
  have h11 : h 1 = d := by simp only [hh]; ring
  have hZc : ContinuousOn Z (Icc 0 2) := by
    refine ContinuousOn.if (fun τ hτ => ?_) ?_ ?_
    · rw [hfront τ hτ, h11, sub_self, hjoin]
    · exact ((Complex.continuous_ofReal.comp hhc).mul continuous_const).continuousOn
    · exact (hc'cont.comp (continuous_id.sub continuous_const).continuousOn hout).add continuousOn_const
  have hac : ContinuousOn a (Icc 0 2) := by
    refine ContinuousOn.if (fun τ hτ => ?_) ?_ ?_
    · rw [hfront τ hτ, h11, sub_self, hmd, hpg0, add_zero]
    · exact (hmc.comp hhc.continuousOn fun τ hτ => hhm τ (hin τ hτ)).div_const _
    · exact ((continuous_const.add (hpgc.comp (continuous_id.sub continuous_const))).div_const _).continuousOn
  have mixed : ∀ τ ∈ Icc (0 : ℝ) 2, τ ≤ 1 → ∀ τ' ∈ Icc (0 : ℝ) 2, 1 < τ' → Z τ ≠ Z τ' := by
    intro τ hτ h1 τ' hτ' h2 heq
    rw [hZ1 τ h1, hZ2 τ' h2] at heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp [hoff] at hre him
    refine hfree (τ'-1) (hsh τ' hτ' h2) (by linarith) hre.symm ?_
    rw [← him]
    exact hhm τ ⟨hτ.1, h1⟩
  have hZi : InjOn Z (Icc 0 2) := by
    intro τ hτ τ' hτ' heq
    rcases le_or_gt τ 1 with h1 | h1 <;> rcases le_or_gt τ' 1 with h2 | h2
    · rw [hZ1 τ h1, hZ1 τ' h2] at heq
      have h3 := congrArg Complex.im heq
      simp [hh] at h3
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd (sub_eq_zero.1 h3) hd
    · exact (mixed τ hτ h1 τ' hτ' h2 heq).elim
    · exact (mixed τ' hτ' h2 τ hτ h1 heq.symm).elim
    · rw [hZ2 τ h1, hZ2 τ' h2] at heq
      have h3 := hc'inj (hsh τ hτ h1) (hsh τ' hτ' h2) (add_right_cancel heq)
      linarith
  have hm01 : ∀ τ ∈ 𝕀, mI (h τ) ∈ Icc (0 : ℝ) 1 := fun τ hτ => (hmv _ (hhm τ hτ)).1
  have ham : MonotoneOn a (Icc 0 2) := by
    intro τ hτ τ' hτ' hle
    rcases le_or_gt τ' 1 with h2 | h2
    · have h1 := hle.trans h2
      rw [ha1 τ h1, ha1 τ' h2]
      have := hmono (show τ ∈ 𝕀 from ⟨hτ.1, h1⟩) (show τ' ∈ 𝕀 from ⟨hτ'.1, h2⟩) hle
      simp only at this
      simp only [hh]
      linarith
    · rcases le_or_gt τ 1 with h1 | h1
      · rw [ha1 τ h1, ha2 τ' h2]
        have := (hm01 τ ⟨hτ.1, h1⟩).2
        have := (hpg01 (τ'-1)).1
        linarith
      · rw [ha2 τ h1, ha2 τ' h2]
        have := hpgm (show τ - 1 ≤ τ' - 1 by linarith)
        linarith
  have ha22 : a 2 = 1 := by
    rw [ha2 2 one_lt_two, show (2 : ℝ) - 1 = 1 by norm_num, hpg1]; norm_num
  refine ⟨fun τ => (Z τ, 0), fun τ => (0, a τ), fun _ => rfl, fun τ hτ => ⟨hZ1 τ hτ, ha1 τ hτ⟩,
    fun τ hτ => ⟨hZ2 τ hτ, ha2 τ hτ⟩, hZc, hZi, hac, ham, ha22, fun τ hτ => ?_⟩
  show a τ ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (Z τ) = H (a τ)
  rcases le_or_gt τ 1 with h1 | h1
  · have hτ1 : τ ∈ 𝕀 := ⟨hτ.1, h1⟩
    have h3 := hm01 τ hτ1
    rw [ha1 τ h1, hZ1 τ h1]
    refine ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ?_⟩
    rw [(hmv _ (hhm τ hτ1)).2, hHleft _ (by linarith [h3.2]), mul_div_cancel₀ _ two_ne_zero]
  · have hu := hsh τ hτ h1
    have h3 := hpg01 (τ-1)
    rw [ha2 τ h1, hZ2 τ h1]
    refine ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ?_⟩
    rw [hper, hHc _ hu]

/-- The clock of a join of two curves which are not constant is injective. (A step of `grown_stubMark` of the other group.) -/
theorem joined_clock_inj {S G : Curve} {H : ℝ → Sph} (hHc : Continuous H) (hHL : 0 < Curve.clock (Lib.N5_2.rawOf H) 1)
    (hHleft : ∀ t : ℝ, t ≤ 1/2 → H t = S.run (2*t)) (hHright : ∀ t : ℝ, 1/2 ≤ t → H t = G.run (2*t-1))
    (hstubne : ¬ ∀ t : 𝕀, S.run t = S.run 0) (hG : ¬ ∀ t : 𝕀, G.run t = G.run 0) :
    Function.Injective (Phi (Lib.N5_2.rawOf H)) := by
  have hHR : ∀ u : 𝕀, Lib.N5_2.rawOf H u = H u := Lib.N1_2.ofFun_spec hHc.continuousOn
  have H_nc : ∀ a b : 𝕀, a < b → (∀ t : ℝ, (a : ℝ) ≤ t → t ≤ b → H t = H a) → False := by
    intro a b hab h
    have hab' : (a : ℝ) < b := hab
    rcases lt_or_ge (a : ℝ) (1/2) with ha | ha
    · set b' := min (b : ℝ) (1/2) with hb'
      have hab2 : (a : ℝ) < b' := lt_min hab' ha
      have hb2 : b' ≤ 1/2 := min_le_right _ _
      refine hstubne (run_const S (a := ⟨2*a, by linarith [a.2.1], by linarith⟩)
        (b := ⟨2*b', by linarith [a.2.1], by linarith⟩) (show (2 : ℝ)*a < 2*b' by linarith) fun t ht1 ht2 => ?_)
      have ht1' : 2*(a : ℝ) ≤ t := ht1
      have ht2' : (t : ℝ) ≤ 2*b' := ht2
      have h1 := h ((t : ℝ)/2) (by linarith) (by linarith [min_le_left (b : ℝ) (1/2)])
      rw [hHleft _ (by linarith), hHleft _ ha.le, mul_div_cancel₀ _ two_ne_zero] at h1
      exact h1
    · have hGc : ∀ t : 𝕀, G.run t = G.run 0 := by
        refine run_const G (a := ⟨2*a-1, by linarith, by linarith [a.2.2]⟩)
          (b := ⟨2*b-1, by linarith, by linarith [b.2.2]⟩) (show 2*(a : ℝ)-1 < 2*b-1 by linarith) fun t ht1 ht2 => ?_
        have ht1' : 2*(a : ℝ)-1 ≤ t := ht1
        have ht2' : (t : ℝ) ≤ 2*b-1 := ht2
        have h1 := h (((t : ℝ)+1)/2) (by linarith) (by linarith)
        rw [hHright _ (by linarith [t.2.1]), hHright _ ha] at h1
        have h2 : 2*(((t : ℝ)+1)/2) - 1 = t := by ring
        rw [h2] at h1
        exact h1
      exact hG hGc
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · refine (H_nc a b hab fun t ht1 ht2 => ?_).elim
    have htI : t ∈ 𝕀 := ⟨a.2.1.trans ht1, ht2.trans b.2.2⟩
    have := const_of_Phi hHL hab.le h ⟨t, htI⟩ ht1 ht2
    rwa [hHR, hHR] at this
  · exact hab
  · refine (H_nc b a hab fun t ht1 ht2 => ?_).elim
    have htI : t ∈ 𝕀 := ⟨b.2.1.trans ht1, ht2.trans a.2.2⟩
    have := const_of_Phi hHL hab.le h.symm ⟨t, htI⟩ ht1 ht2
    rwa [hHR, hHR] at this

/-- The trace of a line piece joined to a curve. (A step of `grown_stubMark` of the other group.) -/
theorem line_join_trace : ∀ x y : ℝ, ∀ f : ℂ → ℂ, Continuous f → Continuous (atInfinity f) → ∀ B : Curve,
    ((linePiece x y).map (atInfinity f)).finish = B.start →
    ∀ z, pt z ∈ (((linePiece x y).map (atInfinity f)).join B).trace →
      (∃ t ∈ 𝕀, pt z = atInfinity f (pt (x + t*(y-x) : ℝ))) ∨ pt z ∈ B.trace := by
  intro x y f _ hf B hfin z hz
  rcases trace_join_sub hfin hz with hz | hz
  · refine Or.inl ?_
    have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))
    rw [Lib.N30_2Trace.trace_map _ hf] at hz
    unfold linePiece at hz
    rw [Lib.N30_2Trace.trace_ofFun hr.continuousOn] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hz
    exact ⟨t, ht, h.symm⟩
  · exact Or.inr hz

/-- The two readings of the force point agree only at the start of the stub. (A step of `grown_stubMark` of the other group.) -/
theorem mark_key {fo dr : ℝ} {c' : ℝ → ℂ} {pg mI1 mI2 : ℝ → ℝ} {Z1 a1 Z2 a2 : ℝ → ℂ × ℝ} (hsep1 : dr < fo) (hsep2 : fo < dr+fullTurn)
    (h2π : 0 < fullTurn)
    (hb1 : ∀ y ∈ Icc dr fo, mI1 y ∈ Icc (0 : ℝ) 1) (hb2 : ∀ y ∈ Icc fo (dr+fullTurn), mI2 y ∈ Icc (0 : ℝ) 1)
    (mne : mI1 fo ≠ mI2 fo ∨ (mI1 fo = 0 ∧ mI2 fo = 0))
    (pgpos : ∀ u ∈ 𝕀, 0 < u → 0 < pg u)
    (pgturn : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, u < v → pg u = pg v → fullTurn ≤ |(c' u).im - (c' v).im| → False)
    (Z1le : ∀ τ, τ ≤ 1 → (Z1 τ).1 = ((fo + τ*(dr - fo) : ℝ) : ℂ)*Complex.I ∧ (a1 τ).2 = mI1 (fo + τ*(dr - fo))/2)
    (Z1gt : ∀ τ, 1 < τ → (Z1 τ).1 = c' (τ-1) + 0 ∧ (a1 τ).2 = (1 + pg (τ-1))/2)
    (Z2le : ∀ τ, τ ≤ 1 → (Z2 τ).1 = ((fo + τ*(dr+fullTurn - fo) : ℝ) : ℂ)*Complex.I ∧ (a2 τ).2 = mI2 (fo + τ*(dr+fullTurn - fo))/2)
    (Z2gt : ∀ τ, 1 < τ → (Z2 τ).1 = c' (τ-1) + fullTurn*Complex.I ∧ (a2 τ).2 = (1 + pg (τ-1))/2)
    {t1 t2 : ℝ} (t1m : t1 ∈ Icc (0 : ℝ) 2) (t2m : t2 ∈ Icc (0 : ℝ) 2) (ZZ : (Z1 t1).1 = (Z2 t2).1) (aa : (a1 t1).2 = (a2 t2).2) :
    (a1 t1).2 = 0 := by
  rcases le_or_gt t1 1 with h1 | h1 <;> rcases le_or_gt t2 1 with h2 | h2
  · rw [(Z1le _ h1).1, (Z2le _ h2).1] at ZZ
    have h3 := congrArg Complex.im ZZ
    simp only [Complex.mul_I_im, Complex.ofReal_re] at h3
    have h4 : t1*(dr - fo) = 0 ∧ t2*(dr+fullTurn - fo) = 0 := by
      have h5 := mul_nonneg t1m.1 (sub_nonneg.2 hsep1.le)
      have h6 := mul_nonneg t2m.1 (sub_nonneg.2 hsep2.le)
      constructor <;> linarith only [h3, h5, h6]
    have h7 : t1 = 0 := (mul_eq_zero.1 h4.1).resolve_right (sub_ne_zero.2 hsep1.ne)
    have h8 : t2 = 0 := (mul_eq_zero.1 h4.2).resolve_right (sub_ne_zero.2 hsep2.ne')
    have e3 : (a1 t1).2 = mI1 fo/2 := by
      rw [(Z1le _ h1).2, h7, zero_mul, add_zero]
    have e4 : (a2 t2).2 = mI2 fo/2 := by
      rw [(Z2le _ h2).2, h8, zero_mul, add_zero]
    rcases mne with h9 | ⟨h9, -⟩
    · rw [e3, e4] at aa
      exact absurd (by linarith : mI1 fo = mI2 fo) h9
    · rw [e3, h9, zero_div]
  · exfalso
    have h3 : (a1 t1).2 ≤ 1/2 := by
      rw [(Z1le _ h1).2]
      have hmem : fo + t1*(dr - fo) ∈ Icc dr fo := by
        have h5 := mul_nonneg t1m.1 (sub_nonneg.2 hsep1.le)
        have h6 := mul_le_of_le_one_left (sub_nonneg.2 hsep1.le) h1
        exact ⟨by nlinarith, by nlinarith⟩
      linarith [(hb1 _ hmem).2]
    have hu : t2 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t2m.2]⟩
    have h4 : 0 < pg (t2-1) := by
      exact pgpos _ hu (by linarith)
    rw [(Z2gt _ h2).2] at aa
    linarith
  · exfalso
    have h3 : (a2 t2).2 ≤ 1/2 := by
      rw [(Z2le _ h2).2]
      have hmem : fo + t2*(dr+fullTurn - fo) ∈ Icc fo (dr+fullTurn) := by
        have h5 := mul_nonneg t2m.1 (sub_nonneg.2 hsep2.le)
        have h6 := mul_le_of_le_one_left (sub_nonneg.2 hsep2.le) h2
        exact ⟨by nlinarith, by nlinarith⟩
      linarith [(hb2 _ hmem).2]
    have hu : t1 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t1m.2]⟩
    have h4 : 0 < pg (t1-1) := by
      exact pgpos _ hu (by linarith)
    rw [(Z1gt _ h1).2] at aa
    linarith
  · exfalso
    have hu : t1 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t1m.2]⟩
    have hv : t2 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t2m.2]⟩
    rw [(Z1gt _ h1).2, (Z2gt _ h2).2] at aa
    rw [(Z1gt _ h1).1, (Z2gt _ h2).1, add_zero] at ZZ
    have hpe : pg (t1-1) = pg (t2-1) := by linarith
    have him := congrArg Complex.im ZZ
    have h9 : (fullTurn*Complex.I : ℂ).im = fullTurn := by simp
    rw [Complex.add_im, h9] at him
    rcases lt_trichotomy (t1-1) (t2-1) with h | h | h
    · refine pgturn _ hu _ hv h hpe ?_
      rw [him, add_sub_cancel_left, abs_of_pos h2π]
    · rw [h] at him
      linarith
    · refine pgturn _ hv _ hu h hpe.symm ?_
      rw [him, sub_add_cancel_left, abs_neg, abs_of_pos h2π]

end IGBlueprint.GrownStub

end
