import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1SndStopCont
import IGBlueprint.Lib.N79_1GwgTop
import IGBlueprint.Lib.N79_1Dkr15
import IGBlueprint.Lib.N80_3FinGrwClk
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N43_3FinSym

/-!
# `ReachAll`: the chain of intermediate cuts for line 1 (piece L5 of `HitMoved`, after ig-max, `ig-79.1-selfsample`)

`reach_all`: for good `I` and a level `s` there are countably many levels `S` above `s` such that, for almost every field,
every cut of level `s` is reached: its force mark is seen as an edge point of the first turn either in `I` or in a reached
cut of a level of `S`.

One thing is assumed and not proved here, `RestLineAE`: for almost every field, the rest of line 1 of `I` past the time of
the cut of level `x` is a line in the strip of that cut. `restLine_given` proves it under the conditional law of the field
given the cut, from `Remainder`. It has to be moved to almost every field as the transfer of piece L3 is moved.

`CutOf`, `Easy`, `FirstTurn`, `Between` and `SepLevels` have the words of s4's root (`tasks/79.1/HitRoot.lean`).
`le_modulus`, `same_modulus`, `shorten`, `time_of_level`, `restart_level` are s4's (`Restart.lean`).
-/

noncomputable section

namespace IGBlueprint.Root79Reach

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Tail
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### The words of s4's root -/

def FirstTurn (I J : AnnularCut) (Φc : ℂ → ℂ) : Prop :=
  (Φc ((J.force:ℂ)*Complex.I)).im ∈ Ioo I.driver (I.driver+fullTurn)

/-- `J` is the grown cut of level `x` of the field `h`, it lies on line 1 of `I`, and `Φc` reads its closed strip in `I`. -/
def CutOf (p : PairParameters) (X : Set AnnularCut) (I : AnnularCut) (h : Fld I.window) (x : ℝ) (J : AnnularCut)
    (Φc : ℂ → ℂ) : Prop :=
  J = I.unselectedGrowth p x h ∧ J ∈ X ∧ J.outer = I.outer ∧ J.modulus = x ∧
    ∃ A T Φ, I.lineBefore p h false A ∧ GrownAt I A T J ∧ Reads I (A.part 0 T) J Φ ∧ Closes I J Φ Φc

def Easy (J₁ J : AnnularCut) (Ψ : ℂ → ℂ) : Prop :=
  (Ψ ((J.force:ℂ)*Complex.I)).re = 0 ∧ FirstTurn J₁ J Ψ

def Between (J₁ : AnnularCut) (Φ₁ : ℂ → ℂ) (J : AnnularCut) (Φc Ψ : ℂ → ℂ) : Prop :=
  ContinuousOn Ψ (closedStrip J.modulus) ∧ MapsTo Ψ (closedStrip J.modulus) (closedStrip J₁.modulus) ∧
    EqOn (Φ₁ ∘ Ψ) Φc (closedStrip J.modulus) ∧ Tendsto Ψ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (J₁.modulus : ℂ))

/-- In every interval of levels there is one at which the grown cut is separated. -/
def SepLevels (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ a b : ℝ, 0 < a → a < b → b < I.modulus →
    ∃ s ∈ Ioo a b, ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p s h).separated

/-! ### The missing statement -/

/-- The piece of the line `A` of `I` from the time `T₁` to some time after `T` is a line `B` in the strip of `J₁`. -/
def RestLine (I J₁ : AnnularCut) (A : Curve) (T₁ T : ℝ) : Prop :=
  ∃ T₂ ∈ Ioo T 1, ∃ B : Curve, IGBlueprint.QGrow.LineData J₁ B ∧ phys J₁ B = phys I (A.part T₁ T₂) ∧
    interior {t ∈ Icc (0:ℝ) 1 | B.run t ∈ J₁.base} = ∅

/-- **Not proved here.** `RestLine` for almost every field. No line of the grown cut chosen for itself is mentioned. -/
def RestLineAE (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x ∈ Ioo 0 I.modulus, ∀ᵐ h ∂I.gaussian p,
    ∀ A T₁, I.lineBefore p h false A → GrownAt I A T₁ (I.unselectedGrowth p x h) →
      (I.unselectedGrowth p x h).marked → (I.unselectedGrowth p x h).separated →
      (I.unselectedGrowth p x h).outer = I.outer → ∀ T ∈ Ioo T₁ 1, RestLine I (I.unselectedGrowth p x h) A T₁ T

/-- `RestLine` under the conditional law of the field given the cut, from `Remainder`. -/
theorem restLine_given (p : PairParameters) (hr : Remainder p) (I : AnnularCut) (good : Good p I) (s : ℝ)
    (hs : s ∈ Ioo 0 I.modulus) (K : AnnularCut → Measure (Fld I.window))
    (hK : Given (I.gaussian p) (I.unselectedGrowth p s) id K) :
    ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
      HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
      ∀ᵐ h ∂K J, ∀ A T₁, I.lineBefore p h false A → GrownAt I A T₁ J → ∀ T ∈ Ioo T₁ 1, RestLine I J A T₁ T := by
  filter_upwards [hr I good s hs K hK] with J e
  intro hm hmod hlaw hsep
  filter_upwards [e hm hmod hlaw hsep] with h f
  intro A T₁ hA hG T hT
  have hT' : (T + 1) / 2 ∈ Ioo T₁ 1 := ⟨by linarith [hT.1, hT.2], by linarith [hT.2]⟩
  obtain ⟨T₂, hT₂, B, hB, e1, e2⟩ := f A T₁ hA hG _ hT'
  exact ⟨T₂, ⟨lt_of_lt_of_le (by linarith [hT.2]) hT₂.1, hT₂.2⟩, B, ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1⟩, e1, e2⟩

/-! ### The level step (s4) -/

open Metric in
open IGBlueprint.Lib.N30_1FinKoebe (Ann) in
open IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth IGBlueprint.Lib.N79_1RingEdge in
theorem le_modulus {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hf : RingMap A a f) (hg : RingMap B b g)
    (hAB : A ⊆ B) : b ≤ a := by
  set U := Ann (Real.exp (-a)) 1 with hU
  set V := Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : ball (0 : ℂ) 1 \ B ⊆ ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hle, heq⟩ := goalGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a)) hdiff hmaps hout
  have := Real.exp_le_exp.1 hle
  linarith

open Metric IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth in
theorem same_modulus {J J' : AnnularCut} (hJ : J.marked) (hJ' : J'.marked) (ho : J.outer = J'.outer)
    (hs : J.stub = J'.stub) : J.modulus = J'.modulus := by
  obtain ⟨F, hF, -⟩ := IGBlueprint.QGrow.cut_ringMap J hJ
  obtain ⟨F', hF', -⟩ := IGBlueprint.QGrow.cut_ringMap J' hJ'
  have hfill : J.fill = J'.fill := by unfold AnnularCut.fill; rw [hs]
  rw [← ho, ← hfill] at hF'
  exact le_antisymm (le_modulus hF' hF subset_rfl) (le_modulus hF hF' subset_rfl)

/-- A time on a stopped line is a time on every longer one. -/
theorem shorten (I : AnnularCut) (A A' : Curve) (hA : IGBlueprint.QGrow.LineData I A)
    (hA' : IGBlueprint.QGrow.LineData I A') (hc : A.Prefix A') (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ T₂ ∈ Ioo (0 : ℝ) 1, A.part 0 T = A'.part 0 T₂ := by
  obtain ⟨τ, hτ, he⟩ := hc
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => ?_
    have h1 : A.finish = A'.start := by
      rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h]
      rfl
    obtain ⟨w, hw, e⟩ := hA.2.2.1
    rw [h1, hA'.2.1] at e
    have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective e
    rw [this] at hw
    simp [AnnularCut.openStrip] at hw
  refine ⟨τ * T, ⟨mul_pos hτ0 hT.1, by nlinarith [hτ.2, hT.2, hT.1]⟩, ?_⟩
  rw [← he]
  exact IGBlueprint.Lib.N1_1.part_part A' hτ ⟨hT.1.le, hT.2.le⟩

/-- On one line 1, a cut of a smaller level is at a later time. -/
theorem time_of_level (I J J' : AnnularCut) (A : Curve) (T T' : ℝ) (hI : I.marked) (hA : IGBlueprint.QGrow.LineData I A)
    (hD : IGBlueprint.QGrow.Driven I A) (hJ : J.marked) (hJ' : J'.marked) (ho : J.outer = I.outer) (ho' : J'.outer = I.outer)
    (g : GrownAt I A T J) (g' : GrownAt I A T' J') (h : J'.modulus < J.modulus) : T < T' := by
  rcases lt_trichotomy T' T with c | c | c
  · have := IGBlueprint.QGrow.modulus_falls I J' J A T' T hI hA hD g'.1.1 c g.1.2 hJ' hJ ho' ho g'.2.1 g.2.1
    exact absurd this (not_lt.2 h.le)
  · have hs : J.stub = J'.stub := by rw [g.2.1, g'.2.1, c]
    have := same_modulus hJ hJ' (ho.trans ho'.symm) hs
    exact absurd this h.ne'
  · exact c

/-- **The level step.** -/
theorem restart_level (p : PairParameters) (I J J'' J₁ : AnnularCut) (h : Fld I.window) (A : Curve) (T T'' s₁ : ℝ)
    (hI : I.marked)
    (nest : ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A)
    (drive : ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.Driven I A)
    (hA : I.lineBefore p h false A)
    (hJ : J.marked) (ho : J.outer = I.outer) (g : GrownAt I A T J)
    (hJ'' : J''.marked) (ho'' : J''.outer = I.outer) (g'' : GrownAt I A T'' J'')
    (hin : I.grownIn p h s₁ J₁) (h1 : J.modulus < s₁) (h2 : s₁ < J''.modulus) :
    J₁.marked ∧ J₁.outer = I.outer ∧ J₁.modulus = s₁ ∧ ∃ T₁ ∈ Ioo T'' T, GrownAt I A T₁ J₁ := by
  have ld : ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.LineData I A :=
    fun A hA => ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  obtain ⟨A₀, hA₀, o1, m1, md1, -, -, T₀, hT₀, st, hg⟩ := hin
  have g₀ : GrownAt I A₀ T₀ J₁ := ⟨hT₀, st, hg⟩
  have key : ∃ T₁, GrownAt I A T₁ J₁ := by
    rcases nest A₀ A hA₀ hA with c | c
    · obtain ⟨T₁, hT₁, e⟩ := shorten I A₀ A (ld _ hA₀) (ld _ hA) c T₀ hT₀
      exact ⟨T₁, hT₁, by rw [← e]; exact st, by rw [← e]; exact hg⟩
    · obtain ⟨τ, hτ, e⟩ := c
      have hτ0 : 0 < τ := by
        refine hτ.1.lt_of_ne fun h0 => ?_
        have f : A.finish = A₀.start := by
          rw [← e, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h0]
          rfl
        obtain ⟨w, hw, ew⟩ := hA.2.2.1
        rw [f, hA₀.2.1] at ew
        have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective ew
        rw [this] at hw
        simp [AnnularCut.openStrip] at hw
      have part : ∀ t ∈ Icc (0 : ℝ) 1, A.part 0 t = A₀.part 0 (τ * t) := fun t ht => by
        rw [← e]
        exact IGBlueprint.Lib.N1_1.part_part A₀ hτ ht
      have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨g.1.1.le, g.1.2.le⟩
      have gJ : GrownAt I A₀ (τ * T) J := by
        refine ⟨⟨mul_pos hτ0 g.1.1, by nlinarith [hτ.2, g.1.1, g.1.2]⟩, ?_, ?_⟩
        · rw [← part T hTI]; exact g.2.1
        · rw [← part T hTI]; exact g.2.2
      have lt : T₀ < τ * T := time_of_level I J₁ J A₀ T₀ (τ * T) hI (ld _ hA₀) (drive _ hA₀) m1 hJ o1 ho g₀ gJ
        (by rw [md1]; exact h1)
      have hlt : T₀ / τ < 1 := (div_lt_one hτ0).2 (lt.trans_le (by nlinarith [g.1.2]))
      have h0 : 0 < T₀ / τ := div_pos hT₀.1 hτ0
      have eq : τ * (T₀ / τ) = T₀ := by field_simp
      have e1 := part (T₀ / τ) ⟨h0.le, hlt.le⟩
      rw [eq] at e1
      exact ⟨T₀ / τ, ⟨h0, hlt⟩, by rw [e1]; exact st, by rw [e1]; exact hg⟩
  obtain ⟨T₁, g₁⟩ := key
  refine ⟨m1, o1, md1, T₁, ⟨?_, ?_⟩, g₁⟩
  · exact time_of_level I J'' J₁ A T'' T₁ hI (ld _ hA) (drive _ hA) hJ'' m1 ho'' o1 g'' g₁ (by rw [md1]; exact h2)
  · exact time_of_level I J₁ J A T₁ T hI (ld _ hA) (drive _ hA) m1 hJ o1 ho g₁ g (by rw [md1]; exact h1)

/-! ### Lines in the strip of a cut -/

/-- One turn. -/
abbrev tu : ℂ := (fullTurn : ℂ) * Complex.I

theorem tau_eq : IGBlueprint.Lib.N79_1RingEdge.τ = tu := by
  unfold IGBlueprint.Lib.N79_1RingEdge.τ tu fullTurn
  push_cast
  ring

theorem fullTurn_pos' : (0:ℝ) < fullTurn := by
  unfold fullTurn
  positivity

theorem tu_ne : tu ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 fullTurn_pos'.ne') Complex.I_ne_zero

theorem norm_int_tu (n : ℤ) : ‖(n:ℂ) * tu‖ = |(n:ℝ)| * fullTurn := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg fullTurn_pos'.le]

theorem line_run {I : AnnularCut} (hI : I.marked) {A : Curve} (h : A.trace ⊆ I.strip ∪ I.base) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : A.run u = pt (value (A.run u)) ∧ (value (A.run u)).re ∈ Ico 0 I.modulus := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  rcases h ⟨u, hu, rfl⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · rw [← e]
    exact ⟨rfl, le_of_lt hz.1, hz.2⟩
  · rw [← e]
    refine ⟨rfl, ?_⟩
    have hz' : z.re = 0 := hz
    show z.re ∈ Ico 0 I.modulus
    rw [hz']
    exact ⟨le_rfl, hm⟩

theorem line_cont {I : AnnularCut} {A : Curve} (h : A.trace ⊆ I.strip ∪ I.base) :
    ContinuousOn (fun u => value (A.run u)) (Icc (0:ℝ) 1) :=
  IGBlueprint.Root79StoppedCont.value_continuousOn A
    (IGBlueprint.Root79TailDeep.lineFinite_of (I := I) (h.trans subset_union_left))

theorem line_closed {I : AnnularCut} (hI : I.marked) {A : Curve} (h : A.trace ⊆ I.strip ∪ I.base) :
    MapsTo (fun u => value (A.run u)) (Icc (0:ℝ) 1) (closedStrip I.modulus) :=
  fun _ hu => Ico_subset_Icc_self (line_run hI h hu).2

theorem cont_phys {I : AnnularCut} (hI : I.marked) {B : Curve} (h : B.trace ⊆ I.strip ∪ I.base) :
    ContinuousOn (I.logPoint ∘ value) B.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have fin : ∀ x ∈ B.trace, ∃ z : ℂ, z.re ∈ Icc 0 I.modulus ∧ x = pt z := by
    intro x hx
    rcases h hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, Ioo_subset_Icc_self hz, e.symm⟩
    · have hz' : z.re = 0 := hz
      exact ⟨z, by rw [hz']; exact ⟨le_rfl, hm.le⟩, e.symm⟩
  refine ContinuousOn.comp (t := closedStrip I.modulus) (strip_facts I hI).cont ?_ ?_
  · intro x hx
    obtain ⟨z, -, rfl⟩ := fin x hx
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt value ((z : ℂ) : Sph)
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := fin x hx
    exact hz

/-- A line of a cut does not rest at one point of the plane. -/
theorem no_rest_line {I : AnnularCut} (hI : I.marked) {B : Curve} (hB : B.Simple) (h : B.trace ⊆ I.strip ∪ I.base)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, I.logPoint (value (B.run c)) ≠ I.logPoint (value (B.run a)) := by
  obtain ⟨⟨e, he, hst, -⟩, -⟩ := hI.2.2.2.2.2.2.2
  exact IGBlueprint.Lib.N79_1Gwg.no_rest hI he hst hB h ha hab hb

/-! ### Where the force mark of a grown cut is -/

theorem mark_mem {I J : AnnularCut} {A : Curve} {Φ Φc : ℂ → ℂ} (hJm : J.marked) (hJ : J.separated)
    (r : Reads I A J Φ) (c : Closes I J Φ Φc) :
    pt (Φc ((J.force:ℂ)*Complex.I)) ∈ (I.pieces A true).1.trace ∧
      pt (Φc ((J.force:ℂ)*Complex.I)) ∈ (I.pieces A true).2.trace := by
  have hm : 0 < J.modulus := hJm.2.2.2.1
  have yre : ((J.force:ℂ)*Complex.I).re = 0 := by simp
  have yc : (J.force:ℂ)*Complex.I ∈ closedStrip J.modulus := by
    show ((J.force:ℂ)*Complex.I).re ∈ Icc 0 J.modulus
    rw [yre]
    exact ⟨le_rfl, hm.le⟩
  have cl : (J.force:ℂ)*Complex.I ∈ closure J.openStrip := by
    have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact yc
  haveI : NeBot (𝓝[J.openStrip] ((J.force:ℂ)*Complex.I)) := mem_closure_iff_nhdsWithin_neBot.1 cl
  have sub : J.openStrip ⊆ closedStrip J.modulus := fun w hw => Ioo_subset_Icc_self hw
  have lim : Tendsto Φ (𝓝[J.openStrip] ((J.force:ℂ)*Complex.I)) (𝓝 (Φc ((J.force:ℂ)*Complex.I))) :=
    ((c.cont _ yc).mono sub).tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin c.eq)
  have sf : J.force - J.driver ∈ Ioo 0 fullTurn := hJ
  obtain ⟨z, hz, t⟩ := r.2.2.2.2.1 J.force ⟨by linarith [sf.1], le_rfl⟩
  obtain ⟨z', hz', t'⟩ := r.2.2.2.2.2 J.force ⟨le_rfl, by linarith [sf.2]⟩
  rw [tendsto_nhds_unique t lim] at hz
  rw [tendsto_nhds_unique t' lim] at hz'
  exact ⟨hz, hz'⟩

/-- The segment of the base from `a` to `b`. -/
theorem seg_facts (a b : ℝ) :
    ((linePiece a b).map (atInfinity (fun z => z*Complex.I))).trace =
        (fun t : ℝ => pt (((a + t*(b-a) : ℝ) : ℂ)*Complex.I)) '' unitInterval ∧
      ((linePiece a b).map (atInfinity (fun z => z*Complex.I))).finish = pt ((b:ℂ)*Complex.I) := by
  have hF : Continuous (fun t : ℝ => realPt (a + t*(b-a))) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have hG : Continuous (fun t : ℝ => pt (((a + t*(b-a) : ℝ) : ℂ)*Complex.I)) :=
    OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have e : (linePiece a b).map (atInfinity (fun z => z*Complex.I)) =
      Curve.ofFun (fun t : ℝ => pt (((a + t*(b-a) : ℝ) : ℂ)*Complex.I)) := by
    refine IGBlueprint.Lib.N47_2Fin.map_ofFun (F := fun t : ℝ => realPt (a + t*(b-a))) hF.continuousOn ?_
    rintro _ ⟨t, -, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (atInfinity (fun z => z*Complex.I)) ((((a + t*(b-a) : ℝ) : ℂ)) : Sph)
    rw [OnePoint.continuousAt_coe]
    exact (OnePoint.continuous_coe.comp (continuous_id.mul continuous_const)).continuousAt
  rw [e]
  refine ⟨IGBlueprint.Lib.N5_2.trace_ofFun hG.continuousOn, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun t : ℝ => pt (((a + t*(b-a) : ℝ) : ℂ)*Complex.I)) hG.continuousOn
  rw [hφ.finish]
  congr 3
  ring

/-- The two sides of the grown set, `driver < force`: the image of the force mark is an edge point of the first turn, or
line 1 of `I` passes both through it and through its translate by one turn. -/
theorem mark_or_twice {I : AnnularCut} {A : Curve} (hI : I.marked) (hsep : I.separated)
    (hA : IGBlueprint.QGrow.LineData I A) {T : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) {q : ℂ}
    (h1 : pt q ∈ (I.pieces (A.part 0 T) true).1.trace) (h2 : pt q ∈ (I.pieces (A.part 0 T) true).2.trace) :
    (q.re = 0 ∧ q.im ∈ Ioo I.driver (I.driver+fullTurn)) ∨
      ∃ u₁ ∈ Icc (0:ℝ) T, ∃ u₂ ∈ Icc (0:ℝ) T, value (A.run u₁) = q ∧ value (A.run u₂) = q - tu := by
  have sf : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
  have sub : ∀ u ∈ Icc (0:ℝ) T, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hT.2.le⟩
  have run : ∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (value (A.run u)) := fun u hu => (line_run hI hA.2.2.2 hu).1
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.1.le⟩
  have v0 : value (A.run 0) = (I.driver:ℂ)*Complex.I := by
    change value A.start = _
    rw [hA.2.1]
    rfl
  have pst : (A.part 0 T).start = A.start := IGBlueprint.Lib.N60_4Fin.part_start A 0 T
  have ptr : (A.part 0 T).trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have pfin : IGBlueprint.Root79XCover.LineFinite (A.part 0 T) := by
    refine IGBlueprint.Root79TailDeep.lineFinite_of (I := I) ?_
    rw [ptr]
    refine (image_mono ?_).trans (hA.2.2.2.trans subset_union_left)
    exact fun u hu => sub u hu
  have pv : ∀ u ∈ Icc (0:ℝ) 1, ∃ u' ∈ Icc (0:ℝ) T, (A.part 0 T).run u = pt (value (A.run u')) := by
    intro u hu
    have : (A.part 0 T).run u ∈ A.run '' Icc 0 T := by
      rw [← ptr]
      exact ⟨u, hu, rfl⟩
    obtain ⟨u', hu', e⟩ := this
    exact ⟨u', hu', by rw [← e]; exact run u' (sub u' hu')⟩
  have m1 : (∃ y ∈ Icc I.driver I.force, q = (y:ℂ)*Complex.I) ∨ ∃ u ∈ Icc (0:ℝ) T, value (A.run u) = q := by
    have j : ((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).finish = (A.part 0 T).start := by
      rw [(seg_facts _ _).2, pst, hA.2.1]
      rfl
    change pt q ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join (A.part 0 T)).trace at h1
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join j, (seg_facts _ _).1, ptr] at h1
    rcases h1 with ⟨t, ht, e⟩ | ⟨u, hu, e⟩
    · have ht' : t ∈ Icc (0:ℝ) 1 := ht
      refine Or.inl ⟨I.force + t*(I.driver-I.force), ⟨?_, ?_⟩, (OnePoint.coe_injective e).symm⟩
      · nlinarith [ht'.1, ht'.2, sf.1]
      · nlinarith [ht'.1, ht'.2, sf.1]
    · refine Or.inr ⟨u, hu, ?_⟩
      rw [e]
      rfl
  have m2 : (∃ y ∈ Icc I.force (I.driver+fullTurn), q = (y:ℂ)*Complex.I) ∨
      ∃ u ∈ Icc (0:ℝ) T, value (A.run u) = q - tu := by
    have ls : (liftShift (A.part 0 T) 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) := by
      have hG : ContinuousOn (fun t => pt (deck 1 (value ((A.part 0 T).run t)))) (Icc (0:ℝ) 1) := by
        have hv := IGBlueprint.Root79StoppedCont.value_continuousOn _ pfin
        have hd : Continuous (deck 1) := by
          unfold deck
          fun_prop
        exact OnePoint.continuous_coe.comp_continuousOn (hd.comp_continuousOn hv)
      have e : liftShift (A.part 0 T) 1 = Curve.ofFun (fun t => pt (deck 1 (value ((A.part 0 T).run t)))) := by
        have hr : Continuous (A.part 0 T).run := IGBlueprint.Lib.N60_4Fin.run_cont _
        change Curve.ofFun (atInfinity (deck 1) ∘ (A.part 0 T).run) = _
        congr 1
        funext t
        have fin : ∃ z : ℂ, (A.part 0 T).run t = pt z := by
          have : (A.part 0 T).run t ∈ (A.part 0 T).trace := by
            by_cases ht : t ∈ unitInterval
            · exact ⟨t, ht, rfl⟩
            · by_cases t0 : t < 0
              · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
                simp [Curve.run, ht, t0]
              · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
                simp [Curve.run, ht, t0]
          rw [ptr] at this
          obtain ⟨u, hu, e⟩ := this
          exact ⟨_, e.symm.trans (run u (sub u hu))⟩
        obtain ⟨z, hz⟩ := fin
        show atInfinity (deck 1) ((A.part 0 T).run t) = pt (deck 1 (value ((A.part 0 T).run t)))
        rw [hz]
        rfl
      rw [e]
      obtain ⟨φ, hφ⟩ := exists_clocked hG
      rw [hφ.start]
      have : (A.part 0 T).run 0 = pt ((I.driver:ℂ)*Complex.I) := by
        change (A.part 0 T).start = _
        rw [pst, hA.2.1]
        rfl
      rw [this]
      change pt (deck 1 ((I.driver:ℂ)*Complex.I)) = _
      congr 1
      unfold deck
      push_cast
      ring
    have j : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish =
        (liftShift (A.part 0 T) 1).start := by
      rw [(seg_facts _ _).2, ls]
    change pt q ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
      (liftShift (A.part 0 T) 1)).trace at h2
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join j, (seg_facts _ _).1,
      IGBlueprint.Root79StoppedCont.trace_liftShift _ pfin] at h2
    rcases h2 with ⟨t, ht, e⟩ | ⟨u, hu, e⟩
    · have ht' : t ∈ Icc (0:ℝ) 1 := ht
      refine Or.inl ⟨I.force + t*(I.driver+fullTurn-I.force), ⟨?_, ?_⟩, (OnePoint.coe_injective e).symm⟩
      · nlinarith [ht'.1, ht'.2, sf.2]
      · nlinarith [ht'.1, ht'.2, sf.2]
    · obtain ⟨u', hu', e'⟩ := pv u hu
      refine Or.inr ⟨u', hu', ?_⟩
      have e1 : deck 1 (value ((A.part 0 T).run u)) = q := OnePoint.coe_injective e
      rw [e'] at e1
      change deck 1 (value (A.run u')) = q at e1
      rw [← e1]
      unfold deck tu
      push_cast
      ring
  rcases m1 with ⟨y, hy, ey⟩ | ⟨u, hu, eu⟩ <;> rcases m2 with ⟨y', hy', ey'⟩ | ⟨u', hu', eu'⟩
  · left
    have : y = y' := by
      have := congrArg Complex.im (ey.symm.trans ey')
      simpa using this
    have yf : y = I.force := le_antisymm hy.2 (this ▸ hy'.1)
    rw [ey, yf]
    refine ⟨by simp, ?_⟩
    have i : ((I.force:ℂ)*Complex.I).im = I.force := by simp
    rw [i]
    exact ⟨by linarith [sf.1], by linarith [sf.2]⟩
  · rcases hy.1.lt_or_eq with c | c
    · left
      rw [ey]
      refine ⟨by simp, ?_⟩
      have i : ((y:ℂ)*Complex.I).im = y := by simp
      rw [i]
      exact ⟨c, by linarith [hy.2, sf.2]⟩
    · right
      refine ⟨0, z0, u', hu', ?_, eu'⟩
      rw [v0, ey, ← c]
  · rcases hy'.2.lt_or_eq with c | c
    · left
      rw [ey']
      refine ⟨by simp, ?_⟩
      have i : ((y':ℂ)*Complex.I).im = y' := by simp
      rw [i]
      exact ⟨by linarith [hy'.1, sf.1], c⟩
    · right
      refine ⟨u, hu, 0, z0, eu, ?_⟩
      rw [v0, ey', c]
      unfold tu
      push_cast
      ring
  · exact Or.inr ⟨u, hu, u', hu', eu, eu'⟩

/-! ### The last visit before the last turn -/

/-- `v u` is a translate of `q`. -/
def Lat (v : ℝ → ℂ) (q : ℂ) (u : ℝ) : Prop := ∃ n : ℤ, v u = q + n * tu

theorem late_pick {v : ℝ → ℂ} {q : ℂ} {T δ M : ℝ} (inj : InjOn v (Icc (0:ℝ) 1)) (hT : T ≤ 1)
    (bd : ∀ u ∈ Icc (0:ℝ) 1, ‖v u‖ ≤ M)
    (uc : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, |t - t'| < δ → ‖v t - v t'‖ < fullTurn)
    {u₁ u₂ : ℝ} (h1 : u₁ ∈ Icc (0:ℝ) T) (h2 : u₂ ∈ Icc (0:ℝ) T) (l1 : Lat v q u₁) (l2 : Lat v q u₂)
    (ne : v u₁ ≠ v u₂) :
    ∃ b c : ℝ, 0 ≤ b ∧ b + δ ≤ c ∧ c ≤ T ∧ ∀ u ∈ Icc (0:ℝ) T, b < u → Lat v q u → u = c := by
  have sub : ∀ u ∈ Icc (0:ℝ) T, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hT⟩
  set V : Set ℝ := {u | u ∈ Icc (0:ℝ) T ∧ Lat v q u} with hV
  have Vfin : V.Finite := by
    refine Set.Finite.of_finite_image (f := v) ?_ (inj.mono fun u hu => sub u hu.1)
    set N : ℤ := ⌈(M + ‖q‖) / fullTurn⌉ with hN
    refine Set.Finite.subset ((Set.finite_Icc (-N) N).image fun n : ℤ => q + n * tu) ?_
    rintro _ ⟨u, ⟨hu, n, e⟩, rfl⟩
    refine ⟨n, ?_, e.symm⟩
    have h3 : ‖(n:ℂ) * tu‖ ≤ M + ‖q‖ := by
      have e' : (n:ℂ) * tu = v u - q := by rw [e]; ring
      rw [e']
      exact (norm_sub_le _ _).trans (add_le_add (bd u (sub u hu)) le_rfl)
    rw [norm_int_tu] at h3
    have h4 : |(n:ℝ)| ≤ (N:ℝ) := ((le_div_iff₀ fullTurn_pos').2 h3).trans (Int.le_ceil _)
    have h5 : |n| ≤ N := by exact_mod_cast h4
    exact abs_le.1 h5
  have mem : ∀ u, u ∈ Vfin.toFinset ↔ u ∈ V := fun u => Vfin.mem_toFinset
  have m1 : u₁ ∈ Vfin.toFinset := (mem _).2 ⟨h1, l1⟩
  have m2 : u₂ ∈ Vfin.toFinset := (mem _).2 ⟨h2, l2⟩
  set c := Vfin.toFinset.max' ⟨u₁, m1⟩ with hc
  have cV : c ∈ V := (mem _).1 (Finset.max'_mem _ _)
  set W := Vfin.toFinset.filter fun u => v u ≠ v c with hW
  have Wne : W.Nonempty := by
    by_cases e : v u₁ = v c
    · exact ⟨u₂, Finset.mem_filter.2 ⟨m2, fun e' => ne (e.trans e'.symm)⟩⟩
    · exact ⟨u₁, Finset.mem_filter.2 ⟨m1, e⟩⟩
  set b := W.max' Wne with hb
  have bW := Finset.mem_filter.1 (W.max'_mem Wne)
  have bV : b ∈ V := (mem _).1 bW.1
  have bc : b ≤ c := Finset.le_max' _ _ bW.1
  refine ⟨b, c, bV.1.1, ?_, cV.1.2, ?_⟩
  · by_contra hh
    have close : |b - c| < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 bc)]
      linarith [not_le.1 hh]
    have small := uc b (sub b bV.1) c (sub c cV.1) close
    obtain ⟨n, en⟩ := bV.2
    obtain ⟨m, em⟩ := cV.2
    have diff : v b - v c = ((n - m : ℤ) : ℂ) * tu := by
      rw [en, em]
      push_cast
      ring
    have nm : n - m ≠ 0 := by
      intro e
      rw [e, Int.cast_zero, zero_mul, sub_eq_zero] at diff
      exact bW.2 diff
    rw [diff, norm_int_tu] at small
    have one : (1:ℝ) ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs nm
    nlinarith [fullTurn_pos']
  · intro u hu bu lu
    have uV : u ∈ Vfin.toFinset := (mem _).2 ⟨hu, lu⟩
    have e : v u = v c := by
      by_contra ne'
      exact absurd (W.le_max' u (Finset.mem_filter.2 ⟨uV, ne'⟩)) (not_le.2 bu)
    exact inj (sub u hu) (sub c cV.1) e

/-! ### One step of the chain -/

/-- A continuous function on a connected set with values in the turns is constant. -/
theorem lattice_const {S : Set ℂ} (hS : IsPreconnected S) {d : ℂ → ℂ} (hd : ContinuousOn d S)
    (h : ∀ w ∈ S, ∃ n : ℤ, d w = n * tu) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : d a = d b := by
  set k : ℂ → ℝ := fun w => (d w / tu).re with hk
  have kc : ContinuousOn k S := Complex.continuous_re.comp_continuousOn (hd.div_const _)
  have kv : ∀ w (n : ℤ), d w = n * tu → k w = n := by
    intro w n e
    simp only [hk, e, mul_div_assoc, div_self tu_ne, mul_one, Complex.intCast_re]
  have no : ∀ x ∈ S, ∀ y ∈ S, ∀ n m : ℤ, d x = n * tu → d y = m * tu → ¬ n < m := by
    intro x hx y hy n m en em lt
    have mid : (n:ℝ) + 1/2 ∈ Icc (k x) (k y) := by
      rw [kv x n en, kv y m em]
      have : (n:ℝ) + 1 ≤ m := by exact_mod_cast lt
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, e⟩ := hS.intermediate_value hx hy kc mid
    obtain ⟨j, ej⟩ := h z hz
    rw [kv z j ej] at e
    have : (2*j : ℝ) = 2*n + 1 := by linarith
    have : 2*j = 2*n + 1 := by exact_mod_cast this
    omega
  obtain ⟨n, en⟩ := h a ha
  obtain ⟨m, em⟩ := h b hb
  have : n = m := le_antisymm (not_lt.1 (no b hb a ha m n em en)) (not_lt.1 (no a ha b hb n m en em))
  rw [en, em, this]

theorem openStrip_convex (m : ℝ) : Convex ℝ {w : ℂ | w.re ∈ Ioo 0 m} :=
  (convex_Ioo (0:ℝ) m).linear_preimage Complex.reLm

theorem closedStrip_sub_closure {m : ℝ} (hm : 0 < m) : closedStrip m ⊆ closure {w : ℂ | w.re ∈ Ioo 0 m} := by
  have e : {w : ℂ | w.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
  rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
  exact subset_rfl

/-- **The step.** With the rest of line 1 in the strip of the earlier cut `J₁`, and no other translate of the image of the
force mark on line 1 between the two times, the force mark of `J` is easy in `J₁`. -/
theorem step (I J J₁ : AnnularCut) (A : Curve) (T T₁ : ℝ) (Φ Φc Φ₁ Φ₁c : ℂ → ℂ)
    (hI : I.marked) (hA : IGBlueprint.QGrow.LineData I A)
    (hJ : J.marked) (sJ : J.separated) (hJ₁ : J₁.marked) (sJ₁ : J₁.separated) (ho : J.outer = I.outer)
    (ho₁ : J₁.outer = I.outer) (g : GrownAt I A T J) (g₁ : GrownAt I A T₁ J₁) (lt : T₁ < T)
    (r : Reads I (A.part 0 T) J Φ) (c : Closes I J Φ Φc) (r₁ : Reads I (A.part 0 T₁) J₁ Φ₁)
    (c₁ : Closes I J₁ Φ₁ Φ₁c)
    (late : ∀ u₁ ∈ Icc T₁ T, ∀ u₂ ∈ Icc T₁ T, Lat (fun u => value (A.run u)) (Φc ((J.force:ℂ)*Complex.I)) u₁ →
      Lat (fun u => value (A.run u)) (Φc ((J.force:ℂ)*Complex.I)) u₂ → u₁ = u₂)
    (rest : RestLine I J₁ A T₁ T) :
    ∃ Ψ, Between J₁ Φ₁c J Φc Ψ ∧ Easy J₁ J Ψ := by
  obtain ⟨T₂, hT₂, B, hB, phyB, int⟩ := rest
  have gg := IGBlueprint.Lib.N79_1Gwg.growGrow I J₁ J A B T₁ T T₂ hI hJ₁ hJ ho₁ ho g₁ g lt hT₂.1 hT₂.2 hA.1 hA.2.1
    hA.2.2.2 hB.1 hB.2.1 hB.2.2.2 int phyB
  obtain ⟨-, -, T'', g''⟩ := gg
  obtain ⟨Ψ₀, r₀⟩ := g''.2.2
  obtain ⟨Ψ, cΨ⟩ := IGBlueprint.Root79Tail.phiBar J₁ J B T'' Ψ₀
    ⟨hJ₁, sJ₁, hJ, sJ, ho.trans ho₁.symm, hB, g''.1, g''.2.1, r₀⟩
  have m0 : 0 < J.modulus := hJ.2.2.2.1
  have m01 : 0 < J₁.modulus := hJ₁.2.2.2.1
  have sub : J.openStrip ⊆ closedStrip J.modulus := fun w hw => Ioo_subset_Icc_self hw
  have sub₁ : J₁.openStrip ⊆ closedStrip J₁.modulus := fun w hw => Ioo_subset_Icc_self hw
  have conn : IsPreconnected J.openStrip := (openStrip_convex J.modulus).isPreconnected
  have conn₁ : IsPreconnected J₁.openStrip := (openStrip_convex J₁.modulus).isPreconnected
  have Ψo : ∀ w ∈ J.openStrip, Ψ w ∈ J₁.openStrip ∧ J₁.logPoint (Ψ w) = J.logPoint w := by
    intro w hw
    rw [cΨ.eq hw]
    exact r₀.2.1 w hw
  have Φo : ∀ w ∈ J.openStrip, Φc w ∈ I.openStrip ∧ I.logPoint (Φc w) = J.logPoint w := by
    intro w hw
    rw [c.eq hw]
    exact r.2.1 w hw
  have Φ₁o : ∀ w ∈ J₁.openStrip, Φ₁c w ∈ I.openStrip ∧ I.logPoint (Φ₁c w) = J₁.logPoint w := by
    intro w hw
    rw [c₁.eq hw]
    exact r₁.2.1 w hw
  have inj : ∀ a ∈ I.openStrip, ∀ b ∈ I.openStrip, I.logPoint a = I.logPoint b → ∃ n : ℤ, b = a + n * tu := by
    intro a ha b hb e
    have := ((strip_facts I hI).inj a ha b hb).1 (congrArg value e)
    rwa [tau_eq] at this
  -- the two readings agree
  have compc : ContinuousOn (Φ₁c ∘ Ψ) (closedStrip J.modulus) := c₁.cont.comp cΨ.cont cΨ.maps
  have EQ : EqOn (Φ₁c ∘ Ψ) Φc (closedStrip J.modulus) := by
    set d : ℂ → ℂ := fun w => Φ₁c (Ψ w) - Φc w with hd
    have dc : ContinuousOn d J.openStrip := (compc.mono sub).sub (c.cont.mono sub)
    have dl : ∀ w ∈ J.openStrip, ∃ n : ℤ, d w = n * tu := by
      intro w hw
      obtain ⟨h1, e1⟩ := Φ₁o _ (Ψo w hw).1
      obtain ⟨h2, e2⟩ := Φo w hw
      obtain ⟨n, en⟩ := inj _ h2 _ h1 (by rw [e2, e1, (Ψo w hw).2])
      exact ⟨n, by simp only [hd, en]; ring⟩
    have cl : (J.modulus : ℂ) ∈ closure J.openStrip :=
      closedStrip_sub_closure m0 (show ((J.modulus:ℂ)).re ∈ Icc 0 J.modulus by
        rw [Complex.ofReal_re]; exact ⟨m0.le, le_rfl⟩)
    haveI : NeBot (𝓝[J.openStrip] (J.modulus : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 cl
    have l1 : Tendsto (fun w => Φ₁c (Ψ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) := by
      have a : Tendsto Ψ₀ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝[J₁.openStrip] (J₁.modulus : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨r₀.2.2.1, eventually_of_mem self_mem_nhdsWithin fun w hw => (r₀.2.1 w hw).1⟩
      refine (r₁.2.2.1.comp a).congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun w hw => ?_)
      show Φ₁ (Ψ₀ w) = Φ₁c (Ψ w)
      rw [cΨ.eq hw, c₁.eq (r₀.2.1 w hw).1]
    have l2 : Tendsto Φc (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) :=
      r.2.2.1.congr' (eventuallyEq_of_mem self_mem_nhdsWithin c.eq.symm)
    have l0 : Tendsto d (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
      have := l1.sub l2
      rwa [sub_self] at this
    have zero : ∀ w ∈ J.openStrip, d w = 0 := by
      intro w hw
      have cst : Tendsto d (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (d w)) :=
        tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun w' hw' =>
          lattice_const conn dc dl hw hw')
      exact tendsto_nhds_unique cst l0
    have eo : EqOn (Φ₁c ∘ Ψ) Φc J.openStrip := fun w hw => sub_eq_zero.1 (zero w hw)
    exact eo.of_subset_closure compc c.cont sub (closedStrip_sub_closure m0)
  have TEND : Tendsto Ψ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (J₁.modulus : ℂ)) :=
    r₀.2.2.1.congr' (eventuallyEq_of_mem self_mem_nhdsWithin cΨ.eq.symm)
  refine ⟨Ψ, ⟨cΨ.cont, cΨ.maps, EQ, TEND⟩, ?_⟩
  -- the force mark is easy in `J₁`
  have mem := mark_mem hJ sJ r₀ cΨ
  rcases mark_or_twice hJ₁ sJ₁ hB g''.1 mem.1 mem.2 with easy | ⟨s₁, hs₁, s₂, hs₂, e1, e2⟩
  · exact easy
  exfalso
  have yc : (J.force:ℂ)*Complex.I ∈ closedStrip J.modulus := by
    show ((J.force:ℂ)*Complex.I).re ∈ Icc 0 J.modulus
    have : ((J.force:ℂ)*Complex.I).re = 0 := by simp
    rw [this]
    exact ⟨le_rfl, m0.le⟩
  set q' := Ψ ((J.force:ℂ)*Complex.I) with hq'
  set q := Φc ((J.force:ℂ)*Complex.I) with hq
  have q'c : q' ∈ closedStrip J₁.modulus := cΨ.maps _ yc
  have Fq : Φ₁c q' = q := EQ yc
  -- the reading of `J₁` commutes with one turn, up to a fixed number of turns
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Φ₁c (q' - tu) = q + n * tu := by
    have back : ∀ w : ℂ, (w - tu).re = w.re := fun w => by simp [tu]
    have mo : MapsTo (fun w => w - tu) J₁.openStrip J₁.openStrip := fun w hw => by
      show (w - tu).re ∈ Ioo 0 J₁.modulus
      rw [back]
      exact hw
    have mc : MapsTo (fun w => w - tu) (closedStrip J₁.modulus) (closedStrip J₁.modulus) := fun w hw => by
      show (w - tu).re ∈ Icc 0 J₁.modulus
      rw [back]
      exact hw
    have ec : ContinuousOn (fun w => Φ₁c (w - tu)) (closedStrip J₁.modulus) :=
      c₁.cont.comp ((continuous_id.sub continuous_const).continuousOn) mc
    set d : ℂ → ℂ := fun w => Φ₁c (w - tu) - Φ₁c w with hd
    have dc : ContinuousOn d J₁.openStrip := (ec.mono sub₁).sub (c₁.cont.mono sub₁)
    have dl : ∀ w ∈ J₁.openStrip, ∃ k : ℤ, d w = k * tu := by
      intro w hw
      obtain ⟨h1, f1⟩ := Φ₁o _ (mo hw)
      obtain ⟨h2, f2⟩ := Φ₁o w hw
      have per : J₁.logPoint (w - tu) = J₁.logPoint w := by
        have := (strip_facts J₁ hJ₁).per w (-1)
        rw [tau_eq] at this
        rw [show w - tu = w + ((-1:ℤ):ℂ) * tu by push_cast; ring]
        exact this
      obtain ⟨k, ek⟩ := inj _ h2 _ h1 (by rw [f2, f1, per])
      exact ⟨k, by simp only [hd, ek]; ring⟩
    have w0 : ((J₁.modulus/2 : ℝ) : ℂ) ∈ J₁.openStrip := by
      show (((J₁.modulus/2 : ℝ) : ℂ)).re ∈ Ioo 0 J₁.modulus
      rw [Complex.ofReal_re]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨n, hn⟩ := dl _ w0
    have eo : EqOn (fun w => Φ₁c (w - tu)) (fun w => Φ₁c w + n * tu) J₁.openStrip := by
      intro w hw
      have := lattice_const conn₁ dc dl hw w0
      rw [hn] at this
      show Φ₁c (w - tu) = Φ₁c w + n * tu
      rw [← this]
      simp only [hd]
      ring
    have ea := eo.of_subset_closure ec (c₁.cont.add continuousOn_const) sub₁ (closedStrip_sub_closure m01)
    refine ⟨n, ?_⟩
    have := ea q'c
    simpa only [Fq] using this
  -- the line `B` and the line `A`
  set β : ℝ → ℂ := fun s => value (B.run s) with hβ
  set v : ℝ → ℂ := fun u => value (A.run u) with hv
  have T₁0 : 0 < T₁ := g₁.1.1
  have T₁₂ : T₁ < T₂ := lt.trans hT₂.1
  have T₂1 : T₂ < 1 := hT₂.2
  set F : ℝ → Sph := fun s => I.logPoint (v (T₁ + (T₂ - T₁) * s)) with hF
  set G : ℝ → Sph := fun s => J₁.logPoint (β s) with hG
  have aff : MapsTo (fun s : ℝ => T₁ + (T₂ - T₁) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have vc : ContinuousOn v (Icc (0:ℝ) 1) := line_cont hA.2.2.2
  have βc : ContinuousOn β (Icc (0:ℝ) 1) := line_cont hB.2.2.2
  have Fc : ContinuousOn F (Icc (0:ℝ) 1) :=
    (strip_facts I hI).cont.comp (vc.comp (by fun_prop) aff) fun s hs => line_closed hI hA.2.2.2 (aff hs)
  have Gc : ContinuousOn G (Icc (0:ℝ) 1) := (strip_facts J₁ hJ₁).cont.comp βc (line_closed hJ₁ hB.2.2.2)
  have same : Curve.ofFun G = Curve.ofFun F := by
    have e := IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) T₁0.le T₁₂.le T₂1.le
      (cont_phys hI hA.2.2.2)
    change phys J₁ B = _
    rw [phyB]
    exact e
  have Fn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d ∈ Icc a b, F d ≠ F a := by
    intro a b ha hab hb
    have d0 : (0:ℝ) < T₂ - T₁ := sub_pos.2 T₁₂
    obtain ⟨d, hd, ne⟩ := no_rest_line hI hA.1 hA.2.2.2 (a := T₁ + (T₂ - T₁) * a) (b := T₁ + (T₂ - T₁) * b)
      (by nlinarith) (by nlinarith) (by nlinarith)
    have eq : T₁ + (T₂ - T₁) * ((d - T₁) / (T₂ - T₁)) = d := by
      field_simp
      ring
    refine ⟨(d - T₁) / (T₂ - T₁), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ d0]
      nlinarith [hd.1]
    · rw [div_le_iff₀ d0]
      nlinarith [hd.2]
    · simp only [hF, eq]
      exact ne
  have Gn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d ∈ Icc a b, G d ≠ G a := fun a b ha hab hb =>
    no_rest_line hJ₁ hB.1 hB.2.2.2 ha hab hb
  obtain ⟨σ, hσ, hFσ⟩ := IGBlueprint.Lib.N80_3Fin.Grw.clk_between Gc Fc same Fn
  have s01 : ∀ s ∈ Icc (0:ℝ) T'', s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans g''.1.2.le⟩
  have T''1 : T'' ∈ Icc (0:ℝ) 1 := ⟨g''.1.1.le, g''.1.2.le⟩
  have σ0 : σ 0 = 0 := hσ.zero
  have σT : 0 < σ T'' := by
    refine (hσ.maps T''1).1.lt_of_ne fun h0 => ?_
    obtain ⟨d, hd, ne⟩ := Gn 0 T'' le_rfl g''.1.1 g''.1.2.le
    apply ne
    have dI := s01 d hd
    have : σ d = 0 := le_antisymm (h0 ▸ hσ.mono dI T''1 hd.2) (hσ.maps dI).1
    rw [← hFσ d dI, ← hFσ 0 ⟨le_rfl, zero_le_one⟩, this, σ0]
  have σT1 : σ T'' ≤ 1 := (hσ.maps T''1).2
  set TA := T₁ + (T₂ - T₁) * σ T'' with hTA
  have d0 : (0:ℝ) < T₂ - T₁ := sub_pos.2 T₁₂
  have TA1 : T₁ < TA := by
    have := mul_pos d0 σT
    linarith
  have TA2 : TA ≤ T₂ := by
    have := mul_le_mul_of_nonneg_left σT1 d0.le
    linarith
  have TA3 : TA < 1 := TA2.trans_lt T₂1
  -- the piece of `B` which makes `J` from `J₁` is the piece of `A` from `T₁` to `TA`
  have piece : phys J₁ (B.part 0 T'') = phys I (A.part T₁ TA) := by
    have eB := IGBlueprint.Lib.N60_4Fin.part_map (A := B) (Φ := J₁.logPoint ∘ value) le_rfl g''.1.1.le g''.1.2.le
      (cont_phys hJ₁ hB.2.2.2)
    have eA := IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) T₁0.le TA1.le TA3.le
      (cont_phys hI hA.2.2.2)
    unfold phys
    rw [eB, eA]
    set f' : ℝ → Sph := fun s => (I.logPoint ∘ value) (A.run (T₁ + (TA - T₁) * s)) with hf'
    have aff' : MapsTo (fun s : ℝ => T₁ + (TA - T₁) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have f'c : ContinuousOn f' (Icc (0:ℝ) 1) :=
      (strip_facts I hI).cont.comp (vc.comp (by fun_prop) aff') fun s hs => line_closed hI hA.2.2.2 (aff' hs)
    have mT : ∀ s ∈ Icc (0:ℝ) 1, T'' * s ∈ Icc (0:ℝ) 1 := fun s hs =>
      ⟨mul_nonneg g''.1.1.le hs.1, mul_le_one₀ g''.1.2.le hs.1 hs.2⟩
    have le : ∀ s ∈ Icc (0:ℝ) 1, σ (T'' * s) ≤ σ T'' := fun s hs =>
      hσ.mono (mT s hs) T''1 (mul_le_of_le_one_right g''.1.1.le hs.2)
    have clk : Clk (fun s => σ (T'' * s) / σ T'') := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb ab
        exact div_le_div_of_nonneg_right (hσ.mono (mT a ha) (mT b hb) (mul_le_mul_of_nonneg_left ab g''.1.1.le)) σT.le
      · intro s hs
        exact ⟨div_nonneg (hσ.maps (mT s hs)).1 σT.le, (div_le_one σT).2 (le s hs)⟩
      · intro y hy
        have yT : y * σ T'' ∈ Icc (σ 0) (σ T'') := by
          rw [σ0]
          exact ⟨mul_nonneg hy.1 σT.le, mul_le_of_le_one_left σT.le hy.2⟩
        obtain ⟨z, hz, ez⟩ := intermediate_value_Icc g''.1.1.le
          (hσ.cont.mono (Icc_subset_Icc_right g''.1.2.le)) yT
        have zT : z / T'' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hz.1 g''.1.1.le, (div_le_one g''.1.1).2 hz.2⟩
        refine ⟨z / T'', zT, ?_⟩
        show σ (T'' * (z / T'')) / σ T'' = y
        rw [mul_div_cancel₀ _ g''.1.1.ne', ez, mul_div_assoc, div_self σT.ne', mul_one]
    refine ofFun_reparam f'c clk fun s hs => ?_
    have h1 : T₁ + (TA - T₁) * (σ (T'' * s) / σ T'') = T₁ + (T₂ - T₁) * σ (T'' * s) := by
      have : TA - T₁ = (T₂ - T₁) * σ T'' := by rw [hTA]; ring
      rw [this, mul_assoc, mul_div_cancel₀ _ σT.ne']
    have h2 := hFσ (T'' * s) (mT s hs)
    have h3 : 0 + (T'' - 0) * s = T'' * s := by ring
    show I.logPoint (value (A.run (T₁ + (TA - T₁) * (σ (T'' * s) / σ T'')))) =
      J₁.logPoint (value (B.run (0 + (T'' - 0) * s)))
    rw [h1, h3]
    exact h2
  have same_time : TA = T := by
    obtain ⟨⟨e, he, hst, -⟩, -⟩ := hJ.2.2.2.2.2.2.2
    have jn : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ c, b ≤ c → c ≤ 1 →
        (phys I (A.part a b)).join (phys I (A.part b c)) = phys I (A.part a c) := fun a b ha hab _ c hbc hc =>
      IGBlueprint.Lib.N79_1Gwg.map_adj (cont_phys hI hA.2.2.2) ha hab hbc hc
    have ends : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        (phys I (A.part a b)).start = I.logPoint (v a) ∧ (phys I (A.part a b)).finish = I.logPoint (v b) := by
      intro a b ha hab hb
      have e := IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) ha hab hb (cont_phys hI hA.2.2.2)
      have aff' : MapsTo (fun s : ℝ => a + (b - a) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have cc : ContinuousOn (fun s => (I.logPoint ∘ value) (A.run (a + (b - a) * s))) (Icc (0:ℝ) 1) :=
        (strip_facts I hI).cont.comp (vc.comp (by fun_prop) aff') fun s hs => line_closed hI hA.2.2.2 (aff' hs)
      obtain ⟨φ, hφ⟩ := exists_clocked cc
      unfold phys
      rw [e, hφ.start, hφ.finish]
      constructor
      · simp [hv]
      · simp [hv]
    have sJ1 : J₁.stub = I.stub.join (phys I (A.part 0 T₁)) := g₁.2.1
    have stubI : I.stub.finish = I.logPoint (v 0) := by
      have h := hI.2.2.2.2.2.1
      have v0 : v 0 = (I.driver:ℂ)*Complex.I := by
        change value A.start = _
        rw [hA.2.1]
        rfl
      rw [v0]
      exact h.symm
    have two : ∀ b, T₁ ≤ b → b ≤ 1 →
        (I.stub.join (phys I (A.part 0 T₁))).join (phys I (A.part T₁ b)) = I.stub.join (phys I (A.part 0 b)) := by
      intro b hb hb1
      have j1 : I.stub.finish = (phys I (A.part 0 T₁)).start := by
        rw [(ends 0 T₁ le_rfl T₁0.le (lt.le.trans g.1.2.le)).1, stubI]
      have j2 : (phys I (A.part 0 T₁)).finish = (phys I (A.part T₁ b)).start := by
        rw [(ends 0 T₁ le_rfl T₁0.le (lt.le.trans g.1.2.le)).2, (ends T₁ b T₁0.le hb hb1).1]
      rw [IGBlueprint.Lib.N8_2Arc.join_assoc j1 j2, jn 0 T₁ le_rfl T₁0.le (lt.le.trans g.1.2.le) b hb hb1]
    have stubA : J.stub = I.stub.join (phys I (A.part 0 TA)) := by
      rw [g''.2.1]
      change J₁.stub.join (phys J₁ (B.part 0 T'')) = _
      rw [piece, sJ1, two TA TA1.le TA3.le]
    have stubT : J.stub = I.stub.join (phys I (A.part 0 T)) := g.2.1
    have rest0 : ∀ a b : ℝ, 0 < a → a < b → b ≤ 1 → J.stub = I.stub.join (phys I (A.part 0 a)) →
        J.stub = I.stub.join (phys I (A.part 0 b)) → False := by
      intro a b ha hab hb ea eb
      have a1 : a ≤ 1 := hab.le.trans hb
      have j1 : I.stub.finish = (phys I (A.part 0 a)).start := by
        rw [(ends 0 a le_rfl ha.le a1).1, stubI]
      have j2 : (phys I (A.part 0 a)).finish = (phys I (A.part a b)).start := by
        rw [(ends 0 a le_rfl ha.le a1).2, (ends a b ha.le hab.le hb).1]
      have eq : J.stub.join (phys I (A.part a b)) = J.stub := by
        conv_lhs => rw [ea]
        rw [IGBlueprint.Lib.N8_2Arc.join_assoc j1 j2, jn 0 a le_rfl ha.le a1 b hab.le hb, ← eb]
      have jf : J.stub.finish = (phys I (A.part a b)).start := by
        have : J.stub.finish = I.logPoint (v a) := by
          have j3 : I.stub.finish = (phys I (A.part 0 a)).start := j1
          rw [ea, IGBlueprint.Lib.N43_3Fin.join_finish j3, (ends 0 a le_rfl ha.le a1).2]
        rw [this, (ends a b ha.le hab.le hb).1]
      rw [hst] at eq jf
      obtain ⟨z, hz⟩ := IGBlueprint.Lib.N79_1Gwg.self_join he jf eq
      obtain ⟨d, hd, ne⟩ := no_rest_line hI hA.1 hA.2.2.2 ha.le hab hb
      apply ne
      have aff' : MapsTo (fun s : ℝ => a + (b - a) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have cc : ContinuousOn (fun s => (I.logPoint ∘ value) (A.run (a + (b - a) * s))) (Icc (0:ℝ) 1) :=
        (strip_facts I hI).cont.comp (vc.comp (by fun_prop) aff') fun s hs => line_closed hI hA.2.2.2 (aff' hs)
      have tr : (phys I (A.part a b)).trace = (fun s => (I.logPoint ∘ value) (A.run (a + (b - a) * s))) '' unitInterval := by
        unfold phys
        rw [IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) ha.le hab.le hb (cont_phys hI hA.2.2.2)]
        exact IGBlueprint.Lib.N5_2.trace_ofFun cc
      have allz : ∀ u ∈ Icc a b, I.logPoint (v u) = z := by
        intro u hu
        have ba : (0:ℝ) < b - a := sub_pos.2 hab
        have mem : I.logPoint (v u) ∈ (phys I (A.part a b)).trace := by
          rw [tr]
          refine ⟨(u - a) / (b - a), ⟨div_nonneg (by linarith [hu.1]) ba.le,
            (div_le_one ba).2 (by linarith [hu.2])⟩, ?_⟩
          show I.logPoint (value (A.run (a + (b - a) * ((u - a) / (b - a))))) = I.logPoint (v u)
          rw [mul_div_cancel₀ _ ba.ne', add_sub_cancel]
        rw [hz] at mem
        have ct : (Curve.const z).trace = {z} := by
          unfold Curve.const
          rw [IGBlueprint.Lib.N5_2.trace_ofFun continuousOn_const]
          exact Set.Nonempty.image_const (show (unitInterval : Set ℝ).Nonempty from ⟨0, le_rfl, zero_le_one⟩) z
        rwa [ct, mem_singleton_iff] at mem
      change I.logPoint (v d) = I.logPoint (v a)
      rw [allz d hd, allz a ⟨le_rfl, hab.le⟩]
    rcases lt_trichotomy TA T with c | c | c
    · exact (rest0 TA T (T₁0.trans TA1) c g.1.2.le stubA stubT).elim
    · exact c
    · exact (rest0 T TA g.1.1 c TA3.le stubT stubA).elim
  -- on the whole of `B` the two readings differ by turns
  have turns : ∀ s ∈ Icc (0:ℝ) 1, ∃ k : ℤ, Φ₁c (β s) - v (T₁ + (T₂ - T₁) * σ s) = k * tu := by
    set w : ℝ → ℂ := fun s => Φ₁c (β s) - v (T₁ + (T₂ - T₁) * σ s) with hw
    have wc : ContinuousOn w (Icc (0:ℝ) 1) := by
      refine (c₁.cont.comp βc (line_closed hJ₁ hB.2.2.2)).sub (vc.comp ?_ fun s hs => aff (hσ.maps hs))
      exact continuousOn_const.add (continuousOn_const.mul hσ.cont)
    set L : Set ℂ := range fun k : ℤ => (k:ℂ) * tu with hL
    have Lc : IsClosed L := by
      have e : L = (fun z => z * tu) '' (range fun k : ℤ => (k:ℂ)) := by
        rw [hL, ← range_comp]
        rfl
      rw [e]
      refine (Homeomorph.mulRight₀ tu tu_ne).isClosedMap _ ?_
      exact Complex.isometry_intCast.isClosedEmbedding.isClosed_range
    set D : Set ℝ := {s | s ∈ Icc (0:ℝ) 1 ∧ B.run s ∈ J₁.strip} with hD
    have dense : Icc (0:ℝ) 1 ⊆ closure D := by
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      refine closure_minimal ?_ isClosed_closure
      intro s hs
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_contra hh
      push Not at hh
      have : Metric.ball s ε ∩ Ioo (0:ℝ) 1 ⊆ {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J₁.base} := by
        rintro t ⟨tb, t01⟩
        have tI : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self t01
        refine ⟨tI, ?_⟩
        rcases hB.2.2.2 ⟨t, tI, rfl⟩ with c | c
        · have := hh t ⟨tI, c⟩
          rw [Metric.mem_ball, dist_comm] at tb
          exact absurd tb (not_lt.2 this)
        · exact c
      have : s ∈ interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J₁.base} :=
        interior_maximal this (Metric.isOpen_ball.inter isOpen_Ioo) ⟨Metric.mem_ball_self hε, hs⟩
      rw [int] at this
      exact this
    have onD : MapsTo w D L := by
      rintro s ⟨sI, hs⟩
      obtain ⟨z, hz, ez⟩ := hs
      have βs : β s = z := by
        show value (B.run s) = z
        rw [← ez]
        rfl
      have βo : β s ∈ J₁.openStrip := by
        rw [βs]
        exact hz
      obtain ⟨h1, f1⟩ := Φ₁o _ βo
      set u := T₁ + (T₂ - T₁) * σ s with hu
      have uI : u ∈ Icc (0:ℝ) 1 := aff (hσ.maps sI)
      have e : I.logPoint (v u) = I.logPoint (Φ₁c (β s)) := by
        rw [f1]
        exact hFσ s sI
      have uo : v u ∈ I.openStrip := by
        have c := (line_run hI hA.2.2.2 uI).2
        refine ⟨c.1.lt_of_ne fun h0 => ?_, c.2⟩
        have on := (strip_facts I hI).edge (v u) h0.symm
        have off := (strip_facts I hI).mem _ h1
        rw [← e] at off
        refine off.2 fun comp => ?_
        exact connectedComponentIn_subset _ _ comp on
      obtain ⟨k, ek⟩ := inj _ uo _ h1 e
      exact ⟨k, by simp only [hw, ← hu, ek]; ring⟩
    intro s hs
    have : w s ∈ closure L := by
      have cw : ContinuousWithinAt w D s := (wc s hs).mono fun t ht => ht.1
      exact cw.mem_closure (dense hs) onD
    rw [Lc.closure_eq] at this
    obtain ⟨k, ek⟩ := this
    exact ⟨k, ek.symm⟩
  -- two visits of line 1 between `T₁` and `T`
  have s1I := s01 s₁ hs₁
  have s2I := s01 s₂ hs₂
  have between : ∀ s ∈ Icc (0:ℝ) T'', T₁ + (T₂ - T₁) * σ s ∈ Icc T₁ T := by
    intro s hs
    have sI := s01 s hs
    refine ⟨?_, ?_⟩
    · have := mul_nonneg d0.le (hσ.maps sI).1
      linarith
    · rw [← same_time, hTA]
      have := mul_le_mul_of_nonneg_left (hσ.mono sI T''1 hs.2) d0.le
      linarith
  have lat1 : Lat v q (T₁ + (T₂ - T₁) * σ s₁) := by
    obtain ⟨k, ek⟩ := turns s₁ s1I
    have : β s₁ = q' := e1
    rw [this, Fq] at ek
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination -ek
  have lat2 : Lat v q (T₁ + (T₂ - T₁) * σ s₂) := by
    obtain ⟨k, ek⟩ := turns s₂ s2I
    have : β s₂ = q' - tu := e2
    rw [this, hn] at ek
    refine ⟨n - k, ?_⟩
    push_cast
    linear_combination -ek
  have eqt := late _ (between s₁ hs₁) _ (between s₂ hs₂) lat1 lat2
  have σeq : σ s₁ = σ s₂ := mul_left_cancel₀ d0.ne' (add_left_cancel eqt)
  have ne12 : s₁ ≠ s₂ := by
    intro h
    have : q' = q' - tu := calc
      q' = β s₁ := e1.symm
      _ = β s₂ := by rw [h]
      _ = q' - tu := e2
    exact tu_ne (by linear_combination this)
  have flat : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a < b → σ a = σ b → False := by
    intro a b ha hb ab e
    obtain ⟨d, hd, ne⟩ := Gn a b ha.1 ab hb.2
    apply ne
    have dI : d ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hd.1, hd.2.trans hb.2⟩
    have : σ d = σ a := le_antisymm (e ▸ hσ.mono dI hb hd.2) (hσ.mono ha dI hd.1)
    rw [← hFσ d dI, ← hFσ a ha, this]
  rcases lt_or_gt_of_ne ne12 with c | c
  · exact flat s₁ s₂ s1I s2I c σeq
  · exact flat s₂ s₁ s2I s1I c σeq.symm

/-! ### The chain -/

/-- **`ReachAll`** for line 1. -/
theorem reach_all (p : PairParameters) (sep : SepLevels p) (grow : GrowSome p) (nest : Nested p)
    (drive : DrivenLines p) (rest : RestLineAE p) :
    ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus, ∃ S : Set ℝ, S.Countable ∧ S ⊆ Ioo s I.modulus ∧
      ∀ X : Set AnnularCut, (∀ J ∈ X, Good p J) →
        (∀ x ∈ insert s S, ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p x), J.separated → J ∈ X) →
        ∀ᵐ h ∂I.gaussian p, ∀ R : ℝ → AnnularCut → (ℂ → ℂ) → Prop,
          (∀ x J Φc, CutOf p X I h x J Φc → Easy I J Φc → R x J Φc) →
          (∀ x J Φc x₁ J₁ Φ₁ Ψ, x₁ ∈ S → x < x₁ → CutOf p X I h x J Φc → CutOf p X I h x₁ J₁ Φ₁ → R x₁ J₁ Φ₁ →
            Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ → R x J Φc) →
          ∀ J Φc, CutOf p X I h s J Φc → R s J Φc := by
  intro I good s hs
  have pick : ∀ ab : ℚ × ℚ, ∃ x : ℝ, (s < ab.1 ∧ (ab.1:ℝ) < ab.2 ∧ (ab.2:ℝ) < I.modulus) →
      x ∈ Ioo (ab.1:ℝ) ab.2 ∧ ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p x h).separated := by
    intro ab
    by_cases c : s < ab.1 ∧ (ab.1:ℝ) < ab.2 ∧ (ab.2:ℝ) < I.modulus
    · obtain ⟨x, hx, sx⟩ := sep I good ab.1 ab.2 (hs.1.trans c.1) c.2.1 c.2.2
      exact ⟨x, fun _ => ⟨hx, sx⟩⟩
    · exact ⟨0, fun c' => absurd c' c⟩
  choose f hf using pick
  set S : Set ℝ := f '' {ab : ℚ × ℚ | s < ab.1 ∧ (ab.1:ℝ) < ab.2 ∧ (ab.2:ℝ) < I.modulus} with hS
  have Sc : S.Countable := (Set.to_countable _).image f
  have Ssub : S ⊆ Ioo s I.modulus := by
    rintro _ ⟨ab, c, rfl⟩
    have := (hf ab c).1
    exact ⟨c.1.trans this.1, this.2.trans c.2.2⟩
  have Sdense : ∀ a b : ℝ, s ≤ a → a < b → b ≤ I.modulus → ∃ x ∈ S, x ∈ Ioo a b := by
    intro a b sa ab bm
    obtain ⟨c, ac, cb⟩ := exists_rat_btwn ab
    obtain ⟨d, cd, db⟩ := exists_rat_btwn cb
    have cond : s < ((c, d) : ℚ × ℚ).1 ∧ (((c, d) : ℚ × ℚ).1 : ℝ) < ((c, d) : ℚ × ℚ).2 ∧
        (((c, d) : ℚ × ℚ).2 : ℝ) < I.modulus := ⟨sa.trans_lt ac, cd, db.trans_le bm⟩
    have m := (hf (c, d) cond).1
    exact ⟨f (c, d), ⟨(c, d), cond, rfl⟩, ac.trans m.1, m.2.trans db⟩
  refine ⟨S, Sc, Ssub, fun X good_X hX => ?_⟩
  have inI : ∀ x ∈ insert s S, x ∈ Ioo 0 I.modulus := by
    rintro x (rfl | hx)
    · exact hs
    · exact ⟨hs.1.trans (Ssub hx).1, (Ssub hx).2⟩
  have grows : ∀ x ∈ insert s S, I.grows p x (I.unselectedGrowth p x) := by
    intro x hx
    letI : Nonempty AnnularCut := ⟨I⟩
    exact Classical.epsilon_spec (grow I good.1 good.2.1 x (inI x hx))
  have each : ∀ᵐ h ∂I.gaussian p, ∀ x₁ ∈ S, I.grownIn p h x₁ (I.unselectedGrowth p x₁ h) ∧
      (I.unselectedGrowth p x₁ h).separated ∧
      ((I.unselectedGrowth p x₁ h).separated → I.unselectedGrowth p x₁ h ∈ X) ∧
      ∀ A T₁, I.lineBefore p h false A → GrownAt I A T₁ (I.unselectedGrowth p x₁ h) →
        (I.unselectedGrowth p x₁ h).marked → (I.unselectedGrowth p x₁ h).separated →
        (I.unselectedGrowth p x₁ h).outer = I.outer → ∀ T ∈ Ioo T₁ 1,
          RestLine I (I.unselectedGrowth p x₁ h) A T₁ T := by
    refine (ae_ball_iff Sc).2 fun x hx => ?_
    have hx' : x ∈ insert s S := mem_insert_of_mem _ hx
    have g := grows x hx'
    have sx : ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p x h).separated := by
      obtain ⟨ab, c, rfl⟩ := hx
      exact (hf ab c).2
    filter_upwards [g.2.1, sx, ae_of_ae_map g.1 (hX x hx'), rest I good x (inI x hx')] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [each, nest I good.1 good.2.1, drive I good.1 good.2.1] with h He Hn Hd
  intro R easy stepR
  have ld : ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.LineData I A :=
    fun A hA => ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  intro J₀ Φ₀ h₀
  obtain ⟨eJ, JX, oJ, mJ, A, T, Φ, hA, hG, hr, hc⟩ := h₀
  have hAl := ld A hA
  set v : ℝ → ℂ := fun u => value (A.run u) with hv
  have vc : ContinuousOn v (Icc (0:ℝ) 1) := line_cont hAl.2.2.2
  have vinj : InjOn v (Icc (0:ℝ) 1) := by
    intro a ha b hb e
    refine hAl.1 ha hb ?_
    rw [(line_run good.1 hAl.2.2.2 ha).1, (line_run good.1 hAl.2.2.2 hb).1]
    exact congrArg pt e
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn vc
  obtain ⟨δ, δ0, uc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous vc)
    fullTurn fullTurn_pos'
  have uc' : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, |t - t'| < δ → ‖v t - v t'‖ < fullTurn := by
    intro t ht t' ht' d
    have := uc t ht t' ht' (by rwa [Real.dist_eq])
    rwa [dist_eq_norm] at this
  -- the induction on the time on line 1
  have main : ∀ n : ℕ, ∀ x ∈ insert s S, ∀ J Φc, J = I.unselectedGrowth p x h → J ∈ X → J.outer = I.outer →
      J.modulus = x → ∀ (A : Curve) (T : ℝ) (Φ : ℂ → ℂ), I.lineBefore p h false A →
      (∀ u ∈ Icc (0:ℝ) 1, value (A.run u) = v u) → GrownAt I A T J → Reads I (A.part 0 T) J Φ → Closes I J Φ Φc →
      T < n * (δ/2) → R x J Φc := by
    intro n
    induction n with
    | zero =>
      intro x _ J Φc _ _ _ _ A' T Φ _ _ hG _ _ hT
      rw [Nat.cast_zero, zero_mul] at hT
      exact absurd hT (not_lt.2 hG.1.1.le)
    | succ n ih =>
      intro x hx J Φc eJ JX oJ mJ A' T Φ hA' vA hG hr hc hT
      have hl := ld A' hA'
      have hcut : CutOf p X I h x J Φc := ⟨eJ, JX, oJ, mJ, A', T, Φ, hA', hG, hr, hc⟩
      have gJ := good_X J JX
      have mm := mark_mem gJ.1 gJ.2.1 hr hc
      rcases mark_or_twice good.1 good.2.1 hl hG.1 mm.1 mm.2 with ez | ⟨u₁, hu₁, u₂, hu₂, e1, e2⟩
      · exact easy x J Φc hcut ez
      set q := Φc ((J.force:ℂ)*Complex.I) with hq
      have sub : ∀ u ∈ Icc (0:ℝ) T, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hG.1.2.le⟩
      have v1 : v u₁ = q := by rw [← vA u₁ (sub u₁ hu₁)]; exact e1
      have v2 : v u₂ = q - tu := by rw [← vA u₂ (sub u₂ hu₂)]; exact e2
      have l1 : Lat v q u₁ := ⟨0, by rw [v1]; simp⟩
      have l2 : Lat v q u₂ := ⟨-1, by rw [v2]; push_cast; ring⟩
      have ne : v u₁ ≠ v u₂ := by
        rw [v1, v2]
        intro e
        exact tu_ne (by linear_combination e)
      obtain ⟨b, c, b0, bc, cT, last⟩ := late_pick vinj hG.1.2.le hM uc' hu₁ hu₂ l1 l2 ne
      set t1 := b + δ/8 with ht1
      set t2 := b + δ/4 with ht2
      have t2T : t2 < T := by linarith
      have t12 : t1 < t2 := by linarith
      have t10 : 0 < t1 := by linarith
      have T1 : T < 1 := hG.1.2
      have vinj' : A'.Simple := hl.1
      obtain ⟨m, mc, ma, m0, mg⟩ := IGBlueprint.CutRoute.modulusAlongWhole I good.1 good.2.1 A'
        ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩ (Hd A' hA')
      have cutAt : ∀ t ∈ Ioo (0:ℝ) 1, ∃ K : AnnularCut, K.outer = I.outer ∧ K.marked ∧ K.modulus = m t ∧
          GrownAt I A' t K := by
        intro t ht
        obtain ⟨K, ko, km, kmod, -, -, kst, kal⟩ := (mg t ⟨ht.1, ht.2.le⟩ (m t)).2 rfl
        exact ⟨K, ko, km, kmod, ht, kst, kal⟩
      have TI : T ∈ Ioo (0:ℝ) 1 := hG.1
      have mT : x = m T := by
        obtain ⟨K, ko, km, kmod, kg⟩ := cutAt T TI
        rw [← mJ, ← kmod]
        exact same_modulus gJ.1 km (oJ.trans ko.symm) (hG.2.1.trans kg.2.1.symm)
      have t1I : t1 ∈ Ioo (0:ℝ) 1 := ⟨t10, t12.trans (t2T.trans T1)⟩
      have t2I : t2 ∈ Ioo (0:ℝ) 1 := ⟨t10.trans t12, t2T.trans T1⟩
      have cc : ∀ t ∈ Ioo (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 := fun t ht => Ioo_subset_Icc_self ht
      have m21 : m t2 < m t1 := ma (cc _ t1I) (cc _ t2I) t12
      have mT2 : x < m t2 := mT ▸ ma (cc _ t2I) (cc _ TI) t2T
      have m1I : m t1 < I.modulus := m0 ▸ ma ⟨le_rfl, zero_le_one⟩ (cc _ t1I) t10
      have sx : s ≤ x := by
        rcases hx with rfl | hx
        · exact le_rfl
        · exact (Ssub hx).1.le
      obtain ⟨x₁, x₁S, x₁m⟩ := Sdense (m t2) (m t1) (sx.trans mT2.le) m21 m1I.le
      obtain ⟨Ka, ao, am, amod, ag⟩ := cutAt t1 t1I
      obtain ⟨Kb, bo, bm, bmod, bg⟩ := cutAt t2 t2I
      obtain ⟨gin, sep1, inX, rst⟩ := He x₁ x₁S
      set J₁ := I.unselectedGrowth p x₁ h with hJ₁
      obtain ⟨m1, o1, md1, T₁, hT₁, g₁⟩ := restart_level p I Kb Ka J₁ h A' t2 t1 x₁ good.1 Hn Hd hA' bm bo bg am ao
        ag gin (by rw [bmod]; exact x₁m.1) (by rw [amod]; exact x₁m.2)
      have J₁X : J₁ ∈ X := inX sep1
      obtain ⟨Φ₁, r₁⟩ := g₁.2.2
      obtain ⟨Φ₁c, c₁⟩ := IGBlueprint.Root79Tail.phiBar I J₁ A' T₁ Φ₁
        ⟨good.1, good.2.1, m1, sep1, o1, hl, g₁.1, g₁.2.1, r₁⟩
      have T₁T : T₁ < T := hT₁.2.trans t2T
      have R1 : R x₁ J₁ Φ₁c := by
        refine ih x₁ (mem_insert_of_mem _ x₁S) J₁ Φ₁c hJ₁ J₁X o1 md1 A' T₁ Φ₁ hA' vA g₁ r₁ c₁ ?_
        have h2 : T < ((n:ℝ) + 1) * (δ/2) := by exact_mod_cast hT
        nlinarith [hT₁.2]
      have late : ∀ a ∈ Icc T₁ T, ∀ a' ∈ Icc T₁ T, Lat (fun u => value (A'.run u)) q a →
          Lat (fun u => value (A'.run u)) q a' → a = a' := by
        have one : ∀ a ∈ Icc T₁ T, Lat (fun u => value (A'.run u)) q a → a = c := by
          intro a ha la
          have a0 : 0 ≤ a := g₁.1.1.le.trans ha.1
          have aI : a ∈ Icc (0:ℝ) 1 := ⟨a0, ha.2.trans T1.le⟩
          refine last a ⟨a0, ha.2⟩ (by linarith [hT₁.1, ha.1]) ?_
          obtain ⟨k, ek⟩ := la
          exact ⟨k, by rw [← vA a aI]; exact ek⟩
        intro a ha a' ha' la la'
        rw [one a ha la, one a' ha' la']
      have rl := rst A' T₁ hA' g₁ m1 sep1 o1 T ⟨T₁T, T1⟩
      obtain ⟨Ψ, bt, ez⟩ := step I J J₁ A' T T₁ Φ Φc Φ₁ Φ₁c good.1 hl gJ.1 gJ.2.1 m1 sep1 oJ o1 hG g₁ T₁T hr hc r₁ c₁
        late rl
      refine stepR x J Φc x₁ J₁ Φ₁c Ψ x₁S (mT2.trans x₁m.1) hcut
        ⟨hJ₁, J₁X, o1, md1, A', T₁, Φ₁, hA', g₁, r₁, c₁⟩ R1 bt ez
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (δ/2))
  exact main n s (mem_insert _ _) J₀ Φ₀ eJ JX oJ mJ A T Φ hA (fun _ _ => rfl) hG hr hc
    ((div_lt_iff₀ (by linarith)).1 hn)

end IGBlueprint.Root79Reach
