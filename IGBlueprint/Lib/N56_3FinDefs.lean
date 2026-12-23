import IGBlueprint.Lib.Stm56_3
import IGBlueprint.S56BanksData
import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N29_2Reindex

/-!
# Node 56.3: the steps, and the frozen statement from them

The proof follows node 52.1. The gate pairs, the boxes, the order of the lifted lines and the heights of the contacts are taken
from there. New is the dimension of the contacts in a chart of one side.

`StrandDim`: the strand of a pocket visits the real line in a set with the dimension of Miller and Wu, also near the origin.
`RimGates`: at the contacts of a gate pair, seen in a chart of one side of either line, the dimension is the one of `StrandDim`.
`RimCells`: a box gives a cell of such contacts, for either line. `RimLaw`: a deterministic statement, from cells at all contacts
to the dimension in the charts of the frozen statement. `n56_3_from`: the frozen statement from these and from 52.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N52_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- The real points which a strand visits. -/
def hits (a : Stage) : Set ℝ := {x | ∃ s : ℝ≥0, a.η s = (x : ℂ)}

/-- On the side `e` the set `N` has dimension `d`, also near the origin. -/
structure HitDim (e : Side) (d : ℝ≥0∞) (N : Set ℝ) : Prop where
  up : dimH (N ∩ e.ray) ≤ d
  low : ∀ r > 0, d ≤ dimH (N ∩ e.ray ∩ ball 0 r)

/-- **Step 1.** The strand of a pocket. -/
def StrandDim (k : ℝ) : Prop :=
  ∀ (e : Side) (m : ℝ), -2 < m → m < k / 2 - 2 →
    ∀ᵐ a ∂stageLaw k (Word.one e 0 m), HitDim e (ENNReal.ofReal (1 - (m + 2) * (m + 4 - k / 2) / k)) (hits a)

/-- `q` maps a half disc into the piece `M` of the side of `c` on which `d` lies, near `c p.1`, and its diameter into `c`. -/
structure Faces (c d : ℝ → ℂ) (p : ℝ × ℝ) (δ ε : ℝ) (M : Set ℂ) (q : ℂ → ℂ) (x₀ r : ℝ) : Prop where
  sub : M ⊆ ball (c p.1) ε
  conn : IsPreconnected M
  avoid : ∀ u, |u - p.1| < δ → c u ∉ M
  meet : ∃ v, |v - p.2| < δ ∧ d v ∈ M
  pos : 0 < r
  hol : DifferentiableOn ℂ q (H ∩ ball (x₀ : ℂ) r)
  cont : ContinuousOn q (Hc ∩ ball (x₀ : ℂ) r)
  inj : InjOn q (H ∩ ball (x₀ : ℂ) r)
  maps : MapsTo q (H ∩ ball (x₀ : ℂ) r) M
  bd : ∀ x : ℝ, |x - x₀| < r → ∃ u, |u - p.1| < δ ∧ q x = c u

/-- The real points of the half disc which `q` maps to the pairs of `C` near `p`. -/
def seen (C : Set (ℝ × ℝ)) (c : ℝ → ℂ) (p : ℝ × ℝ) (δ : ℝ) (q : ℂ → ℂ) (x₀ r : ℝ) : Set ℝ :=
  {x : ℝ | |x - x₀| < r ∧ q x ∈ c '' (Prod.fst '' Near C p δ)}

/-- In a chart from the side of `d` the pairs of `C` near `p` have dimension at most `D`. -/
def SeenLe (D : ℝ≥0∞) (C : Set (ℝ × ℝ)) (c d : ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, ∀ M q x₀ r, Faces c d p δ ε M q x₀ r → dimH (seen C c p δ q x₀ r) ≤ D

/-- In a chart at `c p.1` from the side of `d` the pairs of `C` near `p` have dimension at least `D`. -/
def SeenGe (D : ℝ≥0∞) (C : Set (ℝ × ℝ)) (c d : ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, ∀ M q x₀ r, Faces c d p δ ε M q x₀ r → q x₀ = c p.1 →
    D ≤ dimH (seen C c p δ q x₀ r)

/-- The dimension at the height of a gate pair. -/
def gateDim (k : ℝ) (e : Side) (g : GatePair) : ℝ≥0∞ := ENNReal.ofReal (oneSidedDimension k (e.sign * g.height k))

/-- The facts at the contacts of two ordered gate lines, seen from the side of the other line. -/
structure GateRim (k : ℝ) (e : Side) (g : GatePair) (h : HField) : Prop where
  le₁ : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∃ q ∈ (g.first k h).gateContacts (g.second k h), q.1 < p.1) →
      SeenLe (gateDim k e g) ((g.first k h).gateContacts (g.second k h)) (g.first k h).pos (g.second k h).pos p
  le₂ : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∃ q ∈ (g.first k h).gateContacts (g.second k h), q.1 < p.1) →
      SeenLe (gateDim k e g) (Prod.swap '' (g.first k h).gateContacts (g.second k h)) (g.second k h).pos (g.first k h).pos p.swap
  ge₁ : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1) → ∀ D < gateDim k e g, ∀ δ > 0,
      ∃ p' ∈ Near ((g.first k h).gateContacts (g.second k h)) p δ,
        SeenGe D ((g.first k h).gateContacts (g.second k h)) (g.first k h).pos (g.second k h).pos p'
  ge₂ : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1) → ∀ D < gateDim k e g, ∀ δ > 0,
      ∃ p' ∈ Near ((g.first k h).gateContacts (g.second k h)) p δ,
        SeenGe D (Prod.swap '' (g.first k h).gateContacts (g.second k h)) (g.second k h).pos (g.first k h).pos p'.swap

/-- **Step 2.** -/
def RimGates (k : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered k e → e.sign * g.height k < 2 * lp k → ∀ᵐ h ∂g.steps.law, GateRim k e g h

/-- The test on a gate pair. -/
def rimTest (k : ℝ) (g : GatePair) : Set HField :=
  {h | ∀ e : Side, g.ordered k e → e.sign * g.height k < 2 * lp k → GateRim k e g h}

/-- The curves `c`, `d` with the contacts `C`, moved by `φ`, are the projections of `a` on `(s₀, s₁]` and of `b` on `(t₀, t₁]`,
and the contacts have dimension `D` in charts of the side of `a` on which `b` lies. -/
structure RimCell (D : ℝ≥0∞) (a b : ℝ → ℂ) (s t δ : ℝ) (c d : ℝ → ℂ) (C : Set (ℝ × ℝ)) (V : Set ℂ) (φ : ℂ → ℂ)
    (s₀ s₁ t₀ t₁ : ℝ) (τ σ : ℝ → ℝ) : Prop where
  op : IsOpen V
  hol : DifferentiableOn ℂ φ V
  inj : InjOn φ V
  s₀l : s - δ < s₀
  s₀s : s₀ < s
  ss₁ : s < s₁
  s₁l : s₁ < s + δ
  t₀l : t - δ < t₀
  t₀t : t₀ < t
  tt₁ : t < t₁
  t₁l : t₁ < t + δ
  cτ : ContinuousOn τ (Icc s₀ s₁)
  mτ : StrictMonoOn τ (Icc s₀ s₁)
  cσ : ContinuousOn σ (Icc t₀ t₁)
  mσ : StrictMonoOn σ (Icc t₀ t₁)
  first : ∀ r ∈ Ioc s₀ s₁, c (τ r) ∈ V ∧ φ (c (τ r)) = Complex.exp (a r)
  second : ∀ r ∈ Ioc t₀ t₁, d (σ r) ∈ V ∧ φ (d (σ r)) = Complex.exp (b r)
  con : ∀ r ∈ Ioo s₀ s₁, ∀ r' ∈ Ioo t₀ t₁, a r = b r' → (τ r, σ r') ∈ C
  eq : ∀ p ∈ C, c p.1 = d p.2
  off : ∀ r ∈ Ioo s₀ s₁, ∀ r' ∈ Ioo t₀ t₁, a r = b r' → ∃ᶠ u in 𝓝 r', b u ∉ range a
  le : ∀ r ∈ Ioo s₀ s₁, ∀ r' ∈ Ioo t₀ t₁, a r = b r' → (∃ u ∈ Ioo s₀ s₁, ∃ u' ∈ Ioo t₀ t₁, a u = b u' ∧ u < r) →
    SeenLe D C c d (τ r, σ r')
  ge : ∀ D' < D, ∃ r ∈ Ioo s₀ s₁, ∃ r' ∈ Ioo t₀ t₁, a r = b r' ∧ SeenGe D' C c d (τ r, σ r')

def HasRim (D : ℝ≥0∞) (a b : ℝ → ℂ) (s t δ : ℝ) : Prop :=
  ∃ c d C V φ s₀ s₁ t₀ t₁ τ σ, RimCell D a b s t δ c d C V φ s₀ s₁ t₀ t₁ τ σ

/-- **Step 3.** Small boxes give small cells for either line. -/
def RimCells (k : ℝ) : Prop :=
  ∀ a b : Passage, a.line → b.line → Below a.pos b.pos → a.offset - b.offset < 2 * lp k → ∀ s t, a.pos s = b.pos t →
    ∀ T : GatePair → Set HField, (∀ g, T g ⊆ rimTest k g ∩ {_h | g.height k = b.offset - a.offset}) →
      (∀ δ > 0, Box k T (a.project 0) (b.project 0) s t .left δ) → ∀ δ > 0,
        HasRim (ENNReal.ofReal (oneSidedDimension k (a.offset - b.offset))) a.pos b.pos s t δ ∧
          HasRim (ENNReal.ofReal (oneSidedDimension k (a.offset - b.offset))) b.pos a.pos t s δ

/-- A chart near every point of `I`, with the real line in `a` and the upper side in `S`. -/
def Charted (a : ℝ → ℂ) (S : Set ℂ) (I : Set ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ I, ∃ δ > 0, DifferentiableOn ℂ f (H ∩ ball (x : ℂ) δ) ∧ ContinuousOn f (Hc ∩ ball (x : ℂ) δ) ∧
    InjOn f (Hc ∩ ball (x : ℂ) δ) ∧ (∀ y : ℝ, |y - x| < δ → f y ∈ range a) ∧ MapsTo f (H ∩ ball (x : ℂ) δ) S

/-- **Step 4.** From cells of every size at every contact to the dimension in the charts. -/
def RimLaw : Prop :=
  ∀ (D : ℝ≥0∞) (a b : ℝ → ℂ) (S S' : Set ℂ), ProperLine a → ProperLine b → SidePair a S S' → (∀ r, b r ∉ S') →
    (∀ s t, a s = b t → ∀ δ > 0, HasRim D a b s t δ) →
      ∀ I J : Set ℝ, IsOpen I → IsOpen J → ∀ f, Charted a S I f →
        dimH {x ∈ I | f x ∈ b '' J} ≤ D ∧ ({x ∈ I | f x ∈ b '' J}.Nonempty → dimH {x ∈ I | f x ∈ b '' J} = D)

theorem typical_rim {k : ℝ} (h1 : RimGates k) : Typical k (rimTest k) := by
  intro g _
  have h3 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e → e.sign * g.height k < 2 * lp k → GateRim k e g h := fun e => by
    by_cases he : g.ordered k e ∧ e.sign * g.height k < 2 * lp k
    · exact (h1 e g he.1 he.2).mono fun h h4 _ _ => h4
    · exact ae_of_all _ fun h h4 h5 => absurd ⟨h4, h5⟩ he
  filter_upwards [h3 .left, h3 .right] with h h4 h5 e
  cases e
  exacts [h4, h5]

theorem charted_of {a b : Passage} {I : Set ℝ} {f : ℂ → ℂ} (h : a.bankChart b I f) :
    Charted a.pos (if b.offset < a.offset then a.above else a.below) I f := by
  intro x hx
  obtain ⟨δ, hδ, h1, h2, h3, h4, h5, -⟩ := h x hx
  have hcl : ∀ z : ℂ, z ∈ Hc → z ∈ closure H := fun z hz => by
    have h6 : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    show z ∈ closure QuantumZipper.H
    rw [h6]; exact hz
  refine ⟨δ, hδ, h1.mono fun z hz => ⟨hz.2, hz.1⟩, h2.mono fun z hz => ⟨hz.2, hcl z hz.1⟩, InjOn.mono (fun z hz => And.intro hz.2 (hcl z hz.1)) h3,
    fun y hy => h4 y ?_, fun z hz => ?_⟩
  · have := abs_lt.1 hy
    exact ⟨by linarith, by linarith⟩
  · have h6 : f z ∈ f '' (ball (x : ℂ) δ ∩ H) := mem_image_of_mem f ⟨hz.2, hz.1⟩
    exact h5 h6

/-- **The frozen statement of 56.3 from the steps and the steps 2, 3, 4 of 52.1.** -/
theorem n56_3_from (h1 : ∀ k, flowing k → RimGates k) (h2 : ∀ p : Seed, p.good → p.q < 4 → N52_1Fin.Boxes p)
    (h3 : ∀ p : Seed, p.good → p.q < 4 → Sorted p) (h4 : ∀ k, flowing k → Heights k)
    (h5 : ∀ k, flowing k → RimCells k) (h6 : RimLaw) : IGBlueprint.Lib.Stm.n56_3 := by
  intro Ω _ p P θ h γ hp hk hg
  have hf : flowing p.q := ⟨hp.1, hk⟩
  -- one order of the two lines
  have main : ∀ (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray), conicPair p P θ h γ → ∀ᵐ x ∂P, ∀ i j : ℤ,
      θ 0 * p.σ + i * p.r < θ 1 * p.σ + j * p.r →
        (sheets p (θ 0) (γ x 0) i).chartLaw p.q (sheets p (θ 1) (γ x 1) j) ∧
          (sheets p (θ 1) (γ x 1) j).chartLaw p.q (sheets p (θ 0) (γ x 0) i) := by
    intro θ γ hg
    filter_upwards [h2 p hp hk P θ h γ hg _ (typical_rim (h1 _ hf)), h3 p hp hk P θ h γ hg] with x x1 x2 i j hij
    obtain ⟨la, lb, hB⟩ := x2 i j hij
    set a := sheets p (θ 0) (γ x 0) i with ha
    set b := sheets p (θ 1) (γ x 1) j with hb
    have hoff : 0 < a.offset - b.offset := by
      show 0 < (-θ 0 * p.σ - i * p.r) - (-θ 1 * p.σ - j * p.r)
      linarith
    have hH := h4 _ hf a b la lb rfl rfl hB
    have hcell : a.offset - b.offset < 2 * lp p.q → ∀ s t, a.pos s = b.pos t → ∀ δ > 0,
        HasRim (ENNReal.ofReal (oneSidedDimension p.q (a.offset - b.offset))) a.pos b.pos s t δ ∧
          HasRim (ENNReal.ofReal (oneSidedDimension p.q (a.offset - b.offset))) b.pos a.pos t s δ := by
      intro hD s t hst δ hδ
      obtain ⟨⟨O, f, hr⟩, hbox⟩ := x1 i j s t hst
      have hnot : ¬ (a.project 0).sameIn (b.project 0) s t := fun h6 =>
        hoff.ne' (sub_eq_zero.2 ((hH s t hst).1 (hr.1 h6).1))
      obtain ⟨-, ⟨e, d, hsg⟩, hr2, -⟩ := hr.2.1 hnot
      obtain ⟨rfl, rfl⟩ := (hH s t hst).2 e d hsg
      obtain ⟨-, -, -, -, c5⟩ := hr2 _ _ hsg
      have e0 : Side.sign .left * (b.offset - a.offset) = a.offset - b.offset := by
        show -1 * _ = _; ring
      rw [e0] at c5
      refine h5 _ hf a b la lb hB hD s t hst (fun g => rimTest p.q g ∩ {_h | g.height p.q = b.offset - a.offset})
        (fun g => Subset.rfl) (fun δ hδ => ?_) δ hδ
      obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, b1, b2, b3⟩ := hbox hnot .left (c5.1 hoff).1 (c5.1 hoff).2 δ hδ
      exact ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, b1, ⟨b2, ((hH s t hst).2 _ _ b3.2.2.2.2.2.2.2.2.2.2.2.2).2⟩, b3⟩
    have pa : ProperLine a.pos := ⟨la.2.1, la.2.2.1, la.2.2.2.1, la.2.2.2.2⟩
    have pb : ProperLine b.pos := ⟨lb.2.1, lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2⟩
    constructor
    · intro hΔ I J hI hJ f hf'
      have e1 : |a.offset - b.offset| = a.offset - b.offset := abs_of_pos hoff
      have h7 := charted_of hf'
      rw [ite_eq_left (by linarith : b.offset < a.offset)] at h7
      rw [e1] at hΔ
      have h8 := h6 _ a.pos b.pos _ _ pa pb (Or.inl ⟨rfl, rfl⟩) (fun r => hB.up pb r)
        (fun s t hst δ hδ => (hcell hΔ.2 s t hst δ hδ).1) I J hI hJ f h7
      rw [← e1] at h8
      exact h8
    · intro hΔ I J hI hJ f hf'
      have e1 : |b.offset - a.offset| = a.offset - b.offset := by
        rw [abs_sub_comm]; exact abs_of_pos hoff
      have h7 := charted_of hf'
      rw [ite_eq_right (by linarith : ¬ a.offset < b.offset)] at h7
      rw [e1] at hΔ
      have h8 := h6 _ b.pos a.pos _ _ pb pa (Or.inr ⟨rfl, rfl⟩) (fun r => hB.down pa r)
        (fun s t hst δ hδ => (hcell hΔ.2 t s hst.symm δ hδ).2) I J hI hJ f h7
      rw [← e1] at h8
      exact h8
  have hg' : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ := hg
  have hsw : conicPair p P (θ ∘ ![1, 0]) h (fun x i => γ x (![1, 0] i)) := N29_2.rayFamily_precomp hg' ![1, 0] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide))
  filter_upwards [main θ γ hg, main _ _ hsw] with x x1 x2 i j
  rcases lt_trichotomy (θ 0 * p.σ + i * p.r) (θ 1 * p.σ + j * p.r) with hlt | heq | hlt
  · exact x1 i j hlt
  · have h0 : |(sheets p (θ 0) (γ x 0) i).offset - (sheets p (θ 1) (γ x 1) j).offset| = 0 := by
      rw [abs_eq_zero]
      show (-θ 0 * p.σ - i * p.r) - (-θ 1 * p.σ - j * p.r) = 0
      linarith
    constructor
    · intro hΔ
      exact absurd h0 hΔ.1.ne'
    · intro hΔ
      rw [abs_sub_comm] at h0
      exact absurd h0 hΔ.1.ne'
  · exact (x2 j i hlt).symm

end IGBlueprint.Lib.N56_3Fin
