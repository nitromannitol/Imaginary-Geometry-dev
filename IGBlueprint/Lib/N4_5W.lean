import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N2_2Act4
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_5Y
import IGBlueprint.Lib.N4_5Z
import IGBlueprint.Lib.N4_5ZA
import IGBlueprint.Lib.N4_5Q
import InteractingSLE.Foundations.Complex.DerivLog

/-!
# Node 4.5, the frozen value: the deterministic statement

The mean of IG I at time `s` along one stage (`stageMean`, the coupling mean `u_s ∘ g_s − χ arg g_s'` with
`u_s` the bounded harmonic extension of the force data at time `s`), and the deterministic statement
`FrozenValue` behind the frozen value at closing (IG.tex 1767-1796): for every eligible pocket of a
simple generated stage there is a closing time at which, read in the pocket chart, the means converge
locally uniformly on `ℍ` to the bounded harmonic extension of the pocket heights plus the winding
term (the right side of `N4_5J.PointMean`).

`frozen_of_flow` reduces the convergence at one pocket to the flow data of the printed proof:
the renormalized maps `ψ_s = λ_s g_s ∘ φ + μ_s` are univalent and real on growing real intervals, the
pocket stays off the hull, the argument of `g_s'` vanishes at a real base point, and the
renormalized force data are jump sums whose jumps converge in the extended reals to the jumps of
the pocket heights.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5W

open IGBlueprint

/-- The mean of IG I at time `s` along the stage `a`. -/
def stageMean (q : ℝ) (w : Word) (a : Stage) (s : ℝ≥0) : ℂ → ℝ :=
  InteractingSLE.couplingMean q (fun r : ℝ => a.W r.toNNReal) (s : ℝ)
    (IGBlueprint.Lib.N2_2Integrand.uExt q w (fun _ : Unit => a) () s)

/-- **The frozen value at closing, deterministic form.** -/
def FrozenValue (k : ℝ) (w : Word) : Prop :=
  ∀ a : Stage, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
      a.toDrive.transports w →
      a.life = ⊤ → ∀ p : Pocket,
    p.eligible w a.path → ∃ σ : ℝ≥0∞, σ ≤ a.life ∧
      ∃ u : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) u ∧
        TendstoLocallyUniformlyOn
          (fun (s : ℝ≥0) (z : ℂ) => stageMean k w a s (localCoord p.chart z))
          (fun z => u z + chi k * p.arg z)
          (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) QuantumZipper.H

local notation "QH" => QuantumZipper.H

/-- A bounded harmonic extension of data equal to `g'` off a larger exceptional set. -/
theorem isBHE_mono {g g' : ℝ → ℝ} {S S' : Set ℝ} {u : ℂ → ℝ}
    (h : InteractingSLE.IsBoundedHarmonicExtension g S u) (hS : S ⊆ S')
    (hg : ∀ x ∉ S', g x = g' x) : InteractingSLE.IsBoundedHarmonicExtension g' S' u :=
  ⟨h.1, h.2.1, fun x hx => by rw [← hg x hx]; exact h.2.2 x fun h' => hx (hS h')⟩

/-- **The frozen value at one pocket, from the flow data.** -/
theorem frozen_of_flow (k : ℝ) (w : Word) (a : Stage) (p : Pocket) {c : Curve} (hp : p.ofChord c)
    (σ : ℝ≥0∞) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    {lam μ r : ℝ≥0 → ℝ}
    (hlam : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), 0 < lam s)
    (hr : Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) atTop)
    (hout : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ z ∈ QH,
      localCoord p.chart z ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    {ψ : ℝ≥0 → ℂ → ℂ}
    (hψ : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ z ∈ QH,
      ψ s z = (lam s : ℂ) *
        QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z) + μ s)
    (hP : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
      IGBlueprint.Lib.N4_5X.Univ (ψ s) (r s))
    {x₀ : ℝ} (hx₀ : x₀ ∈ p.side.ray)
    (hbase : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
      Tendsto (fun z => (QuantumZipper.logDerivFwd (fun r : ℝ => a.W r.toNNReal) (s : ℝ)
        (localCoord p.chart z)).im) (𝓝[QH] (x₀ : ℂ)) (𝓝 0))
    {J : Type} [Fintype J] (c₀ : ℝ) (α : J → ℝ) {b : ℝ≥0 → J → ℝ} {e : J → EReal}
    (hb : ∀ j, Tendsto (fun s => (b s j : EReal))
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) (𝓝 (e j)))
    (hrep : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ ζ ∈ QH,
      IGBlueprint.Lib.N2_2Integrand.uExt k w (fun _ : Unit => a) () s ((ζ - μ s) / lam s) =
        IGBlueprint.Lib.N4_5Y.jumpSum c₀ α (b s) ζ)
    (hset : IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w)
    (hval : ∀ x ∉ p.changes w,
      IGBlueprint.Lib.N4_5Y.jstepSum c₀ α e x = p.pocketHeights w k x) :
    ∃ u : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) u ∧
      TendstoLocallyUniformlyOn
        (fun (s : ℝ≥0) (z : ℂ) => stageMean k w a s (localCoord p.chart z))
        (fun z => u z + chi k * p.arg z)
        (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) QH := by
  set W : ℝ → ℝ := fun r : ℝ => a.W r.toNNReal
  set φ := localCoord p.chart
  obtain ⟨hφd, hφH, -, -, harg⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  have hcal := hp.2.2.2.2.2.2.2.2.2
  refine ⟨IGBlueprint.Lib.N4_5Y.jlimSum c₀ α e,
    isBHE_mono (IGBlueprint.Lib.N4_5Y.isBoundedHarmonicExtension_jlimSum c₀ α e) hset hval, ?_⟩
  set L : ℝ≥0 → ℂ → ℝ := fun s z => (QuantumZipper.logDerivFwd W s (φ z)).im + p.arg z
  set U : ℝ≥0 → ℂ → ℝ := fun s ζ =>
    IGBlueprint.Lib.N2_2Integrand.uExt k w (fun _ : Unit => a) () s ((ζ - μ s) / lam s)
  refine IGBlueprint.Lib.N4_5X.frozen_assembly' hr hP
    (IGBlueprint.Lib.N4_5Y.continuousOn_jlimSum c₀ α e) (U := U) ?_ (L := L) ?_ (x₀ := x₀) ?_
    p.arg (chi k) ?_
  · intro z₀ hz₀
    refine (IGBlueprint.Lib.N4_5Y.tendsto_jumpSum_prod (c := c₀) (a := α) hb z₀ hz₀).congr' ?_
    filter_upwards [hrep.prod_mk (QuantumZipper.isOpen_H.mem_nhds hz₀)] with q hq
    exact (hq.1 q.2 hq.2).symm
  · filter_upwards [hlam, hout, hψ] with s hs hso hsψ
    have hzH : ∀ z ∈ QH, φ z ∈ QH \ QuantumZipper.fwdHull W (s : ℝ) := fun z hz =>
      ⟨hφH hz, hso z hz⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.add ?_ ?_
      · exact Complex.continuous_im.continuousAt.comp
          ((InteractingSLE.continuousAt_logDerivFwd hW (s.2) (hzH z hz.1)).comp
            ((hφd z hz.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1)).continuousAt)
      · exact harg.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz.1)
    · have hEq : ψ s =ᶠ[𝓝 z] fun z => (lam s : ℂ) * QuantumZipper.fwdMap W s (φ z) + μ s :=
        Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hz.1) hsψ
      rw [hEq.deriv_eq]
      exact IGBlueprint.Lib.N4_5X.argOf_deriv_flow (μ s : ℂ)
        (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW s.2 (hzH z hz.1))
        ((hφd z hz.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1)).hasDerivAt
        (hcal.1.2 z hz.1) hs
  · filter_upwards [hbase] with s hs
    simpa using hs.add (hcal.2 x₀ hx₀)
  · filter_upwards [hlam, hψ] with s hs hsψ z hz
    rw [hsψ z hz]
    have e : (((lam s : ℂ) * QuantumZipper.fwdMap W s (φ z) + μ s) - μ s) / lam s =
        QuantumZipper.fwdMap W s (φ z) := by
      have : (lam s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      field_simp
      ring
    simp only [U, L, stageMean, InteractingSLE.couplingMean, e, chi]
    ring

/-! ### The force data at time `s` as a renormalized jump sum -/

/-- The force word of `w` with its weights (the positions play no role in the extension). -/
def fword (w : Word) : InteractingSLE.Impl.ForceWord :=
  { nL := w.left.length, nR := w.right.length, xL := fun _ => 0, xR := fun _ => 0,
    ρL := w.ρL, ρR := w.ρR, antitone_xL := fun _ _ _ => le_rfl, xL_nonpos := fun _ => le_rfl,
    monotone_xR := fun _ _ _ => le_rfl, xR_nonneg := fun _ => le_rfl }

/-- The jumps of the force data at time `s`: the driver and the centred force points. -/
def fjumps {Ω : Type} (w : Word) (X : Ω → Stage) (ω : Ω) (s : ℝ≥0) :
    Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim
    (fun i => min 0 (IGBlueprint.Lib.N2_2Integrand.drvL w X i s ω -
      IGBlueprint.Lib.N2_2Integrand.drvW X s ω))
    (fun i => max 0 (IGBlueprint.Lib.N2_2Integrand.drvR w X i s ω -
      IGBlueprint.Lib.N2_2Integrand.drvW X s ω)))

/-- The constant of the jump sum. -/
def fconst (k : ℝ) (w : Word) : ℝ := Real.pi / Real.sqrt k * (-1 - ∑ i, w.ρL i)

/-- The weights of the jump sum. -/
def fweights (k : ℝ) (w : Word) : Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → ℝ :=
  Sum.elim (fun _ => 2 * (Real.pi / Real.sqrt k))
    (Sum.elim (fun i => Real.pi / Real.sqrt k * w.ρL i) (fun i => Real.pi / Real.sqrt k * w.ρR i))

theorem uExt_eqOn_jumpSum {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (w : Word) (X : Ω → Stage) (ω : Ω) (s : ℝ≥0) :
    EqOn (IGBlueprint.Lib.N2_2Integrand.uExt k w X ω s)
      (IGBlueprint.Lib.N4_5Y.jumpSum (fconst k w) (fweights k w) (fjumps w X ω s)) QH := by
  intro z hz
  have h := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension
    (InteractingSLE.Impl.forceJumpSet_finite (fword w) _ _)
    (InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k (fword w)
      (fun i => IGBlueprint.Lib.N2_2Integrand.drvL w X i s ω -
        IGBlueprint.Lib.N2_2Integrand.drvW X s ω)
      (fun i => IGBlueprint.Lib.N2_2Integrand.drvR w X i s ω -
        IGBlueprint.Lib.N2_2Integrand.drvW X s ω))
    (IGBlueprint.Lib.N2_2Integrand.uExt_spec k w X ω s) hz
  rw [h, IGBlueprint.Lib.N4_5Y.forceExt_eq_jumpSum]
  rfl

/-- **The renormalized force data** `u_s((ζ − μ)/λ)` are the jump sum with the jumps `λ bⱼ + μ`. -/
theorem uExt_renorm {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (w : Word) (X : Ω → Stage) (ω : Ω) (s : ℝ≥0)
    {lam : ℝ} (hl : 0 < lam) (μ : ℝ) {ζ : ℂ} (hζ : ζ ∈ QH) :
    IGBlueprint.Lib.N2_2Integrand.uExt k w X ω s ((ζ - μ) / lam) =
      IGBlueprint.Lib.N4_5Y.jumpSum (fconst k w) (fweights k w)
        (fun j => lam * fjumps w X ω s j + μ) ζ := by
  have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hmem : (ζ - μ) / lam ∈ QH := by
    show 0 < ((ζ - μ) / lam).im
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hζ hl
  rw [uExt_eqOn_jumpSum k w X ω s hmem, ← IGBlueprint.Lib.N4_5Y.jumpSum_affine _ _ _ _ hl μ]
  congr 1
  field_simp
  ring

/-- **The flow data at one pocket** (the hypotheses of `frozen_of_flow`), with
`l = comap coe (𝓝[<] σ)`, `W` the driver and `φ` the pocket chart. -/
def FlowData (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (σ : ℝ≥0∞) : Prop :=
  (Continuous fun r : ℝ => a.W r.toNNReal) ∧
  ∃ lam μ r : ℝ≥0 → ℝ,
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), 0 < lam s) ∧
    Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) atTop ∧
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ z ∈ QH,
      localCoord p.chart z ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧
    (∃ ψ : ℝ≥0 → ℂ → ℂ,
      (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ z ∈ QH,
        ψ s z = (lam s : ℂ) *
          QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z) + μ s) ∧
      ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
        IGBlueprint.Lib.N4_5X.Univ (ψ s) (r s)) ∧
    (∃ x₀ ∈ p.side.ray, ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
      Tendsto (fun z => (QuantumZipper.logDerivFwd (fun r : ℝ => a.W r.toNNReal) (s : ℝ)
        (localCoord p.chart z)).im) (𝓝[QH] (x₀ : ℂ)) (𝓝 0)) ∧
    ∃ (J : Type) (_ : Fintype J) (c₀ : ℝ) (α : J → ℝ) (b : ℝ≥0 → J → ℝ) (e : J → EReal),
      (∀ j, Tendsto (fun s => (b s j : EReal))
        (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) (𝓝 (e j))) ∧
      (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ ζ ∈ QH,
        IGBlueprint.Lib.N2_2Integrand.uExt k w (fun _ : Unit => a) () s ((ζ - μ s) / lam s) =
          IGBlueprint.Lib.N4_5Y.jumpSum c₀ α (b s) ζ) ∧
      IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w ∧
      ∀ x ∉ p.changes w, IGBlueprint.Lib.N4_5Y.jstepSum c₀ α e x = p.pocketHeights w k x

/-- **The frozen value from the flow data at every eligible pocket.** -/
theorem frozenValue_of_flow (k : ℝ) (w : Word)
    (h : ∀ a : Stage, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
        a.toDrive.transports w →
      a.life = ⊤ → ∀ p : Pocket,
      p.eligible w a.path → ∃ σ : ℝ≥0∞, σ ≤ a.life ∧ FlowData k w a p σ) :
    FrozenValue k w := by
  intro a ha hf hs hW0 htr hl p hp
  obtain ⟨σ, hσ, hW, lam, μ, r, hlam, hr, hout, ⟨ψ, hψ, hP⟩, ⟨x₀, hx₀, hbase⟩, J, hJ, c₀, α, b, e,
    hb, hrep, hset, hval⟩ := h a ha hf hs hW0 htr hl p hp
  exact ⟨σ, hσ, frozen_of_flow k w a p hp.1 σ hW hlam hr hout hψ hP hx₀ hbase c₀ α hb hrep hset
    hval⟩

/-! ### The flow data from boundary limits -/

/-- (F1): the driver of a frozen stage is continuous. -/
theorem continuous_W_of_frozen {a : Stage} {w : Word} (hf : a.toDrive.frozen w) :
    Continuous fun r : ℝ => a.W r.toNNReal :=
  hf.1.comp continuous_real_toNNReal

/-- The boundary value of `g_s ∘ φ` at a real point (its limit from `ℍ`, real part). -/
def bval (a : Stage) (p : Pocket) (s : ℝ≥0) (x : ℝ) : ℝ :=
  (limUnder (𝓝[QH] (x : ℂ)) fun z =>
    QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z)).re

/-- The normalization: `λ_s = 1/(b_s(1) − b_s(0))`. -/
def lamF (a : Stage) (p : Pocket) (s : ℝ≥0) : ℝ := (bval a p s 1 - bval a p s 0)⁻¹

/-- The normalization: `μ_s = −b_s(0)/(b_s(1) − b_s(0))`. -/
def muF (a : Stage) (p : Pocket) (s : ℝ≥0) : ℝ := -(bval a p s 0) / (bval a p s 1 - bval a p s 0)

/-- **The univalence data at one time, from the boundary limits.** -/
theorem flow_univ (a : Stage) (p : Pocket) {c : Curve} (hp : p.ofChord c)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (s : ℝ≥0) {R : ℝ} (hR : 1 < R)
    (hout : ∀ z ∈ QH,
      localCoord p.chart z ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ))
    (hBL : ∀ x : ℝ, |x| < R → ∃ v : ℝ, Tendsto (fun z =>
      QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
        (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) :
    ∃ ψ : ℂ → ℂ, 0 < lamF a p s ∧ (∀ z ∈ QH, ψ z = (lamF a p s : ℂ) *
      QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z) +
        muF a p s) ∧ IGBlueprint.Lib.N4_5X.Univ ψ R := by
  set W : ℝ → ℝ := fun r : ℝ => a.W r.toNNReal
  set φ := localCoord p.chart
  obtain ⟨hφd, hφH, hφi, -, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  have hzH : ∀ z ∈ QH, φ z ∈ QH \ QuantumZipper.fwdHull W (s : ℝ) := fun z hz =>
    ⟨hφH hz, hout z hz⟩
  have hd : DifferentiableOn ℂ (fun z => QuantumZipper.fwdMap W s (φ z)) (QH ∩ Metric.ball 0 R) :=
    fun z hz => ((QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW s.2 (hzH z hz.1)).differentiableAt.comp
      z ((hφd z hz.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1))).differentiableWithinAt
  have hinj : InjOn (fun z => QuantumZipper.fwdMap W s (φ z)) (QH ∩ Metric.ball 0 R) := fun u hu v hv h =>
    hφi hu.1 hv.1 (QuantumZipper.FwdHolo.injOn_fwdMap hW s.2 (hzH u hu.1) (hzH v hv.1) h)
  have hmap : MapsTo (fun z => QuantumZipper.fwdMap W s (φ z)) (QH ∩ Metric.ball 0 R) QH := fun z hz =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW s.2 (hzH z hz.1)
  have hB : ∀ x : ℝ, |x| < R → Tendsto (fun z => QuantumZipper.fwdMap W s (φ z))
      (𝓝[QH] (x : ℂ)) (𝓝 (bval a p s x : ℂ)) := fun x hx => by
    obtain ⟨v, hv⟩ := hBL x hx
    have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x
    have e : bval a p s x = v := by
      simp only [bval]; rw [hv.limUnder_eq]; simp
    rw [e]; exact hv
  obtain ⟨h01, ψ, hψ, hU⟩ := IGBlueprint.Lib.N4_5Z.univ_of_limits hR hd hinj hmap hB
  exact ⟨ψ, inv_pos.2 (by linarith), fun z hz => hψ z hz, hU⟩

/-- **The flow data in primitive form**: a radius `r_s → ∞`, the pocket off the hull, the boundary
limits of `g_s ∘ φ` on `(−r_s, r_s)`, the base point, and the limits of the renormalized jumps. -/
def FlowData2 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (σ : ℝ≥0∞) : Prop :=
  ∃ r : ℝ≥0 → ℝ, Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) atTop ∧
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ z ∈ QH,
      localCoord p.chart z ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ x : ℝ, |x| < r s →
      ∃ v : ℝ, Tendsto (fun z =>
        QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
          (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) ∧
    (∃ x₀ ∈ p.side.ray, ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
      Tendsto (fun z => (QuantumZipper.logDerivFwd (fun r : ℝ => a.W r.toNNReal) (s : ℝ)
        (localCoord p.chart z)).im) (𝓝[QH] (x₀ : ℂ)) (𝓝 0)) ∧
    ∃ e : Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → EReal,
      (∀ j, Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s : ℝ) :
        EReal)) (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) (𝓝 (e j))) ∧
      IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w ∧
      ∀ x ∉ p.changes w,
        IGBlueprint.Lib.N4_5Y.jstepSum (fconst k w) (fweights k w) e x = p.pocketHeights w k x

theorem flowData_of_2 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) {c : Curve} (hp : p.ofChord c)
    (σ : ℝ≥0∞) (hW : Continuous fun r : ℝ => a.W r.toNNReal) (h : FlowData2 k w a p σ) :
    FlowData k w a p σ := by
  obtain ⟨r, hr, hout, hBL, hbase, e, he, hset, hval⟩ := h
  have key : ∀ s : ℝ≥0, (1 < r s ∧ (∀ z ∈ QH, localCoord p.chart z ∉
      QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧ ∀ x : ℝ, |x| < r s →
      ∃ v : ℝ, Tendsto (fun z =>
        QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
          (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) →
      ∃ ψ : ℂ → ℂ, 0 < lamF a p s ∧ (∀ z ∈ QH, ψ z = (lamF a p s : ℂ) *
        QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z) +
          muF a p s) ∧ IGBlueprint.Lib.N4_5X.Univ ψ (r s) :=
    fun s hs => flow_univ a p hp hW s hs.1 hs.2.1 hs.2.2
  choose! ψ hψ using key
  have hcond := (hr.eventually_gt_atTop 1).and (hout.and hBL)
  refine ⟨hW, lamF a p, muF a p, r, hcond.mono fun s h => (hψ s h).1, hr, hout,
    ⟨ψ, hcond.mono fun s h => (hψ s h).2.1, hcond.mono fun s h => (hψ s h).2.2⟩, hbase,
    Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length), inferInstance, fconst k w, fweights k w,
    fun s j => lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s, e, he, ?_, hset, hval⟩
  filter_upwards [hcond] with s hs ζ hζ
  exact uExt_renorm k w (fun _ : Unit => a) () s (hψ s hs).1 (muF a p s) hζ

/-- **The frozen value from the primitive flow data at every eligible pocket.** -/
theorem frozenValue_of_flow2 (k : ℝ) (w : Word)
    (h : ∀ a : Stage, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
        a.toDrive.transports w →
      a.life = ⊤ → ∀ p : Pocket,
      p.eligible w a.path → ∃ σ : ℝ≥0∞, σ ≤ a.life ∧ FlowData2 k w a p σ) :
    FrozenValue k w :=
  frozenValue_of_flow k w fun a ha hf hs hW0 htr hl p hp => by
    obtain ⟨σ, hσ, h2⟩ := h a ha hf hs hW0 htr hl p hp
    exact ⟨σ, hσ, flowData_of_2 k w a p hp.1 σ (continuous_W_of_frozen hf) h2⟩

/-! ### (F3) and (F4) from the gap ray -/

/-- **(F3) and the base point off the closed hull**, at one time before the lifetime, from a real
ray through the image `y` of the base point that misses the trace up to that time. -/
theorem off_hull (a : Stage) (p : Pocket) {c : Curve} (hp : p.ofChord c) (hgen : a.generated)
    (s : ℝ≥0) (hsl : (s : ℝ≥0∞) < a.life) {Q : Set ℂ} (hQc : Convex ℝ Q) (hQcl : IsClosed Q)
    (hQu : ¬ Bornology.IsBounded Q) (hQR : ∀ q ∈ Q, q.im = 0)
    (hAQ : Disjoint (a.η '' Icc 0 s) Q) {x₀ y : ℝ} (hyQ : (y : ℂ) ∈ Q)
    (hφ : Tendsto (localCoord p.chart) (𝓝[QH] (x₀ : ℂ)) (𝓝 (y : ℂ)))
    (hDA : Disjoint (points p.dom) (a.η '' Icc 0 s)) :
    (∀ z ∈ QH, localCoord p.chart z ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧
      (y : ℂ) ∉ closure (QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) := by
  obtain ⟨hφd, hφH, -, hφim, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  have hfill := hgen.1.2.2 s hsl
  have hA : IsCompact (a.η '' Icc 0 s) :=
    isCompact_Icc.image_of_continuousOn (hgen.1.2.1.mono fun t ht => by
      show (t : ℝ≥0∞) ≤ a.life
      exact le_trans (by exact_mod_cast ht.2) hsl.le)
  have hKH : QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) ⊆ QH := fun z hz => hz.1
  obtain ⟨δ, hδ, hball⟩ :=
    IGBlueprint.Lib.N4_5ZA.notMem_closure_filling hA hfill hKH hQc hQcl hQu hQR hAQ hyQ
  have hD : IsPreconnected (points p.dom) := by
    rw [← hφim]; exact IGBlueprint.Lib.N4_5.isPreconnected_QH.image _ hφd.continuousOn
  have hDH : points p.dom ⊆ QH := by rw [← hφim]; exact image_subset_iff.2 hφH
  have hyD : (y : ℂ) ∈ closure (points p.dom) := by
    have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x₀
    exact mem_closure_of_tendsto hφ (eventually_nhdsWithin_of_forall fun z hz =>
      hφim ▸ mem_image_of_mem _ hz)
  have hoff := IGBlueprint.Lib.N4_5ZA.pocket_off_hull hfill hD hDH hDA hδ hball hyD
  refine ⟨fun z hz => (hoff (hφim ▸ mem_image_of_mem _ hz)).2,
    IGBlueprint.Lib.N4_5ZA.notMem_closure_of_ball hδ hball⟩

/-- **The flow data with (F3), (F4) replaced by the gap ray**: a real point `x₀` of the side ray
whose chart image `y` lies on a closed convex unbounded real set `Q` missing the trace up to times
near `σ`. -/
def FlowData3 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (σ : ℝ≥0∞) : Prop :=
  ∃ r : ℝ≥0 → ℝ, Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) atTop ∧
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), ∀ x : ℝ, |x| < r s →
      ∃ v : ℝ, Tendsto (fun z =>
        QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
          (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) ∧
    (∃ x₀ ∈ p.side.ray, ∃ y : ℝ, Tendsto (localCoord p.chart) (𝓝[QH] (x₀ : ℂ)) (𝓝 (y : ℂ)) ∧
      ∃ Q : Set ℂ, Convex ℝ Q ∧ IsClosed Q ∧ ¬ Bornology.IsBounded Q ∧ (∀ q ∈ Q, q.im = 0) ∧
        (y : ℂ) ∈ Q ∧
        ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
          (s : ℝ≥0∞) < a.life ∧ Disjoint (a.η '' Icc 0 s) Q) ∧
    ∃ e : Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → EReal,
      (∀ j, Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s : ℝ) :
        EReal)) (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) (𝓝 (e j))) ∧
      IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w ∧
      ∀ x ∉ p.changes w,
        IGBlueprint.Lib.N4_5Y.jstepSum (fconst k w) (fweights k w) e x = p.pocketHeights w k x

/-- The pocket misses the trace of the stage. -/
theorem dom_disjoint {a : Stage} {p : Pocket} (hp : p.ofChord a.path) (hgen : a.generated)
    (s : ℝ≥0) : Disjoint (points p.dom) (a.η '' Icc 0 s) := by
  obtain ⟨z, -, hz⟩ := hp.2.2.2.1
  rw [Set.disjoint_left]
  rintro u hu ⟨t, -, rfl⟩
  have := connectedComponentIn_subset _ _ (hz ▸ hu)
  exact this.2 (IGBlueprint.Lib.N4_5Q.mem_finiteTrace hgen t)

theorem flowData2_of_3 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (hp : p.ofChord a.path)
    (hgen : a.generated) (σ : ℝ≥0∞) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) (h : FlowData3 k w a p σ) : FlowData2 k w a p σ := by
  obtain ⟨r, hr, hBL, ⟨x₀, hx₀, y, hφ, Q, hQc, hQcl, hQu, hQR, hyQ, hev⟩, e, he, hset,
    hval⟩ := h
  have hoff : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
      (∀ z ∈ QH, localCoord p.chart z ∉
        QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧
      (y : ℂ) ∉ closure (QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) :=
    hev.mono fun s hs => off_hull a p hp hgen s hs.1 hQc hQcl hQu hQR hs.2 hyQ hφ
      (dom_disjoint hp hgen s)
  obtain ⟨-, hφH, -, -, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  refine ⟨r, hr, hoff.mono fun s hs => hs.1, hBL, ⟨x₀, hx₀, hoff.mono fun s hs =>
    IGBlueprint.Lib.N4_5ZA.base_tendsto hW (by simpa using hW0) s.2 hφH hφ hs.2⟩, e, he, hset, hval⟩

/-- **The frozen value from the flow data with the gap ray, at every eligible pocket.** -/
theorem frozenValue_of_flow3 (k : ℝ) (w : Word)
    (h : ∀ a : Stage, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
        a.toDrive.transports w →
      a.life = ⊤ → ∀ p : Pocket,
      p.eligible w a.path → ∃ σ : ℝ≥0∞, σ ≤ a.life ∧ FlowData3 k w a p σ) :
    FrozenValue k w :=
  frozenValue_of_flow2 k w fun a ha hf hs hW0 htr hl p hp => by
    obtain ⟨σ, hσ, h3⟩ := h a ha hf hs hW0 htr hl p hp
    exact ⟨σ, hσ, flowData2_of_3 k w a p hp.1 ha σ (continuous_W_of_frozen hf) hW0 h3⟩

end IGBlueprint.Lib.N4_5W
