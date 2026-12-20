import IGBlueprint.Lib.N4_5V
import Mathlib.Topology.Instances.EReal.Lemmas
import InteractingSLE.Frozen.Spec.IsBoundedHarmonicExtension

/-!
# Node 4.5, the frozen value: sums of moving jumps

The renormalized boundary data of the mean at time `s` are a constant plus a finite sum of steps
`aⱼ 𝟙[bⱼ ≤ x]` (`forceExt_eq_jumpSum`). Their bounded harmonic extension is the jump sum
`c + ∑ aⱼ jumpExt bⱼ z` (`jumpSum`). When each jump converges in the extended reals, the jump sums
converge continuously on `ℍ` (`tendsto_jumpSum_prod`, the input `hU` of `N4_5X.frozen_assembly`).
The limit `jlimSum` is the bounded harmonic extension of the limit steps, where a jump escaping
to `−∞` contributes the constant `aⱼ` and a jump escaping to `+∞` nothing
(`isBoundedHarmonicExtension_jlimSum`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N4_5Y

open InteractingSLE.Impl

local notation "QH" => QuantumZipper.H

variable {J : Type} [Fintype J]

/-- A sum of jumps. -/
def jumpSum (c : ℝ) (a : J → ℝ) (b : J → ℝ) (z : ℂ) : ℝ := c + ∑ j, a j * jumpExt (b j) z

/-- The limit of one moving jump, by its limit `e` in the extended reals. -/
def jlim (e : EReal) (z : ℂ) : ℝ := if e = ⊥ then 1 else if e = ⊤ then 0 else jumpExt e.toReal z

/-- The limit of a sum of moving jumps. -/
def jlimSum (c : ℝ) (a : J → ℝ) (e : J → EReal) (z : ℂ) : ℝ := c + ∑ j, a j * jlim (e j) z

/-- The limit step: `𝟙[e ≤ x]`. -/
def jstep (e : EReal) (x : ℝ) : ℝ := if e ≤ (x : EReal) then 1 else 0

/-- The limit boundary data. -/
def jstepSum (c : ℝ) (a : J → ℝ) (e : J → EReal) (x : ℝ) : ℝ := c + ∑ j, a j * jstep (e j) x

/-- The finite jumps of the limit. -/
def jset (e : J → EReal) : Set ℝ := {x : ℝ | (x : EReal) ∈ range e}

theorem jset_finite (e : J → EReal) : (jset e).Finite :=
  (Set.finite_range e).preimage (EReal.coe_injective.injOn)

variable {ι : Type*} {l : Filter ι}

theorem tendsto_jumpExt_ereal {b : ι → ℝ} {e : EReal}
    (hb : Tendsto (fun i => (b i : EReal)) l (𝓝 e)) {z : ι → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hz₀ : 0 < z₀.im) :
    Tendsto (fun i => jumpExt (b i) (z i)) l (𝓝 (jlim e z₀)) := by
  induction e using EReal.rec with
  | bot =>
    simp only [jlim, ↓reduceIte]
    refine IGBlueprint.Lib.N4_5V.tendsto_jumpExt_atBot (tendsto_atBot.2 fun x => ?_) hz hz₀
    exact ((EReal.tendsto_nhds_bot_iff_real.1 hb) x).mono fun i hi => (EReal.coe_lt_coe_iff.1 hi).le
  | top =>
    simp only [jlim, top_ne_bot, ↓reduceIte]
    refine IGBlueprint.Lib.N4_5V.tendsto_jumpExt_atTop (tendsto_atTop.2 fun x => ?_) hz hz₀
    exact ((EReal.tendsto_nhds_top_iff_real.1 hb) x).mono fun i hi => (EReal.coe_lt_coe_iff.1 hi).le
  | coe β =>
    simp only [jlim, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    exact IGBlueprint.Lib.N4_5V.tendsto_jumpExt (EReal.tendsto_coe.1 hb) hz hz₀

theorem tendsto_jumpSum {c : ℝ} {a : J → ℝ} {b : ι → J → ℝ} {e : J → EReal}
    (hb : ∀ j, Tendsto (fun i => (b i j : EReal)) l (𝓝 (e j))) {z : ι → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hz₀ : 0 < z₀.im) :
    Tendsto (fun i => jumpSum c a (b i) (z i)) l (𝓝 (jlimSum c a e z₀)) :=
  tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
    (tendsto_jumpExt_ereal (hb j) hz hz₀).const_mul (a j))

/-- **Continuous convergence of the jump sums on `ℍ`.** -/
theorem tendsto_jumpSum_prod {c : ℝ} {a : J → ℝ} {b : ι → J → ℝ} {e : J → EReal}
    (hb : ∀ j, Tendsto (fun i => (b i j : EReal)) l (𝓝 (e j))) :
    ∀ z₀ ∈ QH, Tendsto (fun q : ι × ℂ => jumpSum c a (b q.1) q.2) (l ×ˢ 𝓝 z₀)
      (𝓝 (jlimSum c a e z₀)) := fun _ hz₀ =>
  tendsto_jumpSum (fun j => (hb j).comp tendsto_fst) tendsto_snd hz₀

theorem jlim_cases (e : EReal) :
    jlim e = (fun _ => 1) ∨ jlim e = (fun _ => 0) ∨ (e ≠ ⊥ ∧ e ≠ ⊤ ∧ jlim e = jumpExt e.toReal) := by
  by_cases h1 : e = ⊥
  · left; funext z; simp [jlim, h1]
  by_cases h2 : e = ⊤
  · right; left; funext z; simp [jlim, h2]
  right; right; refine ⟨h1, h2, ?_⟩; funext z; simp [jlim, h1, h2]

theorem continuousAt_jlim (e : EReal) {z₀ : ℂ} (hz₀ : 0 < z₀.im) : ContinuousAt (jlim e) z₀ := by
  rcases jlim_cases e with h | h | ⟨-, -, h⟩ <;> rw [h]
  · exact continuousAt_const
  · exact continuousAt_const
  · exact IGBlueprint.Lib.N4_5V.tendsto_jumpExt (l := 𝓝 z₀) tendsto_const_nhds tendsto_id hz₀

theorem continuousOn_jlimSum (c : ℝ) (a : J → ℝ) (e : J → EReal) :
    ContinuousOn (jlimSum c a e) QH := fun z₀ hz₀ => by
  have : ContinuousAt (jlimSum c a e) z₀ :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
      (continuousAt_jlim (e j) hz₀).tendsto.const_mul (a j))
  exact this.continuousWithinAt

theorem abs_jlim_le (e : EReal) {z : ℂ} (hz : z ∈ QH) : |jlim e z| ≤ 1 := by
  rcases jlim_cases e with h | h | ⟨-, -, h⟩ <;> rw [h]
  · simp
  · simp
  · exact abs_jumpExt_le _ hz

theorem harmonicOnNhd_jlim (e : EReal) : InnerProductSpace.HarmonicOnNhd (jlim e) QH := by
  rcases jlim_cases e with h | h | ⟨-, -, h⟩ <;> rw [h]
  · exact InnerProductSpace.harmonicOnNhd_const _
  · exact InnerProductSpace.harmonicOnNhd_const _
  · exact harmonicOnNhd_jumpExt _

theorem tendsto_jlim (e : EReal) {x : ℝ} (hx : (x : EReal) ≠ e) :
    Tendsto (fun z => jlim e z) (𝓝[QH] (x : ℂ)) (𝓝 (jstep e x)) := by
  induction e using EReal.rec with
  | bot =>
    simp only [jlim, jstep, ↓reduceIte, bot_le]
    exact tendsto_const_nhds
  | top =>
    have : ¬ ((⊤ : EReal) ≤ (x : EReal)) := not_le.2 (EReal.coe_lt_top x)
    simp only [jlim, jstep, top_ne_bot, ↓reduceIte, this]
    exact tendsto_const_nhds
  | coe β =>
    simp only [jlim, jstep, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe,
      EReal.coe_le_coe_iff]
    exact tendsto_jumpExt fun h => hx (by rw [h])

/-- **The limit is the bounded harmonic extension of the limit steps.** -/
theorem isBoundedHarmonicExtension_jlimSum (c : ℝ) (a : J → ℝ) (e : J → EReal) :
    InteractingSLE.IsBoundedHarmonicExtension (jstepSum c a e) (jset e) (jlimSum c a e) := by
  refine ⟨?_, ⟨|c| + ∑ j, |a j|, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have h := (InnerProductSpace.harmonicOnNhd_const (E := ℂ) c).add
      (harmonicOnNhd_finsetSum Finset.univ fun j _ => harmonicOnNhd_const_mul (a j)
        (harmonicOnNhd_jlim (e j)))
    exact h
  · unfold jlimSum
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_jlim_le (e j) hz))
  · have hxj : ∀ j, (x : EReal) ≠ e j := fun j h => hx ⟨j, h.symm⟩
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
      (tendsto_jlim (e j) (hxj j)).const_mul (a j))

/-- **Affine invariance of jump sums.** -/
theorem jumpSum_affine (c : ℝ) (a : J → ℝ) (b : J → ℝ) (z : ℂ) {lam : ℝ} (hl : 0 < lam) (m : ℝ) :
    jumpSum c a (fun j => lam * b j + m) ((lam : ℂ) * z + m) = jumpSum c a b z := by
  simp only [jumpSum, IGBlueprint.Lib.N4_5V.jumpExt_affine _ _ hl]

/-- **The extension of the force data as a jump sum.** -/
theorem forceExt_eq_jumpSum (κ : ℝ) (F : ForceWord) (vL : Fin F.nL → ℝ) (vR : Fin F.nR → ℝ)
    (z : ℂ) :
    forceExt κ F vL vR z = jumpSum (Real.pi / Real.sqrt κ * (-1 - ∑ i, F.ρL i))
      (Sum.elim (fun _ : Unit => 2 * (Real.pi / Real.sqrt κ))
        (Sum.elim (fun i => Real.pi / Real.sqrt κ * F.ρL i)
          (fun i => Real.pi / Real.sqrt κ * F.ρR i)))
      (Sum.elim (fun _ : Unit => 0) (Sum.elim (fun i => min 0 (vL i)) (fun i => max 0 (vR i))))
      z := by
  simp only [forceExt, jumpSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton, mul_sub, mul_one, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_add, mul_neg]
  simp only [mul_assoc]
  ring

end IGBlueprint.Lib.N4_5Y
