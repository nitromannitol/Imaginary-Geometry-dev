import IGBlueprint.S79GaussianData

/-! The two facts `angle` and `read` of a marked cut which node 79.1 takes. The facts on the lift
of the disk coordinate and on its turn are hypotheses here: harmonic on the strip, the shift by one
turn of the lift and the period of the turn. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.AnnularCut
open IGBlueprint

/-- **angle**. -/
theorem angle_of_harmonic (p : PairParameters) (I : AnnularCut)
    (him : InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) I.openStrip)
    (hturn : InnerProductSpace.HarmonicOnNhd I.diskTurn I.openStrip) :
    InnerProductSpace.HarmonicOnNhd (fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
      I.openStrip := by
  have h := (him.const_smul (c := -γ p)).sub (hturn.const_smul (c := chi p.q))
  exact h

lemma deck_mem_openStrip (I : AnnularCut) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    deck n w ∈ I.openStrip := by
  have e : (deck n w).re = w.re := by simp [deck]
  show (deck n w).re ∈ Ioo 0 I.modulus
  rw [e]
  exact hw

lemma deck_deck (a b : ℤ) (w : ℂ) : deck a (deck b w) = deck (a+b) w := by
  unfold deck
  push_cast
  ring

lemma deck_zero' (w : ℂ) : deck 0 w = w := by simp [deck]

/-- A function on the strip with the period of one turn has it for every number of turns. -/
lemma periodic_deck {α : Type*} (I : AnnularCut) {f : ℂ → α}
    (h : ∀ w ∈ I.openStrip, f (deck 1 w) = f w) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    f (deck n w) = f w := by
  induction n using Int.induction_on generalizing w with
  | zero => rw [deck_zero']
  | succ k ih =>
    rw [add_comm, ← deck_deck, h _ (I.deck_mem_openStrip _ hw), ih hw]
  | pred k ih =>
    have h1 := h _ (I.deck_mem_openStrip (-(k:ℤ) - 1) hw)
    rw [deck_deck, show (1 : ℤ) + (-(k:ℤ) - 1) = -(k:ℤ) by ring, ih hw] at h1
    exact h1.symm

lemma logPoint_deck (I : AnnularCut) (n : ℤ) (w : ℂ) : I.logPoint (deck n w) = I.logPoint w := by
  unfold logPoint
  congr 2
  have e : deck n w - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + n * (2 * π * Complex.I) := by
    unfold deck fullTurn
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The points of the open strip are read in the region, and two of them with the same point differ
by whole turns. -/
lemma logPoint_read (I : AnnularCut) (hI : I.marked) :
    (∀ w ∈ I.openStrip, pt (value (I.logPoint w)) = I.logPoint w) ∧
      ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, I.logPoint x = I.logPoint y →
        ∃ n : ℤ, x = deck n y := by
  obtain ⟨hgood, -, -, -, hext, -⟩ := hI
  obtain ⟨hp1, -⟩ := hgood
  have hpole : pole ∉ I.region := fun h => by
    have h1 : pole ∈ (I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ :=
      connectedComponentIn_subset _ _ h.1
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hp1⟩)
  obtain ⟨⟨-, -, hb, -, -⟩, -⟩ := hext
  have hmem : ∀ w ∈ I.openStrip,
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ pt '' ring I.modulus := by
    intro w hw
    have h1 : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp]
      linarith [h1.1]
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_one_iff]
      linarith [h1.2]
  refine ⟨fun w hw => ?_, fun x hx y hy e => ?_⟩
  · have h1 : I.logPoint w ∈ I.region := hb.mapsTo (hmem w hw)
    have h2 : I.logPoint w ≠ OnePoint.infty := by
      intro e
      have e' : I.logPoint w = pole := e
      rw [e'] at h1
      exact hpole h1
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h2
    rw [← hz]
    rfl
  · have h1 := OnePoint.coe_injective (hb.injOn (hmem x hx) (hmem y hy) e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have e1 : x = y + n * (2 * π * Complex.I) := by linear_combination hn
    rw [e1]
    unfold deck fullTurn
    push_cast
    ring

/-- **read**. -/
theorem read_of_lift (p : PairParameters) (I : AnnularCut) (hI : I.marked)
    (hcyl : ∃ m, I.harmonicCylinder p m)
    (hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w))
    (hturn : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w) :
    ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w)
      - γ p*(I.diskLift w).im - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im := by
  intro w hw
  have hreg : ∀ z ∈ I.openStrip, I.regularMean p (deck 1 z) = I.regularMean p z := by
    have h : I.harmonicCylinder p (I.regularMean p) := Classical.epsilon_spec hcyl
    exact h.2.1
  have him : ∀ z ∈ I.openStrip, (I.diskLift (deck 1 z)).im - (deck 1 z).im
      = (I.diskLift z).im - z.im := by
    intro z hz
    have e : ∀ u : ℂ, (deck 1 u).im = u.im + 2*π := fun u => by
      simp [deck, fullTurn]
    rw [hshift z hz, e, e]
    ring
  obtain ⟨hval, hinj⟩ := I.logPoint_read hI
  have hpt : pt (localCoord (I.logPoint ∘ value) w) = I.logPoint w := hval w hw
  set z := localCoord (I.logPoint ∘ value) w with hz
  set P : ℂ → Prop := fun v => v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
    I.logPoint v = pt z with hP
  have hex : ∃ v, P v := by
    have h2 : (0:ℝ) < 2*π := by positivity
    refine ⟨deck (-⌊w.im/(2*π)⌋) w, I.deck_mem_openStrip _ hw, ?_, ?_⟩
    · have e : (deck (-⌊w.im/(2*π)⌋) w).im = 2*π * Int.fract (w.im/(2*π)) := by
        have h3 : (deck (-⌊w.im/(2*π)⌋) w).im = w.im - ⌊w.im/(2*π)⌋ * (2*π) := by
          simp [deck, fullTurn]
          ring
        rw [h3, Int.fract]
        field_simp
      rw [e]
      exact ⟨mul_nonneg h2.le (Int.fract_nonneg _),
        mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)⟩
    · rw [logPoint_deck, hpt]
  have hspec : P (Classical.epsilon P) := Classical.epsilon_spec hex
  obtain ⟨n, hn⟩ := hinj _ hspec.1 w hw (hspec.2.2.trans hpt)
  have e1 : I.physicalMean p z = I.regularMean p (Classical.epsilon P)
      + γ p*((I.diskLift (Classical.epsilon P)).im - (Classical.epsilon P).im)
      + chi p.q*I.diskTurn (Classical.epsilon P) := rfl
  have a1 := I.periodic_deck hreg n hw
  have a2 := I.periodic_deck (f := fun v => (I.diskLift v).im - v.im) him n hw
  have a3 := I.periodic_deck hturn n hw
  rw [e1, hn, a1, a2, a3]
  ring

end IGBlueprint.AnnularCut
