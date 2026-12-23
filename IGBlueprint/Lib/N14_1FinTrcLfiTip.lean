import IGBlueprint.Lib.N14_1FinTrcLfiRay
import IGBlueprint.Lib.N59_2FinTip

/-!
# Completions of a left record, part 3: from the standard end to the tip

`Room`, `Wall`, `Pth`: the region of the exterior part, the record, and the old exterior part in the picture of a window. `Dom`: the
open set of the plane in which a new exterior part may run.
* **`reach_tip`**: the points of the box just to the left of the tip are in the component of `Dom` of the point `i exp (-4 a)`. (Push the old
  exterior part off the left wall by a small rotation; near the tip the record does not separate, `TipArc.local_conn`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The points of the sectors above the angle `3 θ / 2`, a little beyond the left wall. -/
def Sec (θ : ℝ) : Region := logPoint '' {ζ : ℂ | 3 * θ / 2 < ζ.im ∧ ζ.im < 3 * Real.pi / 2}

theorem isOpen_sec (θ : ℝ) : IsOpen (Sec θ) :=
  isOpen_log ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

/-- The part of the box which an exterior part must avoid. -/
def core (G : EndBox) : Region := G.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}

/-- The box in the window. -/
structure Bx (a θ : ℝ) (G : EndBox) : Prop where
  a1 : 1 ≤ a
  th : 0 < θ
  th' : θ < Real.pi / 8
  valid : G.valid
  low : G.area ⊆ band 0 (a / 4)
  off : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 7 * θ / 4 → logPoint ζ ∉ G.area

/-- The region of the exterior part. -/
structure Room (a θ : ℝ) (U : Region) : Prop where
  op : IsOpen U
  low : ∀ p, IGBlueprint.low (-(17 * a / 16)) p → p ∈ U
  ang : ∀ p ∈ U, p ∈ closure half → ¬ IGBlueprint.low (-(17 * a / 16)) p → p ∈ Sec θ

/-- The record. -/
structure Wall (a : ℝ) (G : EndBox) (R : Curve) : Prop where
  tip : Tip G R
  lev : ∀ p ∈ R.trace, ¬ low (-(33 * a / 32)) p
  fin : pole ∉ R.trace

/-- The old exterior part. -/
structure Pth (G : EndBox) (U : Region) (R : Curve) (f : ℝ → Sph) (S : ℝ) : Prop where
  cont : Continuous f
  pos : 0 < S
  zero : f 0 = pt 0
  tip : f S = R.start
  mem : ∀ s ∈ Icc 0 S, f s ∈ U ∧ f s ∈ closure half ∧ f s ∉ G.w ∧ f s ∉ core G
  off : ∀ s ∈ Ico 0 S, f s ∉ R.trace

/-- The open conditions besides the record and the half plane. -/
def Opn (a θ : ℝ) (G : EndBox) (U : Region) : Region := {p | p ∈ U ∧ high (-(5 * a)) p ∧ p ∈ Sec θ ∧ p ∉ G.w ∧ p ∉ core G}

/-- Where the new exterior part may run. -/
def Dom (a θ : ℝ) (G : EndBox) (U : Region) (R : Curve) : Set ℂ := {z | pt z ∈ Opn a θ G U ∧ pt z ∈ half ∧ pt z ∉ R.trace}

variable {a θ : ℝ} {G : EndBox} {U : Region} {R : Curve} {f : ℝ → Sph} {S : ℝ}

theorem core_closed (h : G.valid) : IsClosed (core G) := by
  refine (((frame_compact.of_isClosed_subset ?_ fun _ hz => hz.1)).image_of_continuousOn (h.1.mono fun _ hz => hz.1)).isClosed
  exact frame_compact.isClosed.inter ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))

theorem trace_closed (R : Curve) : IsClosed R.trace := N9_8.isClosed_trace R

theorem opn_open (hB : Bx a θ G) (hU : Room a θ U) : IsOpen (Opn a θ G U) := by
  have e : Opn a θ G U = U ∩ ({p | high (-(5 * a)) p} ∩ (Sec θ ∩ (G.wᶜ ∩ (core G)ᶜ))) := by ext p; rfl
  rw [e]
  exact hU.op.inter ((N14_1.isOpen_high _).inter ((isOpen_sec θ).inter ((w_closed hB.valid).isOpen_compl.inter
    (core_closed hB.valid).isOpen_compl)))

theorem half_open : IsOpen half := by
  have : half = pt '' {z : ℂ | 0 < z.im} := rfl
  rw [this]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

theorem pt_cont : Continuous pt := OnePoint.continuous_coe

theorem dom_open (hB : Bx a θ G) (hU : Room a θ U) : IsOpen (Dom a θ G U R) :=
  ((opn_open hB hU).inter (half_open.inter (trace_closed R).isOpen_compl)).preimage pt_cont

/-- The angle of a point of the sector in the closed half plane. -/
theorem sec_half {p : Sph} (_hθ : 0 < θ) (h : p ∈ Sec θ) (hp : p ∈ closure half) :
    ∃ ζ : ℂ, 3 * θ / 2 < ζ.im ∧ ζ.im ≤ Real.pi ∧ p = logPoint ζ := by
  obtain ⟨ζ, ⟨h1, h2⟩, rfl⟩ := h
  refine ⟨ζ, h1, ?_, rfl⟩
  by_contra h3
  have h3 := not_le.1 h3
  have h4 : 0 ≤ (Complex.exp ζ).im := N6_3Fin.closure_half_coe hp
  rw [Complex.exp_im] at h4
  have h5 : Real.sin ζ.im < 0 := by
    rw [← neg_pos, ← Real.sin_sub_pi]
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact absurd h4 (not_le.2 (mul_neg_of_pos_of_neg (Real.exp_pos _) h5))

theorem sec_of {ζ : ℂ} (h1 : 3 * θ / 2 < ζ.im) (h2 : ζ.im < Real.pi) : logPoint ζ ∈ Sec θ :=
  ⟨ζ, ⟨h1, by linarith [Real.pi_pos]⟩, rfl⟩

theorem area_of_w (p : Sph) (h : p ∈ G.w ∨ p ∈ core G) : p ∈ G.area := by
  rcases h with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨z, hz.1, rfl⟩
  · exact ⟨z, hz.1, rfl⟩

theorem Bx.high (hB : Bx a θ G) {p : Sph} (h : p ∈ G.area) : high (-(a / 2)) p := by
  have h1 : ¬ IGBlueprint.low (0 - a / 4) p := (hB.low h).2
  exact N10_9Fin.Ts.not_low_high (by linarith [hB.a1]) h1

theorem Bx.sec (hB : Bx a θ G) {p : Sph} (h : p ∈ G.area) : p ∈ Sec θ := by
  obtain ⟨ζ, h1, h2, rfl⟩ := half_log.1 (hB.valid.2.2 h)
  refine sec_of ?_ h2
  by_contra h3
  exact hB.off ζ h1.le (by linarith [hB.th, not_lt.1 h3]) h

/-- The tip is in the open conditions. -/
theorem tip_opn (hB : Bx a θ G) (hR : Wall a G R) (hf : Pth G U R f S) : R.start ∈ Opn a θ G U ∧ R.start ∈ half := by
  obtain ⟨z, hz, -, -, e⟩ := hR.tip.start
  have hA : R.start ∈ G.area := ⟨z, hz, e.symm⟩
  obtain ⟨h1, -, h2, h3⟩ := hf.mem S ⟨hf.pos.le, le_rfl⟩
  rw [hf.tip] at h1 h2 h3
  refine ⟨⟨h1, ?_, hB.sec hA, h2, h3⟩, hB.valid.2.2 hA⟩
  have h4 := hB.high hA
  by_contra h5
  exact N14_1FinTrc.low_high (h := -(3 * a / 4)) (h' := -(a / 2)) (by linarith [hB.a1])
    (by_contra fun h6 => h5 (N10_9Fin.Ts.not_low_high (by linarith [hB.a1]) h6)) h4

/-- A point which is not a point of the record. -/
theorem box_off (hB : Bx a θ G) (hR : Wall a G R) {z : ℂ} (hz : z ∈ EndBox.frame) (h1 : z.re ≤ 0) (h2 : |z.im| ≤ 2)
    (h : G.F z ∈ R.trace) : G.F z = R.start := by
  rcases hR.tip.rest _ h with h3 | ⟨w, hw, h3, -, e⟩ | ⟨-, h3⟩
  · exact h3
  · have := hB.valid.2.1 hz hw e
    rw [this] at h1; linarith
  · exact absurd ⟨z, ⟨hz, by linarith, h2⟩, rfl⟩ h3

/-- The last time below the window. -/
theorem last_low (hB : Bx a θ G) (hR : Wall a G R) (hf : Pth G U R f S) : ∃ s₀, 0 ≤ s₀ ∧ s₀ < S ∧
    (∃ ζ : ℂ, ζ.re = -(17 * a / 16) ∧ f s₀ = logPoint ζ) ∧ ∀ s ∈ Icc s₀ S, ¬ low (-(17 * a / 16)) (f s) := by
  set h := -(17 * a / 16) with hh
  set A : Set ℝ := Icc 0 S ∩ {s | ¬ high h (f s)} with hA
  have hAc : IsClosed A := isClosed_Icc.inter ((N14_1.isOpen_high h).isClosed_compl.preimage hf.cont)
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hf.pos.le⟩, by show ¬ high h (f 0); rw [hf.zero]; exact not_high_zero _⟩
  have hbd : BddAbove A := ⟨S, fun t ht => ht.1.2⟩
  have m := hAc.csSup_mem ⟨0, h0A⟩ hbd
  set s₀ := sSup A
  have hup : ∀ s ∈ Icc 0 S, s₀ < s → high h (f s) := fun s hs h1 => by
    by_contra h2; exact absurd (le_csSup hbd ⟨hs, h2⟩) (not_le.2 h1)
  have hS : s₀ < S := by
    refine m.1.2.lt_of_ne fun e => m.2 ?_
    show high h (f s₀)
    rw [e, hf.tip]
    obtain ⟨z, hz, -, -, e⟩ := hR.tip.start
    have h1 : ¬ low (0 - a / 4) R.start := (hB.low ⟨z, hz, e.symm⟩).2
    exact N10_9Fin.Ts.not_low_high (by linarith [hB.a1]) h1
  have hlow : ∀ s ∈ Icc s₀ S, ¬ low h (f s) := by
    have hc : IsClosed {s | ¬ low h (f s)} := (N14_1.isOpen_low h).isClosed_compl.preimage hf.cont
    have h1 : Ioo s₀ S ⊆ {s | ¬ low h (f s)} := fun s hs h2 =>
      N14_1FinTrc.low_high le_rfl h2 (hup s ⟨m.1.1.trans hs.1.le, hs.2.le⟩ hs.1)
    have h2 := closure_minimal h1 hc
    rw [closure_Ioo hS.ne] at h2
    exact h2
  refine ⟨s₀, m.1.1, hS, ?_, hlow⟩
  have h1 := hlow s₀ ⟨le_rfl, hS.le⟩
  have h2 : ¬ high h (f s₀) := m.2
  rcases point_cases (f s₀) with e | e | ⟨ζ, e⟩
  · rw [e] at h1; exact absurd (Or.inl rfl) h1
  · rw [e] at h2; exact absurd (Or.inl rfl) h2
  · refine ⟨ζ, ?_, e⟩
    rw [e, low_log] at h1
    rw [e, high_log] at h2
    linarith

end IGBlueprint.Lib.N14_1FinTrcLfi
