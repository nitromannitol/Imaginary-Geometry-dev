import IGBlueprint.Lib.SameRecord
import IGBlueprint.Lib.N64_4FinHgt
import IGBlueprint.Lib.N62_7FinAll

/-!
# Node 64.4: from the law of one chord to the bank

`reg_ae`: the arrival of a bank lands at a regular point, has the jumps, and its completed curve is the bank (63.7). `slit_ae`: the slit. `cond_ae`: what
holds almost surely for a chord under every conditional law of 62.5, given the landing record, holds almost surely; the event may be read from other data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.SameRecord (sameSetting)

variable {K : ℝ} {s e : Side}

/-- The chord `j`. -/
abbrev chd (a : Arrival) (j : ℕ) : Curve := N62_7Fin.chord N43_3Fin.flip N47_2Fin.jointGraph a j

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

theorem seedI : -Complex.I⁻¹ = Complex.I := by rw [Complex.inv_I, neg_neg]

/-- What 63.7 gives for the arrival of a bank. -/
structure Reg (K : ℝ) (s e : Side) (g : HField) : Prop where
  hit : (arr K s e g).regularHit
  jump : (arr K s e g).jumpLaw
  piece : N63_7Fin.pieces (arr K s e g)
  comp : N63_7Fin.completed (arr K s e g) = (geometricBanks K (s.rootWord K) Complex.I g e).map (coverOut Complex.I)

theorem reg_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) : ∀ᵐ g ∂JR K s, Reg K s e g :=
  ((h63 K hK).2.1 s Complex.I I_mem e).2.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem turn_mem (e : Side) : e.θ + π ∈ Icc (π/2) (3*π/2) := by
  have := Real.pi_pos
  unfold Side.θ
  cases e <;> simp only [Side.sign] <;> constructor <;> linarith

theorem slit_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) :
    ∀ᵐ g ∂JR K s, Slit (arr K s e g).stem (arr K s e g).z (arr K s e g).x (arr K s e g).port (arr K s e g).seam := by
  filter_upwards [reg_ae h63 hK s e, N62_7Fin.n62_7 K (s.rootWord K) Complex.I (e.θ+π) hK (N49_2Fin.word_ok hK).1 I_mem (turn_mem e)] with g h1 h2
  exact N62_7Fin.slitStep _ (N62_7Fin.seed_mem I_mem) h1.hit h1.jump (h2 h1.hit).1.1

/-- **From the conditional law of one chord to an event.** -/
theorem cond_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) (j : ℕ) {E : Set HField} (hE : NullMeasurableSet E (JR K s))
    {C : Arrival → Prop} {R : Arrival → Curve → Prop} (hC : ∀ a a', sameSetting a a' → C a' → C a)
    (hR : ∀ a a' c, sameSetting a a' → R a' c → R a c)
    (hdet : ∀ᵐ g ∂JR K s, j ≤ (arr K s e g).turns → C (arr K s e g) → R (arr K s e g) (chd (arr K s e g) j) → g ∈ E)
    (hlaw : ∀ g, let a := arr K s e g; Slit a.stem a.z a.x a.port a.seam → j ≤ a.turns → C a → (a.word j).legal →
      ∀ᵐ c ∂chordal (dual K) (a.word j), R a c) :
    ∀ᵐ g ∂JR K s, j ≤ (arr K s e g).turns → C (arr K s e g) → g ∈ E := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hw := (N49_2Fin.word_ok (s := s) hK).1
  have hr := N63_7Fin.root_range hK s
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set A := arr K s e with hA
  have hreg := reg_ae h63 hK s e
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := N62_5Fin.n62_5 K (s.rootWord K) Complex.I (e.θ+π) hK hw I_mem (turn_mem e)
  have hP : (JR K s).restrict {g | (outwardArrival K (s.rootWord K) Complex.I (e.θ+π) g).regularHit} = JR K s :=
    Measure.restrict_eq_self_of_ae_mem (hreg.mono fun _ h => h.hit)
  rw [hP] at hG hc hrec
  have hrm : AEMeasurable (Arrival.record ∘ A) (JR K s) := hG.1
  have hc' := ae_of_ae_map hrm hc
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  have hcon : ∀ᵐ g ∂JR K s, ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g := by
    have hE : MeasurableSet {p : (Curve × ℤ × ℝ) × HField | hrm.mk _ p.2 = p.1} :=
      measurableSet_eq_fun (hrm.measurable_mk.comp measurable_snd) measurable_fst
    have h1 := ae_of_ae_map hrm (N5_2Fin.ae_kernel_of_ae hG hE (hrm.ae_eq_mk.mono fun x hx => hx.symm))
    have h2 := ae_of_ae_map hrm (N43_1Fin.given_all hG hrm.ae_eq_mk)
    filter_upwards [h1, h2] with g a b
    filter_upwards [a, b] with g' a' b' using b'.trans a'
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hd' := ae_of_ae_map hrm (N43_1Fin.given_all hG hdet)
  have h0 := N36_2Fin.of_cond hG hE (C := fun g => j ≤ (A g).turns ∧ C (A g)) (by
    filter_upwards [hc', hpr, hcon, slit_ae h63 hK s e, hd'] with g h1 h2 h3 h4 h5 ⟨hj, hCg⟩
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨-, -, -, -, h6⟩, h7⟩ := (h1.and h3).exists
    have h8 := hsame g g' h7
    obtain ⟨h9, h10⟩ := h6 hr
    have hj' : j ≤ (A g').turns := by rw [SameRecord.turns_eq h8]; exact hj
    have hleg := (h9.1 j hj').1
    have hpath := h10 j hj'
    rw [show (outwardArrival K (s.rootWord K) Complex.I (e.θ+π) g').word j = (A g).word j from SameRecord.word_eq h8 j] at hleg hpath
    have hgood := hlaw g h4 hj hCg hleg
    rw [← N15_6.paired_fst hk.1 hleg.1, ← show _ = paired (dual K) ((A g).word j) from hpath.2] at hgood
    have h11 := ae_of_ae_map hpath.1 (ae_of_ae_map measurable_fst.aemeasurable hgood)
    filter_upwards [h11, h3, h5] with g'' h12 h13 h14
    have h15 := hsame g g'' h13
    exact h14 (by rw [SameRecord.turns_eq h15]; exact hj) (hC _ _ h15 hCg) (hR _ _ _ h15 h12))
  filter_upwards [h0] with g h h1 h2 using h ⟨h1, h2⟩

end IGBlueprint.Lib.N64_4Fin
