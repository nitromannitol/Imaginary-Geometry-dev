import IGBlueprint.Lib.N79_1PosInsLoc
import IGBlueprint.Lib.N79_1PosStaMat
import IGBlueprint.Lib.N63_1FinCvd

/-!
# Step 1a of 79.1, `OpeningStep`: its two parts

`CoverStep` speaks of the lines of the edge only: near a contact a line runs along lines which start near the contact.
`ShortStep` compares the path of the band with a short line of the edge which starts near a contact.
Both hold on both sides of the starting point; the clause `follows` does not tell on which side of a contact its line starts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N79_1PosSta (edgeWord)

/-- Outside the half disc of radius `r` at the height `y` of the inner edge. -/
def capOut (y r : ℝ) : Set Sph := (pt '' {w : ℂ | 0 ≤ w.re ∧ ‖w - y * Complex.I‖ < r})ᶜ

/-- **Part 1.** A second line of the edge, near a contact with the edge after its start: for each radius it runs, before and after the contact,
along a line which starts at a rational height near the contact and has not left the small half disc. Only contacts within one turn above the
driver and off the force mark: there the word of the near line is ready. Beyond the driver it need not be, so the bounds are needed. -/
def CoverStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → ∀ (c ε y : ℝ), 0 < ε →
  2 * ε < min π I.modulus → |y - c| < ε → (edgeWord p I true c ε y).ready →
    ∀ᵐ h ∂I.gaussian p, (I.edgeLine p true c ε y h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ,
      (I.edgeLine p true c ε y h).run τ = pt (y₀ * Complex.I) → I.driver < y₀ → y₀ < I.driver + fullTurn → y₀ ≠ I.force →
      |y₀ - c| < ε ∧ ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |y' - c| < ε ∧ (edgeWord p I true c ε y').ready ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
          ((I.edgeLine p true c ε y h).part a b).subarc ((I.edgeLine p true c ε y' h).through (capOut y' r))

/-- **Part 2.** The path of the second band and a short line of the edge from a height in the opening do not branch. The half disc of four times
the radius lies in the window of the band and in the half disc of the line, and does not contain the mark. -/
def ShortStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), p.good → I.marked → I.separated → I.outer.matched p →
  0 < η → RibbonFits I m η → ∀ (T : Tube), T.fits p I m η true → ∀ F, Codes p I m η true T F →
    ∀ c ε y r : ℝ, 0 < ε → 2 * ε < min π I.modulus → (edgeWord p I true c ε y).ready → 0 < r → |y - c| + 4 * r < ε → 4 * r < I.modulus →
      4 * r ≤ |y - mark I true| → |y - mark I true| + 4 * r * (1 + |m true|) < 3 / 2 * η * I.modulus →
        ∀ᵐ h ∂I.gaussian p, ApartRays ((I.edgeLine p true c ε y h).through (capOut y r)) (F (stripRead p I true (bandWin I m η true) h))

/-! ### Times of a piece -/

/-- A shorter part is a piece of a longer part. -/
theorem part_subarc (K : Curve) {x x' y' y : ℝ} (hx : x ≤ x') (hxy : x' ≤ y') (hy : y' ≤ y) (h : x < y) :
    (K.part x' y').subarc (K.part x y) := by
  obtain ⟨κ, -, -, -, kma, kmo, hk⟩ := N63_1Fin.sub_clock K x y
  have hd : 0 < y - x := by linarith
  have a0 : 0 ≤ (x' - x) / (y - x) := div_nonneg (by linarith) hd.le
  have ab : (x' - x) / (y - x) ≤ (y' - x) / (y - x) := by gcongr
  have b1 : (y' - x) / (y - x) ≤ 1 := (div_le_one hd).2 (by linarith)
  have he := hk _ _ a0 ab b1
  rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', add_sub_cancel, add_sub_cancel] at he
  have ma : (x' - x) / (y - x) ∈ Icc (0:ℝ) 1 := ⟨a0, ab.trans b1⟩
  have mb : (y' - x) / (y - x) ∈ Icc (0:ℝ) 1 := ⟨a0.trans ab, b1⟩
  exact ⟨_, kma ma, _, ⟨kmo ma mb ab, (kma mb).2⟩, he⟩

/-- A time of a piece, read on the long curve: a neighborhood of one time is a piece of each neighborhood of the other. -/
theorem time_in {A R : Curve} (hA : A.Simple) (hR : R.Simple) {a b t : ℝ} (ha : 0 ≤ a) (hat : a < t) (htb : t < b) (hb : b ≤ 1)
    (h : (A.part a b).subarc R) : ∃ τ ∈ Ioo (0:ℝ) 1, R.run τ = A.run t ∧ ∀ a' b' : ℝ, 0 ≤ a' → a' < τ → τ < b' → b' ≤ 1 →
      ∃ a₁ b₁ : ℝ, 0 ≤ a₁ ∧ a₁ < t ∧ t < b₁ ∧ b₁ ≤ 1 ∧ (A.part a₁ b₁).subarc (R.part a' b') := by
  have hab := hat.trans htb
  obtain ⟨p, q, hp, hpq, hq, -, g, g1, g2, gc, gm, -, gr, -⟩ := N79_1Nest.piece_change hA hR ha hab hb h
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have mt : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have h1 : p < g t := g1 ▸ gm ma mt hat
  have h2 : g t < q := g2 ▸ gm mt mb htb
  refine ⟨g t, ⟨hp.trans_lt h1, h2.trans_le hq⟩, gr t mt, fun a' b' ha' h3 h4 hb' => ?_⟩
  obtain ⟨a₁, h5, h6⟩ : ∃ a₁ ∈ Ico a t, a' < g a₁ := by
    have e : ∀ᶠ x in 𝓝[Icc a b] t, a' < g x := (gc t mt).eventually (lt_mem_nhds h3)
    have e2 : ∀ᶠ x in 𝓝[<] t, a' < g x := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hat]
      exact e.filter_mono (nhdsWithin_mono t (show Ico a t ⊆ Icc a b from fun x hx => ⟨hx.1, hx.2.le.trans htb.le⟩))
    obtain ⟨x, hx, hx'⟩ := (e2.and (Ico_mem_nhdsLT hat)).exists
    exact ⟨x, hx', hx⟩
  obtain ⟨b₁, h7, h8⟩ : ∃ b₁ ∈ Ioc t b, g b₁ < b' := by
    have e : ∀ᶠ x in 𝓝[Icc a b] t, g x < b' := (gc t mt).eventually (gt_mem_nhds h4)
    have e2 : ∀ᶠ x in 𝓝[>] t, g x < b' := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT htb]
      exact e.filter_mono (nhdsWithin_mono t (show Ioc t b ⊆ Icc a b from fun x hx => ⟨hat.le.trans hx.1.le, hx.2⟩))
    obtain ⟨x, hx, hx'⟩ := (e2.and (Ioc_mem_nhdsGT htb)).exists
    exact ⟨x, hx', hx⟩
  have hlt : a₁ < b₁ := h5.2.trans h7.1
  have m1 : a₁ ∈ Icc a b := ⟨h5.1, h5.2.le.trans htb.le⟩
  have m2 : b₁ ∈ Icc a b := ⟨hat.le.trans h7.1.le, h7.2⟩
  have hg := gm m1 m2 hlt
  have q0 : 0 ≤ a₁ := ha.trans h5.1
  have q1 : b₁ ≤ 1 := h7.2.trans hb
  refine ⟨a₁, b₁, q0, h5.2, h7.1, q1, ?_⟩
  have s1 := N4_5B.simple_part hA q0 hlt q1
  have s2 := N4_5B.simple_part hR (ha'.trans h6.le) hg (h8.le.trans hb')
  have him : A.run '' Icc a₁ b₁ = R.run '' Icc (g a₁) (g b₁) := by
    have hsub : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc h5.1 h7.2
    rw [← (gc.mono hsub).image_Icc_of_monotoneOn hlt.le (gm.monotoneOn.mono hsub), image_image]
    exact image_congr fun x hx => (gr x (hsub hx)).symm
  have one : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos, le_rfl⟩
  have e := N79_1Nest.part_eq_part s1 s2 one one
    (((N15_1.trace_part A q0 hlt.le q1).trans him).trans (N15_1.trace_part R (ha'.trans h6.le) hg.le (h8.le.trans hb')).symm)
    (((N1_1J.part_start A a₁ b₁).trans (gr a₁ m1).symm).trans (N1_1J.part_start R _ _).symm)
  rw [N1_1.part_zero_one, N1_1.part_zero_one] at e
  rw [e]
  exact part_subarc R h6.le hg.le h8.le (h3.trans h4)

end IGBlueprint.Lib.N79_1Pos
