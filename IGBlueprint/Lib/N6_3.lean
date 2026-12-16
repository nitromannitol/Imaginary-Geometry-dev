import IGBlueprint.Ends
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.StageLaw

/-!
# Node 6.3: the joint end germ, measure-theoretic assembly

IG.tex 2349-2413, second paragraph of the proof: "Represent a completed joint germ indicator by
the limsup of Borel versions on shrinking stub pairs under the mixture, extending them to all
pairs. With the first stub fixed this tests a terminal germ. Integrating against the terminal
reference therefore gives a zero-one initial germ function, since any finite prefix of the
sequence can be dropped."

We first prove this abstractly for a tower of observations `s n : X → X` (stubs at shrinking
radii, `s n = φ n M ∘ s M` for `M ≤ n`), a law `μ`, a reversal `rev`, an initial reference `α` and
a terminal reference `β` (`assembly`). The inputs are:

* `hinit`: on initial germ sets `μ` and `α` agree and `α` is zero-one (initial germ, IG.tex
  2363-2364, via 2.1 and 4.1);
* `hterm`: given the initial stub at any level, a terminal germ test of the reversed curve
  integrates against `β` (the slit word has the same final cumulatives; terminal identification);
* `hbeta`: `β` is zero-one on terminal germ sets.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N6_3

open IGBlueprint

section Abstract

variable {X : Type} [MeasurableSpace X]

/-- A set measurable with respect to every observation of the tower. -/
def Germ (s : ℕ → X → X) (T : Set X) : Prop :=
  ∀ M, MeasurableSet[MeasurableSpace.comap (s M) inferInstance] T

/-- A tower of observations: later observations are measurable functions of earlier ones. -/
structure Tower (s : ℕ → X → X) (φ : ℕ → ℕ → X → X) : Prop where
  meas : ∀ n, Measurable (s n)
  fmeas : ∀ n M, Measurable (φ n M)
  comp : ∀ n M, M ≤ n → ∀ x, s n x = φ n M (s M x)

/-- The observation of a pair. -/
def pairObs (s : ℕ → X → X) (n : ℕ) (p : X × X) : X × X := (s n p.1, s n p.2)

theorem measurableSet_frequently {D : ℕ → Set X} (hD : ∀ n, MeasurableSet (D n)) :
    MeasurableSet {y | ∃ᶠ n in atTop, y ∈ D n} := by
  have : {y | ∃ᶠ n in atTop, y ∈ D n} = limsup D atTop := by
    ext y; rw [mem_limsup_iff_frequently_mem]; rfl
  rw [this]; exact MeasurableSet.measurableSet_limsup hD

theorem frequently_and_le_iff (N : ℕ) {p : ℕ → Prop} :
    (∃ᶠ n in atTop, N ≤ n ∧ p n) ↔ ∃ᶠ n in atTop, p n := by
  simp only [frequently_atTop]
  constructor
  · intro h a
    obtain ⟨b, hab, -, hb⟩ := h a
    exact ⟨b, hab, hb⟩
  · intro h a
    obtain ⟨b, hab, hb⟩ := h (max a N)
    exact ⟨b, le_trans (le_max_left _ _) hab, le_trans (le_max_right _ _) hab, hb⟩

/-- Borel versions of a known set. -/
theorem exists_version {m : Measure (X × X)} {s : ℕ → X → X} {n : ℕ} {A : Set (X × X)}
    (h : Known m (MeasurableSpace.comap (pairObs s n) inferInstance) A) :
    ∃ C : Set (X × X), MeasurableSet C ∧ ∀ᵐ p ∂m, p ∈ A ↔ pairObs s n p ∈ C := by
  obtain ⟨B, hB, hAB⟩ := h
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  exact ⟨C, hC, hAB⟩

section Tower

variable {s : ℕ → X → X} {φ : ℕ → ℕ → X → X} (ht : Tower s φ)
include ht

/-- The limsup of the versions, read from the level-`N` stub of the first curve. -/
def lev (C : ℕ → Set (X × X)) (N : ℕ) : Set (X × X) :=
  {q | ∃ᶠ n in atTop, N ≤ n ∧ (φ n N q.1, s n q.2) ∈ C n}

omit ht in
theorem lev_def (C : ℕ → Set (X × X)) (N : ℕ) (q : X × X) :
    q ∈ lev (s := s) (φ := φ) C N ↔ ∃ᶠ n in atTop, N ≤ n ∧ (φ n N q.1, s n q.2) ∈ C n :=
  Iff.rfl

theorem measurableSet_lev {C : ℕ → Set (X × X)} (hC : ∀ n, MeasurableSet (C n)) (N : ℕ) :
    MeasurableSet (lev (s := s) (φ := φ) C N) := by
  have : lev (s := s) (φ := φ) C N =
      {q | ∃ᶠ n in atTop, q ∈ (if N ≤ n then
        (fun q : X × X => (φ n N q.1, s n q.2)) ⁻¹' C n else ∅)} := by
    ext q
    simp only [lev, mem_setOf_eq]
    rw [← frequently_and_le_iff N (p := fun n => q ∈ (if N ≤ n then
        (fun q : X × X => (φ n N q.1, s n q.2)) ⁻¹' C n else ∅))]
    refine frequently_congr (Eventually.of_forall fun n => ?_)
    by_cases hn : N ≤ n
    · simp [hn]
    · simp [hn]
  rw [this]
  refine measurableSet_frequently fun n => ?_
  split_ifs
  · exact (hC n).preimage (((ht.fmeas n N).comp measurable_fst).prodMk
      ((ht.meas n).comp measurable_snd))
  · exact MeasurableSet.empty

/-- Membership in the limsup is read from any level. -/
theorem mem_lev_iff (C : ℕ → Set (X × X)) (N : ℕ) (p : X × X) :
    (∃ᶠ n in atTop, pairObs s n p ∈ C n) ↔ (s N p.1, p.2) ∈ lev (s := s) (φ := φ) C N := by
  rw [lev_def, ← frequently_and_le_iff N]
  refine frequently_congr (Eventually.of_forall fun n => ?_)
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    simpa [pairObs, ht.comp n N hn] using h
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    simpa [pairObs, ht.comp n N hn] using h

/-- Sections of the limsup are germ sets. -/
theorem germ_section {C : ℕ → Set (X × X)} (hC : ∀ n, MeasurableSet (C n)) (x : X) :
    Germ s {y | ∃ᶠ n in atTop, pairObs s n (x, y) ∈ C n} := by
  intro M
  have : {y | ∃ᶠ n in atTop, pairObs s n (x, y) ∈ C n} =
      s M ⁻¹' {z | ∃ᶠ n in atTop, z ∈ (if M ≤ n then
        (fun z : X => (s n x, φ n M z)) ⁻¹' C n else ∅)} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage]
    rw [← frequently_and_le_iff M (p := fun n => pairObs s n (x, y) ∈ C n),
      ← frequently_and_le_iff M]
    refine frequently_congr (Eventually.of_forall fun n => ?_)
    by_cases hn : M ≤ n
    · simp [hn, pairObs, ht.comp n M hn]
    · simp [hn]
  rw [this]
  refine MeasurableSpace.measurableSet_comap.mpr ⟨_, measurableSet_frequently fun n => ?_, rfl⟩
  split_ifs
  · exact (hC n).preimage (measurable_const.prodMk (ht.fmeas n M))
  · exact MeasurableSet.empty

omit ht in
theorem germ_measurable (hs : Measurable (s 0)) {T : Set X} (hT : Germ s T) : MeasurableSet T :=
  hs.comap_le _ (hT 0)

/-- **Assembly.** A set known on every pair of stubs, up to null sets of `m`, has under the
two-end law the probability of an initial germ set under `α`, zero or one; under the product
reference it has the same probability. -/
theorem assembly (rev : X → X) (hrev : Measurable rev) (μ α β : Measure X) [IsFiniteMeasure β]
    (hinit : ∀ G, Germ s G → μ G = α G ∧ ZeroOne α G)
    (hterm : ∀ (N : ℕ) (E : Set (X × X)), MeasurableSet E → (∀ y, Germ s (Prod.mk y ⁻¹' E)) →
      μ {x | (s N x, rev x) ∈ E} = ∫⁻ x, β (Prod.mk (s N x) ⁻¹' E) ∂μ)
    (hbeta : ∀ T, Germ s T → ZeroOne β T)
    (m : Measure (X × X)) (A : Set (X × X))
    (hA : ∀ n, Known m (MeasurableSpace.comap (pairObs s n) inferInstance) A) :
    ∃ G, Germ s G ∧ ZeroOne α G ∧
      ((μ.map fun x => (x, rev x)) ≪ m → (μ.map fun x => (x, rev x)) A = α G) ∧
      ((α.prod β) ≪ m → (α.prod β) A = α G) := by
  choose C hC hAC using fun n => exists_version (hA n)
  set E : Set (X × X) := {p | ∃ᶠ n in atTop, pairObs s n p ∈ C n} with hEdef
  have hEm : MeasurableSet E :=
    measurableSet_frequently fun n => (hC n).preimage
      (((ht.meas n).comp measurable_fst).prodMk ((ht.meas n).comp measurable_snd))
  -- `A` is the limsup of its versions, up to `m`-null sets
  have hAE : A =ᵐ[m] E := by
    filter_upwards [ae_all_iff.mpr hAC] with p hp
    show (p ∈ A) = (p ∈ E)
    apply propext
    have h1 : (∃ᶠ n in atTop, pairObs s n p ∈ C n) ↔ ∃ᶠ _ in atTop, p ∈ A :=
      frequently_congr (Eventually.of_forall fun n => (hp n).symm)
    simp only [hEdef, mem_setOf_eq, h1, frequently_const]
  -- the terminal reference of a section
  set g : X → ℝ≥0∞ := fun x => β (Prod.mk x ⁻¹' E) with hg
  have hsec : ∀ x, Germ s (Prod.mk x ⁻¹' E) := fun x => germ_section ht hC x
  have hg01 : ∀ x, g x = 0 ∨ g x = 1 := fun x => hbeta _ (hsec x)
  -- read through level `N`
  have hlev : ∀ N x, Prod.mk x ⁻¹' E = Prod.mk (s N x) ⁻¹' lev (s := s) (φ := φ) C N := by
    intro N x; ext y
    simp only [mem_preimage, hEdef, mem_setOf_eq]
    exact mem_lev_iff ht C N (x, y)
  set G : Set X := {x | g x = 1} with hGdef
  have hG : Germ s G := by
    intro M
    have : G = s M ⁻¹' {y | β (Prod.mk y ⁻¹' lev (s := s) (φ := φ) C M) = 1} := by
      ext x; simp only [hGdef, hg, mem_setOf_eq, mem_preimage, hlev M x]
    rw [this]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨_, (measurable_measure_prodMk_left
      (measurableSet_lev ht hC M)) (measurableSet_singleton 1), rfl⟩
  have hGm : MeasurableSet G := germ_measurable (ht.meas 0) hG
  have hgind : g = G.indicator 1 := by
    funext x
    rcases hg01 x with h | h
    · have : x ∉ G := by simp [hGdef, h]
      rw [indicator_of_notMem this, h]
    · have : x ∈ G := h
      rw [indicator_of_mem this, h]; rfl
  have hint : ∀ ν : Measure X, ∫⁻ x, g x ∂ν = ν G := by
    intro ν; rw [hgind, lintegral_indicator_one hGm]
  refine ⟨G, hG, (hinit G hG).2, fun hPm => ?_, fun hQm => ?_⟩
  · have hmeas : Measurable fun x : X => (x, rev x) := measurable_id.prodMk hrev
    rw [measure_congr (hPm.ae_le hAE), Measure.map_apply hmeas hEm]
    have h1 : (fun x => (x, rev x)) ⁻¹' E = {x | (s 0 x, rev x) ∈ lev (s := s) (φ := φ) C 0} := by
      ext x; simp only [mem_preimage, hEdef, mem_setOf_eq]; exact mem_lev_iff ht C 0 (x, rev x)
    rw [h1, hterm 0 _ (measurableSet_lev ht hC 0) (fun y => ?_)]
    · have : (fun x => β (Prod.mk (s 0 x) ⁻¹' lev (s := s) (φ := φ) C 0)) = g := by
        funext x; simp only [hg, hlev 0 x]
      rw [this, hint, (hinit G hG).1]
    · -- sections of the level-0 set are germ sets
      intro M
      have : Prod.mk y ⁻¹' lev (s := s) (φ := φ) C 0 =
          s M ⁻¹' {z | ∃ᶠ n in atTop, z ∈ (if M ≤ n then
            (fun z : X => (φ n 0 y, φ n M z)) ⁻¹' C n else ∅)} := by
        ext z
        simp only [mem_preimage, lev, mem_setOf_eq]
        rw [← frequently_and_le_iff M (p := fun n => 0 ≤ n ∧ (φ n 0 y, s n z) ∈ C n),
          ← frequently_and_le_iff M (p := fun n => s M z ∈ (if M ≤ n then
            (fun z : X => (φ n 0 y, φ n M z)) ⁻¹' C n else ∅))]
        refine frequently_congr (Eventually.of_forall fun n => ?_)
        by_cases hn : M ≤ n
        · simp [hn, ht.comp n M hn]
        · simp [hn]
      rw [this]
      refine MeasurableSpace.measurableSet_comap.mpr ⟨_, measurableSet_frequently fun n => ?_, rfl⟩
      split_ifs
      · exact (hC n).preimage (measurable_const.prodMk (ht.fmeas n M))
      · exact MeasurableSet.empty
  · rw [measure_congr (hQm.ae_le hAE), Measure.prod_apply hEm]
    exact hint α

end Tower

end Abstract

/-! ### Curves: stubs at radii `1/(n+1)` -/

section Curves

/-- The radii of the tower. -/
def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_anti {M n : ℕ} (h : M ≤ n) : rad n ≤ rad M := by
  unfold rad
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

/-- The stub at level `n`. -/
def stubSeq (n : ℕ) (c : Curve) : Curve := c.stub (rad n)

/-- The stub at level `n` read from the stub at a lower level. -/
def stubF (n _M : ℕ) (c : Curve) : Curve := c.stub (rad n)

theorem tower : Tower stubSeq stubF :=
  ⟨fun n => measurable_stub _, fun n _ => measurable_stub _,
    fun n _ h c => (stub_stub c (rad_pos n) (rad_anti h)).symm⟩

theorem known_of_jointGerm {m : Measure (Curve × Curve)} {A : Set (Curve × Curve)}
    (h : JointGerm m A) (n : ℕ) :
    Known m (MeasurableSpace.comap (pairObs stubSeq n) inferInstance) A :=
  h (rad n) (rad_pos n)

/-- **Node 6.3 from its three inputs.** With `α` the initial adjacent chord and `β` the exchanged
terminal adjacent chord:
* `hinit`: initial germ sets have the same probability under `chordal k w` and `α`, and `α` is
  zero-one on them;
* `hterm`: given the initial stub at any level, a terminal germ test of the reversed chord
  integrates against `β`;
* `hbeta`: `β` is zero-one on germ sets. -/
theorem n6_3_of (k : ℝ) (w : Word)
    [IsFiniteMeasure (inChart exchange (adjLaw k (w.total .right) (w.total .left)))]
    (hinit : ∀ G, Germ stubSeq G →
      chordal k w G = adjLaw k (w.cum .left 0) (w.cum .right 0) G ∧
        ZeroOne (adjLaw k (w.cum .left 0) (w.cum .right 0)) G)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w)
    (hbeta : ∀ T, Germ stubSeq T →
      ZeroOne (inChart exchange (adjLaw k (w.total .right) (w.total .left))) T) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have key := fun (m : Measure (Curve × Curve)) (A : Set (Curve × Curve)) (hA : JointGerm m A) =>
    assembly tower Curve.rev hrev (chordal k w) (adjLaw k (w.cum .left 0) (w.cum .right 0))
      (inChart exchange (adjLaw k (w.total .right) (w.total .left))) hinit hterm hbeta m A
      (known_of_jointGerm hA)
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨G, -, h01, hP, -⟩ := key _ A hA
    have e : twoEnds (chordal k w) A = _ := hP (Measure.AbsolutelyContinuous.refl _)
    unfold ZeroOne
    rw [e]; exact h01
  · obtain ⟨G, -, h01, hP, hQ⟩ := key _ A hA
    have e1 : twoEnds (chordal k w) A = _ :=
      hP (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    have e2 : endReference k w A = _ :=
      hQ (Measure.absolutelyContinuous_of_le (by
        rw [add_comm]; exact Measure.le_add_right le_rfl))
    refine ⟨e1.trans e2.symm, ?_⟩
    unfold ZeroOne
    rw [e1]; exact h01

/-- Germ sets pull back to germ sets under the end exchange. -/
theorem germ_preimage_exchange {T : Set Curve} (hT : Germ stubSeq T) :
    Germ stubSeq (N1_1.cmap iso_exchange ⁻¹' T) := by
  intro M
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hT M)
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨N1_1.cmap iso_exchange ⁻¹' D, (N1_1.measurable_cmap iso_exchange) hD, ?_⟩
  ext c
  simp only [mem_preimage, stubSeq, stub_cmap]

/-- **The terminal reference is zero-one on germ sets** once the adjacent chord is. -/
theorem zeroOne_exchange {μ : Measure Curve} (h : ∀ T, Germ stubSeq T → ZeroOne μ T) :
    ∀ T, Germ stubSeq T → ZeroOne (inChart exchange μ) T := by
  intro T hT
  have hTm : MeasurableSet T := germ_measurable (measurable_stub _) hT
  unfold inChart
  rw [N1_1.map_eq_cmap' iso_exchange]
  unfold ZeroOne
  rw [Measure.map_apply (N1_1.measurable_cmap iso_exchange) hTm]
  exact h _ (germ_preimage_exchange hT)

/-- **Node 6.3 from the germ statements at the start.**
* `hG1`: the adjacent chords `(l, r)` at the start and `(R, L)` of the final cumulatives are
  zero-one on germ sets;
* `hG2`: initial germ sets have the same probability under `chordal k w` and the initial adjacent
  chord;
* `hterm`: given the initial stub at any level, a terminal germ test of the reversed chord
  integrates against the exchanged terminal adjacent chord. -/
theorem n6_3_of_germs (k : ℝ) (w : Word)
    [IsFiniteMeasure (inChart exchange (adjLaw k (w.total .right) (w.total .left)))]
    (hG1 : ∀ T, Germ stubSeq T → ZeroOne (adjLaw k (w.cum .left 0) (w.cum .right 0)) T ∧
      ZeroOne (adjLaw k (w.total .right) (w.total .left)) T)
    (hG2 : ∀ G, Germ stubSeq G →
      chordal k w G = adjLaw k (w.cum .left 0) (w.cum .right 0) G)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of k w (fun G hG => ⟨hG2 G hG, (hG1 G hG).1⟩) hterm
    (zeroOne_exchange fun T hT => (hG1 T hT).2)

theorem ordered_adjacent (a b : ℝ) : (Word.adjacent a b).ordered := by
  have hL : ∀ i, (Word.adjacent a b).xL i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  have hR : ∀ i, (Word.adjacent a b).xR i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · rw [hL, hL]
  · rw [hL]
  · rw [hR, hR]
  · rw [hR]

/-- **Node 6.3 from its bridges**, for `0 < k` (no measure-theoretic side condition left). -/
theorem n6_3_of_bridges (k : ℝ) (w : Word) (hk : 0 < k)
    (hG1 : ∀ T, Germ stubSeq T → ZeroOne (adjLaw k (w.cum .left 0) (w.cum .right 0)) T ∧
      ZeroOne (adjLaw k (w.total .right) (w.total .left)) T)
    (hG2 : ∀ G, Germ stubSeq G →
      chordal k w G = adjLaw k (w.cum .left 0) (w.cum .right 0) G)
    (hterm : ∀ (N : ℕ) (E : Set (Curve × Curve)), MeasurableSet E →
      (∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) →
      chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
        ∫⁻ c, inChart exchange (adjLaw k (w.total .right) (w.total .left))
          (Prod.mk (stubSeq N c) ⁻¹' E) ∂chordal k w) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  haveI : IsProbabilityMeasure (adjLaw k (w.total .right) (w.total .left)) :=
    StageLaw.isProbabilityMeasure_chordal hk (ordered_adjacent _ _)
  haveI : IsFiniteMeasure (inChart exchange (adjLaw k (w.total .right) (w.total .left))) := by
    unfold inChart; infer_instance
  exact n6_3_of_germs k w hG1 hG2 hterm

end Curves

end IGBlueprint.Lib.N6_3
