import MoT.Anc_6_2Def
import MoT.S05M6A
import MoT.S06O4C

/-!
# Piece 9b2a, part C: a pin in the exterior, chosen from the geometry

`F ω` is a random chart of the strip in the half-plane or the disk, known from `𝒟`. The open exterior of the right half-strip is then a known random
window (`meas_ext`). From one fixed list of tests of mass one, `unitTest i`, take the first with support in the exterior, and add to the field `g` the
constant `pinC` for which it is zero on this test. For the pinned field, what is observed is known from the field on the exterior modulo
constants: this is the hypothesis `hpin` of Lemma 6.2 (`pinned`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc6 S05M6

/-! ## Tests of mass one -/

theorem exists_unitTest (z : ℂ) (n : ℕ) :
    ∃ b : PlaneTest, ∫ w, b w = 1 ∧ tsupport b ⊆ Metric.closedBall z (1 / ((n : ℝ) + 1)) := by
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let f : ContDiffBump z := ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, by linarith⟩
  refine ⟨⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, subset_univ _⟩, f.integral_normed, ?_⟩
  exact (f.tsupport_normed_eq (μ := volume)).subset

/-- A fixed list of tests of mass one, with supports in small balls everywhere. -/
def unitTest (i : ℕ) : PlaneTest := (exists_unitTest (TopologicalSpace.denseSeq ℂ i.unpair.1) i.unpair.2).choose

theorem unitTest_int (i : ℕ) : ∫ w, unitTest i w = 1 :=
  (exists_unitTest (TopologicalSpace.denseSeq ℂ i.unpair.1) i.unpair.2).choose_spec.1

theorem exists_unitTest_in {V : Window} (hV : (points V).Nonempty) : ∃ i, tsupport (unitTest i) ⊆ points V := by
  obtain ⟨w, hw⟩ := hV
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 V.isOpen w hw
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w (half_pos hε)
  refine ⟨Nat.pair m n, fun x hx => hb ?_⟩
  have h1 := (exists_unitTest (TopologicalSpace.denseSeq ℂ (Nat.pair m n).unpair.1) (Nat.pair m n).unpair.2).choose_spec.2 hx
  rw [Nat.unpair_pair, Metric.mem_closedBall] at h1
  rw [Metric.mem_ball]
  calc dist x w ≤ dist x (TopologicalSpace.denseSeq ℂ m) + dist (TopologicalSpace.denseSeq ℂ m) w := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm _ w]; exact add_lt_add_of_le_of_lt (h1.trans hn.le) hm
    _ = ε := by ring

/-! ## The random window -/

instance : Nonempty (points rightStrip) := ⟨⟨1 + (π / 2 : ℝ) * Complex.I, S06O4.right_iff.2 (by
  simp; exact Real.pi_pos)⟩⟩

theorem right_sub : points rightStrip ⊆ points quantumStrip := S06O4.right_sub

/-- A dense sequence of points of the right half-strip. -/
def rq (n : ℕ) : ℂ := (TopologicalSpace.denseSeq (points rightStrip) n : ℂ)

theorem rq_mem (n : ℕ) : rq n ∈ points quantumStrip := right_sub (TopologicalSpace.denseSeq (points rightStrip) n).2

theorem ext_le (D : Anc6.Frame) (f : ℂ → ℂ) : exterior D f ≤ D.win := fun _ hz => (interior_subset hz).1

theorem sub_ext_iff {D : Anc6.Frame} {f : ℂ → ℂ} (hf : Conf f quantumStrip D.win) {U : Set ℂ} (hU : IsOpen U) :
    U ⊆ points (exterior D f) ↔ U ⊆ points D.win ∧ ∀ n, f (rq n) ∉ U := by
  constructor
  · refine fun h => ⟨h.trans (ext_le D f), fun n hn => (interior_subset (h hn)).2 (subset_closure ⟨_, ?_, rfl⟩)⟩
    exact (TopologicalSpace.denseSeq (points rightStrip) n).2
  · rintro ⟨h1, h2⟩
    refine interior_maximal (fun x hx => ⟨h1 hx, fun hc => ?_⟩) hU
    obtain ⟨_, hy, z, hz, rfl⟩ := mem_closure_iff.1 hc U hU hx
    have hcont : Continuous fun w : points rightStrip => f w :=
      continuousOn_iff_continuous_domRestrict.1 (hf.diff.continuousOn.mono right_sub)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (points rightStrip)).exists_mem_open (hU.preimage hcont) ⟨⟨z, hz⟩, hy⟩
    exact h2 n hn

/-- The exterior is not empty: it contains the image of the left half-strip. -/
theorem ext_nonempty {D : Anc6.Frame} {f : ℂ → ℂ} (hf : Conf f quantumStrip D.win) : (points (exterior D f)).Nonempty := by
  let L : Set ℂ := {z | z ∈ points quantumStrip ∧ z.re < 0}
  have hL : IsOpen L := quantumStrip.isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
  have ho : IsOpen (f '' L) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hd : HasStrictDerivAt f (deriv f z) z :=
      ((hf.diff.analyticAt (quantumStrip.isOpen.mem_nhds hz.1)).hasStrictFDerivAt).hasStrictDerivAt
    rw [← hd.map_nhds_eq (hf.deriv_ne hz.1)]
    exact image_mem_map (hL.mem_nhds hz)
  have hz : (-1 + (π / 2 : ℝ) * Complex.I : ℂ) ∈ L :=
    ⟨S06O2.mem_strip.2 (by simp; exact Real.pi_pos), by simp⟩
  refine ⟨_, (sub_ext_iff hf ho).2 ⟨?_, fun n => ?_⟩ ⟨_, hz, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hf.maps hz.1
  · rintro ⟨z, hz, e⟩
    rw [hf.inj hz.1 (rq_mem n) e] at hz
    exact lt_asymm hz.2 (S06O4.right_iff.1 (TopologicalSpace.denseSeq (points rightStrip) n).2).2

section Known

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : Anc6.Frame} {F : Ω → ℂ → ℂ}

theorem meas_ext (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) :
    Measurable[S05M6.star 𝒟 P] fun ω => exterior D (F ω) := by
  refine @measurable_generateFrom _ _ (S05M6.star 𝒟 P) _ _ ?_
  rintro _ ⟨U, hU, rfl⟩
  refine ⟨{ω | ¬ (U ⊆ points D.win ∧ ∀ n, F ω (rq n) ∉ U)}, ?_, ?_⟩
  · have h : MeasurableSet[𝒟] {ω | ∀ n, F ω (rq n) ∉ U} := by
      simp only [ofPred_forall]
      exact .iInter fun n => ((hF _ (rq_mem n)) hU.measurableSet).compl
    exact (MeasurableSet.inter (MeasurableSet.const _) h).compl
  · filter_upwards [hc] with ω hω
    refine propext ?_
    show (U \ points (exterior D (F ω))).Nonempty ↔ ¬ (U ⊆ points D.win ∧ ∀ n, F ω (rq n) ∉ U)
    rw [← sub_ext_iff hω hU, sdiff_nonempty]

/-! ## The pin -/

/-- The supports in the exterior. -/
def InExt (D : Anc6.Frame) (f : ℂ → ℂ) (i : ℕ) : Prop := tsupport (unitTest i) ⊆ points (exterior D f)

theorem idx_ex (D : Anc6.Frame) (f : ℂ → ℂ) : ∃ i, InExt D f i ∨ ∀ j, ¬ InExt D f j := by
  by_cases h : ∃ i, InExt D f i
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The number of the first test with support in the exterior. -/
def idx (D : Anc6.Frame) (f : ℂ → ℂ) : ℕ := Nat.find (idx_ex D f)

theorem idx_spec {f : ℂ → ℂ} (hf : Conf f quantumStrip D.win) : InExt D f (idx D f) := by
  rcases Nat.find_spec (idx_ex D f) with h | h
  · exact h
  · obtain ⟨i, hi⟩ := exists_unitTest_in (ext_nonempty hf); exact absurd hi (h i)

theorem meas_idx (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) :
    Measurable[S05M6.star 𝒟 P] fun ω => idx D (F ω) := by
  have h1 : ∀ i, MeasurableSet[S05M6.star 𝒟 P] {ω | InExt D (F ω) i} := fun i =>
    (meas_ext hF hc) (Lib.N2_3.measurableSet_subset_window (unitTest i).hasCompactSupport)
  refine @measurable_find _ (S05M6.star 𝒟 P) _ _ (fun ω => idx_ex D (F ω)) fun k => ?_
  have h2 : MeasurableSet[S05M6.star 𝒟 P] {ω | ∀ j, ¬ InExt D (F ω) j} := by
    simp only [ofPred_forall]
    exact .iInter fun j => (h1 j).compl
  exact (h1 k).union h2

/-- The constant which makes the field zero on the chosen test. -/
def pinC (D : Anc6.Frame) (f : ℂ → ℂ) (h : Fld D.win) : ℝ := -h (asTest D.win (unitTest (idx D f)))

theorem meas_at {α : Type} [MeasurableSpace α] {f : ℕ → α → ℝ} (hf : ∀ i, Measurable (f i)) {N : α → ℕ} (hN : Measurable N) :
    Measurable fun a => f (N a) a :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × α => f p.1 p.2) hf).comp (hN.prodMk measurable_id)

theorem meas_ite {α : Type} [MeasurableSpace α] {p : α → Prop} (hp : MeasurableSet {a | p a}) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a => if p a then f a else 0 := Measurable.ite hp hf measurable_const

theorem aemeasurable_pinC (h𝒟 : 𝒟 ≤ mΩ) (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z)
    (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) {g : Ω → Fld D.win} (hg : AEMeasurable g P) :
    AEMeasurable (fun ω => pinC D (F ω) (g ω)) P := by
  have h1 := (knownBy_of_star (meas_idx hF hc)).aemeasurable h𝒟
  have h2 : Measurable fun p : Fld D.win × ℕ => -p.1 (asTest D.win (unitTest p.2)) :=
    meas_at (f := fun i (p : Fld D.win × ℕ) => -p.1 (asTest D.win (unitTest i)))
      (fun i => ((S03F1.measurable_eval _).comp measurable_fst).neg) measurable_snd
  exact h2.comp_aemeasurable (hg.prodMk h1)

theorem read_eq {f : ℂ → ℂ} (h : Fld D.win) {φ : PlaneTest} (hφ : tsupport φ ⊆ points (exterior D f)) :
    (⟨exterior D f, restrictField (exterior D f) h⟩ : Patch).read φ = h (asTest D.win φ) := by
  unfold Patch.read
  rw [ite_eq_left hφ, Lib.N2_3R.restrictField_apply (ext_le D f)]
  congr 1
  refine DFunLike.ext' ?_
  have e : ⇑(asTest (exterior D f) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφ
  rw [Lib.N2_3.coe_asTest φ (hφ.trans (ext_le D f)), Lib.N2_3.coe_asTest _ (by rw [e]; exact hφ.trans (ext_le D f)), e]

/-- **The additive constant is fixed from the exterior**: the hypothesis `hpin` of Lemma 6.2 for the pinned field. -/
theorem pinned (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z)
    (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) (g : Ω → Fld D.win) :
    let h : Ω → Fld D.win := fun ω => shift (g ω) (pinC D (F ω) (g ω))
    ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) A := by
  intro h
  have h1 : 𝒟 ≤ (seenMod 𝒟 D F h) := le_sup_left
  have h2 : S05M6.star 𝒟 P ≤ S05M6.star (seenMod 𝒟 D F h) P := fun s ⟨t, ht, e⟩ => ⟨t, h1 _ ht, e⟩
  have hext : Measurable[S05M6.star (seenMod 𝒟 D F h) P] fun ω => exterior D (F ω) := (meas_ext hF hc).mono h2 le_rfl
  have hidx : Measurable[S05M6.star (seenMod 𝒟 D F h) P] fun ω => idx D (F ω) := (meas_idx hF hc).mono h2 le_rfl
  have hzero : ∀ φ : PlaneTest, ∫ z, φ z = 0 → Measurable[S05M6.star (seenMod 𝒟 D F h) P] fun ω => (seenPatch D F h ω).read φ := fun φ hφ => by
    have h3 : MeasurableSpace.comap (fun ω => (seenPatch D F h ω).read φ) inferInstance ≤ (seenMod 𝒟 D F h) :=
      (le_iSup (fun φ : {φ : PlaneTest // ∫ z, φ z = 0} =>
        MeasurableSpace.comap (fun ω => (seenPatch D F h ω).read φ.1) inferInstance) ⟨φ, hφ⟩).trans le_sup_right
    exact (measurable_iff_comap_le.2 h3).mono le_star le_rfl
  have hread : ∀ φ : PlaneTest, Measurable[S05M6.star (seenMod 𝒟 D F h) P] fun ω => (seenPatch D F h ω).read φ := fun φ => by
    let φ' : ℕ → PlaneTest := fun i => φ - (∫ z, φ z) • unitTest i
    have h0 : ∀ i, ∫ z, φ' i z = 0 := fun i => by
      have e : ∀ z, φ' i z = φ z - (∫ z, φ z) * unitTest i z := fun z => rfl
      simp only [e]
      rw [integral_sub, integral_const_mul, unitTest_int, mul_one, sub_self]
      · exact φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      · exact ((unitTest i).continuous.integrable_of_hasCompactSupport (unitTest i).hasCompactSupport).const_mul _
    have h4 : Measurable[S05M6.star (seenMod 𝒟 D F h) P] fun ω => (seenPatch D F h ω).read (φ' (idx D (F ω))) :=
      @meas_at Ω (S05M6.star (seenMod 𝒟 D F h) P) (fun i ω => (seenPatch D F h ω).read (φ' i)) (fun i => hzero _ (h0 i)) _ hidx
    have h5 : Measurable[S05M6.star (seenMod 𝒟 D F h) P] fun ω => if tsupport φ ⊆ points (exterior D (F ω)) then
        (seenPatch D F h ω).read (φ' (idx D (F ω))) else 0 :=
      @meas_ite Ω (S05M6.star (seenMod 𝒟 D F h) P) _ (hext (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport)) _ h4
    refine KnownBy.star ((knownBy_of_star h5).congr ?_)
    filter_upwards [hc] with ω hω
    show _ = (⟨exterior D (F ω), restrictField (exterior D (F ω)) (h ω)⟩ : Patch).read φ
    by_cases hφ : tsupport φ ⊆ points (exterior D (F ω))
    · have hi := idx_spec hω
      set i := idx D (F ω) with hi'
      have hφ' : tsupport (φ' i) ⊆ points (exterior D (F ω)) := by
        refine (tsupport_sub (⇑φ) fun z => (∫ z, φ z) * unitTest i z).trans (union_subset hφ ?_)
        exact (tsupport_mul_subset_right (f := fun _ => ∫ z, φ z)).trans hi
      rw [ite_eq_left hφ]
      show (⟨exterior D (F ω), restrictField (exterior D (F ω)) (h ω)⟩ : Patch).read (φ' i) = _
      rw [read_eq _ hφ', read_eq _ hφ]
      have hle := ext_le D (F ω)
      have e : asTest D.win (φ' i) = asTest D.win φ - (∫ z, φ z) • asTest D.win (unitTest i) := by
        refine DFunLike.ext _ _ fun z => ?_
        have e1 := congrFun (Lib.N2_3.coe_asTest _ (hφ'.trans hle)) z
        have e2 := congrFun (Lib.N2_3.coe_asTest _ (hφ.trans hle)) z
        have e3 := congrFun (Lib.N2_3.coe_asTest _ (hi.trans hle)) z
        rw [e1]
        show φ z - (∫ z, φ z) * unitTest i z = asTest D.win φ z - (∫ z, φ z) * asTest D.win (unitTest i) z
        rw [e2, e3]
      have hpin : h ω (asTest D.win (unitTest i)) = 0 := by
        show shift (g ω) (pinC D (F ω) (g ω)) _ = 0
        rw [S03F1.shift_eval, Lib.N2_3.coe_asTest _ (hi.trans hle), unitTest_int, pinC, ← hi']; ring
      rw [e, map_sub, map_smul, hpin, smul_zero, sub_zero]
    · rw [ite_eq_right hφ]
      unfold Patch.read; rw [ite_eq_right hφ]
  have hpatch : Measurable[S05M6.star (seenMod 𝒟 D F h) P] (seenPatch D F h) :=
    (@Lib.N2_3.measurable_patch_iff Ω (S05M6.star (seenMod 𝒟 D F h) P) _).2 ⟨hext, hread⟩
  intro A hA
  have h3 : seen 𝒟 D F h ≤ S05M6.star (seenMod 𝒟 D F h) P := sup_le (h1.trans le_star) (measurable_iff_comap_le.1 hpatch)
  obtain ⟨B, hB, e⟩ := h3 _ hA
  exact ⟨B, hB, e.mono fun ω hω => Iff.of_eq hω⟩

end Known

end MoT.S09B2A
