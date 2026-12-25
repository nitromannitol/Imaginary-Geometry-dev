import IGBlueprint.Lib.N14_2Slit
import MoT.S13MC
import MoT.S13OA
import MoT.S13OB

/-!
# 13.M, part D: positions on the outer bank of the pieces are positions on the bank of the ambient chain

"The left bank of `V` is the left bank of the pieces of `B`, plus contacts, which are null" (13.O in `V`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (Good shore)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {γ : ℝ} {q : RawChain (Dec hWin 1)} {f : CutData} {σ : Side}

theorem forget_isSome (q : RawChain (Dec hWin 1)) (i : ℕ) : (forget q i).isSome = (q i).isSome := by simp [forget, RawChain.map]

theorem forget_lab (q : RawChain (Dec hWin 1)) (i : ℕ) : lab (forget q) i = lab q i := by
  unfold lab forget RawChain.map; cases q i <;> rfl

theorem fieldAt_forget {i : ℕ} {l : ℝ} {h : HField} {c : _root_.Fin 1 → Curve} (e : q i = some (l, h, c)) : fieldAt (forget q) i = h := by
  simp [fieldAt, forget, RawChain.map, e]

/-- What is used of 13.O: the outer lengths are the ambient ones, and contacts are null. -/
structure OuterLen (γ : ℝ) (q : RawChain (Dec hWin 1)) (f : CutData) (σ : Side) : Prop where
  outer : ∀ m l' g, f.out m = some (l', g) → ∀ l h c, q (f.idx m) = some (l, h, c) →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ g σ B = qLen γ h (outerImage (f.piece m).F σ B)
  contact : ∀ i l h c, q i = some (l, h, c) → qLen γ h (c 0).realTrace = 0

/-- The outer ray in the charts of all entries. -/
structure Rays (f : CutData) (σ : Side) (G : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ m, (f.out m).isSome → ∀ x > 0, 0 < G m x
  mono : ∀ m, (f.out m).isSome → StrictMonoOn (G m) (Ioi 0)
  cont : ∀ m, (f.out m).isSome → ContinuousOn (G m) (Ioi 0)
  eq : ∀ m, (f.out m).isSome → ∀ x > 0, (f.piece m).F (realPt (σ.sign * x)) = realPt (σ.sign * G m x)

theorem Lists.rays (hd : Lists γ q σ f) : ∃ G, Rays f σ G := by
  have hG' : ∀ m, ∃ G : ℝ → ℝ, (f.out m).isSome → (∀ x > 0, 0 < G x) ∧ StrictMonoOn G (Ioi 0) ∧ ContinuousOn G (Ioi 0) ∧
      ∀ x > 0, (f.piece m).F (realPt (σ.sign * x)) = realPt (σ.sign * G x) := fun m => by
    by_cases hm : (f.out m).isSome
    · obtain ⟨-, -, c, -, hp, -⟩ := hd.entry hm
      obtain ⟨G, hG⟩ := S13O.outer_ray hp
      exact ⟨G, fun _ => hG⟩
    · exact ⟨id, fun h => (hm h).elim⟩
  choose G hG' using hG'
  exact ⟨G, fun m h => (hG' m h).1, fun m h => (hG' m h).2.1, fun m h => (hG' m h).2.2.1, fun m h => (hG' m h).2.2.2⟩

theorem sign_real_inj {a b : ℝ} (h : realPt (σ.sign * a) = realPt (σ.sign * b)) : a = b := by
  have := congrArg (fun z => σ.sign * z) (S13O.realPt_inj h)
  simpa only [S13O.sign_mul_self] using this

theorem Lists.time (hd : Lists γ q σ f) {m : ℕ} {x : ℝ} (hm : (f.out m).isSome) (hx : 0 < x) : (f.piece m).u σ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, c, -, hp, -⟩ := hd.entry hm
  have h1 := time_mem hp σ hx
  have h2 := piece_times hp σ
  exact ⟨h2.1.trans h1.1.le, h1.2.le.trans h2.2.2⟩

theorem Lists.run (hd : Lists γ q σ f) {G : ℕ → ℝ → ℝ} (hR : Rays f σ G) {m : ℕ} {x : ℝ} (hm : (f.out m).isSome) (hx : 0 < x) :
    (rayCurve σ).run ((f.piece m).u σ x) = realPt (σ.sign * G m x) := by
  obtain ⟨-, -, c, -, hp, -⟩ := hd.entry hm
  have := (hp.2 σ).2.2.2.2.2.2.2 x hx
  rw [S12E1.wall_out] at this
  rw [← this]; exact hR.eq m hm x hx

/-- Later times are farther points. -/
theorem Lists.far (hd : Lists γ q σ f) {G : ℕ → ℝ → ℝ} (hR : Rays f σ G) {m m' : ℕ} {x x' : ℝ} (hm : (f.out m).isSome) (hx : 0 < x)
    (hm' : (f.out m').isSome) (hx' : 0 < x') (h : (f.piece m).u σ x < (f.piece m').u σ x') : G m x < G m' x' := by
  have h1 := S12E1.ray_height σ (hd.time hm hx) (hd.time hm' hx') h
  simp only [Function.comp_apply, hd.run hR hm hx, hd.run hR hm' hx'] at h1
  have p1 := hR.pos m hm x hx
  have p2 := hR.pos m' hm' x' hx'
  have hsg := S13O.sign_mul_self σ
  rw [S12G.height_side (s := σ) (by rw [hsg]; exact p1.le) (by rw [hsg]; exact p2.le), hsg, hsg] at h1
  exact h1

/-- Entries which share a point of the ray are in the order of the ray. -/
theorem Lists.clash (hd : Lists γ q σ f) (hl : Labelled q) (hG : Chords q) {G : ℕ → ℝ → ℝ} (hR : Rays f σ G) {m₁ m₂ : ℕ} {y₁ y₂ : ℝ}
    (h1 : (f.out m₁).isSome) (h2 : (f.out m₂).isSome) (hy1 : 0 < y₁) (hy2 : 0 < y₂) (hi : f.idx m₁ = f.idx m₂)
    (hg : G m₁ y₁ ≤ G m₂ y₂) : ¬ lab f.out m₂ < lab f.out m₁ := by
  intro hlt
  rcases hd.tri hl hG h1 h2 with rfl | h | h
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (hd.lab_of_bef h1 h2 h)
  · rcases h.before (τ := σ) hd h2 h1 hy2 hy1 with h | h
    · rw [hi] at h; exact lt_irrefl _ h
    · exact not_lt.2 hg (hd.far hR h2 hy2 h1 hy1 h.2)

/-- The point `y` of the bank of bead `i`, off the chord, is in a piece. -/
theorem Lists.reach (hd : Lists γ q σ f) (hG : Chords q) {G : ℕ → ℝ → ℝ} (hR : Rays f σ G) {i : ℕ} {l : ℝ} {h : HField}
    {c : _root_.Fin 1 → Curve} (e : q i = some (l, h, c)) {y : ℝ} (hy : 0 < y) (hn : realPt (σ.sign * y) ∉ (c 0).trace) :
    ∃ m x, (f.out m).isSome ∧ 0 < x ∧ f.idx m = i ∧ G m x = y := by
  obtain ⟨v, hv, e₂⟩ : realPt (σ.sign * y) ∈ (rayCurve σ).run '' Ioo 0 1 := by
    rw [S12E1.ray_open]; exact ⟨_, by show 0 < σ.sign * _; rwa [S13O.sign_mul_self], rfl⟩
  obtain ⟨m₁, x, h1, hx, hi, ht⟩ := hd.at_ray hG e (Ioo_subset_Icc_self hv) (by rw [e₂]; exact hn)
  exact ⟨m₁, x, h1, hx, hi, sign_real_inj ((hd.run hR h1 hx).symm.trans ((congrArg _ ht).trans e₂))⟩

/-! ## The measure on all banks together -/

/-- The length on the bank `σ` of all beads. -/
def allBanks (γ : ℝ) (p : RawChain HField) (σ : Side) : Measure (ℕ × ℝ) :=
  Measure.sum fun j => (if (p j).isSome then bankLen γ (fieldAt p j) σ else 0).map (Prod.mk j)

theorem allBanks_slice {p : RawChain HField} {i : ℕ} (hi : (p i).isSome) {B : Set ℝ} (hB : MeasurableSet B) :
    allBanks γ p σ ({i} ×ˢ B) = bankLen γ (fieldAt p i) σ B := by
  have hm := (measurableSet_singleton i).prod hB
  rw [allBanks, Measure.sum_apply _ hm, tsum_eq_single i]
  · rw [Measure.map_apply measurable_prodMk_left hm, ite_eq_left hi]
    congr 1; ext z; simp
  · intro j hj
    rw [Measure.map_apply measurable_prodMk_left hm]
    have e : Prod.mk j ⁻¹' ({i} ×ˢ B) = (∅ : Set ℝ) := by ext z; simp [hj]
    rw [e, measure_empty]

/-- The points before the point `x` of bead `n`. -/
def upTo (p : RawChain HField) (n : ℕ) (x : ℝ) : Set (ℕ × ℝ) :=
  {z | 0 < z.2 ∧ (p z.1).isSome ∧ (lab p z.1 < lab p n ∨ z.1 = n ∧ z.2 ≤ x)}

theorem pos_allBanks {p : RawChain HField} {n : ℕ} (hn : (p n).isSome) (x : ℝ) : bankPos γ p σ n x = allBanks γ p σ (upTo p n x) := by
  have e : upTo p n x = (⋃ j, {z : ℕ × ℝ | z.1 = j ∧ 0 < z.2 ∧ (p j).isSome ∧ lab p j < lab p n}) ∪ {n} ×ˢ Ioc 0 x := by
    ext ⟨j, y⟩
    simp only [upTo, mem_ofPred_eq, mem_union, mem_iUnion, mem_prod, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3 | ⟨h3, h4⟩⟩
      · exact .inl ⟨j, rfl, h1, h2, h3⟩
      · exact .inr ⟨h3, h1, h4⟩
    · rintro (⟨_, rfl, h1, h2, h3⟩ | ⟨rfl, h1, h4⟩)
      · exact ⟨h1, h2, .inl h3⟩
      · exact ⟨h1, hn, .inr ⟨rfl, h4⟩⟩
  have hS : ∀ j, {z : ℕ × ℝ | z.1 = j ∧ 0 < z.2 ∧ (p j).isSome ∧ lab p j < lab p n} =
      if (p j).isSome ∧ lab p j < lab p n then {j} ×ˢ Ioi 0 else ∅ := fun j => by
    split_ifs with h
    · ext z; simp [h.1, h.2]
    · ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h' => h h'.2.2
  have hm : ∀ j, MeasurableSet {z : ℕ × ℝ | z.1 = j ∧ 0 < z.2 ∧ (p j).isSome ∧ lab p j < lab p n} := fun j => by
    rw [hS]; split_ifs
    exacts [(measurableSet_singleton _).prod measurableSet_Ioi, MeasurableSet.empty]
  rw [e, measure_union ?_ ((measurableSet_singleton _).prod measurableSet_Ioc), measure_iUnion ?_ hm, allBanks_slice hn measurableSet_Ioc,
    pos_eq]
  · congr 1
    refine tsum_congr fun j => ?_
    rw [hS]
    split_ifs with h
    · rw [allBanks_slice h.1 measurableSet_Ioi]
      unfold bankTotal bankLen
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_self]
    · exact measure_empty.symm
  · exact fun i j hij => disjoint_left.2 fun z h1 h2 => hij (h1.1.symm.trans h2.1)
  · refine disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨j, h3, -, -, h4⟩ := mem_iUnion.1 h1
    rw [← h3, show z.1 = n from h2.1] at h4
    exact lt_irrefl _ h4

end MoT.S13M
