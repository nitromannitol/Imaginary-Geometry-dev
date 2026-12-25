import MoTWeld.BeadChoice
import MoTWeld.LabelledLaw

/-!
# The chosen beads have all properties used for the seam

Let `r` be a labelled wedge and `d` a list of the components of the slit plane with the same ordered beads. Then the chosen sequence satisfies
`SeamSample`, its fields are centered, and its labelled fields are the configuration `config`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Labelled

open MoT.Anc MoT.S16C3B

/-- What the ordered beads of the wedge say about the entries of a list. -/
theorem entries {γ W : ℝ} {r r' : RawChain HField} (N : Nice γ W r) (S : SameBeads γ r r') :
    (∀ m, (r' m).isSome → 0 < reads γ W r' m) ∧
    (∀ m m', (r' m).isSome → (r' m').isSome → (reads γ W r' m < reads γ W r' m' ↔ lab r' m < lab r' m')) ∧
    ∀ m, (r' m).isSome → ∃ (a : ℝ) (f : HField), 0 < a ∧ Good γ f ∧ fieldAt r' m = chg γ hWin (mulChart a) f := by
  obtain ⟨e, h1, h2⟩ := S
  have key : ∀ m, (r' m).isSome → ∃ i : {i // (r i).isSome}, (e i : ℕ) = m ∧ reads γ W r' m = lab r i := fun m hm => by
    refine ⟨e.symm ⟨m, hm⟩, by simp, ?_⟩
    have h3 := reads_same N.good h1 h2 W (e.symm ⟨m, hm⟩)
    rw [Equiv.apply_symm_apply] at h3
    rw [← N.reads _ (e.symm ⟨m, hm⟩).2]
    exact h3
  refine ⟨fun m hm => ?_, fun m m' hm hm' => ?_, fun m hm => ?_⟩
  · obtain ⟨i, -, h3⟩ := key m hm
    rw [h3]; exact N.pos i i.2
  · obtain ⟨i, h3, h4⟩ := key m hm
    obtain ⟨j, h5, h6⟩ := key m' hm'
    rw [h4, h6, h2 i j, h3, h5]
  · obtain ⟨i, h3, -⟩ := key m hm
    obtain ⟨a, ha, h4⟩ := h1 i
    rw [h3] at h4
    exact ⟨a, _, ha, N.good i i.2, h4⟩

/-- The field of an entry is the field of the plane, read in the chart of its piece. -/
theorem field_of {γ : ℝ} {h : PlaneField} {c : Curve} {d : CutData} (hd : IsSlitCut γ (h, fun _ => c) d) {m : ℕ} (hm : (d.out m).isSome) :
    fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h := by
  obtain ⟨⟨l, g⟩, hx⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', h1, -, h2⟩ := hd.1 m l g hx
  obtain ⟨-, h3⟩ := S13C0.single_eq h1
  obtain ⟨rfl, -⟩ := Prod.mk.inj h3
  rw [fieldAt_eq hx, h2]

theorem pick_bij {r : RawChain HField} (hr : {m | (r m).isSome}.Infinite) : BijOn (pick r) univ {m | (r m).isSome} := by
  refine ⟨fun n _ => Nat.nth_mem_of_infinite hr n, (Nat.nth_injective hr).injOn, fun m hm => ?_⟩
  have := Nat.range_nth_of_infinite hr
  obtain ⟨n, hn⟩ : m ∈ range (Nat.nth fun m => (r m).isSome = true) := by rw [this]; exact hm
  exact ⟨n, mem_univ _, hn⟩

variable {γ W : ℝ} {h : PlaneField} {c : Curve} {d : CutData} {r : RawChain HField}

theorem seamSample (hR : Rng γ W) (hd : IsSlitCut γ (h, fun _ => c) d) (geo : Sk16.SlitGeometry c d) (len : Sk16.SlitLengths γ d)
    (sh : shoreLen γ d .left = shoreLen γ d .right) (ends : ∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1)
    (inf : {m | (d.out m).isSome}.Infinite) (N : Nice γ W r) (S : SameBeads γ r d.out) :
    SeamSample γ (h, fun _ => c) d (pick d.out) (fun n => cent γ d.out (pick d.out n)) (fun n => fac γ W * reads γ W d.out (pick d.out n)) := by
  obtain ⟨e1, e2, e3⟩ := entries N S
  have po : ∀ n, (d.out (pick d.out n)).isSome := fun n => Nat.nth_mem_of_infinite inf n
  have hf := fac_pos hR
  refine ⟨hd, geo, ?_, ?_, len, sh, ends, pick_bij inf, fun n => mul_pos hf (e1 _ (po n)), fun n k => ?_, fun n s => ?_, fun n s => ?_⟩
  · exact ((geo.ends 0 unitInterval.zero_mem).1).2 rfl
  · exact ((geo.ends 1 unitInterval.one_mem).2).2 rfl
  · rw [mul_lt_mul_iff_right₀ hf]
    exact e2 _ _ (po n) (po k)
  · obtain ⟨a, f, ha, G, h1⟩ := e3 _ (po n)
    have h2 := read_dil G ha (cent γ d.out (pick d.out n)) s
    rw [← h1, ← slitBead_field (field_of hd (po n))] at h2
    exact h2
  · obtain ⟨a, f, ha, G, h1⟩ := e3 _ (po n)
    rw [h1, total_dil G.len ha]
    exact G.fin s

theorem centered (hd : IsSlitCut γ (h, fun _ => c) d) (inf : {m | (d.out m).isSome}.Infinite) (N : Nice γ W r) (S : SameBeads γ r d.out)
    (n : ℕ) : centeredStrip γ (choice γ W d h n).2.field := by
  have po : (d.out (pick d.out n)).isSome := Nat.nth_mem_of_infinite inf n
  obtain ⟨a, f, ha, G, h1⟩ := (entries N S).2.2 _ po
  have h2 := centered_dil G ha
  rw [← h1, ← slitBead_center (field_of hd po)] at h2
  exact h2

theorem points_choice (hd : IsSlitCut γ (h, fun _ => c) d) (inf : {m | (d.out m).isSome}.Infinite) :
    points₇₆ (choice γ W d h) = config γ W d.out := by
  have po : ∀ n, (d.out (pick d.out n)).isSome := fun n => Nat.nth_mem_of_infinite inf n
  let e : ℕ ≃ {m // (d.out m).isSome} := Equiv.ofBijective (fun n => ⟨pick d.out n, po n⟩)
    ⟨fun n k hnk => (pick_bij inf).injOn (mem_univ _) (mem_univ _) (congrArg Subtype.val hnk), fun ⟨m, hm⟩ => by
      obtain ⟨n, -, hn⟩ := (pick_bij inf).surjOn hm
      exact ⟨n, Subtype.ext hn⟩⟩
  ext A hA
  rw [config_apply γ W _ hA, ← e.tsum_eq]
  unfold points₇₆
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun n => ?_
  rw [Measure.dirac_apply' _ hA]
  have : ((choice γ W d h n).1, (choice γ W d h n).2.field) = mark γ W d.out (e n) :=
    Prod.ext rfl (slitBead_center (field_of hd (po n)))
  rw [this]

end MoT.Weld.Labelled
