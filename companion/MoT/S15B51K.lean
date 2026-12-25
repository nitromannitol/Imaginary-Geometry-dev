import MoT.S15B51H
import MoT.S15B51I
import MoT.S15B51J

/-!
# Piece 15.B4, J: neighbouring sectors match (`matching`)

Along the ray `j` the lengths read in the two sectors next to it are the lengths read in the two sides of this ray alone, and these match by 15.B1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open MoT.Anc MoT.Sk13 MoT.S13M
open MoT.S13F (pos pos_mem)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ}

/-- The lists of the pieces exist. -/
theorem lists_exist (hγ : γ ∈ Ioo 0 2) {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {W : ℝ} {ρ : Measure (RawChain HField)} (h : Rep γ W ρ) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r := by
  have := h.prob
  have := prob_fanLaw hγ hw
  filter_upwards [ae_forget h.reg, S13S2.ae_decorate (S13C1.walls_geometry hγ w hw)] with r h1 h2
  exact Classical.skolem.1 fun i => (S13C0.sector_chain (S13S2.labelled_forget h1.labels) i fun j l h c e => (h2 j l h c e).1 i).1

/-- The middle one of three sectors, along both rays. -/
theorem mid_sub (hγ : γ ∈ Ioo 0 2) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} (h : Rep γ (x + y + z) ρ) :
    ∀ᵐ r ∂fan3 γ x y z ρ, ∀ d : CutData, d.Of γ half (walls 1) r →
      (∃ e : CutData, e.Of γ half (walls 1) (keep 0 r) ∧ ∀ i t v, At γ d .left i t v → At γ e .left i t v) ∧
      ∃ e : CutData, e.Of γ half (walls 0) (keep 1 r) ∧ ∀ i t v, At γ d .right i t v → At γ e .right i t v := by
  have pρ := h.prob
  have hp := pos3 hx hy hz
  have pw := prob_fanLaw hγ hp
  have hρ : Rep γ (∑ i, (![x, y, z] : Fin 3 → ℝ) i) ρ := by rwa [S13S2.sum3]
  have h0 := S13S2.pos_zero (x := x) (y := y) (z := z)
  have h1 := S13S2.pos_one (x := x) (y := y) (z := z)
  have hR := inner_good hγ hp (s := .right) (j := 0) (j' := 1) (by show pos _ 0 < pos _ 1; rw [h0, h1]; linarith) hy hz
    (by show pos _ 1 - pos _ 0 = y; rw [h0, h1]; ring) (by show ∑ i, _ - pos _ 0 = y + z; rw [h0, S13S2.sum3]; ring) hρ
  have hL := inner_good hγ hp (s := .left) (j := 1) (j' := 0) (by show pos _ 0 < pos _ 1; rw [h0, h1]; linarith) hx hy h0 h1 hρ
  have hS := S13S1.sectors_of_sector hγ hx hy hz (h.reg.mono fun _ h => h.labels)
  have hG := S13S2.ae_decorate (ρ := ρ) (S13C1.fan_good hγ _ hp)
  filter_upwards [hR, hL, hS, hG, lists_exist hγ hp hρ] with r hR hL hS hG hex
  obtain ⟨d₀, hd₀⟩ := hex
  intro d hd
  have hd' : ∀ i, (Function.update d₀ 1 d i).Of γ half (walls i) r := fun i => by
    by_cases hi : i = 1
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; exact hd₀ i
  obtain ⟨hS1, hS2⟩ := hS _ hd'
  constructor
  · obtain ⟨e, he, hl, hQ⟩ := hR
    obtain ⟨f, hf⟩ := hS1 e he
    exact ⟨e, he, nest_sub (s := .right) (j := 0) (fun c => by simp [walls, Side.select, Side.opp]) (fun i l h c e => (hG i l h c e).1 0) he hl hQ hf hd
      (by simp [Side.select, Side.opp])⟩
  · obtain ⟨e, he, hl, hQ⟩ := hL
    obtain ⟨f, hf⟩ := hS2 e he
    exact ⟨e, he, nest_sub (s := .left) (j := 1) (fun c => by simp [walls, Side.select, Side.opp]) (fun i l h c e => (hG i l h c e).1 1) he hl hQ hf hd
      (by simp [Side.select, Side.opp])⟩

/-- Two readings which are parts of matched readings are matched. -/
theorem matched_sub {a e d d' : CutData} (h : Matched γ a .right e .left) (h1 : ∀ i t v, At γ d .right i t v → At γ a .right i t v)
    (h2 : ∀ i t v, At γ d' .left i t v → At γ e .left i t v) : Matched γ d .right d' .left := by
  obtain ⟨k1, k2, k3⟩ := matched_iff.1 h
  refine matched_iff.2 ⟨fun m x hm hx => ?_, fun m x hm hx => ?_, fun i t v i' t' v' ha hb => k3 _ _ _ _ _ _ (h1 _ _ _ ha) (h2 _ _ _ hb)⟩
  · obtain ⟨m', x', hm', hx', -, -, e'⟩ := h1 _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩
    exact e' ▸ k1 m' x' hm' hx'
  · obtain ⟨m', x', hm', hx', -, -, e'⟩ := h2 _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩
    exact e' ▸ k2 m' x' hm' hx'

section Rays

variable {n : ℕ} {w : Fin (n + 1) → ℝ} {ρ : Measure (RawChain HField)}

theorem pair_sub (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) {j j' : Fin n} (hj : j'.1 = j.1 + 1) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∀ d : CutData, d.Of γ half (walls j'.castSucc) r →
      (∃ e : CutData, e.Of γ half (walls 1) (keep j r) ∧ ∀ i t v, At γ d .left i t v → At γ e .left i t v) ∧
      ∃ e : CutData, e.Of γ half (walls 0) (keep j' r) ∧ ∀ i t v, At γ d .right i t v → At γ e .right i t v := by
  have pρ := h.prob
  have h1 := mid_sub hγ (pos_mem hw j).1 (hw j'.castSucc) (sub_pos.2 (pos_mem hw j').2) (by rwa [pair_sum hj])
  rw [← pair_law hγ hw hj] at h1
  filter_upwards [ae_of_ae_map (measurable_restr _).aemeasurable h1] with r h2 d hd
  have := h2 d ((of_restr _ _ _ (pair_walls hj) r d).2 hd)
  rwa [pair_keep0, pair_keep1] at this

/-- The sector right of the ray `j`. -/
theorem right_sub (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) (j : Fin n) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∀ d : CutData, d.Of γ half (walls j.succ) r →
      ∃ e : CutData, e.Of γ half (walls 1) (keep j r) ∧ ∀ i t v, At γ d .left i t v → At γ e .left i t v := by
  by_cases hj : j.1 + 1 < n
  · have e : j.succ = (⟨j.1 + 1, hj⟩ : Fin n).castSucc := Fin.ext (by simp)
    rw [e]
    exact (pair_sub hγ hw h (j := j) (j' := ⟨j.1 + 1, hj⟩) rfl).mono fun r h d hd => (h d hd).1
  · have hj' : j.1 + 1 = n := by have := j.2; omega
    have e : j.succ = Fin.last n := Fin.ext (by simp [hj'])
    rw [e]
    exact .of_forall fun r d hd => ⟨d, (of_restr _ _ _ (last_walls hj') r d).2 hd, fun _ _ _ h => h⟩

/-- The sector left of the ray `j`. -/
theorem left_sub (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) (j : Fin n) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∀ d : CutData, d.Of γ half (walls j.castSucc) r →
      ∃ e : CutData, e.Of γ half (walls 0) (keep j r) ∧ ∀ i t v, At γ d .right i t v → At γ e .right i t v := by
  by_cases hj : j.1 = 0
  · have e : j.castSucc = 0 := Fin.ext (by simp [hj])
    rw [e]
    exact .of_forall fun r d hd => ⟨d, (of_restr _ _ _ (first_walls hj) r d).2 hd, fun _ _ _ h => h⟩
  · exact (pair_sub hγ hw h (j := ⟨j.1 - 1, by omega⟩) (j' := j) (by simp; omega)).mono fun r h d hd => (h d hd).2

/-- **Neighbouring sectors match** (clause 2 of 15.B4). -/
theorem matching (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
      ∀ i : Fin n, Matched γ (d i.castSucc) .right (d i.succ) .left := by
  have pρ := h.prob
  have hF : ∀ j : Fin n, ∀ᵐ r ∂decorate ρ (fanLaw γ w), Fine γ (keep j r) := fun j => by
    have hx := pos_mem hw j
    have h1 := fine_law hγ hx.1 (sub_pos.2 hx.2) (by rwa [add_sub_cancel])
    rw [← keep_law hγ hw] at h1
    exact ae_of_ae_map (measurable_keep j).aemeasurable h1
  filter_upwards [ae_all_iff.2 hF, ae_all_iff.2 (right_sub hγ hw h), ae_all_iff.2 (left_sub hγ hw h)] with r h1 h2 h3 d hd j
  obtain ⟨e, he, he'⟩ := h2 j _ (hd _)
  obtain ⟨a, ha, ha'⟩ := h3 j _ (hd _)
  have hc : IsCut γ (keep j r) fun s => s.select a e := fun s => by cases s <;> assumption
  exact matched_sub ((h1 j).2 _ hc).seam ha' he'

end Rays

/-- **15.B4** (Theorem 15.4 with several rays). -/
theorem text_fan : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i),
    let P := rawDecorated γ (∑ i, w i) (fanLaw γ w)
    HasLawOn P (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) ∧
    (∀ᵐ r ∂P, (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i : Fin n, Matched γ (d i.castSucc) .right (d i.succ) .left) ∧
    Recovers P (fun r i => sector γ i r) (beads γ) := by
  intro γ hγ n w hw P
  have hW := sum_pos' hw
  have hr := rep_wedge hγ hW
  obtain ⟨F, hF, hFa⟩ := recover hγ hw
  have hs : HasLawOn P (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) :=
    sectors_transfer hγ hw hW hr hr (sectors_law hγ hw)
  exact ⟨hs, (lists_exist hγ hw hr).and (matching hγ hw hr), hs.1, F, hF, hFa⟩

end MoT.S15B51
