import IGBlueprint.Lib.N79_1DlvThr
import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1DlmOrd
import IGBlueprint.Lib.N29_12FinStrip

/-!
# Node 79.1, line 2 of a grown cut: the gap of `J` and the gap of `I`

`between_of`: by `SideStep` a point between line 1 of `J` and its translate is read between line 1 of `I` and its translate (the converse is `lane_of`).
`gap_im`: the gap is bounded. `wall`: a point of the closed gap on any translate of line 1 is on line 1 or on the next translate.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint N79_1Rul N79_1Dlv Set Filter Topology
open IGBlueprint.Root79Tail (Grown Closes Xset closedStrip)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_deck_succ)
open IGBlueprint.Lib.N79_1RingEdge (τ)
open scoped Real Classical

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem deck_add (n : ℤ) (w : ℂ) : deck n w = w + n * τ := by
  unfold deck τ; simp [fullTurn]; ring

theorem deck_strip {I : AnnularCut} {w : ℂ} (n : ℤ) (h : w ∈ I.openStrip) : deck n w ∈ I.openStrip := by
  have : (deck n w).re = w.re := by simp [deck]
  exact ⟨this ▸ h.1, this ▸ h.2⟩

/-- One turn in `J` is one turn in `I`. -/
theorem turn (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ J.openStrip) (n : ℤ) : Φ (deck n w) = deck n (Φ w) := by
  rw [deck_add, deck_add]; exact Root79Pass.shift_one R.grown R.closes w hw n

theorem image_open (R : Rest I J A B C T Φ Φc) {U : Set ℂ} (hU : IsOpen U) (h : U ⊆ J.openStrip) : IsOpen (Φ '' U) :=
  Root79Line2.reads_image_open ⟨0, 0, 0⟩ R.grown.markI R.grown.markJ R.grown.reads hU h

theorem maps (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ J.openStrip) : Φ w ∈ I.openStrip := (R.grown.reads.2.1 w hw).1

/-- `SideStep` for the lower side. -/
theorem down_of (hS : SideStep) (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ J.openStrip) (h : w ∈ downSet (J.extendedLine C).pos) :
    Φ w ∈ downSet (I.extendedLine B).pos := by
  have pI := R.properI
  have pJ := R.properJ
  have side : ∀ v ∈ J.openStrip, v ∈ downSet (J.extendedLine C).pos → Φ v ∉ upSet (I.extendedLine B).pos := fun v hv hd hu =>
    Set.disjoint_left.1 pJ.sides.2.2.1 ((hS I J A B C T Φ Φc R v hv).2 hu) hd
  by_contra hn
  have on : Φ w ∈ range (I.extendedLine B).pos := N29_5Fin.mem_range_of_notMem pI (side w hw h) hn
  have o1 : IsOpen (Φ '' (J.openStrip ∩ downSet (J.extendedLine C).pos)) :=
    image_open R ((isOpen_Ioo.preimage Complex.continuous_re).inter pJ.sides.2.1) inter_subset_left
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := mem_closure_iff.1 ((pI.subset_closure_sides on).1) _ o1 ⟨w, ⟨hw, h⟩, rfl⟩
  exact side v hv.1 hv.2 hv'

/-- **The gap of `J` is read in the gap of `I`.** -/
theorem between_of (hS : SideStep) (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ J.openStrip) (hb : w ∈ J.gap C true) :
    Φ w ∈ I.gap B true := by
  have h1 : w ∈ (J.extendedLine C).above := hb.1
  have h2 : w ∈ downSet (deck 1 ∘ (J.extendedLine C).pos) := hb.2
  have ew : deck 1 (deck (-1) w) = w := by simp [deck]
  have h3 : deck (-1) w ∈ downSet (J.extendedLine C).pos := by
    have := (N29_5Fin.side_deck R.properJ 0 1 (deck (-1) w)).2
    rw [ew, zero_add, N29_5Fin.deck_zero_comp] at this
    exact this.1 h2
  have h4 := down_of hS R (deck_strip (-1) hw) h3
  refine ⟨(hS I J A B C T Φ Φc R w hw).1 h1, ?_⟩
  show Φ w ∈ downSet (deck 1 ∘ (I.extendedLine B).pos)
  have := (N29_5Fin.side_deck R.properI 0 1 (Φ (deck (-1) w))).2
  rw [← turn R (deck_strip (-1) hw), ew, zero_add, N29_5Fin.deck_zero_comp] at this
  exact this.2 h4

/-- Line 1 is below its next translate. -/
theorem below_one {G : Curve} (h : I.ordered (B, G)) : Below (I.extendedLine B).pos (deck 1 ∘ (I.extendedLine B).pos) := by
  obtain ⟨h1, h2, -⟩ := h.2.2 0
  have a : Below (deck 0 ∘ (I.extendedLine B).pos) (deck 0 ∘ (I.extendedLine G).pos) := ⟨h1.1, h1.2.1⟩
  have b : Below (deck 0 ∘ (I.extendedLine G).pos) (deck (0 + 1) ∘ (I.extendedLine B).pos) := ⟨h2.1, h2.2.1⟩
  have := a.trans b
  rwa [zero_add, N29_5Fin.deck_zero_comp] at this

theorem below_far {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) (m : ℤ) (k : ℕ) : Below (deck m ∘ f) (deck (m + k) ∘ f) := by
  induction k with
  | zero => simpa using Below.refl _
  | succ k ih =>
    have := ih.trans (below_deck_succ hf h (m + k))
    rwa [show m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- **Which translates touch the closed gap.** -/
theorem wall {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {z : ℂ} (h1 : z ∈ closure (upSet f)) (h2 : z ∈ closure (downSet (deck 1 ∘ f)))
    {n : ℤ} (hn : z ∈ range (deck n ∘ f)) : z ∈ range f ∨ z ∈ range (deck 1 ∘ f) := by
  have hs := (N29_2.properLine_deck hf n).subset_closure_sides hn
  rcases le_or_gt n 0 with hn0 | hn0
  · left
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 = n + (k : ℤ) := ⟨(-n).toNat, by omega⟩
    have h3 := below_far hf h n k
    rw [← hk, N29_5Fin.deck_zero_comp] at h3
    exact N29_12Fin.mem_line hf h1 (closure_mono h3.1 hs.2)
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 1 + (k : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have h3 := below_far hf h 1 k
    rw [← hk] at h3
    exact N29_12Fin.mem_line (N29_2.properLine_deck hf 1) (closure_mono h3.2 hs.1) h2

/-- **The gap is bounded.** -/
theorem gap_im {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (m : ℝ) : ∃ M : ℝ, ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ upSet f → w ∈ downSet g → |w.im| ≤ M := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound 0 m
  obtain ⟨K, hK⟩ := hg.exists_im_bound 0 m
  refine ⟨max H K, fun w hw h1 h2 => abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra hlt
    have : w ∈ downSet f := hf.mem_downSet_of_ray fun t ht => by
      rintro ⟨s, hs⟩
      have hr : (f s).re = w.re := by rw [hs]; simp
      have hi : (f s).im = w.im - t := by rw [hs]; simp
      have := (abs_lt.1 (hH s (hr ▸ hw))).1
      rw [hi] at this
      linarith [le_max_left H K, not_le.1 hlt]
    exact Set.disjoint_left.1 hf.sides.2.2.1 h1 this
  · by_contra hlt
    have : w ∈ upSet g := hg.mem_upSet_of_ray fun t ht => by
      rintro ⟨s, hs⟩
      have hr : (g s).re = w.re := by rw [hs]; simp
      have hi : (g s).im = w.im + t := by rw [hs]; simp
      have := (abs_lt.1 (hK s (hr ▸ hw))).2
      rw [hi] at this
      linarith [le_max_right H K, not_le.1 hlt]
    exact Set.disjoint_left.1 hg.sides.2.2.1 this h2

/-- **The disks of `J` are bounded.** -/
theorem disk_far (R : Rest I J A B C T Φ Φc) {D : Chamber} (hD : D ∈ J.disks C true) : pole ∉ closure D.U := by
  obtain ⟨M, hM⟩ := gap_im R.properJ (N29_2.properLine_deck R.properJ 1) J.modulus
  have K : IsCompact (Icc 0 J.modulus ×ℂ Icc (-M) M) := isCompact_Icc.reProdIm isCompact_Icc
  have h1 : D.U ⊆ pt '' (Icc 0 J.modulus ×ℂ Icc (-M) M) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := N79_1RulMov.disk_sub hD hx
    obtain ⟨w', hw', e⟩ := hD.2.2.1 hx
    obtain rfl : w' = w := OnePoint.coe_injective e
    have hr : w'.re ∈ Icc 0 J.modulus := ⟨hw.1.le, hw.2.le⟩
    exact ⟨w', ⟨hr, abs_le.1 (hM w' hr hw'.1 hw'.2)⟩, rfl⟩
  intro h
  obtain ⟨w, -, e⟩ := closure_minimal h1 (K.image OnePoint.continuous_coe).isClosed h
  exact OnePoint.coe_ne_infty w e

end IGBlueprint.Lib.N79_1Dmf
