import IGBlueprint.Lib.N79_1FedPdsOrd

/-!
# `StayEdge` of node 79.1: a common arc which ends at a real point

`TipPart`: a text which is false for a gap of `2π`. `Ride`: a common arc of `A` and `B` with one clock. `ride_mid`: an arc which ends between the two roots contradicts `TipPart`.
`ride_far`: an arc which ends beyond a root lies on a second line of the same root, against `Apart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat)
open IGBlueprint.Lib.N79_1FedRwf (Apart)

/-- **FALSE for `θ₁ = θ₂ + 2π` and `q > 2` (argument on paper):** the two lines can merge before a common real point, and then `A` runs through the tips of `B`. The text: for a
dense set of times `T` of `B`, as long as `A` has met no real point of `B[0, T]`, it does not meet the tip `B(T)`. Do not try to prove this text. -/
def TipPart : Prop := ∀ q : ℝ, flowing q → ∀ v x₁ x₂ θ₁ θ₂ : ℝ, x₂ < x₁ → θ₂ + π ≤ θ₁ → ((flat v).word q x₁ θ₁).ready → ((flat v).word q x₂ θ₂).ready →
  ∀ᵐ h ∂(flat v).law, ∀ u w : ℝ, 0 ≤ u → u < w → w ≤ 1 → ∃ T ∈ Ioo u w, ∀ s ∈ Icc (0:ℝ) 1,
    (∀ s' ∈ Ico 0 s, ∀ T' ∈ Icc 0 T, ∀ y : ℝ, ((flat v).line q x₁ θ₁ h).run s' = pt y → ((flat v).line q x₂ θ₂ h).run T' ≠ pt y) →
      ((flat v).line q x₁ θ₁ h).run s ≠ ((flat v).line q x₂ θ₂ h).run T

/-- A line: a simple curve in the closed half-plane from a real point to the pole. -/
structure Ln (L : Curve) (x : ℝ) : Prop where
  simple : L.Simple
  start : L.run 0 = pt (x : ℂ)
  finish : L.run 1 = pole
  half : L.trace ⊆ closure half

/-- A common arc with one clock, which ends at the real point `p`. -/
structure Ride (A B : Curve) (a b : ℝ → ℝ) (p : ℝ) : Prop where
  ca : ContinuousOn a (Icc 0 1)
  cb : ContinuousOn b (Icc 0 1)
  ma : MapsTo a (Icc 0 1) (Ico 0 1)
  mb : MapsTo b (Icc 0 1) (Ico 0 1)
  da : StrictMonoOn a (Icc 0 1) ∨ StrictAntiOn a (Icc 0 1)
  db : StrictMonoOn b (Icc 0 1) ∨ StrictAntiOn b (Icc 0 1)
  dir : StrictMonoOn a (Icc 0 1) ∨ StrictMonoOn b (Icc 0 1)
  on : ∀ σ ∈ Icc (0:ℝ) 1, A.run (a σ) = B.run (b σ)
  last : B.run (b 1) = pt (p : ℂ)

variable {A B : Curve} {a b : ℝ → ℝ} {p x₁ x₂ : ℝ}

theorem pt_real_inj {y z : ℝ} (h : pt (y : ℂ) = pt (z : ℂ)) : y = z := Complex.ofReal_injective (OnePoint.coe_injective h)

/-- Beyond a visited real point nothing nearer to the root is visited. -/
theorem Ln.no_back {L : Curve} {x : ℝ} (hL : Ln L x) {s t y z : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) (ey : L.run s = pt (y : ℂ)) (ez : L.run t = pt (z : ℂ)) :
    ¬ (x < z ∧ z < y) ∧ ¬ (y < z ∧ z < x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have := line_order (σ := .right) hL.simple hL.start hL.finish hL.half hs0 hst ht1 ey ez (by simp [Side.sign]; linarith) (by simp [Side.sign]; linarith)
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
    linarith
  · rintro ⟨h1, h2⟩
    have := line_order (σ := .left) hL.simple hL.start hL.finish hL.half hs0 hst ht1 ey ez (by simp [Side.sign]; linarith) (by simp [Side.sign]; linarith)
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this
    linarith

/-- A time between the ends of the clock is taken inside. -/
theorem clock_mem {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) {σ₀ T : ℝ} (h0 : 0 ≤ σ₀) (h1 : σ₀ < 1) (hT : T ∈ Ioo (min (f σ₀) (f 1)) (max (f σ₀) (f 1))) :
    ∃ σ ∈ Ioo σ₀ 1, f σ = T := by
  have hs : uIcc σ₀ 1 ⊆ Icc (0:ℝ) 1 := by rw [uIcc_of_le h1.le]; exact Icc_subset_Icc_left h0
  obtain ⟨σ, hσ, e⟩ := intermediate_value_uIcc (hc.mono hs) (show T ∈ uIcc (f σ₀) (f 1) from ⟨hT.1.le, hT.2.le⟩)
  rw [uIcc_of_le h1.le] at hσ
  refine ⟨σ, ⟨hσ.1.lt_of_ne ?_, hσ.2.lt_of_ne ?_⟩, e⟩
  · rintro rfl
    rcases min_choice (f σ₀) (f 1) with h | h <;> rcases max_choice (f σ₀) (f 1) with h' | h' <;> rw [h, h'] at hT <;>
      first | exact lt_irrefl _ (hT.1.trans hT.2) | exact hT.1.ne e | exact hT.2.ne' e
  · rintro rfl
    rcases min_choice (f σ₀) (f 1) with h | h <;> rcases max_choice (f σ₀) (f 1) with h' | h' <;> rw [h, h'] at hT <;>
      first | exact lt_irrefl _ (hT.1.trans hT.2) | exact hT.1.ne e | exact hT.2.ne' e

/-- **The end between the roots.** -/
theorem ride_mid (hA : Ln A x₁) (hB : Ln B x₂) (h : Ride A B a b p) (h1 : x₂ < p) (h2 : p < x₁)
    (htip : ∀ u w : ℝ, 0 ≤ u → u < w → w ≤ 1 → ∃ T ∈ Ioo u w, ∀ s ∈ Icc (0:ℝ) 1,
      (∀ s' ∈ Ico 0 s, ∀ T' ∈ Icc 0 T, ∀ y : ℝ, A.run s' = pt y → B.run T' ≠ pt y) → A.run s ≠ B.run T) : False := by
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : b 0 ≠ b 1 := by
    rcases h.db with d | d
    · exact (d i0 i1 one_pos).ne
    · exact (d i0 i1 one_pos).ne'
  obtain ⟨T, hT, H⟩ := htip _ _ (le_min (h.mb i0).1 (h.mb i1).1) (min_lt_max.2 hne) (max_le (h.mb i0).2.le (h.mb i1).2.le)
  obtain ⟨σ, hσ, rfl⟩ := clock_mem h.cb le_rfl one_pos hT
  have iσ : σ ∈ Icc (0:ℝ) 1 := ⟨hσ.1.le, hσ.2.le⟩
  have eA : A.run (a 1) = pt (p : ℂ) := (h.on 1 i1).trans h.last
  have tA : ∀ {s}, s ∈ Icc (0:ℝ) 1 → s < 1 ∨ s = 1 := fun hs => hs.2.lt_or_eq
  refine H (a σ) ⟨(h.ma iσ).1, (h.ma iσ).2.le⟩ (fun s' hs' T' hT' y e1 e2 => ?_) (h.on σ iσ)
  have js : s' ∈ Icc (0:ℝ) 1 := ⟨hs'.1, hs'.2.le.trans (h.ma iσ).2.le⟩
  have jT : T' ∈ Icc (0:ℝ) 1 := ⟨hT'.1, hT'.2.trans (h.mb iσ).2.le⟩
  have ja : a 1 ∈ Icc (0:ℝ) 1 := ⟨(h.ma i1).1, (h.ma i1).2.le⟩
  have jb : b 1 ∈ Icc (0:ℝ) 1 := ⟨(h.mb i1).1, (h.mb i1).2.le⟩
  rcases lt_trichotomy y p with hy | rfl | hy
  · -- `A` has passed `p` before, on the arc
    have k1 : a 1 < s' := by
      rcases lt_trichotomy s' (a 1) with k | k | k
      · exact ((hA.no_back hs'.1 k ja.2 e1 eA).2 ⟨hy, h2⟩).elim
      · rw [k, eA] at e1; exact (hy.ne (pt_real_inj e1).symm).elim
      · exact k
    have k2 : a 1 < a σ := k1.trans hs'.2
    have db : StrictMonoOn b (Icc 0 1) := h.dir.resolve_left fun d => absurd (d iσ i1 hσ.2) (not_lt.2 k2.le)
    obtain ⟨σ', hσ', e⟩ := clock_mem h.ca hσ.1.le hσ.2 (T := s') ⟨(min_le_right _ _).trans_lt k1, hs'.2.trans_le (le_max_left _ _)⟩
    have iσ' : σ' ∈ Icc (0:ℝ) 1 := ⟨hσ.1.le.trans hσ'.1.le, hσ'.2.le⟩
    have e3 : B.run (b σ') = B.run T' := by rw [← h.on σ' iσ', e, e1, e2]
    have e4 := hB.simple ⟨(h.mb iσ').1, (h.mb iσ').2.le⟩ jT e3
    exact absurd (db iσ iσ' hσ'.1) (not_lt.2 (e4 ▸ hT'.2))
  · have k1 : T' = b 1 := hB.simple jT jb (e2.trans h.last.symm)
    have k2 : s' = a 1 := hA.simple js ja (e1.trans eA.symm)
    rcases h.dir with d | d
    · exact absurd (d iσ i1 hσ.2) (not_lt.2 (k2 ▸ hs'.2.le))
    · exact absurd (d iσ i1 hσ.2) (not_lt.2 (k1 ▸ hT'.2))
  · have k1 : b 1 < T' := by
      rcases lt_trichotomy T' (b 1) with k | k | k
      · exact ((hB.no_back hT'.1 k jb.2 e2 h.last).1 ⟨h1, hy⟩).elim
      · rw [k, h.last] at e2; exact (hy.ne (pt_real_inj e2)).elim
      · exact k
    have k2 : b 1 < b σ := k1.trans_le hT'.2
    have da : StrictMonoOn a (Icc 0 1) := h.dir.resolve_right fun d => absurd (d iσ i1 hσ.2) (not_lt.2 k2.le)
    obtain ⟨σ', hσ', e⟩ : ∃ σ' ∈ Ico σ 1, b σ' = T' := by
      rcases hT'.2.lt_or_eq with k | k
      · obtain ⟨σ', hσ', e⟩ := clock_mem h.cb hσ.1.le hσ.2 (T := T') ⟨(min_le_right _ _).trans_lt k1, k.trans_le (le_max_left _ _)⟩
        exact ⟨σ', ⟨hσ'.1.le, hσ'.2⟩, e⟩
      · exact ⟨σ, ⟨le_rfl, hσ.2⟩, k.symm⟩
    have iσ' : σ' ∈ Icc (0:ℝ) 1 := ⟨hσ.1.le.trans hσ'.1, hσ'.2.le⟩
    have e3 : A.run (a σ') = A.run s' := by rw [h.on σ' iσ', e, e1, e2]
    have e4 := hA.simple ⟨(h.ma iσ').1, (h.ma iσ').2.le⟩ js e3
    exact absurd (da.monotoneOn iσ iσ' hσ'.1) (not_le.2 (e4 ▸ hs'.2))

/-- **The end beyond a root.** `M` runs on the arc, and from a time before the end on it lies on `C`; `L` has no common arc with `C`. -/
theorem ride_far {L M C : Curve} {a b : ℝ → ℝ} (ca : ContinuousOn a (Icc 0 1)) (cb : ContinuousOn b (Icc 0 1)) (ma : MapsTo a (Icc 0 1) (Ico 0 1))
    (mb : MapsTo b (Icc 0 1) (Ico 0 1)) (da : InjOn a (Icc 0 1)) (on : ∀ σ ∈ Icc (0:ℝ) 1, L.run (a σ) = M.run (b σ)) {t' : ℝ} (ht : t' < b 1)
    (hC : ∀ t ∈ Ico t' 1, M.run t ∈ C.trace) (hap : Apart L C) : False := by
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : ∀ᶠ σ in 𝓝[Icc 0 1] (1:ℝ), t' < b σ := (cb 1 i1).eventually (lt_mem_nhds ht)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set σ₀ := max 0 (1 - δ / 2) with hσ₀
  have j0 : 0 ≤ σ₀ := le_max_left _ _
  have j1 : σ₀ < 1 := max_lt one_pos (by linarith)
  have hon : ∀ σ ∈ Icc σ₀ 1, L.run (a σ) ∈ C.trace := fun σ hσ => by
    have iσ : σ ∈ Icc (0:ℝ) 1 := ⟨j0.trans hσ.1, hσ.2⟩
    have h3 : t' < b σ := h2 ⟨by
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have := (le_max_right 0 (1 - δ / 2)).trans hσ.1
      constructor <;> linarith [hσ.2], iσ⟩
    rw [on σ iσ]; exact hC _ ⟨h3.le, (mb iσ).2⟩
  have i0 : σ₀ ∈ Icc (0:ℝ) 1 := ⟨j0, j1.le⟩
  have hne : a σ₀ ≠ a 1 := fun e => j1.ne (da i0 i1 e)
  obtain ⟨t, ht', hn⟩ := hap _ _ (le_min (ma i0).1 (ma i1).1) (min_lt_max.2 hne) (max_le (ma i0).2.le (ma i1).2.le)
  obtain ⟨σ, hσ, rfl⟩ := clock_mem ca j0 j1 ht'
  exact hn (hon σ ⟨hσ.1.le, hσ.2.le⟩)

end IGBlueprint.Lib.N79_1FedPds
