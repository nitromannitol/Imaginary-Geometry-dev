import IGBlueprint.Lib.N69_4FinSid
import IGBlueprint.Lib.N69_2FinAsm
import IGBlueprint.Lib.N69_1FinTrn

/-!
# Node 69.2, `SeamGerm`: a curve of the cover in the logarithmic plane

`lk u k`: the logarithmic coordinate of a point of the cover, moved by `k` turns. `Rn u k X L b κ`: up to the time `b` the curve `X` runs in the half-plane, and in
the coordinate along the line `L` with the clock `κ`. `rn_of`: such a run from `Lgc`, for a curve which stays over a compact set. `over_ex`: this set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N69_1Fin (ctr ctr_mem over_lg lg_diff lg_inj dkk dk0)
open IGBlueprint.Lib.N69_4Fin (Lgc Qs qs_ex qs_compact lg_shift low_in cov_ctr)

/-- The logarithmic coordinate of a point of the cover, moved by `k` turns. -/
def lk (u : ℂ) (k : ℤ) (x : Sph) : ℂ := deck k (N69_1Fin.lg u (value x))

variable {u : ℂ} {k : ℤ} {x y : Sph}

theorem deck_inj (k : ℤ) : Function.Injective (deck k) := fun a b h => by simpa [deck] using h

theorem exp_deck' (k : ℤ) (z : ℂ) : Complex.exp (deck k z) = Complex.exp z := by
  rw [show deck k z = z + k * (2 * π * Complex.I) by unfold deck fullTurn; push_cast; ring]; exact Complex.exp_periodic.int_mul k z

theorem half_pt (hx : x ∈ half) : value x ∈ H ∧ x = pt (value x) := by obtain ⟨v, hv, rfl⟩ := hx; exact ⟨hv, rfl⟩

theorem half_ne_pole (hx : x ∈ half) : x ≠ pole := by rw [(half_pt hx).2]; exact OnePoint.coe_ne_infty _

theorem lk_inj (hu : u ∈ H) (hx : x ∈ half) (hy : y ∈ half) (h : lk u k x = lk u k y) : x = y := by
  rw [(half_pt hx).2, (half_pt hy).2, lg_inj hu (half_pt hx).1 (half_pt hy).1 (deck_inj k h)]

theorem lk_cover (hu : u ∈ H) (hx : x ∈ half) : coverOut u x = pt (ctr u + Complex.exp (lk u k x)) := by
  unfold lk
  rw [exp_deck', ← over_lg hu (half_pt hx).1, ← (half_pt hx).2]

theorem lk_cont (hu : u ∈ H) (hx : x ∈ half) : ContinuousAt (lk u k) x := by
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have h1 : ContinuousAt (N69_1Fin.lg u) (value x) := (lg_diff hu).continuousOn.continuousAt (ho.mem_nhds (half_pt hx).1)
  have h2 : ContinuousAt (fun y => N69_1Fin.lg u (value y)) x := ContinuousAt.comp (f := value) h1 (N59_2Fin.continuousAt_value' (half_ne_pole hx))
  exact h2.add continuousAt_const

theorem lk_shift (hx : x ∈ half) : coverShift 1 x ∈ half ∧ lk u k (coverShift 1 x) = deck 1 (lk u k x) := by
  obtain ⟨hv, e⟩ := half_pt hx
  obtain ⟨v', h1, h2, h3⟩ := lg_shift (u := u) hv
  rw [← e] at h2
  refine ⟨h2 ▸ ⟨v', h1, rfl⟩, ?_⟩
  unfold lk
  rw [h2, show value (pt v') = v' from rfl, h3, dkk, dkk, add_comm]

theorem lk_back (hx : coverShift 1 x ∈ half) : x ∈ half := by
  obtain ⟨hv, e⟩ := half_pt hx
  obtain ⟨v', h1, h2⟩ := N69_4Fin.lg_shift_neg hv
  have h3 : x = pt v' := N59_2Fin.shift_inj 1 (by rw [← h2, ← e, N59_2Fin.shift_neg' 1])
  exact h3 ▸ ⟨v', h1, rfl⟩

/-- Up to the time `b` the curve `X` runs along the line `L`, with the clock `κ`. -/
structure Rn (u : ℂ) (k : ℤ) (X : Curve) (L : ℝ → ℂ) (b : ℝ) (κ : ℝ → ℝ) : Prop where
  half : ∀ s ∈ Ioc 0 b, X.run s ∈ half
  eq : ∀ s ∈ Ioc 0 b, lk u k (X.run s) = L (κ s)
  mono : StrictMonoOn κ (Ioc 0 b)
  surj : ∀ r ≤ κ b, ∃ s ∈ Ioc 0 b, κ s = r

/-- **A run**, for a curve which stays over `Q` up to the time `b`. -/
theorem rn_of (hu : u ∈ H) {X : Curve} {L : ℝ → ℂ} {E T b : ℝ} {κ : ℝ → ℝ} (h : Lgc u X (deck (-k) ∘ L) E 0 T κ) (hL : Continuous L) {Q : Set ℂ} (hQ : IsClosed Q)
    (hE : ctr u + Complex.exp ((deck (-k) ∘ L) E) ∉ Q) (hb : 0 < b) (hin : ∀ r ∈ Ioc 0 b, coverOut u (X.run r) ∈ pt '' Q) : Rn u k X L b κ := by
  have hL' : Continuous (deck (-k) ∘ L) := hL.add continuous_const
  have hT := (low_in hu h hL' hQ hE hb hin).1
  have hm : ∀ s ∈ Ioc 0 b, s ∈ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt hT⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, h.mono.mono fun s hs => hm s hs, fun r hr => ?_⟩
  · rw [(h.half s (hm s hs)).2]; exact ⟨_, (h.half s (hm s hs)).1, rfl⟩
  · unfold lk
    rw [h.eq s (hm s hs), dk0, Function.comp_apply, dkk, add_neg_cancel, dk0]
  · have hbT := hm b ⟨hb, le_rfl⟩
    obtain ⟨s, hs, rfl⟩ := h.surj r (hr.trans_lt (h.lt b hbT))
    exact ⟨s, ⟨hs.1, (h.mono.le_iff_le hs hbT).1 hr⟩, rfl⟩

/-- **The compact set under a curve which stays in the half-plane.** -/
theorem over_ex (hu : u ∈ H) {X : Curve} (h0 : X.run 0 = pt 0) (hc : ContinuousOn (coverOut u) X.trace) {b : ℝ} (hb : b ≤ 1) (hh : ∀ r ∈ Ioc 0 b, X.run r ∈ half) :
    ∃ J : Set ℂ, IsCompact J ∧ J ⊆ H ∧ ∀ r ∈ Ioc 0 b, coverOut u (X.run r) ∈ pt '' J := by
  have hhalf : coverOut u '' (X.run '' Icc 0 b) ⊆ half := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, h0, cov_ctr hu]; exact ⟨_, ctr_mem hu, rfl⟩
    · exact N57_2Fin.out_half hu (hh r ⟨h, hr.2⟩)
  have hcomp : IsCompact (coverOut u '' (X.run '' Icc 0 b)) :=
    (isCompact_Icc.image (N17_2Window.continuous_run X)).image_of_continuousOn (hc.mono (image_mono (Icc_subset_Icc_right hb)))
  refine ⟨pt ⁻¹' (coverOut u '' (X.run '' Icc 0 b)), OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hcomp fun x h => ?_, fun x h => ?_, fun r hr => ?_⟩
  · obtain ⟨z, -, e⟩ := hhalf h; exact ⟨z, e⟩
  · obtain ⟨z, hz, e⟩ := hhalf h; exact OnePoint.coe_injective e ▸ hz
  · have h : coverOut u (X.run r) ∈ coverOut u '' (X.run '' Icc 0 b) := ⟨_, ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩, rfl⟩
    obtain ⟨z, -, e⟩ := hhalf h
    exact ⟨z, mem_preimage.2 (by rw [show pt z = _ from e]; exact h), e⟩

/-- **One set for two curves.** -/
theorem over_two (hu : u ∈ H) {X Y : Curve} (h0 : X.run 0 = pt 0) (h0' : Y.run 0 = pt 0) (hc : ContinuousOn (coverOut u) X.trace)
    (hc' : ContinuousOn (coverOut u) Y.trace) {b b' : ℝ} (hb : b ≤ 1) (hb' : b' ≤ 1) (hh : ∀ r ∈ Ioc 0 b, X.run r ∈ half) (hh' : ∀ r ∈ Ioc 0 b', Y.run r ∈ half) :
    ∃ n, (∀ r ∈ Ioc 0 b, coverOut u (X.run r) ∈ pt '' Qs u n) ∧ ∀ r ∈ Ioc 0 b', coverOut u (Y.run r) ∈ pt '' Qs u n := by
  obtain ⟨J, j1, j2, j3⟩ := over_ex hu h0 hc hb hh
  obtain ⟨J', i1, i2, i3⟩ := over_ex hu h0' hc' hb' hh'
  obtain ⟨n, hn⟩ := qs_ex (u := u) (j1.union i1) (union_subset j2 i2)
  exact ⟨n, fun r hr => image_mono (subset_union_left.trans hn) (j3 r hr), fun r hr => image_mono (subset_union_right.trans hn) (i3 r hr)⟩

end IGBlueprint.Lib.N69_2Fin
