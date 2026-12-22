import IGBlueprint.Lib.N17_3FinWalls
import IGBlueprint.Lib.N17_1FinArm

/-!
# Node 19.4: a path determines its two walls

`Wal L R c`: the two walls `L`, `R` are, inside the half-plane, the boundaries of the two sides of the path `c`, and
on the two half-axes they are the points of `c`. `wal_unique`: such walls are determined by the path. `Wal.star`:
the relation is kept by the reversed reflection. `wal_of`: it holds for the walls of node 15.1.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N17_1Fin (Front)

/-- One wall `L` on the side `J` of the path `c`. -/
structure Side1 (J : Set ℝ) (L c : Curve) : Prop where
  good : Good L
  sub : L.trace ⊆ c.trace
  rim : L.trace ∩ half = frontier (onSide J c.trace) ∩ half
  floor : ∀ x ∈ J, realPt x ∈ L.trace ↔ realPt x ∈ c.trace

/-- The two walls of a path. -/
structure Wal (L R c : Curve) : Prop where
  left : Side1 (Iio 0) L c
  right : Side1 (Ioi 0) R c
  thin : ∀ d : Curve, d.Simple → ¬ d.trace ⊆ L.trace ∩ R.trace

theorem wal_unique {L R L' R' c : Curve} (h : Wal L R c) (h' : Wal L' R' c) : L = L' ∧ R = R' := by
  have hsub : ∀ {J J' : Set ℝ} {L L' R c : Curve}, (∀ x : ℝ, x ≠ 0 → x ∈ J ∨ x ∈ J') → Side1 J L c → Side1 J L' c →
      Side1 J' R c → (∀ d : Curve, d.Simple → ¬ d.trace ⊆ L.trace ∩ R.trace) → L.trace ⊆ L'.trace := by
    intro J J' L L' R c hJ h h' hR hthin
    have hg := h.good
    have hg' := h'.good
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h0 | rfl
    swap
    · rw [show L.run 0 = pt 0 from hg.2.1, ← hg'.2.1]; exact N15_8Fin.start_mem L'
    rcases ht.2.lt_or_eq with h1 | rfl
    swap
    · rw [show L.run 1 = pole from hg.2.2.1, ← hg'.2.2.1]; exact N15_8Fin.finish_mem L'
    by_contra hn
    have ho : IsOpen (L.run ⁻¹' L'.traceᶜ) :=
      (N9_8.isClosed_trace L').isOpen_compl.preimage (N17_2Window.continuous_run L)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ho.inter isOpen_Ioo) t ⟨hn, h0, h1⟩
    have hs : ∀ s ∈ Icc (t - ε / 2) (t + ε / 2), L.run s ∉ L'.trace ∧ s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have hu := (hs (t - ε / 2) ⟨le_rfl, by linarith⟩).2
    have hv := (hs (t + ε / 2) ⟨by linarith, le_rfl⟩).2
    refine hthin (L.part (t - ε / 2) (t + ε / 2)) (N4_5B.simple_part hg.1 hu.1.le (by linarith) hv.2.le) ?_
    rw [N15_1.trace_part L hu.1.le (by linarith) hv.2.le]
    rintro _ ⟨s, hs', rfl⟩
    obtain ⟨h2, h3⟩ := hs s hs'
    have hm : L.run s ∈ L.trace := ⟨s, ⟨h3.1.le, h3.2.le⟩, rfl⟩
    refine ⟨hm, ?_⟩
    rcases N5_2Fin.closure_half_cases' (hg.2.2.2 hm) with hz | he | ⟨x, he⟩
    · exact absurd (h'.rim.symm.subset (h.rim.subset ⟨hm, hz⟩)).1 h2
    · exact absurd he (fun he => h2 (by rw [he, ← hg'.2.2.1]; exact N15_8Fin.finish_mem L'))
    · rcases eq_or_ne x 0 with rfl | hx
      · exact absurd he fun he => h2 (by
          rw [he, ← N17_1Fin.pt_zero_real, ← hg'.2.1]; exact N15_8Fin.start_mem L')
      · rw [he] at hm h2 ⊢
        rcases hJ x hx with hx | hx
        · exact absurd ((h'.floor x hx).2 (h.sub hm)) h2
        · exact (hR.floor x hx).2 (h.sub hm)
  have hJ : ∀ x : ℝ, x ≠ 0 → x ∈ Iio (0 : ℝ) ∨ x ∈ Ioi (0 : ℝ) := fun x hx => lt_or_gt_of_ne hx
  have hJ' : ∀ x : ℝ, x ≠ 0 → x ∈ Ioi (0 : ℝ) ∨ x ∈ Iio (0 : ℝ) := fun x hx => (hJ x hx).symm
  constructor
  · exact N15_8Fin.ext_trace h.left.good.1 h'.left.good.1 (h.left.good.2.1.trans h'.left.good.2.1.symm)
      ((hsub hJ h.left h'.left h.right h.thin).antisymm (hsub hJ h'.left h.left h'.right h'.thin))
  · exact N15_8Fin.ext_trace h.right.good.1 h'.right.good.1 (h.right.good.2.1.trans h'.right.good.2.1.symm)
      ((hsub hJ' h.right h'.right h.left fun d hd hs => h.thin d hd fun z hz => (hs hz).symm).antisymm
        (hsub hJ' h'.right h.right h'.left fun d hd hs => h'.thin d hd fun z hz => (hs hz).symm))

/-! ### The reversed reflection -/

theorem side_image {J : Set ℝ} (hJ : ∀ x ∈ J, x ≠ 0 ∧ x⁻¹ ∈ J) (A : Set Sph) :
    onSide J (antiH '' A) = antiH '' onSide J A := by
  have hi : ∀ z, antiH (antiH z) = z := N3_2.anti_invol
  refine Subset.antisymm (fun q hq => ⟨antiExchange q, ?_, hi q⟩) ?_
  · refine side_anti hJ ?_
    rwa [show antiExchange (antiExchange q) = q from hi q]
  · rintro _ ⟨q, hq, rfl⟩
    have e : antiH '' (antiH '' A) = A := by
      rw [image_image]; simp only [hi, image_id']
    exact side_anti hJ (A := antiH '' A) (q := antiH q) (by
      rw [e]; rwa [show antiExchange (antiH q) = q from hi q])

theorem Side1.star {J : Set ℝ} (hJ : ∀ x ∈ J, x ≠ 0 ∧ x⁻¹ ∈ J) {L c : Curve} (h : Side1 J L c) :
    Side1 J (starPath L) (starPath c) := by
  have e : ∀ c : Curve, (starPath c).trace = antiH '' c.trace := N3_2.trace_star
  refine ⟨⟨N3_2.star_simple h.good.1, N3_2.star_half h.good.2⟩, ?_, ?_, fun x hx => ?_⟩
  · rw [e, e]; exact image_mono h.sub
  · rw [e, e, side_image hJ, ← antiH.image_frontier]
    conv_lhs => rw [← anti_image_half]
    conv_rhs => rw [← anti_image_half]
    rw [← image_inter antiH.injective, ← image_inter antiH.injective, h.rim]
  · obtain ⟨h0, h1⟩ := hJ x hx
    have e2 : realPt x = antiExchange (realPt x⁻¹) := by rw [N3_2.anti_real (inv_ne_zero h0), inv_inv]
    rw [e2, N3_2.star_trace_iff, N3_2.star_trace_iff]
    exact h.floor _ h1

theorem Wal.star {L R c : Curve} (h : Wal L R c) : Wal (starPath L) (starPath R) (starPath c) := by
  refine ⟨h.left.star neg_inv, h.right.star pos_inv, fun d hd hs => ?_⟩
  refine h.thin (starPath d) (N3_2.star_simple hd) ?_
  rw [N3_2.trace_star]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := hs hz
  exact ⟨N3_2.star_trace_iff.1 (by rwa [N3_2.anti_invol]), N3_2.star_trace_iff.1 (by rwa [N3_2.anti_invol])⟩

/-! ### The walls of node 15.1 -/

theorem onSide_half (J : Set ℝ) (A : Set Sph) : onSide J A ⊆ half := fun _ h => h.1.1

theorem rim_sphere {S : Set ℂ} {T : Set Sph} (h : ∀ z, z ∈ S ↔ pt z ∈ T) {L : Curve}
    (hr : frontier S ∩ QuantumZipper.H = L.finiteTrace ∩ QuantumZipper.H) : L.trace ∩ half = frontier T ∩ half := by
  have hp : pt ⁻¹' frontier T = frontier S := by
    rw [show S = pt ⁻¹' T from ext h]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe T
  ext q
  constructor
  · rintro ⟨h1, z, hz, rfl⟩
    exact ⟨hp.symm.subset (hr.symm.subset ⟨h1, hz⟩).1, z, hz, rfl⟩
  · rintro ⟨h1, z, hz, rfl⟩
    exact ⟨(hr.subset ⟨hp.subset h1, hz⟩).1, z, hz, rfl⟩

theorem wal_of {L R c : Curve} (h : Front L R c) : Wal L R c := by
  have ho := h.order
  refine ⟨⟨⟨ho.1, ho.2.2.1⟩, ho.2.2.2.2.2.2.2.2.1.1, rim_sphere (fun z => left_iff) h.rimL, fun x hx => ?_⟩,
    ⟨⟨ho.2.1, ho.2.2.2.1⟩, ho.2.2.2.2.2.2.2.2.2.1.1, rim_sphere (fun z => right_iff) h.rimR, fun x hx => ?_⟩,
    ho.2.2.2.2.2.1⟩
  · constructor
    · exact fun h1 => (h.floorL.subset ⟨h1, x, Iio_subset_Iic_self hx, rfl⟩).1
    · exact fun h1 => (h.floorL.symm.subset ⟨h1, x, Iio_subset_Iic_self hx, rfl⟩).1
  · constructor
    · exact fun h1 => (h.floorR.subset ⟨h1, x, Ioi_subset_Ici_self hx, rfl⟩).1
    · exact fun h1 => (h.floorR.symm.subset ⟨h1, x, Ioi_subset_Ici_self hx, rfl⟩).1

end IGBlueprint.Lib.N19_4Fin
