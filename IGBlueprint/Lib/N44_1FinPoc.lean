import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N44_1FinPocCtr
import IGBlueprint.Lib.N44_1FinPocCov
import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N43_4FinRay

/-!
# Node 44.1: small pockets of the rays in the half-plane

`pocketStep`: the step `PocketStep`. In the plane (`ae_plane`) each point has a neighbourhood made of finitely many small pieces of
the contour, whose boundaries are on rays from finitely many seeds; each ray is used only up to a time before which it stays in a
given larger open set (`Pocketed`). `N43_2Fin.copy_plane` carries this to the half-plane, with a level of the half-plane as the larger set.
The plane list of seeds is the given list of the half-plane together with its mirror images, so all seeds in the half-plane are given ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N43_2Fin (lev lev_sub exists_lev copy_plane Xr Lv)

section Plane

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- Small pockets for the plane rays from the list `d`: a ray is used at a time before which it stays in `V`. -/
def Pocketed (F : WPField (sd k).r → PlaneRay) (d : ℕ → ℂ) (g : PlaneField) : Prop :=
  ∀ (x : ℂ) (O V : Set ℂ), IsOpen O → x ∈ O → Bornology.IsBounded O → IsOpen V → closure O ⊆ V →
    ∃ (M : Finset ℕ) (P : Finset (Set ℂ)), ⋃₀ (P : Set (Set ℂ)) ∈ 𝓝 x ∧ (∀ i ∈ M, d i ∈ V) ∧
      ∀ B ∈ P, B ⊆ O ∧ ∀ p ∈ frontier B, ∃ i ∈ M, p = d i ∨
        ∃ (s : Side) (t : ℝ), (∀ q ≤ t, ln F s.θ (d i) g q ∈ V) ∧ p = ln F s.θ (d i) g t

theorem theta_left : Side.left.θ = π / 2 := by simp [Side.θ, Side.sign]

theorem theta_right : Side.right.θ = -π / 2 := by simp [Side.θ, Side.sign]

/-- **Small pockets in the plane.** -/
theorem ae_plane (hk : flowing k) (hk' : k ≤ 8 / 3) (hF : PlaneVersion (sd k) F) {d : ℕ → ℂ} (hd : DenseRange d) :
    ∀ᵐ g ∂plaw (sd k), Pocketed F d g := by
  classical
  filter_upwards [good_ae gapStep lineStep fillStep clockStep nullStep areaStep hk hF (S := range d ∪ dyadicSeeds ⊤)
      subset_union_right ((countable_range d).union N31_2Fin.dy_countable),
    ae_all_iff.2 fun i => ae_all_iff.2 fun s : Side => ae_near hk hk' hF s.θ (d i) hd,
    ae_all_iff.2 fun i => ae_all_iff.2 fun s : Side => ae_ray hk hF s.θ (d i)] with g ⟨W, c, T, hc⟩ hn hr
  intro x O V hO hx hOb hV hOV
  obtain ⟨Z, P, h1, h2, h3⟩ := pockets hc W subset_union_left hd hO hx
  have key : ∀ u ∈ Z, ∀ s : Side, ∃ M : Finset ℕ, (∀ i ∈ M, d i ∈ V) ∧ ∀ p ∈ tr (ln F s.θ u g) u ∩ closure O,
      ∃ i ∈ M, p = d i ∨ ∃ t, (∀ q ≤ t, ln F s.θ (d i) g q ∈ V) ∧ p = ln F s.θ (d i) g t := fun u hu s => by
    obtain ⟨⟨i₀, rfl⟩, huO⟩ := h2 u hu
    exact cover_trace (y := fun i => ln F s.θ (d i) g) ((hr i₀ s).ridge _) rfl (fun i => (hr i s).ridge _) (hn i₀ s) hOb hV hOV
      (hOV (subset_closure huO))
  choose! M hM hMc using key
  refine ⟨Z.biUnion fun u => M u .left ∪ M u .right, P, h1, fun i hi => ?_, fun B hB => ⟨(h3 B hB).1, fun p hp => ?_⟩⟩
  · obtain ⟨u, hu, h4⟩ := Finset.mem_biUnion.1 hi
    rcases Finset.mem_union.1 h4 with h4 | h4
    · exact hM u hu .left i h4
    · exact hM u hu .right i h4
  · obtain ⟨a1, a2, a3⟩ := h3 B hB
    have hpO : p ∈ closure O := subset_closure (a1 (a2.frontier_subset hp))
    obtain ⟨u, hu, h4⟩ := mem_iUnion₂.1 (a3 hp)
    have fin : ∀ s : Side, p ∈ tr (ln F s.θ u g) u → (∀ i ∈ M u s, i ∈ Z.biUnion fun u => M u .left ∪ M u .right) →
        ∃ i ∈ Z.biUnion fun u => M u .left ∪ M u .right, p = d i ∨
          ∃ (s : Side) (t : ℝ), (∀ q ≤ t, ln F s.θ (d i) g q ∈ V) ∧ p = ln F s.θ (d i) g t := fun s h5 h6 => by
      obtain ⟨i, hi, h7⟩ := hMc u hu s p ⟨h5, hpO⟩
      exact ⟨i, h6 i hi, h7.imp_right fun h8 => ⟨s, h8⟩⟩
    rcases h4 with h4 | h4
    · refine fin .left (by rw [theta_left]; exact h4) fun i hi => Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ hi⟩
    · refine fin .right (by rw [theta_right]; exact h4) fun i hi => Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_right _ hi⟩

end Plane

/-! ### The list of seeds in the plane -/

/-- The list `z` and its mirror images. -/
def dbl (z : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then z (n / 2) else (starRingEnd ℂ) (z (n / 2))

theorem dbl_even (z : ℕ → ℂ) (i : ℕ) : dbl z (2 * i) = z i := by
  unfold dbl
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem dbl_odd (z : ℕ → ℂ) (i : ℕ) : dbl z (2 * i + 1) = (starRingEnd ℂ) (z i) := by
  unfold dbl
  rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

theorem dbl_up {z : ℕ → ℂ} (hz : ∀ i, z i ∈ H) {n : ℕ} (h : dbl z n ∈ H) : ∃ i, dbl z n = z i := by
  unfold dbl at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨_, rfl⟩
  · exfalso
    have h2 : 0 < ((starRingEnd ℂ) (z (n / 2))).im := h
    have h3 : 0 < (z (n / 2)).im := hz _
    rw [Complex.conj_im] at h2
    linarith

theorem dbl_dense {z : ℕ → ℂ} (hz : denseList hWin z) : DenseRange (dbl z) := by
  have h1 : closure H ⊆ closure (range (dbl z)) := by
    refine closure_minimal (hz.2.trans (closure_mono ?_)) isClosed_closure
    rintro _ ⟨i, rfl⟩; exact ⟨2 * i, dbl_even z i⟩
  have hcl : closure H = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
  intro w
  rcases le_total 0 w.im with h | h
  · exact h1 (by rw [hcl]; exact h)
  · have h2 : (starRingEnd ℂ) w ∈ closure (range z) := by
      refine closure_minimal hz.2 isClosed_closure (?_ : _ ∈ closure H)
      rw [hcl]; show 0 ≤ ((starRingEnd ℂ) w).im
      rw [Complex.conj_im]; linarith
    have h3 := image_closure_subset_closure_image Complex.continuous_conj ⟨_, h2, rfl⟩
    rw [Complex.conj_conj] at h3
    refine closure_mono ?_ h3
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨2 * i + 1, dbl_odd z i⟩

/-! ### The half-plane -/

/-- The positions of a ray are on its curve. -/
theorem mem_halfPath {k θ : ℝ} {b : Steps} {z : ℂ} {h : HField} (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h))
    (hp : ∀ n, (Ray.geometry hWin z (halfRay k θ b z h) n).Prefix (halfPath k θ b z h)) :
    pt z ∈ (halfPath k θ b z h).trace ∧ ∀ t ∈ Lv k θ b z h, pt (Xr k θ b z h t) ∈ (halfPath k θ b z h).trace := by
  have key : ∀ n, pt '' insert z (Xr k θ b z h '' Iic (Ray.endTime (around hWin z) (halfRay k θ b z h) n)) ⊆
      (halfPath k θ b z h).trace := fun n => by
    obtain ⟨h1, h2⟩ := N43_2Fin.trk_fine hf n
    have h3 := N2_3.trace_prefix (hp n)
    rw [h2, N43_1Fin.Trk.trace_crv] at h3
    exact h3
  refine ⟨key 0 ⟨z, mem_insert _ _, rfl⟩, ?_⟩
  rintro t ⟨n, hn⟩
  exact key n ⟨_, mem_insert_of_mem _ ⟨t, hn, rfl⟩, rfl⟩

/-- **Small pockets**: the step `PocketStep`. -/
theorem pocketStep : PocketStep := by
  intro k b z hk0 hk2 hb hz
  have hk : flowing k := ⟨hk0, by linarith⟩
  have hk' : k ≤ 8 / 3 := by linarith
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk
  have hcopy := copy_plane (ι := ℕ × Side) hk hF hb (fun p => z p.1) (fun p => p.2.θ) (fun p => hzH p.1)
    (Q := {g | Pocketed F (dbl z) g}) (ae_plane hk hk' hF (dbl_dense hz.1))
  filter_upwards [hcopy, ae_all_iff.2 fun i => ae_all_iff.2 fun s : Side => N43_4Fin.ae_rep (θ := s.θ) hk hk' hb (hzH i),
    ae_all_iff.2 fun i => ae_all_iff.2 fun s : Side => N43_2Fin.ae_fine_half (θ := s.θ) hk hb (hzH i)] with h h1 h2 h3 x hx O hO
  have hon := fun i s => mem_halfPath (h3 i s) (h2 i s).2
  -- a small disc in a level
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hO (hHo.mem_nhds hx))
  obtain ⟨n, hn⟩ := exists_lev (isCompact_closedBall x r) (hrO.trans inter_subset_right)
  obtain ⟨g, hg, -, hgh⟩ := h1 n
  obtain ⟨M, P, a1, a2, a3⟩ := hg x (Metric.ball x r) (points (lev n)) Metric.isOpen_ball (Metric.mem_ball_self hr)
    Metric.isBounded_ball (lev n).isOpen (Metric.closure_ball_subset_closedBall.trans hn)
  have key : ∀ i ∈ M, ∃ j, dbl z i = z j := fun i hi => dbl_up hzH (lev_sub n (a2 i hi))
  choose! f hfz using key
  classical
  refine ⟨M.image f, P, a1, fun B hB => ⟨((a3 B hB).1.trans Metric.ball_subset_closedBall).trans (hrO.trans inter_subset_left), ?_⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨i, hi, h4⟩ := (a3 B hB).2 p hp
  refine mem_iUnion₂.2 ⟨f i, Finset.mem_image_of_mem f hi, mem_iUnion.2 ?_⟩
  have hiV := a2 i hi
  rw [hfz i hi] at h4 hiV
  rcases h4 with rfl | ⟨s, t, h5, rfl⟩
  · exact ⟨.left, (hon _ .left).1⟩
  · obtain ⟨T, hT, -, hTn, h6⟩ := hgh (f i, s) hiV
    have htT : t < T := not_le.1 fun h7 => hTn (by
      have h8 := h5 T h7
      rw [← h6 T le_rfl] at h8
      exact h8)
    refine ⟨s, ?_⟩
    rw [← h6 t htT.le]
    exact (hon _ s).2 t (N28_2Fin.low_alive hT htT.le)

end IGBlueprint.Lib.N44_1Fin
