import IGBlueprint.Lib.N79_1FedTafTms
import IGBlueprint.Lib.N79_1Inverse

/-!
# `LiftOrder` of node 79.1: the inverse of the reference chart along the path

`Rdr`: a continuous inverse `J` of the reference chart which reads the whole path. `exists_rdr`. `no_past`: a point which the inverse map at the time `s` takes
from the open half-plane is read to no copy of an earlier point of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedLor

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve} {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {J : ℂ → ℂ} {N : Set ℂ}

/-- `J` reads the lifted tips up to the time `τ` as the points of the strip. -/
structure Rdr (I : AnnularCut) (r : Radial) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ) (J : ℂ → ℂ) (N : Set ℂ) : Prop where
  cont : ContinuousOn J N
  read : ∀ u ≤ τ, radialCoverTip r.W u ∈ N ∧ J (radialCoverTip r.W u) = Pt u
  near : ∀ u ≤ τ, ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (radialCoverTip r.W u), z ∈ N
  inside : ∀ z ∈ N, 0 < z.im → J z ∈ I.openStrip ∧ stubMap I (J z) = Complex.exp (Complex.I * z)
  edge : ∀ u ≤ τ, (radialCoverTip r.W u).im = 0 → (Pt u).re = 0

theorem tip_im (hI : I.marked) (ht : TipRead I) (hx : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t)
    (hP : Rp I x r A τ Pt) {u : ℝ≥0} (hu : u ≤ τ) (h : (radialCoverTip r.W u).im = 0) : (Pt u).re = 0 := by
  by_contra h1
  obtain ⟨h2, h3, -⟩ := hP.ins u hu (lt_of_le_of_ne (hP.re u hu).1 (Ne.symm h1))
  have h4 := (ref_read I hI ht).2.1 _ h2
  rw [h3, tip_norm hx, h, neg_zero, Real.exp_zero] at h4
  exact lt_irrefl _ h4

theorem exists_rdr (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hc : Continuous (radialCoverTip r.W))
    (hex : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) (hx : x < I.modulus) (hx0 : 0 < x)
    (hP : Rp I x r A τ Pt) : ∃ J N, Rdr I r τ Pt J N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ref_read I hI ht
  obtain ⟨α, a1, a2, a3, -, -, -, ⟨-, -, -, -, a4⟩, -⟩ := ref_data hI ht
  obtain ⟨N, J, C, d, n0, n1, n2, n3, n4, n5, n5', n6, n7⟩ := N79_1Inverse.strip_inverse (m := I.modulus) (x := (x + I.modulus) / 2) ⟨by linarith, by linarith⟩
    (S := I.openStrip) rfl h1 h2 h3 h4 h5 h6 a1 a2 a3 h8 h9 a4 h7
  have him : ∀ u, 0 ≤ (radialCoverTip r.W u).im := fun u => N23_1.radialCoverTip_im_nonneg hA.cont (hA.gen0 u)
  -- at the real line
  have hreal : ∀ u ≤ τ, (radialCoverTip r.W u).im = 0 → radialCoverTip r.W u ∈ N ∧ J (radialCoverTip r.W u) = Pt u := fun u hu h => by
    have k1 := tip_im hI ht hex hP hu h
    rw [edge_val hA hc hex a4 hP hu k1]
    exact ⟨(n6 _).1, (n6 _).2.trans (Complex.ext (by simp [k1]) (by simp))⟩
  have hnear : ∀ u ≤ τ, radialCoverTip r.W u ∈ N ∧ J (radialCoverTip r.W u) = Pt u →
      ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (radialCoverTip r.W u), z ∈ N := fun u hu h => by
    refine n5' _ h.1 ?_
    rw [h.2]; linarith [(hP.re u hu).2]
  have key : Icc 0 τ ⊆ {u | radialCoverTip r.W u ∈ N ∧ J (radialCoverTip r.W u) = Pt u} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have k1 : IsClosed (radialCoverTip r.W ⁻¹' N ∩ Icc 0 τ) := (n0.preimage hc).inter isClosed_Icc
      have k2 : ContinuousOn (fun u => J (radialCoverTip r.W u) - Pt u) (radialCoverTip r.W ⁻¹' N ∩ Icc 0 τ) :=
        (n1.comp hc.continuousOn fun u hu => hu.1).sub (hP.cont.mono inter_subset_right)
      have k3 := k2.preimage_isClosed_of_isClosed k1 (isClosed_singleton (x := (0:ℂ)))
      convert k3 using 1
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
      tauto
    · exact hreal 0 zero_le (by rw [N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)]; simp)
    · rintro u ⟨hu, hu0, huτ⟩
      have k1 : ∀ᶠ w in 𝓝 u, radialCoverTip r.W w ∈ N :=
        (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto u, Eventually.of_forall him⟩).eventually (hnear u huτ.le hu)
      have k2 : ContinuousWithinAt (fun w => J (radialCoverTip r.W w)) (Ici u) u := by
        have := (n1 _ hu.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto u, k1⟩)
        exact this.mono_left nhdsWithin_le_nhds
      have k3 : ContinuousWithinAt Pt (Ici u) u :=
        (hP.cont u ⟨hu0, huτ.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE huτ) (Icc_subset_Icc_left hu0))
      have k4 : ∀ᶠ w in 𝓝[≥] u, ‖J (radialCoverTip r.W w) - Pt w‖ < 1 := by
        have := (k2.sub k3).norm
        refine this.eventually (gt_mem_nhds ?_)
        show ‖J (radialCoverTip r.W u) - Pt u‖ < 1
        rw [hu.2, sub_self, norm_zero]; exact one_pos
      have k5 : ∀ᶠ w in 𝓝[>] u, ‖J (radialCoverTip r.W w) - Pt w‖ < 1 := k4.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
      filter_upwards [k5, nhdsWithin_le_nhds k1, Ioo_mem_nhdsGT huτ] with w b1 b2 b3
      rcases (him w).eq_or_lt with b4 | b4
      · exact hreal w b3.2.le b4.symm
      · refine ⟨b2, ?_⟩
        obtain ⟨c1, c2⟩ := n7 _ b2 b4
        obtain ⟨c3, c4, -⟩ := hP.ins w b3.2.le (hP.bd w b3.2.le (by
          rw [tip_norm hex, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)))
        obtain ⟨j, hj⟩ := h4 _ c1 _ c3 (by rw [c2, c4, hex])
        have hj0 : j = 0 := by
          by_contra hne
          rw [hj, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul] at b1
          have e1 : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [abs_of_pos Real.two_pi_pos] at b1
          nlinarith [Real.pi_gt_three]
        rw [hj, hj0]; simp
  exact ⟨J, N, n1, fun u hu => key ⟨zero_le, hu⟩, fun u hu => hnear u hu (key ⟨zero_le, hu⟩), n7, fun u hu h => tip_im hI ht hex hP hu h⟩

/-- The reference chart is periodic. -/
theorem stub_deck (hI : I.marked) (ht : TipRead I) (m : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) : stubMap I (deck m w) = stubMap I w := by
  have hper := (ref_read I hI ht).2.2.1
  have hd : ∀ (n : ℤ) (z : ℂ), z ∈ I.openStrip → deck n z ∈ I.openStrip := fun n z hz => by
    show (deck n z).re ∈ Ioo 0 I.modulus
    have hz : z.re ∈ Ioo 0 I.modulus := hz
    unfold deck; simpa using hz
  have key : ∀ n : ℕ, ∀ z ∈ I.openStrip, stubMap I (deck n z) = stubMap I z := by
    intro n
    induction n with
    | zero => intro z _; unfold deck; simp
    | succ n ih =>
      intro z hz
      rw [← ih z hz, ← hper _ (hd n z hz)]
      congr 1
      unfold deck fullTurn; push_cast; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact key n w hw
  · rw [← key n _ (hd _ w hw)]
    congr 1
    unfold deck; push_cast; ring

/-- **No contact with the past from inside.** -/
theorem no_past (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hR : Rdr I r τ Pt J N) {s : ℝ≥0} {ζ : ℂ} (hζ : 0 < ζ.im)
    (hN : radialCoverInv r.W s ζ ∈ N) {k : ℝ≥0} (hk : k ≤ s) (hkτ : k ≤ τ) (m : ℤ) : J (radialCoverInv r.W s ζ) ≠ deck m (Pt k) := by
  intro e
  have h1 : 0 < (radialCoverInv r.W s ζ).im := (radialCoverInv_spec hA.cont (hA.gen0 s)).2.2.2.1 hζ
  obtain ⟨h2, h3⟩ := hR.inside _ hN h1
  have h4 : Pt k ∈ I.openStrip := by
    have h5 : (deck m (Pt k)).re ∈ Ioo 0 I.modulus := e ▸ h2
    show (Pt k).re ∈ Ioo 0 I.modulus
    unfold deck at h5; simpa using h5
  obtain ⟨h5, h6⟩ := hR.read k hkτ
  have h7 : 0 < (radialCoverTip r.W k).im := by
    refine (N23_1.radialCoverTip_im_nonneg hA.cont (hA.gen0 k)).lt_of_ne fun h => ?_
    exact (show (Pt k).re ∈ Ioo 0 I.modulus from h4).1.ne' (hR.edge k hkτ h.symm)
  have h8 := (hR.inside _ h5 h7).2
  rw [h6, ← stub_deck hI ht m h4, ← e, h3, Complex.exp_eq_exp_iff_exists_int] at h8
  obtain ⟨n, hn⟩ := h8
  refine N23_1.radialCoverInv_interior_not_strand hA.cont (fun t _ => hA.gen0 t) hζ n ⟨k, ⟨zero_le, hk⟩, ?_⟩
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  rw [hn]; push_cast; ring

end IGBlueprint.Lib.N79_1FedLor
