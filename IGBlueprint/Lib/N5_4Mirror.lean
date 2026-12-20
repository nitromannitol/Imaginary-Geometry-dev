import IGBlueprint.Lib.N5_4
import IGBlueprint.Lib.N15_3Mirror

/-!
# Node 5.4: the left side by reflection

"Reflect for the left" (IG.tex 2217). Readiness passes to the swapped word (`swap_ready`), and
the chordal law of `w.swap` is the mirror image of that of `w` (`N15_3.chordal_swap`). A confined
landing of the mirrored curve in the mirrored corridor is a confined landing of the curve
(`mirror_step`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N5_4

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3

/-! ### Readiness of the swapped word -/

theorem sum_filter_cast {n m : ℕ} (h : n = m) (x ρ : Fin m → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => x (Fin.cast h i) = 0), ρ (Fin.cast h i)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => x j = 0), ρ j := by
  subst h
  rfl

theorem thr_left_swap (w : Word) :
    (∑ i ∈ Finset.univ.filter (fun i => w.swap.xL i = 0), w.swap.ρL i) =
      ∑ j ∈ Finset.univ.filter (fun j => w.xR j = 0), w.ρR j := by
  rw [← sum_filter_cast (len_swap_left w) w.xR w.ρR]
  refine Finset.sum_congr ?_ fun i _ => ρL_swap w i
  ext i
  simp [xL_swap]

theorem thr_right_swap (w : Word) :
    (∑ i ∈ Finset.univ.filter (fun i => w.swap.xR i = 0), w.swap.ρR i) =
      ∑ j ∈ Finset.univ.filter (fun j => w.xL j = 0), w.ρL j := by
  rw [← sum_filter_cast (len_swap_right w) w.xL w.ρL]
  refine Finset.sum_congr ?_ fun i _ => ρR_swap w i
  ext i
  simp [xR_swap]

/-- **(W)** Readiness passes to the swapped word. -/
theorem swap_ready : ∀ w : Word, w.ready → w.swap.ready := by
  intro w ⟨ho, hthr⟩
  refine ⟨ordered_swap ho, fun h => hthr ?_⟩
  unfold InteractingSLE.ForceWord.ThresholdCondition at h ⊢
  rw [thr_left_swap, thr_right_swap] at h
  exact h.symm

/-! ### The mirror on the half-plane -/

theorem mirror_mem_half_iff (x : Sph) : mirror x ∈ half ↔ x ∈ half := by
  induction x using OnePoint.rec with
  | infty =>
    show pole ∈ half ↔ pole ∈ half
    exact Iff.rfl
  | coe z =>
    show pt (-(star z)) ∈ half ↔ pt z ∈ half
    have key : ∀ u : ℂ, pt u ∈ half ↔ 0 < u.im := fun u => by
      constructor
      · rintro ⟨v, hv, hvu⟩
        have : v = u := OnePoint.coe_injective hvu
        subst this
        exact hv
      · intro hu
        exact ⟨u, hu, rfl⟩
    rw [key, key]
    simp

theorem preimage_mirror_half : mirror ⁻¹' half = half :=
  Set.ext mirror_mem_half_iff

/-- The mirror as a homeomorphism of the sphere. -/
def mirrorHomeo : Sph ≃ₜ Sph where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  continuous_toFun := N3_2.continuous_mirror
  continuous_invFun := N3_2.continuous_mirror

theorem mirror_mem_frontier_half {x : Sph} (hx : x ∈ frontier half) : mirror x ∈ frontier half := by
  have h := mirrorHomeo.preimage_frontier half
  have e : (⇑mirrorHomeo) ⁻¹' half = half := preimage_mirror_half
  rw [e] at h
  have : mirror (mirror x) ∈ frontier half := by rw [mirror_mirror]; exact hx
  have h2 : mirror x ∈ (⇑mirrorHomeo) ⁻¹' frontier half := this
  rwa [h] at h2

theorem crosscut_cmap {a : Curve} (ha : Crosscut half a) : Crosscut half (cmap iso_mirror a) := by
  obtain ⟨hs, ho, h0, h1⟩ := ha
  refine ⟨fun s hs' t ht' hst => ?_, ?_, ?_, ?_⟩
  · rw [N1_3.run_cmap, N1_3.run_cmap] at hst
    exact hs hs' ht' (by simpa [mirror_mirror] using congrArg mirror hst)
  · rintro _ ⟨t, ht, rfl⟩
    rw [N1_3.run_cmap, mirror_mem_half_iff]
    exact ho ⟨t, ht, rfl⟩
  · show (cmap iso_mirror a).run 0 ∈ frontier half
    rw [N1_3.run_cmap]
    exact mirror_mem_frontier_half h0
  · show (cmap iso_mirror a).run 1 ∈ frontier half
    rw [N1_3.run_cmap]
    exact mirror_mem_frontier_half h1

theorem mirror_realPt (y : ℝ) : mirror (realPt y) = realPt (-y) := by
  show mirror (pt (y : ℂ)) = pt ((-y : ℝ) : ℂ)
  rw [mirror_pt]
  congr 1
  simp

theorem mirror_pt_zero : mirror (pt 0) = pt 0 := by
  rw [mirror_pt]
  simp

theorem mem_realPt_neg {J : Set ℝ} {x : Sph} (hx : x ∈ realPt '' J) :
    mirror x ∈ realPt '' (Neg.neg ⁻¹' J) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨-y, ?_, (mirror_realPt y).symm⟩
  show - -y ∈ J
  rwa [neg_neg]

theorem cum_swap_left (w : Word) (r : ℝ) : w.swap.cum .left r = w.cum .right r := by
  exact (sum_map_get w.right (fun p : ℝ × ℝ => (-p.1, p.2))
    (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0)).trans
    (Finset.sum_congr rfl fun i _ => by simp only [abs_neg]; rfl)

theorem cum_swap (w : Word) (e : Side) (r : ℝ) : w.swap.cum e r = w.cum e.opp r := by
  cases e
  · exact cum_swap_left w r
  · exact cum_swap_right w r

/-- A confined landing of the mirrored curve in the mirrored corridor. -/
theorem confinedLanding_of_cmap {c : Curve} {J : Set ℝ} {T U : Region} {d d' : Prop}
    (hd : d → d')
    (h : ConfinedLanding (cmap iso_mirror c) (Neg.neg ⁻¹' J) (mirror ⁻¹' T) (mirror ⁻¹' U) d') :
    ConfinedLanding c J T U d := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := h
  have hr : ∀ s, (cmap iso_mirror c).run s = mirror (c.run s) := N1_3.run_cmap iso_mirror c
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
  · rw [hr] at h1
    have := mem_realPt_neg h1
    rw [mirror_mirror] at this
    simpa using this
  · rintro _ ⟨s, hs, rfl⟩
    have := h2 ⟨s, hs, rfl⟩
    rw [hr] at this
    simpa [mirror_mirror] using this
  · intro s hs hn
    have := h3 s hs (by rw [hr, mirror_mem_half_iff]; exact hn)
    rw [hr] at this
    simpa [mirror_mirror] using this
  · intro hd0
    rintro _ ⟨s, hs, rfl⟩
    have := h4 (hd hd0) ⟨s, hs, rfl⟩
    rw [hr, mirror_mem_half_iff] at this
    exact this

/-- `Positive` through a measurable map. -/
theorem positive_of_map {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {f : Ω → Ω'} (hf : Measurable f) {A : Set Ω} {A' : Set Ω'} (hA : f ⁻¹' A' ⊆ A)
    (h : Positive (μ.map f) A') : Positive μ A := by
  obtain ⟨B, hB, hBA, hpos⟩ := h
  refine ⟨f ⁻¹' B, hf hB, (preimage_mono hBA).trans hA, ?_⟩
  rwa [Measure.map_apply hf hB] at hpos

/-- **(M)** The reflection step: the right side for `w.swap` gives the left side for `w`. -/
theorem mirror_step : ∀ k w, flowing k → w.ready → FixedCorridor k w.swap .right →
    FixedCorridor k w .left := by
  intro k w hk hw hR J r hJ hj hr a ha h0 h1 T U hT ht hU
  obtain ⟨hJo, hJc, hJs, hJr⟩ := hJ
  have hneg : Continuous fun x : ℝ => -x := continuous_neg
  have hJ' : OpenReading w.swap .right (Neg.neg ⁻¹' J) r := by
    refine ⟨hJo.preimage hneg, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · have : Neg.neg ⁻¹' J = (fun x : ℝ => -x) '' J := by
        ext y; simp
      rw [this]
      exact hJc.image _ hneg.continuousOn
    · have h1 : 0 < Side.left.sign * -y := hJs hy
      show 0 < Side.right.sign * y
      simp only [Side.sign] at h1 ⊢
      linarith
    · rw [cum_swap_right, ← abs_neg]
      exact hJr _ hy
  have hj' : Disjoint (Neg.neg ⁻¹' J) w.swap.marks :=
    Set.disjoint_left.2 fun y hy hm => Set.disjoint_left.1 hj hy (marks_swap hm)
  have hU' : mirror ⁻¹' U ∈ 𝓝 (pt 0) := by
    refine N3_2.continuous_mirror.continuousAt.preimage_mem_nhds ?_
    rw [mirror_pt_zero]
    exact hU
  have ht' : (cmap iso_mirror a).trace ⊆ mirror ⁻¹' T := by
    rintro _ ⟨s, hs, rfl⟩
    show mirror ((cmap iso_mirror a).run s) ∈ T
    rw [N1_3.run_cmap, mirror_mirror]
    exact ht ⟨s, hs, rfl⟩
  have h0' : (cmap iso_mirror a).start = pt 0 := by
    show (cmap iso_mirror a).run 0 = pt 0
    rw [N1_3.run_cmap]
    show mirror a.start = pt 0
    rw [h0, mirror_pt_zero]
  have h1' : (cmap iso_mirror a).finish ∈ realPt '' (Neg.neg ⁻¹' J) := by
    rw [finish_cmap]
    exact mem_realPt_neg h1
  have hpos := hR (Neg.neg ⁻¹' J) r hJ' hj' hr (cmap iso_mirror a) (crosscut_cmap ha) h0' h1'
    (mirror ⁻¹' T) (mirror ⁻¹' U) (hT.preimage N3_2.continuous_mirror) ht' hU'
  rw [chordal_swap hk.1 hw.1] at hpos
  refine positive_of_map (measurable_cmap iso_mirror) (fun c hc => ?_) hpos
  refine confinedLanding_of_cmap (fun hd e => ?_) hc
  rw [cum_swap]
  exact hd e.opp

/-- **Node 5.4 from the right side alone**, in the exact form of the frozen statement. -/
theorem n5_4_of_right
    (hright : ∀ k w, flowing k → w.ready → FixedCorridor k w .right)
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r) (hj : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k))
    (a : Curve) (ha : Crosscut half a) (h0 : a.start = pt 0) (h1 : a.finish ∈ realPt '' J)
    (T U : Region) (hT : IsOpen T) (ht : a.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} :=
  n5_4_of_sides hright swap_ready mirror_step k w hk hw s J r hJ hj hr a ha h0 h1 T U hT ht hU

end IGBlueprint.Lib.N5_4
