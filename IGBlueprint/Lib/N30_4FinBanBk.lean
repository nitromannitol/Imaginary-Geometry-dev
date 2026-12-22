import IGBlueprint.Lib.N30_4FinBanPl
import IGBlueprint.Lib.N30_2Fin

/-!
# Node 30.4, banks: the mean of the schedule at the banks of one ray

`sched_bank`: where the ray `i`, cut at a rational time, belongs to the observed set of the schedule, the mean of the
schedule minus the individual mean of this ray tends to zero in every conformal chart at its banks.
`odd_of_tendsto`: a harmonic function of a half disc which tends to zero at the diameter extends oddly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_4Fin

open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

/-- **Odd extension.** -/
theorem odd_of_tendsto {v : ℂ → ℝ} {R : ℝ} (hv : Harmonic (halfDisk R) v)
    (h0 : ∀ y ∈ Ioo (-R) R, Tendsto v (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) {u : ℝ} (hu : u ∈ Ioo 0 R) : oddAcross u v := by
  -- a bound on every smaller half disc
  have hbd : ∀ s ∈ Ioo 0 R, ∃ C : ℝ, ∀ w ∈ halfDisk s, |v w| ≤ C := by
    intro s hs
    let q : Set ℂ → Prop := fun B => ∃ C : ℝ, ∀ w ∈ B ∩ IGBlueprint.H, |v w| ≤ C
    have hK : IsCompact ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 s) :=
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
    have hq : q ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 s) := by
      refine hK.induction_on (p := q) ⟨0, fun w hw => absurd hw.1 (notMem_empty w)⟩ ?_ ?_ ?_
      · rintro A B hAB ⟨C, hC⟩
        exact ⟨C, fun w hw => hC w ⟨hAB hw.1, hw.2⟩⟩
      · rintro A B ⟨C, hC⟩ ⟨C', hC'⟩
        refine ⟨max C C', fun w hw => ?_⟩
        rcases hw.1 with h | h
        · exact (hC w ⟨h, hw.2⟩).trans (le_max_left _ _)
        · exact (hC' w ⟨h, hw.2⟩).trans (le_max_right _ _)
      · rintro w ⟨hw1, hw2⟩
        have hw3 : ‖w‖ < R := (mem_closedBall_zero_iff.1 hw2).trans_lt hs.2
        have key : ∃ C : ℝ, ∀ᶠ y in 𝓝[IGBlueprint.H] w, |v y| ≤ C := by
          rcases (show 0 ≤ w.im from hw1).lt_or_eq with h | h
          · have hwR : w ∈ halfDisk R := mem_halfDisk.2 ⟨h, hw3⟩
            have h1 := ((hv w hwR).1.continuousAt.abs).eventually (gt_mem_nhds (lt_add_one |v w|))
            exact ⟨_, (h1.mono fun y hy => le_of_lt hy).filter_mono nhdsWithin_le_nhds⟩
          · have e : w = (w.re : ℂ) := Complex.ext rfl h.symm
            have hy : w.re ∈ Ioo (-R) R := abs_lt.1 (by
              rw [e, Complex.norm_real, Real.norm_eq_abs] at hw3; exact hw3)
            have h1 := (h0 _ hy).eventually (ball_mem_nhds 0 one_pos)
            rw [← e] at h1
            exact ⟨1, h1.mono fun y hy => by
              have hy : dist (v y) 0 < 1 := hy
              rw [Real.dist_eq, sub_zero] at hy; exact hy.le⟩
        obtain ⟨C, hC⟩ := key
        obtain ⟨O, hO, hOw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hC
        exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, C, fun y hy => hOw hy⟩
    obtain ⟨C, hC⟩ := hq
    exact ⟨C, fun w hw => hC w ⟨⟨le_of_lt (show 0 < w.im from hw.1), ball_subset_closedBall hw.2⟩, hw.1⟩⟩
  refine (n26_2.2 u hu.1 v (hv.mono (halfDisk_mono hu.2.le)) ?_ 0 ⟨by linarith [hu.1], hu.1⟩ fun x hx _ =>
    h0 x ⟨by linarith [hx.1, hu.2], hx.2.trans hu.2⟩).2
  intro s hs
  obtain ⟨C, hC⟩ := hbd s ⟨hs.1, hs.2.trans hu.2⟩
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun w hw => (hC w hw).trans ?_⟩
  have h1 : 0 ≤ max 0 (-Real.log w.im) := le_max_left _ _
  have h2 : (0 : ℝ) < max C 1 := lt_max_of_lt_right one_pos
  nlinarith [le_max_left C 1]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
/-- The comparison with one request, in every conformal chart. -/
theorem core_conf {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} {h M₁ M' M : Ω → Fld b.U} {A₁ A : Ω → Window} {H : Type} [MeasurableSpace H] {R₁ : Ω → H}
    (hG : G ≤ mΩ) (hle : (letI := mΩ; readSigma P R₁) ≤ G) (hh : AEMeasurable h P)
    (hm₁ : letI := mΩ; SplitMean b P (readSigma P R₁) h A₁ M₁)
    (hm' : letI := mΩ; SplitMean b P G h (fun x => A₁ x ⊓ A x) M')
    (heq : ∀ᵐ x ∂P, A₁ x ⊓ A x = A x → M' x = M x) (hR₁ : AEMeasurable R₁ P) {a : H → Window} (ha : Measurable a)
    (hRa : ∀ᵐ x ∂P, a (R₁ x) = A₁ x) (hU : ∀ᵐ x ∂P, A₁ x ≤ b.U)
    (hw : ∀ᵐ x ∂P, IsClosed (b.wall (A₁ x)) ∧ IsPreconnected (b.wall (A₁ x))) :
    ∀ᵐ x ∂P, points (A x) ⊆ points (A₁ x) →
      ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ b.wall (A₁ x)) →
        MapsTo f (halfDisk R) (points (A x)) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => hvalue (M x - M₁ x) (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  classical
  obtain ⟨E, hEm, hEp, hE⟩ := exists_full_set (P := P) (p := fun x => a (R₁ x) = A₁ x ∧ R₁ x = hR₁.mk R₁ x ∧
    IsClosed (b.wall (A₁ x)) ∧ IsPreconnected (b.wall (A₁ x))) (by
      filter_upwards [hRa, hR₁.ae_eq_mk, hw] with x h1 h2 h3 using ⟨h1, h2, h3⟩)
  let K : Ω → Set ℂ := fun x => if x ∈ E then b.wall (A₁ x) else ∅
  have hKcl : ∀ x, IsClosed (K x) := fun x => by
    by_cases hx : x ∈ E
    · simpa only [K, ite_eq_left hx] using (hEp x hx).2.2.1
    · simpa only [K, ite_eq_right hx] using isClosed_empty
  have hKc : ∀ x, IsPreconnected (K x) := fun x => by
    by_cases hx : x ∈ E
    · simpa only [K, ite_eq_left hx] using (hEp x hx).2.2.2
    · simpa only [K, ite_eq_right hx] using isPreconnected_empty
  have hKA : ∀ᵐ x ∂P, b.wall (A₁ x) = K x := by
    filter_upwards [hE] with x hx
    simp only [K, ite_eq_left hx]
  have hKm : ∀ (c : ℂ) (t : ℝ), MeasurableSet[(letI := mΩ; readSigma P R₁)] {x | Disjoint (closedBall c t) (K x)} := by
    intro c t
    have hCm := ha (measurableSet_ball_wall b.U c t)
    refine meas_read (P := P) ?_ hCm ?_
    · have e : {x | Disjoint (closedBall c t) (K x)} = Eᶜ ∪ (E ∩ hR₁.mk R₁ ⁻¹' (a ⁻¹' {A : Window | Disjoint (closedBall c t) (points b.U \ points A)})) := by
        ext x
        by_cases hx : x ∈ E
        · simp only [K, mem_ofPred_eq, mem_union, mem_compl_iff, hx, not_true, false_or, mem_inter_iff, true_and,
            mem_preimage]
          rw [← (hEp x hx).2.1, (hEp x hx).1]
          rfl
        · simp [K, hx]
      rw [e]
      exact hEm.compl.union (hEm.inter (hR₁.measurable_mk hCm))
    · filter_upwards [hE] with x hx
      simp only [K, mem_ofPred_eq, ite_eq_left hx, mem_preimage]
      rw [(hEp x hx).1]
      rfl
  have key := bank_conf h25_5 hle hG hh (M₁ := M₁) (M := M') (A := A₁) (B := fun x => A₁ x ⊓ A x)
    (hU.mono fun x hx => ⟨inf_le_left, hx⟩) hm₁ hm' hKcl hKc hKm hKA
  filter_upwards [key, hKA, heq] with x h1 h2 h3 h4 f R hf h5 h6 t ht
  have e := window_top_iff.2 h4
  rw [e, h3 e] at h1
  exact h1 f R hf (h2 ▸ h5) h6 t ht

/-- What a ray shows until a time in the stage `k`. -/
theorem seen_stage {p : Seed} {U : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g) {k : ℕ} {T : ℝ}
    (hT : T ≤ Ray.endTime (around U z) g k) : (Ray.front U z g T).finiteTrace = (· + z) '' (g k).trace T := by
  have hl : N30_2Cpl.clockLevel (around U z) g T ≤ k := Nat.sInf_le hT
  rw [N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto]
  congr 1
  refine (N27_3K1.rcd_trace (g (N30_2Cpl.clockLevel (around U z) g T)) _).symm.trans ?_
  rw [h.level_absolute hl (N25_1Fin.Rg.clock_le ⟨k, hT⟩), N27_3K1.rcd_trace]

variable {n : ℕ} {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}

/-- **The mean of the schedule at the banks of one ray.** -/
theorem sched_bank (hs : d.samples P h γ) {A : Ω → Window} {M : Ω → Fld d.b.U}
    (hC : Compares d.b P h d.z γ A M) (hMh : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))) (hAU : ∀ x, A x ≤ d.b.U)
    (i : Fin n) (o : Option ℝ) (k : ℕ) :
    ∀ᵐ x ∂P, let e := γ x i k
      let T := stp o (exhauster (around d.b.U (d.z i)) k) e
      e.hasBanks d.p T ∧ (points (A x) ⊆ points d.b.U \ (· + d.z i) '' e.trace T →
        ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - d.z i ∈ e.trace T) →
          MapsTo f (halfDisk R) (points (A x)) → ∀ y ∈ Ioo (-R) R,
            Tendsto (fun w => hvalue (M x) (f w) - (e.mean d.p T (f w - d.z i) - d.θ i * d.p.σ))
              (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) := by
  have hf := hs.2.2.2
  have : IsProbabilityMeasure P := hf.2.1
  have hrg := ae_rg h21 h22 hs.1 hf
  have hex : Exhausts (around d.b.U (d.z i)) (exhauster (around d.b.U (d.z i))) := by
    obtain ⟨x, hx⟩ := hrg.exists
    exact (hx i).ex
  set V := around d.b.U (d.z i) with hV
  let s : Ω → Schedule n 1 := fun x => oneCut i o (exhauster V k) k (γ x)
  let A₁ : Ω → Window := fun x => Schedule.outside d.b.U d.z (γ x) (s x)
  obtain ⟨ha₁, -⟩ := one_request d P h γ hs i o (exhauster V k) k (hex.1 k).1 le_rfl
  obtain ⟨M₁, hSM, hown⟩ := own d hs i o (hex.1 k).1 (k := k) le_rfl
  have hC₁ := hC s ha₁ (ae_of_all _ fun x => ⟨0, by simp [s, oneCut]⟩)
  obtain ⟨hRm, a, ham, hRa⟩ := recovers_record hrg ha₁ .all
  have hthin := N30_2FinE.observed_thin d P h γ hs
  have hwall : ∀ᵐ x ∂P, d.b.wall (A₁ x) = (s x 0).seen d.b.U d.z (γ x) ∧
      IsCompact ((s x 0).seen d.b.U d.z (γ x)) ∧ IsConnected ((s x 0).seen d.b.U d.z (γ x)) ∧
      (s x 0).seen d.b.U d.z (γ x) = (· + d.z i) '' (γ x i k).trace (stp o (exhauster V k) (γ x i k)) := by
    filter_upwards [hthin, hrg] with x hx hrx
    have hT : stp o (exhauster V k) (γ x i k) ≤ Ray.endTime V (γ x i) k := by
      rcases o with - | q
      · exact le_rfl
      · exact min_le_right _ _
    obtain ⟨h1, h2, h3, -, h5⟩ := hx 1 (s x) (fun j => ⟨k, hT⟩) (fun j => by simp [s, oneCut])
    have e : ⋃ j, (s x j).seen d.b.U d.z (γ x) = (s x 0).seen d.b.U d.z (γ x) := by
      ext w; simp [mem_iUnion, Fin.exists_fin_one]
    simp only [e] at h1 h2 h3
    refine ⟨?_, h1, (h5 0 (by simp [s, oneCut])).1, seen_stage (hrx i) hT⟩
    show points d.b.U \ points (Schedule.outside d.b.U d.z (γ x) (s x)) = _
    rw [points_outside, e, h1.isClosed.closure_eq,
      sdiff_sdiff_right_self]
    exact inter_eq_right.2 h2
  have hw : ∀ᵐ x ∂P, IsClosed (d.b.wall (A₁ x)) ∧ IsPreconnected (d.b.wall (A₁ x)) := by
    filter_upwards [hwall] with x hx
    rw [hx.1]
    exact ⟨hx.2.1.isClosed, hx.2.2.1.isPreconnected⟩
  have hU : ∀ᵐ x ∂P, A₁ x ≤ d.b.U := ae_of_all _ fun x => outside_le _ _ _ _
  have key : ∀ᵐ x ∂P, points (A x) ⊆ points (A₁ x) →
      ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ d.b.wall (A₁ x)) →
        MapsTo f (halfDisk R) (points (A x)) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => hvalue (M x - M₁ x) (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
    match hC₁ with
    | ⟨G, M', h1, h2, h3, h4⟩ => exact core_conf (mΩ := mΩ) (G := G) h1 h2 hf.2.2.1.1 hSM h3 h4 hRm ham hRa hU hw
  filter_upwards [key, hwall, hSM.2.2.2.1, hown, hMh] with x h1 h2 h3 h4 h5
  obtain ⟨h6, h7, h8⟩ := h4
  refine ⟨h7, fun h9 f R hf hr hT y hy => ?_⟩
  have h10 : points (A x) ⊆ points (A₁ x) := h9.trans h6.symm.subset
  have hr0 : ∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ d.b.wall (A₁ x) := fun y hy => by
    rw [h2.1, h2.2.2.2]
    exact ⟨_, hr y hy, sub_add_cancel _ _⟩
  have t1 := h1 h10 f R hf hr0 hT y hy
  have t2 := h8 f R hf hr (hT.mono_right h9) y hy
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine t3.congr' ?_
  filter_upwards [halfDisk_mem_nhdsWithin hy] with w hw
  have hw' := hT hw
  rw [HD.value_sub (A x).isOpen (hAU x) h5 (HD.mono h3 h10) hw']
  ring

end IGBlueprint.Lib.N30_4Fin
