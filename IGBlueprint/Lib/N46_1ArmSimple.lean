import IGBlueprint.Lib.N29_13FinCar
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N28_4FinPolar
import IGBlueprint.Lib.N46_1ArmStart

/-! 46.1, the two arms are simple: each regular ray which leaves each of its pieces again (so each one which goes to infinity) never comes back to a point. Two visits of
a point are two flow lines of one angle in one plane field, so for `q <= 8/3` they run together from there on; hence the
ray stays in the compact set which it has drawn. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

/-- The path leaves each of its pieces again. -/
def ArmEscapes (z : ℝ → ℂ) : Prop := ∀ s t : ℝ, 0 ≤ s → s < t → ∃ r ≥ t, z r ∉ z '' Icc s t

theorem armEscapes_of_tendsto {z : ℝ → ℂ} (hz : Continuous z) (htop : Tendsto (Complex.re ∘ z) atTop atTop) :
    ArmEscapes z := by
  intro s t _ _
  obtain ⟨M, hM⟩ := ((isCompact_Icc.image hz : IsCompact (z '' Icc s t)).image Complex.continuous_re).bddAbove
  obtain ⟨r, h1, h2⟩ := ((htop.eventually_gt_atTop M).and (eventually_ge_atTop t)).exists
  exact ⟨r, h2, fun h => absurd (hM (mem_image_of_mem _ h)) (not_le.2 h1)⟩

/-- A path which leaves each of its pieces again, and which at each double point runs forward along its past, is
simple. -/
theorem simple_of_merge {z : ℝ → ℂ} (hz : Continuous z) (hesc : ArmEscapes z)
    (hm : ∀ s t, 0 < s → 0 < t → z s = z t → ∃ u > s, ∃ σ : ℝ → ℝ, σ s = t ∧ ContinuousOn σ (Icc s u) ∧
      StrictMonoOn σ (Icc s u) ∧ ∀ r ∈ Icc s u, z (σ r) = z r)
    (h0 : ∀ t > 0, z t ≠ z 0) : InjOn z (Ici 0) := by
  have key : ∀ s t, 0 ≤ s → s < t → z s ≠ z t := by
    intro s t hs hst he
    rcases hs.lt_or_eq with hs | rfl
    swap
    · exact h0 t hst he.symm
    set K := z '' Icc s t with hKd
    have hK : IsCompact K := isCompact_Icc.image hz
    set S := {r | t ≤ r ∧ z r ∉ K} with hSd
    have hne : S.Nonempty := by
      obtain ⟨r, h1, h2⟩ := hesc s t hs.le hst
      exact ⟨r, h1, h2⟩
    have hbdd : BddBelow S := ⟨t, fun r hr => hr.1⟩
    have htτ : t ≤ sInf S := le_csInf hne fun r hr => hr.1
    have hin : Ico s (sInf S) ⊆ z ⁻¹' K := by
      intro r hr
      rcases le_or_gt r t with h | h
      · exact ⟨r, ⟨hr.1, h⟩, rfl⟩
      · by_contra hn
        exact absurd (csInf_le hbdd ⟨h.le, hn⟩) (not_le.2 hr.2)
    have hτK : z (sInf S) ∈ K := by
      have h1 : sInf S ∈ closure (Ico s (sInf S)) := by
        rw [closure_Ico (by linarith : s < sInf S).ne]
        exact ⟨by linarith, le_rfl⟩
      exact (hK.isClosed.preimage hz).closure_subset_iff.2 hin h1
    obtain ⟨v, hv, hvτ⟩ : ∃ v ∈ Ico s t, z v = z (sInf S) := by
      obtain ⟨v, hv, he'⟩ := hτK
      rcases hv.2.lt_or_eq with h | h
      · exact ⟨v, ⟨hv.1, h⟩, he'⟩
      · exact ⟨s, ⟨le_rfl, hst⟩, by rw [he, ← h]; exact he'⟩
    obtain ⟨u, hu, σ, hσ0, hσc, hσm, hσz⟩ :=
      hm v (sInf S) (lt_of_lt_of_le hs hv.1) (by linarith) hvτ
    have hm' : v < min u t := lt_min hu hv.2
    have hsub : Icc v (min u t) ⊆ Icc v u := Icc_subset_Icc_right (min_le_left _ _)
    have hgt : sInf S < σ (min u t) := by
      have := hσm ⟨le_rfl, hu.le⟩ (hsub ⟨hm'.le, le_rfl⟩) hm'
      rwa [hσ0] at this
    have hnew : ∀ r ∈ Icc (sInf S) (σ (min u t)), z r ∈ K := by
      intro r hr
      have := intermediate_value_Icc hm'.le (hσc.mono hsub)
      rw [hσ0] at this
      obtain ⟨q, hq, rfl⟩ := this hr
      rw [hσz q (hsub hq)]
      exact ⟨q, ⟨le_trans hv.1 hq.1, hq.2.trans (min_le_right _ _)⟩, rfl⟩
    have : σ (min u t) ≤ sInf S := le_csInf hne fun r hr => by
      by_contra hlt
      exact hr.2 (hnew r ⟨csInf_le hbdd hr, (not_le.1 hlt).le⟩)
    linarith
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact absurd he (key a b ha h)
  · exact h
  · exact absurd he.symm (key b a hb h)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- A flow line from any seed does not pass through a given point. -/
theorem ae_ray_ne (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s, ln F θ z h s ≠ w := by
  rcases eq_or_ne z w with rfl | hne
  · exact (ae_ray hk hF θ z).mono fun h h1 s => h1.ne_seed s
  have h1 := N28_4Fin.ae_notMem_range (good hk) hk.2 (sub_ne_zero.2 hne.symm)
  rw [← N24_5.Closed.map_fst_entrance (good hk)] at h1
  have h2 := ae_read (good hk) hF z (θ * (sd k).σ) (Q := fun y => w - z ∉ range y.1.η)
    (ae_of_ae_map measurable_fst.aemeasurable h1)
  exact h2.mono fun h hh s he => hh ⟨_, eq_sub_of_add_eq (show _ + z = w from he)⟩

/-- A ray of 29.12 which leaves each of its pieces again is simple. -/
theorem ae_offGraph_simple (p : Seed) (hp : p.good) (hk : flowing p.q) (hk' : p.q ≤ 8/3) (u : ℂ) (v : ℝ) :
    ∀ᵐ h ∂(Background.plane p.r).law,
      let a := offGraph (.plane p.r) p u v h
      Continuous a.u ∧ a.u 0 = u ∧ (ArmEscapes a.u → InjOn a.u (Ici 0)) := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 h28 hk
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hk) hk.2
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ * (sd p.q).σ = v := ⟨v / (sd p.q).σ, div_mul_cancel₀ v hσ⟩
  have hb : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, N21_2.seed_r_pos hp⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hQ : ∀ᵐ g ∂plaw (sd p.q), Gd hk hG F φ (Complex.exp u) g ∧
      (∀ i j s t, ln F φ (rs i) g s = ln F φ (rs j) g t → Co (ln F φ (rs i) g) (ln F φ (rs j) g) s t) ∧
      ∀ i s, ln F φ (rs i) g s ≠ Complex.exp u := by
    have h2 : ∀ᵐ g ∂plaw (sd p.q), ∀ i j s t, ln F φ (rs i) g s = ln F φ (rs j) g t →
        Co (ln F φ (rs i) g) (ln F φ (rs j) g) s t := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      exact (ae_contact frozen27_5 h28 hk hG hF φ (rs i) (rs j)).mono fun g hg s t hst => (hg s t hst).2 hk'
    exact (ae_gd frozen27_3 frozen27_5 h28 hk hG hF φ (Complex.exp u)).and
      (h2.and (ae_all_iff.2 fun i => ae_ray_ne hk hF φ (rs i) (Complex.exp u)))
  have h1 := part_one frozen27_3 frozen27_5 h28 hp hk.2 hb (u := u) v trivial
  filter_upwards [h1.2, ae_gh frozen27_3 frozen27_5 h28 hp hk hb hG hF φ (Complex.exp u),
    ae_lift hk hp hb hQ] with h h2 h3 h4
  dsimp only
  set a := offGraph (.plane p.r) p u v h with ha
  have hc : Continuous a.u := h2.1.1.1
  have h0 : ∀ t ≤ 0, a.u t = u := h2.1.1.2.1
  have hfl : ∀ t > 0, Fl hk hG F φ (Complex.exp u) p h a.u t := fun t ht => fl_of_cont hφ h3 h2.1 ht
  refine ⟨hc, h0 0 le_rfl, fun hesc => simple_of_merge hc hesc (fun s t hs ht he => ?_) (fun t ht he => ?_)⟩
  · obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -, -, -⟩ := id (hfl s hs)
    obtain ⟨g, hg, hf⟩ := h4 L hL
    obtain ⟨i, v1, v1', -, -, g1, -⟩ := (hfl s hs).chart hL hg.1 hf hx hlog one_pos
    rw [he] at hx hlog
    obtain ⟨j, v2, v2', -, -, g2, -⟩ := (hfl t ht).chart hL hg.1 hf hx hlog one_pos
    have hco := hg.2.1 i j v1 v2 (by rw [g1.pos, g2.pos, he])
    obtain ⟨b, hb', σ, hσ0, hσ⟩ := (g1.co.trans hco).trans g2.co.symm
    have hcd : ContinuousOn (fun r => a.u (σ r) - a.u r) (Icc s b) :=
      (hc.comp_continuousOn hσ.cont).sub hc.continuousOn
    have hd0 : a.u (σ s) - a.u s = 0 := by rw [hσ0, he, sub_self]
    have hsm : ∀ᶠ r in 𝓝[Icc s b] s, ‖a.u (σ r) - a.u r‖ < 2 * π := by
      have := (hcd s ⟨le_rfl, hb'.le⟩).norm
      refine this.eventually (Iio_mem_nhds ?_)
      show ‖a.u (σ s) - a.u s‖ < 2 * π
      rw [hd0, norm_zero]; positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsm
    have hsub : Icc s (min b (s + δ/2)) ⊆ Icc s b := Icc_subset_Icc_right (min_le_left _ _)
    refine ⟨min b (s + δ/2), lt_min hb' (by linarith), σ, hσ0, hσ.cont.mono hsub, hσ.mono.mono hsub,
      fun r hr => ?_⟩
    have h5 : ‖a.u (σ r) - a.u r‖ < 2 * π := by
      refine hball ⟨?_, hsub hr⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
      linarith [hr.2.trans (min_le_right _ _)]
    have h6 : Complex.exp (a.u (σ r)) = Complex.exp (a.u r) := hσ.pos r (hsub hr)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h6
    have h7 : ‖a.u (σ r) - a.u r‖ = |(n : ℝ)| * (2 * π) := by
      rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    rw [h7] at h5
    have h8 : |(n : ℝ)| < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : (0:ℝ) ≤ 2 * π)
      linarith
    have h9 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h8)
    rw [hn, h9]; simp
  · rw [h0 0 le_rfl] at he
    obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -, -, -⟩ := id (hfl t ht)
    obtain ⟨g, hg, hf⟩ := h4 L hL
    obtain ⟨i, v1, v1', -, -, g1, -⟩ := (hfl t ht).chart hL hg.1 hf hx hlog one_pos
    exact hg.2.2 i v1 (by rw [g1.pos, he])

/-- The two arms are continuous, start at the label, and are simple if they leave each of their pieces again. -/
theorem ae_arms_simple_escape (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ) :
    ∀ᵐ x ∂wpField p.r,
      (Continuous (regularArms p x.rep u).1.u ∧ (regularArms p x.rep u).1.u 0 = u ∧
        (ArmEscapes (regularArms p x.rep u).1.u → InjOn (regularArms p x.rep u).1.u (Ici 0))) ∧
      (Continuous (regularArms p x.rep u).2.u ∧ (regularArms p x.rep u).2.u 0 = u ∧
        (ArmEscapes (regularArms p x.rep u).2.u → InjOn (regularArms p x.rep u).2.u (Ici 0))) := by
  have hq : p.q = 16 / K := by rw [hp.2.1]; rfl
  have hK0 : 0 < K := by linarith
  have hq2 : p.q ≤ 2 := by
    rw [hq, div_le_iff₀ hK0]; linarith
  have hk : flowing p.q := ⟨by rw [hq]; positivity, by linarith⟩
  have hr := N21_2.seed_r_pos hp.2.2.1
  have key : ∀ v, ∀ᵐ x ∂wpField p.r, Continuous (regularStart p x.rep u v).u ∧
      (regularStart p x.rep u v).u 0 = u ∧
      (ArmEscapes (regularStart p x.rep u v).u → InjOn (regularStart p x.rep u v).u (Ici 0)) := by
    intro v
    have h := ae_offGraph_simple p hp.2.2.1 hk (by linarith) u v
    rw [N28_3.plane_background_law hp.2.2.1] at h
    refine (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h).mono fun x hx => ?_
    rw [regularStart_rep hr x u v]
    exact hx
  exact (key (period p.q / 4)).and (key (3 * period p.q / 4))

/-- The two arms are continuous, start at the label, and are simple if they go to infinity. -/
theorem ae_arms_simple (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ) :
    ∀ᵐ x ∂wpField p.r,
      (Continuous (regularArms p x.rep u).1.u ∧ (regularArms p x.rep u).1.u 0 = u ∧
        ((regularArms p x.rep u).1.toInfinity → InjOn (regularArms p x.rep u).1.u (Ici 0))) ∧
      (Continuous (regularArms p x.rep u).2.u ∧ (regularArms p x.rep u).2.u 0 = u ∧
        ((regularArms p x.rep u).2.toInfinity → InjOn (regularArms p x.rep u).2.u (Ici 0))) := by
  filter_upwards [ae_arms_simple_escape K p hK hp u] with x h
  exact ⟨⟨h.1.1, h.1.2.1, fun hi => h.1.2.2 (armEscapes_of_tendsto h.1.1 hi)⟩,
    ⟨h.2.1, h.2.2.1, fun hi => h.2.2.2 (armEscapes_of_tendsto h.2.1 hi)⟩⟩

end IGBlueprint.Lib.N46_1
