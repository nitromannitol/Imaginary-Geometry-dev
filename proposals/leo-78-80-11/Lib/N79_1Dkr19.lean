import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.N81_2FinGmkA

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 19320 to 19652. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_Marks
set_option autoImplicit false

noncomputable section

/-! ### Splitting a join, and cancelling its first piece -/
namespace IGBlueprint.Cut79
open IGBlueprint IGBlueprint.Lib MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open scoped NNReal ENNReal Real Classical
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- a part of a curve read in another clock -/
theorem part_of79 {d : Curve} {G : ℝ → Sph} {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (hm : MonotoneOn σ (Icc a b)) (hr : ∀ t ∈ Icc a b, d.run (σ t) = G t) :
    d.part (σ a) (σ b) = Curve.ofFun fun s => G (a + (b - a) * s) := by
  have aff_mem : ∀ {s : ℝ}, s ∈ unitInterval → a + (b - a) * s ∈ Icc a b := fun {s} hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hA : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hB : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hle : σ a ≤ σ b := hm hA hB hab
  rcases hle.eq_or_lt with he | hlt
  · refine N1_2.ofFun_congr fun s hs => ?_
    have h1 := aff_mem hs
    have h2 : σ (a + (b - a) * s) = σ a := le_antisymm ((hm h1 hB h1.2).trans he.ge) (hm hA h1 h1.1)
    rw [← hr _ h1, h2, ← he, sub_self, zero_mul, add_zero]
  · have hd : 0 < σ b - σ a := by linarith
    let ψ : ℝ → ℝ := fun s => (σ (a + (b - a) * s) - σ a) / (σ b - σ a)
    have hc : ContinuousOn ψ unitInterval :=
      ((hσ.comp (by fun_prop) fun s hs => aff_mem hs).sub continuousOn_const).div_const _
    have hmψ : MonotoneOn ψ unitInterval := fun s hs t ht hst => by
      refine div_le_div_of_nonneg_right (sub_le_sub_right (hm (aff_mem hs) (aff_mem ht) ?_) _) hd.le
      nlinarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    have h1 : ψ 1 = 1 := by
      show (σ (a + (b - a) * 1) - σ a) / (σ b - σ a) = 1
      rw [show a + (b - a) * 1 = b by ring, div_self hd.ne']
    have hF : ContinuousOn (fun s => d.run (σ a + (σ b - σ a) * s)) unitInterval :=
      ((N17_2Window.continuous_run d).comp (by fun_prop)).continuousOn
    have key := StrongMarkov.ofFun_comp' (φ := ψ) hF (fun s hs => ⟨h0 ▸ hmψ ⟨le_rfl, zero_le_one⟩ hs hs.1,
      h1 ▸ hmψ hs ⟨zero_le_one, le_rfl⟩ hs.2⟩) hc hmψ h0 h1
    refine key.symm.trans (N1_2.ofFun_congr fun s hs => ?_)
    rw [← hr _ (aff_mem hs)]
    show d.run (σ a + (σ b - σ a) * ((σ (a + (b - a) * s) - σ a) / (σ b - σ a))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem join_split79 {X Y : Curve} (h : X.finish = Y.start) :
    ∃ θ ∈ Icc (0 : ℝ) 1, (X.join Y).part 0 θ = X ∧ (X.join Y).part θ 1 = Y := by
  have hc : Continuous (N1_1J.joinF X Y) := N1_1J.continuous_joinF h
  obtain ⟨κ, hκ⟩ := exists_clocked hc.continuousOn
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (X.join Y).part (κ a) (κ b) =
      Curve.ofFun fun s => N1_1J.joinF X Y (a + (b - a) * s) := fun a b ha hab hb =>
    part_of79 (d := X.join Y) hab (hκ.cont.mono (Icc_subset_Icc ha hb)) (hκ.mono.mono (Icc_subset_Icc ha hb))
      fun t ht => hκ.run t (Icc_subset_Icc ha hb ht)
  refine ⟨κ (1 / 2), hκ.maps hh, ?_, ?_⟩
  · have := key 0 (1 / 2) le_rfl hh.1 hh.2
    rw [hκ.zero] at this
    rw [this]
    refine (N1_2.ofFun_congr (g := X.run) fun s hs => ?_).trans (N62_7Fin.ofFun_run X)
    have h1 : 0 + (1 / 2 - 0) * s ≤ 1 / 2 := by linarith [hs.2]
    refine (ite_eq_left h1).trans ?_
    congr 1; ring
  · have := key (1 / 2) 1 hh.1 hh.2 le_rfl
    rw [hκ.one] at this
    rw [this]
    refine (N1_2.ofFun_congr (g := Y.run) fun s hs => ?_).trans (N62_7Fin.ofFun_run Y)
    change (if 1 / 2 + (1 - 1 / 2) * s ≤ 1 / 2 then X.run (2 * (1 / 2 + (1 - 1 / 2) * s)) else
      Y.run (2 * (1 / 2 + (1 - 1 / 2) * s) - 1)) = Y.run s
    split_ifs with h1
    · have h0 : s = 0 := by linarith [hs.1]
      rw [h0, show 2 * (1 / 2 + (1 - 1 / 2) * (0 : ℝ)) = 1 by norm_num]
      exact h
    · congr 1; ring

theorem join_left_cancel79 {X Y Y' : Curve} (h : X.finish = Y.start) (h' : X.finish = Y'.start)
    (hL : 0 < N1_1.Lc (X.join Y)) (e : X.join Y = X.join Y') : Y = Y' := by
  obtain ⟨θ, hθ, h1, h2⟩ := join_split79 h
  obtain ⟨θ', hθ', h1', h2'⟩ := join_split79 h'
  rw [← e] at h1' h2'
  have h3 := congrArg N1_1.Lc (h1.trans h1'.symm)
  rw [N1_1.Lc_part _ hθ, N1_1.Lc_part _ hθ'] at h3
  have h4 : θ = θ' := mul_right_cancel₀ hL.ne' h3
  rw [← h2, ← h2', h4]

/-- a curve whose trace has two points has positive clock -/
theorem Lc_pos79 {c : Curve} (h : c.trace.Nontrivial) : 0 < N1_1.Lc c := by
  refine lt_of_le_of_ne (N1_1.Lc_nonneg c) fun h0 => ?_
  have hs := (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have hs' : ∀ t : unitInterval, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 := hs
  have hz : Curve.clock c.rep 1 = 0 := h0.symm
  have hc : ∀ t : unitInterval, c.rep t = c.rep 0 := fun t =>
    (N4_3Rep.eq_of_clock_eq c.rep (unitInterval.nonneg t : (0 : unitInterval) ≤ t)
      (by rw [hs' t, hs' 0, hz, mul_zero, mul_zero])).symm
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hmem : ∀ z ∈ c.trace, z = c.rep 0 := by
    rintro z ⟨t, ht, rfl⟩
    rw [show c.run t = c.rep ⟨t, ht⟩ from N17_2Chart.run_coe c ⟨t, ht⟩]
    exact hc _
  exact hxy ((hmem x hx).trans (hmem y hy).symm)

/-- the trace of a generated reference line is not one point -/
theorem prefix_nontrivial79 {e : PlaneRay} (hg : e.generated) (t : ℝ) : (e.prefixTo t).trace.Nontrivial := by
  have htr : ∀ s, (e.prefixTo s).trace = pt '' e.trace s := fun s => by
    rw [N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg s), N15_3G1Cut.trace_ofRaw, N30_1PrefixParts.range_prefixRaw]
    rfl
  rw [htr]
  refine Nontrivial.image ?_ OnePoint.coe_injective
  have h0 : ∀ s, (0 : ℂ) ∈ e.trace s := fun s => mem_insert _ _
  by_contra hn
  have h1 : (e.trace t).Subsingleton := Set.not_nontrivial_iff.1 hn
  have h2 : e.trace (t - 1) = e.trace t := by
    refine Subset.antisymm (insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))) fun z hz => ?_
    rw [h1 hz (h0 t)]
    exact h0 _
  have := N27_1.PrefixPath.time_eq_of_trace_eq hg hg h2
  linarith

/-! ### A line is fixed by its image in the cut domain -/
/-- the times at which the curve is off the edge are dense -/
def Inner (A : Curve) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ c : ℚ, a < c ∧ c < b ∧ 0 < (value (A.run c)).re

theorem Inner.real {A : Curve} (h : Inner A) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (A.run c)).re := by
  obtain ⟨a, hua, hav⟩ := exists_rat_btwn huv
  obtain ⟨b, hab, hbv⟩ := exists_rat_btwn hav
  obtain ⟨c, h1, h2, h3⟩ := h a b (by exact_mod_cast hu.trans hua.le) (by exact_mod_cast hab)
    (by exact_mod_cast hbv.le.trans hv)
  exact ⟨c, hua.trans (by exact_mod_cast h1), lt_trans (by exact_mod_cast h2) hbv, h3⟩

/-- the image of a line with dense inner times has a strictly increasing clock -/
theorem strict_of_dense79 {m : ℝ} {g : ℂ → Sph} {B : Curve} {F : ℝ → Sph} {φ : ℝ → ℝ} (hB : B.Simple)
    (hF : ∀ u, F u = g (value (B.run u))) (hφ : Clocked F φ)
    (hc : ContinuousOn (fun u => value (B.run u)) (Icc 0 1))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)))
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, (value (B.run u)).re ∈ Ico 0 m)
    (hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip m, ∀ w' : ℂ, w'.re ∈ Ico 0 m → g w' = g w →
      ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ)
    (hdense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (B.run c)).re) :
    StrictMonoOn φ (Icc 0 1) := by
  intro u hu v hv huv
  refine lt_of_le_of_ne (hφ.mono hu hv huv.le) fun h => ?_
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hτ : ‖IGBlueprint.Lib.N79_1RingEdge.τ‖ = 2 * π := by
    unfold IGBlueprint.Lib.N79_1RingEdge.τ
    simp [abs_of_pos Real.pi_pos]
  have hconst : ∀ t ∈ Icc u v, F t = F u := fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    have h1 : φ t = φ u := le_antisymm (h ▸ hφ.mono ht' hv ht.2) (hφ.mono hu ht' ht.1)
    rw [← hφ.run t ht', h1, hφ.run u hu]
  obtain ⟨c, huc, hcv, hpos⟩ := hdense u v hu.1 huv hv.2
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans huc.le, hcv.le.trans hv.2⟩
  have hcw : ContinuousWithinAt α (Icc 0 1) c := hc c hc01
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] c, dist (α t) (α c) < 2 * π ∧ 0 < (α t).re :=
    (Metric.tendsto_nhds.1 hcw _ Real.two_pi_pos).and
      ((Complex.continuous_re.continuousAt.comp_continuousWithinAt hcw).eventually (lt_mem_nhds hpos))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨t, hct, htb⟩ := exists_between (lt_min hcv (lt_add_of_pos_right c hδ))
  have htv : t < v := htb.trans_le (min_le_left _ _)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hc01.1.trans hct.le, htv.le.trans hv.2⟩
  have htδ : t ∈ Metric.ball c δ ∩ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ht01⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hct)]
    have := htb.trans_le (min_le_right _ _)
    linarith
  obtain ⟨hd, -⟩ := hsub htδ
  have hFeq : g (α t) = g (α c) := by
    have := (hconst t ⟨huc.le.trans hct.le, htv.le⟩).trans (hconst c ⟨huc.le, hcv.le⟩).symm
    rwa [hF, hF] at this
  obtain ⟨n, hn⟩ := hinj (α c) ⟨hpos, (hm c hc01).2⟩ (α t) (hm t ht01) hFeq
  have hn0 : n = 0 := by
    rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, hτ, Complex.norm_intCast] at hd
    have h1 : |(n : ℝ)| < 1 := by
      by_contra h'
      have := mul_le_mul_of_nonneg_right (not_lt.1 h') Real.two_pi_pos.le
      linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
  have : B.run t = B.run c := by rw [hr t ht01, hr c hc01]; exact congrArg pt hn
  exact hct.ne' (hB ht01 hc01 this)

/-- two lines from the same point with the same image in the cut domain are equal -/
theorem lift_unique79 {m : ℝ} {g : ℂ → Sph} {B B' : Curve} (hB : B.Simple) (hB' : B'.Simple)
    (hc : ContinuousOn (fun u => value (B.run u)) (Icc 0 1)) (hc' : ContinuousOn (fun u => value (B'.run u)) (Icc 0 1))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)))
    (hr' : ∀ u ∈ Icc (0 : ℝ) 1, B'.run u = pt (value (B'.run u)))
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, (value (B.run u)).re ∈ Ico 0 m)
    (hm' : ∀ u ∈ Icc (0 : ℝ) 1, (value (B'.run u)).re ∈ Ico 0 m)
    (h0 : B.start = B'.start)
    (hg : ContinuousOn (g ∘ value) B.trace) (hg' : ContinuousOn (g ∘ value) B'.trace)
    (hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip m, ∀ w' : ℂ, w'.re ∈ Ico 0 m → g w' = g w →
      ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ)
    (hdense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (B.run c)).re)
    (hdense' : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (B'.run c)).re)
    (e : B.map (g ∘ value) = B'.map (g ∘ value)) : B = B' := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set α' : ℝ → ℂ := fun u => value (B'.run u) with hα'
  set F : ℝ → Sph := fun u => g (α u) with hF
  set F' : ℝ → Sph := fun u => g (α' u) with hF'
  have hrun : Continuous B.run := N17_2Window.continuous_run B
  have hrun' : Continuous B'.run := N17_2Window.continuous_run B'
  have hFc : ContinuousOn F (Icc 0 1) := hg.comp hrun.continuousOn fun u hu => mem_image_of_mem _ hu
  have hF'c : ContinuousOn F' (Icc 0 1) := hg'.comp hrun'.continuousOn fun u hu => mem_image_of_mem _ hu
  change Curve.ofFun F = Curve.ofFun F' at e
  obtain ⟨φ, hφ⟩ := exists_clocked hFc
  obtain ⟨φ', hφ'⟩ := exists_clocked hF'c
  have hstrict : StrictMonoOn φ (Icc 0 1) :=
    strict_of_dense79 (g := g) hB (fun _ => rfl) hφ hc hr hm hinj hdense
  have hstrict' : StrictMonoOn φ' (Icc 0 1) :=
    strict_of_dense79 (g := g) hB' (fun _ => rfl) hφ' hc' hr' hm' hinj hdense'
  -- both clocks as order isomorphisms of the unit interval
  have iso : ∀ (ψ : ℝ → ℝ), MapsTo ψ (Icc 0 1) (Icc 0 1) → SurjOn ψ (Icc 0 1) (Icc 0 1) →
      StrictMonoOn ψ (Icc 0 1) → ∃ E : unitInterval ≃o unitInterval, ∀ t : unitInterval, (E t : ℝ) = ψ t := by
    intro ψ hmaps hsurj hmono
    let f : unitInterval → unitInterval := fun t => ⟨ψ t, hmaps t.2⟩
    have hf : StrictMono f := fun a b hab => hmono a.2 b.2 hab
    have hs : Function.Surjective f := fun y => by
      obtain ⟨x, hx, hxy⟩ := hsurj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact ⟨hf.orderIsoOfSurjective f hs, fun t => rfl⟩
  obtain ⟨E, hE⟩ := iso φ hφ.maps hφ.surj hstrict
  obtain ⟨E', hE'⟩ := iso φ' hφ'.maps hφ'.surj hstrict'
  set β : unitInterval → ℂ := fun t => α (E.symm t) with hβ
  set β' : unitInterval → ℂ := fun t => α' (E'.symm t) with hβ'
  have hsame : ∀ t : unitInterval, g (β' t) = g (β t) := by
    intro t
    have h1 := hφ.run (E.symm t : ℝ) (E.symm t).2
    have h2 := hφ'.run (E'.symm t : ℝ) (E'.symm t).2
    rw [← hE, E.apply_symm_apply] at h1
    rw [← hE', E'.apply_symm_apply] at h2
    rw [e] at h1
    exact h2.symm.trans h1
  have hβc : Continuous β := hc.comp_continuous (continuous_subtype_val.comp E.symm.continuous) fun t => (E.symm t).2
  have hβ'c : Continuous β' :=
    hc'.comp_continuous (continuous_subtype_val.comp E'.symm.continuous) fun t => (E'.symm t).2
  set d : unitInterval → ℂ := fun t => β' t - β t with hd
  have hdc : Continuous d := hβ'c.sub hβc
  -- the times where `B` is off the edge are dense
  have hD : Dense {t : unitInterval | 0 < (β t).re} := by
    have h1 : Dense {s : unitInterval | 0 < (α s).re} := by
      refine dense_of_exists_between fun a b hab => ?_
      obtain ⟨c, h1, h2, h3⟩ := hdense a b a.2.1 hab b.2.2
      exact ⟨⟨c, a.2.1.trans h1.le, h2.le.trans b.2.2⟩, h3, h1, h2⟩
    have h2 : {t : unitInterval | 0 < (β t).re} = E.toHomeomorph '' {s | 0 < (α s).re} := by
      ext t
      constructor
      · intro ht
        exact ⟨E.symm t, ht, E.apply_symm_apply t⟩
      · rintro ⟨s, hs, rfl⟩
        change 0 < (α (E.symm (E s))).re
        rw [E.symm_apply_apply]
        exact hs
    rw [h2]
    exact E.toHomeomorph.surjective.denseRange.dense_image E.toHomeomorph.continuous h1
  set L : Set ℂ := range fun n : ℤ => (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ with hL
  have hLc : IsClosed L := by
    have hτ0 : IGBlueprint.Lib.N79_1RingEdge.τ ≠ 0 := by
      unfold IGBlueprint.Lib.N79_1RingEdge.τ
      simp [Real.pi_ne_zero]
    have h : IsClosedEmbedding fun n : ℤ => (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ := by
      have h1 : IsClosedEmbedding (fun n : ℤ => (n : ℂ)) := by
        have h2 := Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
        simpa [Function.comp_def] using h2
      exact (Homeomorph.mulRight₀ _ hτ0).isClosedEmbedding.comp h1
    exact h.isClosed_range
  have hdL : ∀ t, d t ∈ L := by
    have h1 : {t : unitInterval | 0 < (β t).re} ⊆ d ⁻¹' L := by
      intro t ht
      have hb : β t ∈ IGBlueprint.Lib.N79_1RingEdge.strip m := ⟨ht, (hm _ (E.symm t).2).2⟩
      obtain ⟨n, hn⟩ := hinj (β t) hb (β' t) (hm' _ (E'.symm t).2) (hsame t)
      exact ⟨n, by change _ = β' t - β t; rw [hn]; ring⟩
    have h2 := closure_minimal h1 (hLc.preimage hdc)
    rw [hD.closure_eq] at h2
    exact fun t => h2 (mem_univ t)
  have hE0 : ∀ (E : unitInterval ≃o unitInterval), E.symm 0 = 0 ∧ E.symm 1 = 1 := fun E =>
    ⟨E.symm.map_bot, E.symm.map_top⟩
  have hd0 : d 0 = 0 := by
    change α' (E'.symm 0) - α (E.symm 0) = 0
    rw [(hE0 E).1, (hE0 E').1]
    have : B'.run 0 = B.run 0 := h0.symm
    simp [hα, hα', this]
  have hdz : ∀ t, d t = 0 := by
    intro t
    have him : ∀ s, ∃ n : ℤ, (d s).im / (2 * π) = n ∧ d s = (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ := by
      intro s
      obtain ⟨n, hn⟩ := hdL s
      refine ⟨n, ?_, hn.symm⟩
      rw [← hn]
      unfold IGBlueprint.Lib.N79_1RingEdge.τ
      rw [div_eq_iff Real.two_pi_pos.ne']
      simp
    set f : unitInterval → ℝ := fun s => (d s).im / (2 * π) with hf
    have hfc : Continuous f := (Complex.continuous_im.comp hdc).div_const _
    have hf0 : f 0 = 0 := by rw [hf]; simp [hd0]
    obtain ⟨n, hn, hdn⟩ := him t
    suffices n = 0 by rw [hdn, this]; simp
    by_contra hne
    have hft : f t = n := hn
    have half : ∀ y : ℝ, y ∈ uIcc (f 0) (f t) → y ≠ 1 / 2 ∧ y ≠ -1 / 2 := by
      intro y hy
      have : y ∈ range f := by
        have h := intermediate_value_uIcc (f := f) (a := 0) (b := t) hfc.continuousOn hy
        obtain ⟨s, -, hs⟩ := h
        exact ⟨s, hs⟩
      obtain ⟨s, rfl⟩ := this
      obtain ⟨k, hk, -⟩ := him s
      have hk' : f s = k := hk
      constructor <;> intro h <;> rw [hk'] at h
      · have h2 : (2 : ℝ) * k = 1 := by linarith
        have : (2 : ℤ) * k = 1 := by exact_mod_cast h2
        omega
      · have h2 : (2 : ℝ) * k = -1 := by linarith
        have : (2 : ℤ) * k = -1 := by exact_mod_cast h2
        omega
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      refine (half (-1 / 2) ?_).2 rfl
      rw [hf0, hft, uIcc_of_ge (by linarith)]
      constructor <;> linarith
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      refine (half (1 / 2) ?_).1 rfl
      rw [hf0, hft, uIcc_of_le (by linarith)]
      constructor <;> linarith
  have hββ : ∀ t, β' t = β t := fun t => sub_eq_zero.1 (hdz t)
  have himg : ∀ (C : Curve) (γ : ℝ → ℂ) (E : unitInterval ≃o unitInterval),
      (∀ u ∈ Icc (0 : ℝ) 1, C.run u = pt (γ u)) → C.trace = range fun t => pt (γ (E.symm t)) := by
    intro C γ E h
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨E ⟨u, hu⟩, by simp only [E.symm_apply_apply]; exact (h u hu).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨E.symm t, (E.symm t).2, h _ (E.symm t).2⟩
  refine N6_4.eq_of_trace hB hB' ?_ h0 ?_
  · rw [himg B α E hr, himg B' α' E' hr']
    exact congrArg range (funext fun t => congrArg pt (hββ t).symm)
  · have h1 := hββ 1
    change α' (E'.symm 1) = α (E.symm 1) at h1
    rw [(hE0 E).2, (hE0 E').2] at h1
    change B.run 1 = B'.run 1
    rw [hr 1 ⟨zero_le_one, le_rfl⟩, hr' 1 ⟨zero_le_one, le_rfl⟩]
    exact congrArg pt h1.symm

end IGBlueprint.Cut79

end

end Part_Marks

end
