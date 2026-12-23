import IGBlueprint.Lib.N7_4FinB
import IGBlueprint.Lib.ExtWangWuLevelArc
import IGBlueprint.Lib.N7_3FinLast

/-!
# Node 7.4: two curves that step along each other are equal

`eq_of_steps`: a simple curve `c` in the window of the coordinate `K` and a curve `d` that is
injective before its end and steps along `c` in both directions satisfy `d = c.map f`, when `f` is the
change of coordinate and either both end at the pole or `c` ends in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

/-- The image of a curve under a map continuous and injective on its trace. -/
theorem map_facts' {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) :
    (c.map f).run 0 = f (c.run 0) ∧ (c.map f).run 1 = f (c.run 1) ∧
      (c.map f).trace = f '' c.trace := by
  have hc : IsCompact c.trace := N37_3.isCompact_trace c
  have h1 : (c.map f).start = f c.start := by
    rw [N17_2Chart.map_eq hc subset_rfl hf, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply,
      ← N17_2Chart.run_coe]
    rfl
  have h2 : (c.map f).finish = f c.finish := by
    rw [N17_2Chart.map_eq hc subset_rfl hf, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply,
      ← N17_2Chart.run_coe]
    rfl
  refine ⟨h1, h2, ?_⟩
  rw [N17_2Chart.map_eq hc subset_rfl hf, N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, N17_2Chart.rep_mem_trace c u, (N17_2Chart.comp_apply ..).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [N17_2Chart.comp_apply, ← N17_2Chart.run_coe]

theorem simple_map' {c : Curve} {f : SphereMap} (hs : c.Simple) (hf : ContinuousOn f c.trace)
    (hi : InjOn f c.trace) : (c.map f).Simple := by
  rw [N17_2Chart.map_eq (N37_3.isCompact_trace c) subset_rfl hf]
  refine N4_5B.simple_ofRaw fun u v huv => ?_
  rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
  have h := hi (N17_2Chart.rep_mem_trace c u) (N17_2Chart.rep_mem_trace c v) huv
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
  exact Subtype.ext (hs u.2 v.2 h)

/-- A connected subset of a simple arc that contains both ends is the arc. -/
theorem arc_full {g : ℝ → Sph} (hg : ContinuousOn g I) (hi : InjOn g I) {A : Set Sph}
    (hA : IsPreconnected A) (hs : A ⊆ g '' I) (h0 : g 0 ∈ A) (h1 : g 1 ∈ A) : A = g '' I := by
  refine hs.antisymm ?_
  have hc : IsCompact (I : Set ℝ) := isCompact_Icc
  have hinv : ContinuousOn (Function.invFunOn g I) (g '' I) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ?_
    refine ⟨g '' (I ∩ t), ((hc.inter_right ht).image_of_continuousOn
      (hg.mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨h1, ⟨x, hx, rfl⟩⟩
      have h2 := hi.leftInvOn_invFunOn hx
      rw [mem_preimage, h2] at h1
      exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, h3⟩
      refine ⟨?_, h3⟩
      show Function.invFunOn g I (g x) ∈ t
      rw [hi.leftInvOn_invFunOn hx]
      exact hxt
  have hB : IsPreconnected (Function.invFunOn g I '' A) := hA.image _ (hinv.mono hs)
  have h00 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have e0 : Function.invFunOn g I (g 0) = 0 := hi.leftInvOn_invFunOn h00
  have e1 : Function.invFunOn g I (g 1) = 1 := hi.leftInvOn_invFunOn h11
  have hsub : Icc (0 : ℝ) 1 ⊆ Function.invFunOn g I '' A :=
    hB.Icc_subset ⟨_, h0, e0⟩ ⟨_, h1, e1⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hsub hx
  obtain ⟨y, hy, rfl⟩ := hs hp
  rw [hi.leftInvOn_invFunOn hy] at hpx
  rwa [← hpx]

/-- A compact part of the window lies in one of the exhausting discs. -/
theorem exists_rad {K : ℂ → ℂ} (hK : Sym 1 K) {A : Set Sph} (hA : IsCompact A)
    (h : ∀ p ∈ A, ∃ z ∈ ball (0 : ℂ) 1, p = pt (K z)) :
    ∃ l, A ⊆ pt '' (K '' (ball 0 1 ∩ ball 0 (rad 1 l))) := by
  set O : ℕ → Set Sph := fun m => pt '' (K '' (ball 0 1 ∩ ball 0 (rad 1 m)))
  have hO : ∀ m, IsOpen (O m) := by
    intro m
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    exact SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter isOpen_ball)
      (hK.diff.mono inter_subset_left) (hK.inj.mono inter_subset_left)
  have hcov : A ⊆ ⋃ m, O m := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := h p hp
    obtain ⟨m, hm⟩ := rad_exists (mem_ball_zero_iff.1 hz)
    exact mem_iUnion.2 ⟨m, K z, ⟨z, ⟨hz, mem_ball_zero_iff.2 hm⟩, rfl⟩, rfl⟩
  have hdir : Directed (· ⊆ ·) O := by
    refine directed_of_isDirected_le fun i j hij => ?_
    exact image_mono (image_mono (inter_subset_inter_right _
      (ball_subset_ball (rad_mono one_pos hij))))
  exact hA.elim_directed_cover O hO hcov hdir

theorem isOpen_disc {K : ℂ → ℂ} (hK : Sym 1 K) (r : ℝ) :
    IsOpen (pt '' (K '' (ball (0 : ℂ) 1 ∩ ball 0 r))) := by
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
  exact SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter isOpen_ball)
    (hK.diff.mono inter_subset_left) (hK.inj.mono inter_subset_left)

theorem continuousOn_runI (c : Curve) : ContinuousOn c.run I := continuousOn_run c

/-- **Curves that step along each other are equal.** -/
theorem eq_of_steps {K F : ℂ → ℂ} (hK : Sym 1 K) (hF : Sym 1 F) {c d : Curve} {f : SphereMap}
    (hf : ContinuousOn f c.trace) (hfi : InjOn f c.trace)
    (hfK : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → pt (K z) ∈ c.trace → f (pt (K z)) = pt (F z))
    (hc : c.Simple) (hd : InjOn d.run (Ico 0 1)) (hdp : ∀ t ∈ Ico (0 : ℝ) 1, d.run t ≠ pole)
    (hin : ∀ t ∈ Ico (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1, c.run t = pt (K z))
    (hend : f (c.run 1) = pole ∨ ∃ z ∈ ball (0 : ℂ) 1, c.run 1 = pt (K z))
    (h0 : d.run 0 = f (c.run 0))
    (hs : ∀ l, Step K F (rad 1 l) c d ∧ Step F K (rad 1 l) d c) : d = c.map f := by
  have hcI := continuousOn_runI c
  have hdI := continuousOn_runI d
  have h00 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hmt : MapsTo c.run I c.trace := fun t ht => ⟨t, ht, rfl⟩
  set g : ℝ → Sph := fun t => f (c.run t) with hgd
  have hg : ContinuousOn g I := hf.comp hcI hmt
  have hgi : InjOn g I := fun x hx y hy e => hc hx hy (hfi (hmt hx) (hmt hy) e)
  have hcor : ∀ {t s : ℝ}, t ∈ I → Cor K F (c.run t) (d.run s) → d.run s = g t := by
    rintro t s ht ⟨z, hz, hi, h1, h2⟩
    show _ = f (c.run t)
    rw [h2, h1, hfK z hz hi (h1 ▸ hmt ht)]
  -- the second curve follows the first before its end
  have hA : ∀ S ∈ Ico (0 : ℝ) 1, ∃ s ∈ I, d.run s = g S ∧ ∀ q ∈ Icc 0 s, d.run q ∈ g '' I := by
    intro S hS
    have hSI : S ∈ I := ⟨hS.1, hS.2.le⟩
    have hsub : Icc 0 S ⊆ I := fun t ht => ⟨ht.1, ht.2.trans hSI.2⟩
    obtain ⟨l, hl⟩ := exists_rad hK (isCompact_Icc.image_of_continuousOn (hcI.mono hsub))
      (by rintro _ ⟨t, ht, rfl⟩; exact hin t ⟨ht.1, ht.2.trans_lt hS.2⟩)
    obtain ⟨s, hsI, h1, h2⟩ := (hs l).1 S hSI fun t ht => by
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hl ⟨t, ht, rfl⟩
      exact ⟨z, ball_subset_closedBall hz.2, e.symm⟩
    refine ⟨s, hsI, hcor hSI h1, fun q hq => ?_⟩
    obtain ⟨q', hq', h3⟩ := h2 q hq
    exact ⟨q', hsub hq', (hcor (hsub hq') h3).symm⟩
  have hgcl : IsClosed (g '' I) := (isCompact_Icc.image_of_continuousOn hg).isClosed
  -- a time at which the second curve is at the end
  obtain ⟨σ, hσI, hσ1, hσ2⟩ : ∃ σ ∈ I, d.run σ = g 1 ∧ ∀ q ∈ Icc 0 σ, d.run q ∈ g '' I := by
    obtain ⟨S, -, hSlt, hSlim⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 from one_pos)
    have hSI : ∀ n, S n ∈ Ico (0 : ℝ) 1 := fun n => ⟨(hSlt n).1.le, (hSlt n).2⟩
    choose s hsI hs1 hs2 using fun n => hA (S n) (hSI n)
    obtain ⟨σ, hσ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := s) hsI
    refine ⟨σ, hσ, ?_, fun q hq => ?_⟩
    · have l1 : Tendsto (fun n => d.run (s (φ n))) atTop (𝓝 (d.run σ)) :=
        (hdI σ hσ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hsI _⟩)
      have l2 : Tendsto (fun n => g (S (φ n))) atTop (𝓝 (g 1)) :=
        (hg 1 h11).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hSlim.comp hφ.tendsto_atTop,
          Eventually.of_forall fun n => ⟨(hSI _).1, (hSI _).2.le⟩⟩)
      refine tendsto_nhds_unique l1 (l2.congr fun n => (hs1 _).symm)
    · have hqI : q ∈ I := ⟨hq.1, hq.2.trans hσ.2⟩
      have hev : ∀ q' ∈ Ico 0 σ, d.run q' ∈ g '' I := by
        intro q' hq'
        obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hq'.2)).exists
        exact hs2 (φ n) q' ⟨hq'.1, hn.le⟩
      rcases hq.2.lt_or_eq with h | h
      · exact hev q ⟨hq.1, h⟩
      · rcases hσ.1.eq_or_lt with h' | h'
        · rw [h, ← h', h0]
          exact ⟨0, h00, rfl⟩
        · rw [h]
          have hcl : σ ∈ closure (Ico 0 σ) := by
            rw [closure_Ico h'.ne]
            exact ⟨hσ.1, le_rfl⟩
          have hct : ContinuousWithinAt d.run (Ico 0 σ) σ :=
            (hdI σ hσ).mono fun t ht => ⟨ht.1, ht.2.le.trans hσ.2⟩
          have := hct.mem_closure_image hcl
          exact closure_minimal (s := d.run '' Ico 0 σ) (t := g '' I) (image_subset_iff.2 hev) hgcl this
  -- such a time is the last one
  have hlast : ∀ σ ∈ I, d.run σ = g 1 → (∀ q ∈ Icc 0 σ, d.run q ∈ g '' I) →
      σ = 1 ∧ d.run '' Icc 0 σ = g '' I := by
    intro σ hσI hσ1 hσ2
    have hsub : Icc 0 σ ⊆ I := fun t ht => ⟨ht.1, ht.2.trans hσI.2⟩
    have hfull : d.run '' Icc 0 σ = g '' I :=
      arc_full hg hgi (isPreconnected_Icc.image _ (hdI.mono hsub)) (image_subset_iff.2 hσ2)
        ⟨0, ⟨le_rfl, hσI.1⟩, h0⟩ ⟨σ, ⟨hσI.1, le_rfl⟩, hσ1⟩
    refine ⟨?_, hfull⟩
    by_contra hne
    have hσlt : σ < 1 := lt_of_le_of_ne hσI.2 hne
    rcases hend with hp | hp
    · exact hdp σ ⟨hσI.1, hσlt⟩ (hσ1.trans hp)
    · -- the first curve is in one disc
      obtain ⟨l, hl⟩ := exists_rad hK (isCompact_Icc.image_of_continuousOn hcI)
        (by
          rintro _ ⟨t, ht, rfl⟩
          rcases ht.2.lt_or_eq with h | h
          · exact hin t ⟨ht.1, h⟩
          · rw [h]; exact hp)
      set O := pt '' (F '' (ball (0 : ℂ) 1 ∩ ball 0 (rad 1 l))) with hOd
      have hO : IsOpen O := isOpen_disc hF _
      obtain ⟨s', hs', -, hcs⟩ := (hs l).1 1 h11 fun t ht => by
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hl ⟨t, ht, rfl⟩
        exact ⟨z, ball_subset_closedBall hz.2, e.symm⟩
      have hgO : g '' I ⊆ O := by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hl ⟨t, ht, rfl⟩
        -- the point is on the closed upper side
        have hz0 : 0 ≤ z.im := by
          rcases ht.2.lt_or_eq with h | h
          · obtain ⟨s, hsI, ⟨y, hy, hyi, h3, -⟩, -⟩ := (hs l).1 t ht fun r hr => by
              obtain ⟨_, ⟨x, hx, rfl⟩, e'⟩ := hl ⟨r, ⟨hr.1, hr.2.trans ht.2⟩, rfl⟩
              exact ⟨x, ball_subset_closedBall hx.2, e'.symm⟩
            have h4 : K z = K y := OnePoint.coe_injective (e.trans h3)
            rwa [hK.inj hz.1 hy h4]
          · obtain ⟨s, hsI, ⟨y, hy, hyi, h3, -⟩, -⟩ := (hs l).1 t ht fun r hr => by
              obtain ⟨_, ⟨x, hx, rfl⟩, e'⟩ := hl ⟨r, ⟨hr.1, hr.2.trans ht.2⟩, rfl⟩
              exact ⟨x, ball_subset_closedBall hx.2, e'.symm⟩
            have h4 : K z = K y := OnePoint.coe_injective (e.trans h3)
            rwa [hK.inj hz.1 hy h4]
        refine ⟨F z, ⟨z, hz, rfl⟩, ?_⟩
        show _ = f (c.run t)
        rw [← hfK z hz.1 hz0 (by rw [show pt (K z) = c.run t from e]; exact hmt ht)]
        exact congrArg f e
      -- the second curve stays in the disc a little longer
      have hnear : ∀ᶠ t in 𝓝[I] σ, d.run t ∈ O := by
        have h1 : d.run σ ∈ O := hgO (hσ1 ▸ ⟨1, h11, rfl⟩)
        exact (hdI σ hσI).tendsto.eventually (hO.mem_nhds h1)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
      set τ := min (σ + ε / 2) ((σ + 1) / 2) with hτd
      have hτ1 : σ < τ := lt_min (by linarith) (by linarith)
      have hτ2 : τ < 1 := (min_le_right _ _).trans_lt (by linarith)
      have hτI : τ ∈ I := ⟨hσI.1.trans hτ1.le, hτ2.le⟩
      obtain ⟨t, ht, ⟨z, hz, hzi, h1, h2⟩, -⟩ := (hs l).2 τ hτI fun q hq => by
        have hqO : d.run q ∈ O := by
          rcases le_or_gt q σ with h | h
          · exact hgO (hσ2 q ⟨hq.1, h⟩)
          · refine hball ⟨?_, hq.1, hq.2.trans hτI.2⟩
            rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            have : τ ≤ σ + ε / 2 := min_le_left _ _
            linarith [hq.2]
        obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hqO
        exact ⟨z, ball_subset_closedBall hz.2, e.symm⟩
      have h3 : d.run τ ∈ g '' I := ⟨t, ht, (hcor ht ⟨z, hz, hzi, h2, h1⟩).symm⟩
      rw [← hfull] at h3
      obtain ⟨q, hq, hqe⟩ := h3
      have := hd ⟨hq.1, hq.2.trans_lt hσlt⟩ ⟨hτI.1, hτ2⟩ hqe
      linarith [hq.2]
  obtain ⟨rfl, hfull⟩ := hlast σ hσI hσ1 hσ2
  have hdtr : d.trace = g '' I := hfull
  have hds : d.Simple := by
    have hone : ∀ x ∈ Ico (0 : ℝ) 1, d.run x ≠ d.run 1 := by
      intro x hx e
      have := (hlast x ⟨hx.1, hx.2.le⟩ (e.trans hσ1) fun q hq =>
        hσ2 q ⟨hq.1, hq.2.trans hx.2.le⟩).1
      exact hx.2.ne this
    intro x hx y hy e
    rcases hx.2.lt_or_eq with h | h <;> rcases hy.2.lt_or_eq with h' | h'
    · exact hd ⟨hx.1, h⟩ ⟨hy.1, h'⟩ e
    · exact absurd (h' ▸ e) (hone x ⟨hx.1, h⟩)
    · exact absurd (h ▸ e.symm) (hone y ⟨hy.1, h'⟩)
    · rw [h, h']
  obtain ⟨m0, m1, m2⟩ := map_facts' hf
  refine ExtWangWuLevel.curve_ext hds (simple_map' hc hf hfi) ?_ (h0.trans m0.symm) (hσ1.trans m1.symm)
  rw [hdtr, m2]
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, hmt ht, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

end IGBlueprint.Lib.N7_4Fin
