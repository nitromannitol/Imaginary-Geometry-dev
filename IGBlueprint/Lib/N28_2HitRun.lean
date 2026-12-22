import IGBlueprint.Lib.N27_5HitBanks

/-! 28.2, prescribed: the hit of an auxiliary ray by banks, keeping the
stretch of the auxiliary ray which carries the given stretch of the view. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_5 IGBlueprint.Lib.N27_3

/-- The argument identity of a same-read holds along the matching of the two
stretches, near the matched time. -/
theorem good_of_sameRead {k : ℝ} {a u : Passage} {s l r l' r' : ℝ} {φ : ℝ → ℝ}
    (hφ : Corr a u l r l' r' φ) (hls : l < s) (hsr : s < r)
    (hinj : InjOn u.pos (Icc l' r')) (h : SameRead k a u s (φ s)) :
    Good a u k l r φ s := by
  have hlr : l < r := hls.trans hsr
  obtain ⟨-, -, -, -, I, hI, -, f, hfs, -, -, hfc, hfp, hfa⟩ := h
  have hsI : s ∈ Icc l r := ⟨hls.le, hsr.le⟩
  have hφs : φ s ∈ Ioo l' r' :=
    ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr.le) hsI hls,
      hφ.right ▸ hφ.mono hsI (right_mem_Icc.2 hlr.le) hsr⟩
  have hfat : ContinuousAt f s := hfc.continuousAt hI
  have hev : ∀ᶠ i in 𝓝 s, i ∈ I ∧ (i ∈ Icc l r → f i = φ i) := by
    have h1 : ∀ᶠ i in 𝓝 s, f i ∈ Ioo l' r' :=
      hfat.preimage_mem_nhds (hfs.symm ▸ Ioo_mem_nhds hφs.1 hφs.2)
    filter_upwards [hI, h1] with i hiI hfi
    refine ⟨hiI, fun hi => hinj (Ioo_subset_Icc_self hfi) (hφ.maps hlr.le hi) ?_⟩
    rw [hfp i hiI, hφ.pos i hi]
  have h2 : ∀ᶠ q in 𝓝 (s, s), (q.1 ∈ I ∧ (q.1 ∈ Icc l r → f q.1 = φ q.1)) ∧
      (q.2 ∈ I ∧ (q.2 ∈ Icc l r → f q.2 = φ q.2)) := by
    rw [nhds_prod_eq]
    exact (hev.prod_inl _).and (hev.prod_inr _)
  filter_upwards [h2] with q hq h1 h3 h4
  rw [← hq.1.2 h1, ← hq.2.2 h3]
  exact hfa q.1 hq.1.1 q.2 hq.2.1 h4

theorem hitRun {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    (hUO : insideCompactly U O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, LineReg d x ∧ ContinuousOn (d.line x m).pos (d.line x m).I ∧
        ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
          ∀ (l r : ℝ) (j n e : ℕ), l < r → Icc l r ⊆ (d.line x m).I →
            InjOn (d.line x m).pos (Icc l r) →
            N27_5.Runs D (Ray.geometry U (z i j) (y (i, j, n)) e) ((d.line x m).piece l r) →
            ∀ s ∈ Ioo l r, (d.line x m).fresh s → (d.line x m).pos s ∈ points D →
              d.l.marked d.b.U (d.γ x) s m →
              ∃ l' r' : ℝ, ∃ φ : ℝ → ℝ,
                N27_1.liveSample (auxRay k U z θ y (i, j, n)) (z i j) ∧ l' < r' ∧
                Icc l' r' ⊆ (auxRay k U z θ y (i, j, n)).I ∧
                InjOn (auxRay k U z θ y (i, j, n)).pos (Icc l' r') ∧
                (∀ w ∈ Ioo l' r', (auxRay k U z θ y (i, j, n)).fresh w) ∧
                Corr (d.line x m) (auxRay k U z θ y (i, j, n)) l r l' r' φ ∧
                SameRead k (d.line x m) (auxRay k U z θ y (i, j, n)) s (φ s) := by
  obtain ⟨hf, hQ, hμ, -⟩ := he
  obtain ⟨-, hfits, hprob, hh, hsam, -⟩ := hf
  have hsf : SFinite (diskLaw0 U) := by
    by_contra h
    have h0 : μ = 0 := by rw [hμ]; exact Measure.compProd_of_not_sfinite _ _ h
    have h1 : μ univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  set bg : Background := Background.proper U (fun _ => 0) with hbg
  have htop : bg.U ≠ ⊤ := by
    intro e
    obtain ⟨c, r, -, hc⟩ := hU
    change U = ⊤ at e
    have hu : points U = univ := by rw [e]; rfl
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← hu, hc]; exact isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hpg : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  have hq : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  have hDsubU : D ≤ U := fun w hw => hDU.2 (subset_closure hw)
  have hUsubO : U ≤ O := fun w hw => hUO.2 (subset_closure hw)
  have hOb : O ≤ d.b.U := hd.2.2.2.2.2.1
  have hover : d.l.«over» O := hd.2.2.2.2.2.2
  -- the auxiliary samples are regular
  have hreg : ∀ c : ℕ × ℕ,
      Exhausts (around U (z i c.1)) (exhauster (around U (z i c.1))) ∧
      ∀ᵐ p ∂μ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s := by
    intro c
    have h1 := ae_rayReg hpg hq hfits (hsam (i, c.1, c.2))
    refine ⟨h1.1, h1.2.and ?_⟩
    exact sample_tip hk hfits htop (hsam (i, c.1, c.2))
  -- countably many disks, samples and sheets
  let ce : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let Good : (ℕ × ℚ) × (ℕ × ℕ) → Prop := fun c =>
    0 < (c.1.2 : ℝ) ∧ closedBall (ce c.1.1) (c.1.2 : ℝ) ⊆ points D ∧
      z i c.2.1 ∉ closedBall (ce c.1.1) (c.1.2 : ℝ)
  have main : ∀ c : ((ℕ × ℚ) × (ℕ × ℕ)) × ℤ, ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ p ∂μ, p ∈ B) ∧ (Good c.1 → ∀ x ∈ A, ∀ p ∈ B,
        restrictField D p.1 = restrictField D (d.read O x) →
        ∀ s w, (d.line x m).fresh s → (d.line x m).pos s ∈ ball (ce c.1.1.1) (c.1.1.2 : ℝ) →
          d.l.marked d.b.U (d.γ x) s m →
          (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)).fresh w →
          (d.line x m).pos s = (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)).pos w →
          turnLog (ce c.1.1.1) (z i c.1.2.1) c.1.1.2 c.2
              (Ray.atPoint U (z i c.1.2.1) (p.2 (i, c.1.2.1, c.1.2.2)) w)
            = Ray.logPath (around U (z i c.1.2.1)) (p.2 (i, c.1.2.1, c.1.2.2)) w →
          (d.line x m).sameIn (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)) s w →
          (d.line x m).matchedIn (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)) k s w) := by
    rintro ⟨c, j'⟩
    by_cases hc : Good c
    swap
    · exact ⟨univ, univ, ae_of_all _ fun _ => mem_univ _,
        ae_of_all _ fun _ => mem_univ _, fun h => (hc h).elim⟩
    set V : Window := win (ball (ce c.1.1) (c.1.2 : ℝ)) with hVdef
    have hVp : points V = ball (ce c.1.1) (c.1.2 : ℝ) := isOpen_ball.interior_eq
    have hVD : V ≤ D := by
      intro w hw
      have : w ∈ ball (ce c.1.1) (c.1.2 : ℝ) := hVp ▸ hw
      exact hc.2.1 (ball_subset_closedBall this)
    have hVU : V ≤ U := hVD.trans hDsubU
    have hVO : V ≤ O := hVU.trans hUsubO
    let vb : View (Fld U × Draw) := ⟨bg, .flow k 0 0,
      ⟨z i c.2.1, turnLog (ce c.1.1) (z i c.2.1) c.1.2 j'⟩, θ i, Prod.fst,
      fun p => p.2 (i, c.2.1, c.2.2)⟩
    have hva : d.valid P k V :=
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hVO.trans hOb,
        over_mono hover hVO⟩
    have hvb : vb.valid μ k V :=
      ⟨hpg, rfl, hfits, hh, hsam (i, c.2.1, c.2.2), hVU, turnLog_over hc.2.2 j'⟩
    obtain ⟨A, B, hA, hB', hAB⟩ := hB P μ V d vb hp hprob hva hvb
    refine ⟨A, B, hA, hB', fun _ x hx p hp' hread s w hfr hpos hmark hfr' hmeet hmb => ?_⟩
    have hread' : d.read V x = vb.read V p := by
      have h1 : d.read V x = restrictField V (d.read O x) :=
        (read_restrict d.l d.p hover hOb hVO (d.h x)).symm
      have h2 : vb.read V p = restrictField V p.1 := by
        show Sheet.field vb.l V (.flow k 0 0) p.1 = restrictField V p.1
        unfold Sheet.field
        rw [flow_insertion hk, N25_2.regular_zero, add_zero]
      rw [h1, h2, ← N21_2.restrictField_trans hVD (hDsubU.trans hUsubO) (d.read O x), ← hread,
        N21_2.restrictField_trans hVD hDsubU]
    have h0 : ∀ v : ℂ, deck 0 v = v := fun v => by simp [deck]
    exact (hAB x hx p hp' hread' m 0 s w ⟨hfr, hfr', hmeet⟩ (hVp.symm ▸ hpos) hmark
      (hmb.trans (h0 _).symm)).1
  choose A B hA hB' hAB using main
  have hline := N27_5.line_regular hk P O d hd
  refine ⟨{x | LineReg d x ∧ ∀ c, x ∈ A c},
    {p | (∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s) ∧ ∀ c, p ∈ B c},
    hline.and (ae_all_iff.2 hA), ?_, ?_⟩
  · have h1 : ∀ᵐ p ∂μ, (∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s) ∧ ∀ c, p ∈ B c :=
      (ae_all_iff.2 fun c => (hreg c).2).and (ae_all_iff.2 hB')
    rw [hμ] at h1
    haveI := hQ
    exact Measure.ae_ae_of_ae_compProd h1
  · rintro x ⟨hlr, hxA⟩
    have hIm : (d.line x m).I = (d.line x 0).I := rfl
    have hcont : ContinuousOn (d.line x m).pos (d.line x m).I := by
      rw [line_pos_eq d x m, hIm]
      exact hlr.1
    refine ⟨hlr, hcont, fun f y hfy hread l r j n e hlr0 hlrI hinj hruns s hs hfr hpos hmark => ?_⟩
    obtain ⟨hyreg, hyB⟩ := hfy
    obtain ⟨hls, hsr⟩ := hs
    set a := d.line x m with ha
    set u := auxRay k U z θ y (i, j, n) with hu
    obtain ⟨hlive, l', r', hl'r', hI', hinj', hpiece, hfresh⟩ :=
      runs_helper (A := D) (z := z i j) (v := y (i, j, n)) (hreg (j, n)).1
        (hyreg (j, n)).1 k (θ i) hruns
    change N27_1.liveSample u (z i j) at hlive
    change Icc l' r' ⊆ u.I at hI'
    change InjOn u.pos (Icc l' r') at hinj'
    change u.piece l' r' = a.piece l r at hpiece
    change ∀ w ∈ Ioo l' r', u.fresh w at hfresh
    have hac : ContinuousOn a.pos (Icc (l : ℝ) r) := hcont.mono hlrI
    have huc : ContinuousOn u.pos u.I := hlive.2.2.2.1
    have hm : Moving u l' r' := fun w hw => (hlive.2.2.2.2.2 w (hI' hw)).2
    obtain ⟨φ, hφ⟩ := corr_of_piece_eq hlr0 hl'r' hac hinj (huc.mono hI') hm hpiece.symm
    have hsIcc : s ∈ Icc (l : ℝ) r := ⟨hls.le, hsr.le⟩
    set w := φ s with hw
    have hwI : w ∈ Ioo l' r' :=
      ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr0.le) hsIcc hls,
        hφ.right ▸ hφ.mono hsIcc (right_mem_Icc.2 hlr0.le) hsr⟩
    have hwu : w ∈ u.I := hI' (Ioo_subset_Icc_self hwI)
    have hufr : u.fresh w := hfresh w hwI
    have hmeet : a.pos s = u.pos w := hφ.pos s hsIcc
    have hupos : u.pos w
        = Complex.exp (Ray.logPath (around U (z i j)) (y (i, j, n)) w) + z i j := by
      show Complex.exp (deck 0 _) + _ = _
      simp [deck]
    have hz : a.pos s ≠ z i j := by
      rw [hmeet, hupos]
      intro h
      exact Complex.exp_ne_zero _ (add_eq_right.1 h)
    -- a rational disk around the meeting point
    obtain ⟨c, hc, hmem⟩ : ∃ c : ℕ × ℚ, Good (c, (j, n)) ∧
        a.pos s ∈ ball (ce c.1) (c.2 : ℝ) := by
      have hopen : IsOpen (points D ∩ {z i j}ᶜ) := D.isOpen.inter isOpen_compl_singleton
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen (a.pos s) ⟨hpos, hz⟩
      obtain ⟨N, hN⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt
        (a.pos s) (show (0:ℝ) < ε/4 by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
      have hcl : closedBall (ce N) (q : ℝ) ⊆ ball (a.pos s) ε := by
        intro v hv
        rw [mem_closedBall] at hv
        rw [mem_ball]
        have h1 : dist (ce N) (a.pos s) < ε/4 := by rw [dist_comm]; exact hN
        linarith [dist_triangle v (ce N) (a.pos s)]
      refine ⟨(N, q), ⟨?_, fun v hv => (hsub (hcl hv)).1,
        fun hv => (hsub (hcl hv)).2 rfl⟩, ?_⟩
      · exact lt_trans (by positivity) hq1
      · exact mem_ball.2 (hN.trans hq1)
    -- the branch of the logarithm at the meeting point
    have hat : Complex.exp (Ray.logPath (around U (z i j)) (y (i, j, n)) w) + z i j
        = Ray.atPoint U (z i j) (y (i, j, n)) w := (hyreg (j, n)).2 w hwu
    have hatmem : Ray.atPoint U (z i j) (y (i, j, n)) w ∈ ball (ce c.1) (c.2 : ℝ) := by
      rw [← hat, ← hupos, ← hmeet]
      exact hmem
    obtain ⟨j', hj'⟩ := turnLog_branch hc.2.2 hatmem hat
    have haI : OrdConnected a.I := by
      refine ⟨fun p _ q hq v hv => ?_⟩
      exact hlr.2.1 q hq hv.2
    have huI : OrdConnected u.I := by
      refine ⟨fun p _ q hq v hv => ?_⟩
      exact hlive.2.2.1 q hq hv.2
    have hsame : a.sameIn u s w := by
      have hφls : Corr a u l s l' w φ := by
        have hsub : Icc (l : ℝ) s ⊆ Icc (l : ℝ) r := Icc_subset_Icc_right hsr.le
        refine ⟨hφ.mono.mono hsub, hφ.cont.mono hsub, hφ.left, rfl, ?_,
          fun v hv => hφ.pos v (hsub hv)⟩
        have h := intermediate_value_Icc hls.le (hφ.cont.mono hsub)
        rw [hφ.left] at h
        exact h
      refine ⟨l, hlrI (left_mem_Icc.2 hlr0.le), l', hI' (left_mem_Icc.2 hl'r'.le),
        hls, hwI.1, ?_⟩
      exact piece_eq_of_corr hls hwI.1 hφls (hac.mono (Icc_subset_Icc_right hsr.le))
        (huc.mono ((Icc_subset_Icc_right hwI.2.le).trans hI'))
    have hmatch := hAB ((( c, (j, n)), j')) hc x (hxA _) (f, y) (hyB _) hread s w hfr hmem
      hmark hufr hmeet hj' hsame
    exact ⟨l', r', φ, hlive, hl'r', hI', hinj', hfresh, hφ,
      same_read hφ hls hsr rfl haI hcont huI huc hlrI hI' hfr.1 hufr.1 hmatch⟩

end IGBlueprint.Lib.N28_2
