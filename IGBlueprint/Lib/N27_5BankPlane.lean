import IGBlueprint.Lib.N27_5BankResid
import IGBlueprint.Lib.N27_5BankPull
import IGBlueprint.Lib.N27_5BankIntegral
import IGBlueprint.Lib.N27_5BankLift
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N25_5BankTests
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N27_1_CutSlit
import IGBlueprint.Lib.N27_1_SmallFace
import IGBlueprint.Lib.N27_1_AttachEdge

/-! The bank data of one plane sample, chart by chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

/-- A mark at one time of the chart passage is a mark, with the same deck, at
all of its times. -/
theorem mark_everywhere {e : PlaneRay} (h : GoodRay e) {O : Window} {l : Sheet}
    (hover : l.over O) (i₀ m : ℤ) {s0 s1 : ℝ}
    (hin : ∀ s ∈ Icc s0 s1, e.η s + l.z ∈ points O)
    (hm : ∃ s ∈ Icc s0 s1,
      l.log (e.η s + l.z) = (e.addIndex i₀).tipLog s + (m : ℂ) * (2 * π * I)) :
    ∀ s ∈ Icc s0 s1,
      l.log (e.η s + l.z) = (e.addIndex i₀).tipLog s + (m : ℂ) * (2 * π * I) := by
  set D : ℝ → ℂ := fun s =>
    l.log (e.η s + l.z) - ((e.addIndex i₀).tipLog s + (m : ℂ) * (2 * π * I)) with hD
  have htl : (e.addIndex i₀).tipLog = fun t => deck i₀ (e.tipLog t) :=
    funext (N29_1.tipLog_addIndex i₀)
  have hDc : ContinuousOn D (Icc s0 s1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine hover.1.continuousOn.comp ?_ hin
      exact (h.log.cont.add continuous_const).continuousOn
    · rw [htl]
      exact ((h.cont_tip.add continuous_const).add continuous_const).continuousOn
  have hDk : ∀ s ∈ Icc s0 s1, ∃ n : ℤ, D s = (n : ℂ) * (2 * π * I) := by
    intro s hs
    have h1 : Complex.exp (D s) = 1 := by
      simp only [hD]
      rw [Complex.exp_sub, hover.2 _ (hin s hs), add_sub_cancel_right]
      have h2 : Complex.exp ((e.addIndex i₀).tipLog s + (m : ℂ) * (2 * π * I)) = e.η s := by
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          N29_1.tipLog_addIndex, N29_1.exp_deck, h.exp_tip]
      rw [h2, div_self (h.log.ne s)]
    exact Complex.exp_eq_one_iff.1 h1
  obtain ⟨t, ht, hmark⟩ := hm
  have h0 : D t = 0 := sub_eq_zero.2 hmark
  intro s hs
  obtain ⟨n, hn⟩ := hDk s hs
  have hn0 : n = 0 := by
    by_contra hne
    have him : ∀ r ∈ Icc s0 s1, ∀ k : ℤ, D r = (k : ℂ) * (2 * π * I) →
        (D r).im = (k : ℝ) * (2 * π) := by
      intro r _ k hk
      rw [hk]
      simp
    have hsub : uIcc t s ⊆ Icc s0 s1 := uIcc_subset_Icc ht hs
    have hc : ContinuousOn (fun r => (D r).im) (uIcc t s) :=
      Complex.continuous_im.comp_continuousOn (hDc.mono hsub)
    have hmid : ∃ v : ℝ, (v = π ∨ v = -π) ∧ v ∈ uIcc ((D t).im) ((D s).im) := by
      rw [h0, Complex.zero_im, him s hs n hn]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        refine ⟨-π, Or.inr rfl, mem_uIcc.2 (Or.inr ⟨?_, ?_⟩)⟩
        · nlinarith [Real.pi_pos]
        · linarith [Real.pi_pos]
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        refine ⟨π, Or.inl rfl, mem_uIcc.2 (Or.inl ⟨Real.pi_pos.le, ?_⟩)⟩
        nlinarith [Real.pi_pos]
    obtain ⟨v, hv, hvm⟩ := hmid
    obtain ⟨r, hr, hrv⟩ := intermediate_value_uIcc hc hvm
    obtain ⟨k, hk⟩ := hDk r (hsub hr)
    have h2 : (k : ℝ) * (2 * π) = v := by
      rw [← him r (hsub hr) k hk]
      exact hrv
    have h3 : (2 * k : ℤ) = 1 ∨ (2 * k : ℤ) = -1 := by
      rcases hv with rfl | rfl
      · left
        have h4 : (2 * (k : ℝ)) * π = 1 * π := by linarith
        have h5 := mul_right_cancel₀ Real.pi_ne_zero h4
        exact_mod_cast h5
      · right
        have h4 : (2 * (k : ℝ)) * π = (-1) * π := by linarith
        have h5 := mul_right_cancel₀ Real.pi_ne_zero h4
        exact_mod_cast h5
    omega
  rw [hn0, Int.cast_zero, zero_mul] at hn
  exact sub_eq_zero.1 hn

/-- A passage which follows the translated tip up to time `q`: isolation in
the past passes to the old line of the ray, without a return before `q`. -/
theorem isolated_follow {e : PlaneRay} (h : GoodRay e) (z : ℂ) (i m : ℤ) {u : Passage} {q s : ℝ}
    (hsq : s < q) (hpos : ∀ t ≤ q, u.pos t = e.η t + z)
    (harg : ∀ a b, a < b → b ≤ q →
      u.arg a b = (oldLine (e.addIndex i) q).arg a b + m * (2 * π))
    (hi : u.isolatedIn (Iic q) s) :
    (oldLine (e.addIndex i) q).isolatedIn (Iic q) s ∧
      ∀ q' : ℝ, s < q' → ∀ v ∈ Icc q' q, e.η s ≠ e.η v := by
  have hop : (oldLine (e.addIndex i) q).pos = e.η := funext (h.oldLine_pos i q)
  obtain ⟨⟨d, hd, -, -, hinj, hsc, hsa⟩, _, hcl⟩ := hi
  have hcl' : ∀ N ∈ 𝓝 s, e.η s ∉ closure (e.η '' (Iic q \ N)) := by
    intro N hN hmem
    refine hcl N hN ?_
    rw [hpos s hsq.le]
    refine map_mem_closure (f := fun w : ℂ => w + z) (continuous_id.add continuous_const) hmem ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, hpos v hv.1⟩
  have hnoret : ∀ q' : ℝ, s < q' → ∀ v ∈ Icc q' q, e.η s ≠ e.η v := by
    intro q' hsq' v hv heq
    refine hcl' (Iio q') (Iio_mem_nhds hsq') (subset_closure ?_)
    exact ⟨v, ⟨hv.2, not_lt.2 hv.1⟩, heq.symm⟩
  refine ⟨?_, hnoret⟩
  set d' := min d (q - s) with hd'
  have hd'0 : 0 < d' := lt_min hd (sub_pos.2 hsq)
  have hsub : Icc (s - d') (s + d') ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (q - s)]) (by linarith [min_le_left d (q - s)])
  have hle : ∀ t ∈ Icc (s - d') (s + d'), t ≤ q := fun t ht =>
    ht.2.trans (by linarith [min_le_right d (q - s)])
  refine ⟨⟨d', hd'0, fun t ht => hle t ht, ?_, ?_, ?_, ?_⟩, hsq.le, ?_⟩
  · rw [hop]
    exact h.log.cont.continuousOn
  · intro a ha b hb hab
    rw [hop] at hab
    refine hinj (hsub ha) (hsub hb) ?_
    rw [hpos a (hle a ha), hpos b (hle b hb), hab]
  · have h1 : ContinuousOn (Function.uncurry u.arg) (secantDomain (Icc (s - d') (s + d'))) :=
      hsc.mono fun a ha => ⟨hsub ha.1, hsub ha.2.1, ha.2.2⟩
    refine (h1.sub (continuousOn_const (c := (m : ℝ) * (2 * π)))).congr fun a ha => ?_
    change (oldLine (e.addIndex i) q).arg a.1 a.2 = u.arg a.1 a.2 - m * (2 * π)
    rw [harg a.1 a.2 ha.2.2 (hle _ ha.2.1)]
    ring
  · intro a ha
    have h1 := hsa a ⟨hsub ha.1, hsub ha.2.1, ha.2.2⟩
    rw [harg a.1 a.2 ha.2.2 (hle _ ha.2.1)] at h1
    have h2 : ArgOf ((oldLine (e.addIndex i) q).arg a.1 a.2) (u.pos a.2 - u.pos a.1) :=
      (N29_1.argOf_add_int_mul m).1 h1
    have h3 : u.pos a.2 - u.pos a.1 =
        (oldLine (e.addIndex i) q).pos a.2 - (oldLine (e.addIndex i) q).pos a.1 := by
      rw [hpos _ (hle _ ha.1), hpos _ (hle _ ha.2.1), hop]
      ring
    rwa [h3] at h2
  · intro N hN
    rw [hop]
    exact hcl' N hN

/-- The bank data of one configuration of a sample whose line follows a good
ray up to time `q`. -/
theorem ray_config {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {P : Measure Ω} {O : Window}
    {d : View Ω} (hd : d.valid P k O) (x : Ω) {e : PlaneRay} (h : GoodRay e) {i₀ : ℤ}
    {V : Window} (hV : ∀ v : ℂ, v ∈ points V ↔ v + d.l.z ∈ points d.b.U) {Y : Fld V} (q : ℚ)
    (hbanks : e.hasBanks d.p q) {M : ℂ → ℝ} (hM : ContinuousOn M (points V \ e.trace q))
    (hrep : Represents (moveField V d.l.z (d.θ * d.p.σ) (d.h x) - Y) (points V \ e.trace q) M)
    (i : BankIndex) (m : ℤ) (dir : Bool) (s0 s1 : ℝ) (τ : ℝ → ℝ)
    (hbdM : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (halfDisk 1) → InjOn f (halfDisk 1) →
      MapsTo (fun w => f w - d.l.z) (halfDisk 1) (points V \ e.trace q) →
      (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ points d.b.U \ history d x q, IsCompact L →
        ∀ᶠ w in 𝓝[halfDisk 1] (y : ℂ), f w ∉ L) →
      ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∀ s ≤ (q : ℝ),
        Tendsto f (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (e.η s + d.l.z)) →
        Tendsto (fun w => M (f w - d.l.z) - (e.addIndex i₀).mean d.p q (f w - d.l.z))
          (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0))
    (hI : ∀ n : ℤ, Iic (q : ℝ) ⊆ (d.line x n).I)
    (hposn : ∀ n : ℤ, ∀ t ≤ (q : ℝ), (d.line x n).pos t = e.η t + d.l.z)
    (hargn : ∀ n : ℤ, ∀ t t' : ℝ, t < t' → t' ≤ q →
      (d.line x n).arg t t' = (oldLine (e.addIndex i₀) q).arg t t' + n * (2 * π))
    (hoffn : ∀ n : ℤ, (d.line x n).offset = -d.θ * d.p.σ - n * d.p.r)
    (hmkc : d.valid P k O → (∃ s ∈ Icc s0 s1, d.l.marked d.b.U (d.γ x) s m) →
      (∀ s ∈ Icc s0 s1, s ≤ (q : ℝ)) →
      ∃ s ∈ Icc s0 s1,
        d.l.log (e.η s + d.l.z) = (e.addIndex i₀).tipLog s + (m : ℂ) * (2 * π * I))
    (hc : Config d O x q i m dir s0 s1 τ)
    (hres : qpt i.a ∈ i.disk \ pastSet e.η d.l.z q →
      bankChart (pastSet e.η d.l.z q)ᶜ 1 (bankMap (pastSet e.η d.l.z q) i) →
      Tendsto (fun n =>
        pullAdd (hCap 1) (fun w => bankMap (pastSet e.η d.l.z q) i w - d.l.z) (fun _ => 0) Y
          (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) n)) atTop (𝓝 0)) :
    BankData d O k x m dir τ (bankMap (history d x q) i) := by
  have hdv := hd
  obtain ⟨hpg, hpq, -, -, -, hOU, hover⟩ := hd
  obtain ⟨hadm, hon, hmaps, hmk⟩ := hc
  obtain ⟨hdisk, hbc, -, hanch, hzdisk, hsc, hunb⟩ := hadm
  set z : ℂ := d.l.z with hz
  set b : PlaneRay := e.addIndex i₀ with hb
  set u : Passage := d.line x m with hu
  have hupos : ∀ t ≤ (q : ℝ), u.pos t = e.η t + z := hposn m
  set K : Set ℂ := history d x q with hK
  have hKt : K = closure ((fun t => e.η t + z) '' Iic (q : ℝ)) := by
    rw [hK]
    unfold history
    rw [inter_eq_self_of_subset_right (hI 0)]
    exact congrArg closure (image_congr fun t ht => hposn 0 t ht)
  have hKe : K = (fun w => w + z) '' e.trace q := by rw [hKt, h.past_eq]
  have hKp : pastSet e.η z q = K := by rw [h.pastSet_eq, hKe]
  have hKc : IsClosed K := by rw [hKt]; exact isClosed_closure
  have hKpre : IsPreconnected K := by
    rw [hKt]
    refine IsPreconnected.closure (isPreconnected_Iic.image _ ?_)
    exact (h.log.cont.add continuous_const).continuousOn
  have hzK : z ∈ K := by
    rw [hKe]
    exact ⟨0, Or.inl rfl, zero_add z⟩
  set f : ℂ → ℂ := bankMap K i with hf
  obtain ⟨-, hfd, hfi, hfm, hesc⟩ := hbc
  have hfK : MapsTo f (halfDisk 1) Kᶜ := fun w hw => (hfm hw).2
  have hconf := bankMap_conformal hKc hKpre hzK i hsc hzdisk hanch
  have hfp : MapsTo f (halfDisk 1) (pocket K i) := hconf.2.2
  have hfO : MapsTo f (halfDisk 1) (points O) := fun w hw =>
    hdisk (connectedComponentIn_subset _ _ (hfp hw)).1
  have hfext : ∀ w ∈ halfDisk 1, f w - z ∈ b.exterior q := by
    intro w hw
    set C : Set ℂ := connectedComponentIn Kᶜ (qpt i.a) with hC
    have hpK : pocket K i ⊆ C := by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hanch) ?_
      exact (connectedComponentIn_subset _ _).trans fun v hv => hv.2
    set C' : Set ℂ := (fun v => v - z) '' C with hC'
    have hC'pre : IsPreconnected C' :=
      isPreconnected_connectedComponentIn.image _
        (continuous_id.sub continuous_const).continuousOn
    have hC'T : C' ⊆ (e.trace q)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ hmem
      have h1 : v ∈ Kᶜ := connectedComponentIn_subset _ _ hv
      refine h1 ?_
      rw [hKe]
      exact ⟨_, hmem, sub_add_cancel _ _⟩
    have hwC' : f w - z ∈ C' := ⟨f w, hpK (hfp hw), rfl⟩
    have h2 : C' ⊆ connectedComponentIn (e.trace q)ᶜ (f w - z) :=
      hC'pre.subset_connectedComponentIn hwC' hC'T
    have h3 : ¬ Bornology.IsBounded (connectedComponentIn (e.trace q)ᶜ (f w - z)) := by
      intro hbd
      refine hunb ?_
      obtain ⟨R, hR⟩ := (hbd.subset h2).subset_closedBall 0
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + ‖z‖)).subset fun v hv => ?_
      have h4 := hR ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at h4 ⊢
      have h5 := norm_add_le (v - z) z
      rw [sub_add_cancel] at h5
      linarith
    exact mem_unboundedComp_of_unbounded h3
  -- the chart along the line
  obtain ⟨Λ, hΛ, hflat⟩ := exists_chordLift_of_arc (A := points d.b.U \ K)
    (d.b.U.isOpen.sdiff hKc) hfd hfi hfm hesc hon
  obtain ⟨-, hs1q, hsub, -, hinj, -, htc, hmono, hτ, harc⟩ := hon
  have hescK : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ Kᶜ, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), f w ∉ L := by
    intro y hy L hL hLc
    have hle : τ y ≤ (q : ℝ) := (hτ hy).2.le.trans hs1q
    have h1 := (harc y hy).2
    rw [hupos (τ y) hle] at h1
    have h2 : e.η (τ y) + z ∈ K := by
      rw [hKt]
      exact subset_closure ⟨τ y, hle, rfl⟩
    exact h1.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun hm => hL hm h2)
  have hmarks : ∀ s ∈ Icc s0 s1, d.l.log (e.η s + z) = b.tipLog s + (m : ℂ) * (2 * π * I) := by
    have hsq1 : ∀ s ∈ Icc s0 s1, s ≤ (q : ℝ) := fun s hs => hs.2.trans hs1q
    refine mark_everywhere h hover i₀ m (fun s hs => ?_) (hmkc hdv hmk hsq1)
    have h1 := hmaps hs
    rw [hupos s (hsq1 s hs)] at h1
    exact h1
  have hgen : b.generated := fun T => N26_1.geometricTo_addIndex (h.generated T) i₀
  -- the mean part
  set F : ℂ → ℝ := fun w =>
    M (f w - z) + d.l.insertion d.p (f w) - d.θ * d.p.σ with hF
  have hfout : MapsTo (fun w => f w - z) (halfDisk 1) (points V \ e.trace q) := by
    intro w hw
    refine ⟨?_, fun hmem => hfK hw ?_⟩
    · have h1 : f w - z + z ∈ points d.b.U := by
        rw [sub_add_cancel]
        exact (hfm hw).1
      exact (hV _).2 h1
    · rw [hKe]
      exact ⟨_, hmem, sub_add_cancel _ _⟩
  have hFc : ContinuousOn F (halfDisk 1) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact hM.comp (hfd.continuousOn.sub continuousOn_const) hfout
    · exact (continuousOn_insertion hover d.p).comp hfd.continuousOn hfO
  -- the decomposition of the pulled field
  set ψ : ℝ → ℝ := bumpIn (Ioo (1/2) 1) with hψ
  have hb1 := N26_6.bumpIn_spec
  set R : ℕ → ℝ := fun n =>
    pullAdd (hCap 1) (fun w => f w - z) (fun _ => 0) Y (bankTest (hCap 1) ψ n) with hR
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h1 := hres (by rw [hKp]; exact hanch)
    rw [hKp] at h1
    exact h1 ⟨one_pos, hfd, hfi, hfK, hescK⟩
  have hdec : ∀ᶠ n in atTop,
      pullAdd (hCap 1) f (fun _ => 0) (d.read O x) (bankTest (hCap 1) ψ n)
        = R n + ∫ w, F w * testFn ψ n w := by
    obtain ⟨ρ, hρ0, hρ1, hρs⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ tsupport ψ ⊆ Ioo (-ρ) ρ := by
      have hcpt : IsCompact (insert (0 : ℝ) (tsupport ψ)) := hb1.2.1.insert 0
      obtain ⟨M, hM, hMax⟩ := hcpt.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
      have hrange : ∀ y ∈ insert (0 : ℝ) (tsupport ψ), 0 ≤ y ∧ y < 1 := by
        rintro y (rfl | hy)
        · exact ⟨le_rfl, one_pos⟩
        · have h1 := hb1.2.2.1 hy
          exact ⟨by linarith [h1.1], h1.2⟩
      obtain ⟨hM0, hM1⟩ := hrange M hM
      refine ⟨(M + 1) / 2, by linarith, by linarith, fun y hy => ?_⟩
      have h1 : y ≤ M := hMax (mem_insert_of_mem _ hy)
      have h2 := (hrange y (mem_insert_of_mem _ hy)).1
      exact ⟨by linarith, by linarith⟩
    have hex : ∀ᶠ n : ℕ in atTop, ∀ w, (bankTest (hCap 1) ψ n) w = testFn ψ n w := by
      have h1 : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - ρ by linarith))] with n hn w
      have h2 : ρ + ((2 : ℝ) ^ n)⁻¹ < 1 := by
        rw [← inv_pow]
        linarith
      rw [N25_5BankTests.bankTest_exact hρ0 hb1.1 hρs h2]
      rfl
    filter_upwards [hex] with n hn
    have h1 := pull_sheet_identity (U := d.b.U) (V := V) (h := d.h x)
      (H := moveField V z (d.θ * d.p.σ) (d.h x)) (Y := Y) hover hOU d.p (d.θ * d.p.σ) (fun v => (hV v).1) rfl
      hfd hfi hfO hfout sdiff_subset hM hrep (bankTest (hCap 1) ψ n)
    refine h1.trans ?_
    refine congrArg (fun t => R n + t) (integral_congr_ae (Eventually.of_forall fun w => ?_))
    show (M (f w - z) + d.l.insertion d.p (f w) - d.θ * d.p.σ) *
      (bankTest (hCap 1) ψ n) w = F w * testFn ψ n w
    rw [hn w]
  -- the boundary values
  set c0 : ℝ := -(m : ℝ) * d.p.r + (if dir then -lam d.p.q else lam d.p.q) with hc0
  have hconst : ∀ w, F w - chi k * Λ w w - bankConst k u dir =
      (b.mean d.p q (f w - z) + (-d.p.A * (d.l.log (f w)).im - d.p.b * (d.l.log (f w)).re)
        - d.p.σ * Λ w w - c0) + (M (f w - z) - b.mean d.p q (f w - z)) := by
    intro w
    have hoff : u.offset = -d.θ * d.p.σ - m * d.p.r := hoffn m
    have hchi : chi k = d.p.σ := by rw [← hpq]; rfl
    have hlam : lam k = lam d.p.q := by rw [hpq]
    simp only [hF, hc0, bankConst, hoff, hchi, hlam, Sheet.insertion]
    ring
  have hcount : ∀ t : ℝ,
      ({x0 | x0 ∈ Ioo (-1 : ℝ) 1 ∧ b.inv t (cpt (-(b.V t))) = pt (b.η (τ x0))}).Countable := by
    intro t
    refine Set.Subsingleton.countable fun a ha c hc' => ?_
    have h1 : e.η (τ a) = e.η (τ c) := by
      have h2 := ha.2.symm.trans hc'.2
      exact OnePoint.coe_injective h2
    have h3 : τ a = τ c := by
      refine hinj ⟨(hτ ha.1).1.le, (hτ ha.1).2.le⟩ ⟨(hτ hc'.1).1.le, (hτ hc'.1).2.le⟩ ?_
      have ha' : τ a ≤ (q : ℝ) := (hτ ha.1).2.le.trans hs1q
      have hc'' : τ c ≤ (q : ℝ) := (hτ hc'.1).2.le.trans hs1q
      rw [hupos _ ha', hupos _ hc'', h1]
    cases dir
    · exact (show StrictAntiOn τ (Ioo (-1) 1) from hmono).injOn ha.1 hc'.1 h3
    · exact (show StrictMonoOn τ (Ioo (-1) 1) from hmono).injOn ha.1 hc'.1 h3
  set Bad : Set ℝ := ⋃ t ∈ insert (q : ℝ) (range ((↑) : ℚ → ℝ)),
    {x0 | x0 ∈ Ioo (-1 : ℝ) 1 ∧ b.inv t (cpt (-(b.V t))) = pt (b.η (τ x0))} with hBad
  have hBadc : Bad.Countable :=
    ((countable_range _).insert _).biUnion fun t _ => hcount t
  have hface : ∀ x0 ∈ Ioo (-1 : ℝ) 1,
      (∃ M, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), |F w - chi k * Λ w w - bankConst k u dir| ≤ M) ∧
      (x0 ∉ Bad → Tendsto (fun w => F w - chi k * Λ w w - bankConst k u dir)
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0)) := by
    intro x0 hx0
    set s : ℝ := τ x0 with hs
    have hsI : s ∈ Ioo s0 s1 := hτ hx0
    have hsq : s < q := hsI.2.trans_le hs1q
    have hiso : u.isolatedIn (Iic (q : ℝ)) s := by
      have h1 := (harc x0 hx0).1
      rwa [inter_eq_self_of_subset_right (hI m)] at h1
    obtain ⟨hiold, hne⟩ := isolated_follow h z i₀ m hsq hupos (hargn m) hiso
    have hreg : ExitReg ⊤ b q := h.exitReg i₀ q
    have hn0 : (oldLine b q).pos s ≠ 0 := by
      rw [hb, h.oldLine_pos]
      exact h.log.ne s
    obtain ⟨d', q', hcl⟩ := cutSlit hreg hsq hiold hn0
    have hsq' : s < (q' : ℝ) := hcl.2.1
    have hq'q : (q' : ℝ) < q := hcl.2.2.1
    obtain ⟨φe, hl⟩ := exteriorLog hreg hq'q.le
    obtain ⟨cL, rL, gL, pL, hL⟩ := smallFace hreg hcl hiold hl Side.left
    obtain ⟨cR, rR, gR, pR, hR'⟩ := smallFace hreg hcl hiold hl Side.right
    obtain ⟨A, hA⟩ := attachEdge hreg hq'q.le hl
    have hρ : 0 < min (1 - x0) (x0 + 1) := lt_min (by linarith [hx0.2]) (by linarith [hx0.1])
    have hlim : ∀ y ∈ Ioo (x0 - min (1 - x0) (x0 + 1)) (x0 + min (1 - x0) (x0 + 1)),
        Tendsto f (𝓝[halfDisk 1] (y : ℂ)) (𝓝 (b.η (τ y) + z)) := by
      intro y hy
      have h1 := min_le_left (1 - x0) (x0 + 1)
      have h2 := min_le_right (1 - x0) (x0 + 1)
      have hy1 : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h3 := (harc y hy1).2
      rw [hupos (τ y) ((hτ hy1).2.le.trans hs1q)] at h3
      exact h3
    have hz1 : b.η s + z ∈ points O := by
      have h1 := hmaps ⟨hsI.1.le, hsI.2.le⟩
      rw [hupos s hsq.le] at h1
      exact h1
    have hmain := boundary_limit (U := ⊤) (b := b) (s := s) (q' := q') (q := q) hreg hq'q hgen
      hl hA hL hR' (pd := d.p) hpg (f := f) (z0 := z) hfd hfext (x0 := x0) hx0 (τ := τ)
      (dir := dir) htc rfl hsq' hρ hlim hmono
      (fun v hv => hne q' hsq' v hv) (u := u) (m := m) (hargn m) (Λ := Λ) hΛ hflat
      (lg := d.l.log) (O := points O) O.isOpen hover.1 hover.2 hz1
      (hmarks s ⟨hsI.1.le, hsI.2.le⟩)
    obtain ⟨⟨C, hC⟩, hlimit⟩ := hmain
    have hdiff : Tendsto (fun w => M (f w - z) - b.mean d.p q (f w - z))
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) :=
      hbdM f hfd hfi hfout hesc x0 hx0 s hsq.le (hlim x0 ⟨by linarith, by linarith⟩)
    refine ⟨⟨C + 1, ?_⟩, fun hbad => ?_⟩
    · filter_upwards [hC, Metric.tendsto_nhds.1 hdiff 1 one_pos] with w hw hw'
      rw [Real.dist_eq, sub_zero] at hw'
      rw [hconst]
      exact (abs_add_le _ _).trans (add_le_add hw hw'.le)
    have hnb : ∀ t ∈ insert (q : ℝ) (range ((↑) : ℚ → ℝ)),
        b.inv t (cpt (-(b.V t))) ≠ pt (b.η s) := by
      intro t ht heq
      refine hbad ?_
      rw [hBad]
      exact mem_biUnion ht ⟨hx0, heq⟩
    have h1 := hlimit (hnb _ (Or.inr ⟨q', rfl⟩)) (hnb _ (Or.inl rfl))
    have h2 := h1.add hdiff
    rw [add_zero] at h2
    exact h2.congr fun w => (hconst w).symm
  refine bankData_of_error (Λ := Λ) hΛ hflat hFc hRlim hdec (fun x0 hx0 => (hface x0 hx0).1) ?_
  filter_upwards [hBadc.ae_notMem volume] with x0 hx0 hmem
  exact (hface x0 hmem).2 hx0

/-- Every configuration of almost every plane sample has its bank data. -/
theorem plane_banks {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {O : Window} {d : View Ω} (hd : d.valid P k O) (hU : d.b.U = ⊤) :
    ∀ᵐ x ∂P, ∀ (q : ℚ) (i : BankIndex) (m : ℤ) (dir : Bool) (s0 s1 : ℝ) (τ : ℝ → ℝ),
      Config d O x q i m dir s0 s1 τ →
      BankData d O k x m dir τ (bankMap (history d x q) i) := by
  have hd' := hd
  obtain ⟨hpg, hpq, -, -, hsample, -, -⟩ := hd'
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [if_pos hU] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have hq4 : d.p.q < 4 := by
    rw [hpq]
    exact hk.2
  have hE : IsEntrance d.p (entrance d.p) := Classical.epsilon_spec (n21_2 d.p hpg).2
  have hlift : ∀ Q : PlaneRay → Prop, (∀ᵐ y ∂entrance d.p, Q y.1) → ∀ᵐ x ∂P, Q (e x) := by
    intro Q hQ
    rw [← hlaw.2] at hQ
    exact ae_of_ae_map hlaw.1 hQ
  have hgood : ∀ᵐ x ∂P, GoodRay (e x) := by
    have h1 := hlift _ (N29_1.ae_entrance_fst hpg (N29_1.ae_logProps hpg hq4))
    have h2 := hlift _ hE.2.1.2.2.1
    have h3 := hlift _ (N29_1.ae_entrance_fst hpg (N25_6.rayLaw_rational_separated d.p hpg))
    filter_upwards [h1, h2, h3] with x a b c
    exact ⟨a, b, c⟩
  have he : AEMeasurable e P := measurable_fst.comp_aemeasurable hlaw.1
  have hstage := fun q : ℚ => plane_stage hpg hlaw
    (hal.mono fun x ⟨j, hj, _⟩ => ⟨j, hj⟩) (q : ℝ)
  choose Y _ hYG hYr using hstage
  have hres : ∀ᵐ x ∂P, ∀ (q : ℚ) (i : BankIndex), (0 : ℝ) < i.sc → d.l.z ∉ i.disk →
      qpt i.a ∈ i.disk \ pastSet (e x).η d.l.z q →
      bankChart (pastSet (e x).η d.l.z q)ᶜ 1 (bankMap (pastSet (e x).η d.l.z q) i) →
      Tendsto (fun n =>
        pullAdd (hCap 1) (fun w => bankMap (pastSet (e x).η d.l.z q) i w - d.l.z) (fun _ => 0)
          (Y q x) (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) n)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun i => ?_
    by_cases hi : (0 : ℝ) < i.sc ∧ d.l.z ∉ i.disk
    · filter_upwards [ae_chart_residual he hgood q (hYG q) d.l.z i hi.1 hi.2] with x hx _ _
      exact hx
    · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hi
  filter_upwards [hgood, hal, ae_all_iff.2 hYr, hres] with x h hx hY hr q i m dir s0 s1 τ hc
  obtain ⟨j, hj, hγ⟩ := hx
  have hline : ∀ n : ℤ, d.line x n =
      Passage.fromRay ⊤ d.l.z ((e x).addIndex j).sequence d.p d.θ n := by
    intro n
    unfold View.line
    rw [hU, hγ]
  have hbanks := (hY q).2.1
  have hmean : ContinuousOn (fun v => ((e x).addIndex j).mean d.p q v) ((e x).outside q) := by
    have h1 := (N26_1.addIndex_hasBanks_and_mean hpg j (s := q)
      (h.compact_trace q).isClosed hbanks).1
    intro v hv
    exact (h1.1 v hv).1.continuousAt.continuousWithinAt
  have hout : (e x).outside q = points (⊤ : Window) \ (e x).trace q := by
    rw [points_top, ← compl_eq_univ_diff]
    rfl
  rw [hout] at hmean
  have hrep := (hY q).2.2 j hj
  rw [hout] at hrep
  refine ray_config (e := e x) (i₀ := j) (V := ⊤) (Y := Y q x) hd x h
    (fun v => by rw [hU]; exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) q hbanks hmean hrep
    i m dir s0 s1 τ (fun f _ _ _ _ x0 _ s _ _ => by
      simp only [sub_self]
      exact tendsto_const_nhds)
    (fun n => ?_) (fun n t _ => ?_) (fun n t t' htt ht' => ?_) (fun n => ?_) ?_ hc
    (hr q i hc.1.2.2.2.2.2.1 hc.1.2.2.2.2.1)
  · rw [hline, h.line_I]
    exact subset_univ _
  · rw [hline, h.line_pos]
  · rw [hline, h.line_arg, h.oldLine_arg j htt ht']
    push_cast
    ring
  · rw [hline]
    exact GoodRay.line_offset d.l.z j d.p d.θ n
  · rintro - ⟨s, hs, hmark⟩ -
    refine ⟨s, hs, ?_⟩
    have h1 : Ray.atPoint ⊤ d.l.z ((e x).addIndex j).sequence s = (e x).η s + d.l.z := by
      have h2 := N29_1.atPoint_sequence h.log.toTipProps j s
      unfold Ray.atPoint at h2 ⊢
      rw [around_top]
      rw [N29_1.around_top_zero, add_zero] at h2
      rw [h2]
    have h3 : Ray.logPath (around ⊤ d.l.z) ((e x).addIndex j).sequence s =
        ((e x).addIndex j).tipLog s := by
      rw [around_top, N29_1.logPath_sequence h.log.toTipProps, N29_1.tipLog_addIndex]
    unfold Sheet.marked at hmark
    rw [hU, hγ, h1, h3] at hmark
    rw [hmark]
    unfold deck fullTurn
    push_cast
    ring

end IGBlueprint.Lib.N27_5
