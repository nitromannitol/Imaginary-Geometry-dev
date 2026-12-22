import IGBlueprint.Lib.N27_5SeedPieces
import IGBlueprint.Lib.N27_5SignalsDefs
import IGBlueprint.Lib.N27_5SitesBorel
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N2_3Restrict

/-!
# Fresh visits of the zero-boundary seed are recorded by the site tests
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

/-- The field of the maximal law of the zero-boundary seed is the free field of the window. -/
theorem maximal_field {k : ℝ} (hk : flowing k) {U : Window} (hU : Disk U)
    (h0 : (0 : ℂ) ∈ points U) :
    (maximal (.flow k 0 0) U (fun _ => 0)).map Prod.snd = gffLaw U fun _ => 0 := by
  have h := (helper_frame hk hU h0).2.2.2
  have key : ∀ W : Window, W = U → ∀ a : ℂ, a = 0 →
      (maximal (.flow k 0 0) W (fun _ => 0)).map Prod.snd =
        (gffLaw U fun _ => 0).map (moveField W a 0) →
      (maximal (.flow k 0 0) U (fun _ => 0)).map Prod.snd = gffLaw U fun _ => 0 := by
    intro W hW a ha h1
    subst hW ha
    have h2 : (moveField W 0 0 : Fld W → Fld W) = id := funext moveField_zero_window
    rw [h2, Measure.map_id] at h1
    exact h1
  exact key _ (around_zero U) 0 rfl h

theorem seedLight {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) (hs : ShortHelpers k) :
    ZeroLight k R := by
  intro U hU h0
  set p : Seed := .flow k 0 0 with hpdef
  set μ0 := maximal p U (fun _ => 0) with hμ0
  haveI : IsProbabilityMeasure μ0 := by
    have h := (helper_frame hk hU h0).2.2.1
    rwa [around_zero] at h
  let Aq : ℚ × ℚ × ℚ → Window := fun q =>
    ⟨Metric.ball (⟨(q.1 : ℝ), (q.2.1 : ℝ)⟩ : ℂ) (q.2.2 : ℝ), isOpen_ball⟩
  let ι := {n : (ℚ × ℚ × ℚ) × ℚ × ℚ //
    0 < n.1.2.2 ∧ insideCompactly (Aq n.1) U ∧ (n.2.1 : ℝ) ≤ (n.2.2 : ℝ)}
  have hAle : ∀ n : ι, Aq n.1.1 ≤ U := fun n x hx => n.2.2.1.2 (subset_closure hx)
  have hAd : ∀ n : ι, Disk (Aq n.1.1) := fun n =>
    ⟨_, _, Rat.cast_pos.2 n.2.1, rfl⟩
  -- measurable subarcs
  have hf : ∀ n : ι, ∃ f : MaxPair U → RawCurve, Measurable f ∧
      ∀ᵐ x ∂μ0, N27_1.Q025.Items.Transfer.regular U 0 x.1 →
        (n.1.2.2 : ℝ) ∈ (Passage.ray U 0 x.1 k 0).I →
        (Passage.ray U 0 x.1 k 0).piece (n.1.2.1 : ℝ) (n.1.2.2 : ℝ) = Curve.ofRaw (f x) ∧
          ∀ u : unitInterval, f x u = pt ((Passage.ray U 0 x.1 k 0).pos
            ((n.1.2.1 : ℝ) + ((n.1.2.2 : ℝ) - (n.1.2.1 : ℝ)) * (u : ℝ))) :=
    fun n => exists_piece_version U k _ _ n.2.2.2 μ0
  choose f hfm hfae using hf
  let J : ι → MaxPair U → Curve := fun n x => Curve.ofRaw (f n x)
  have hJm : ∀ n, Measurable (J n) := fun n =>
    CurveBorel.continuous_ofRaw.measurable.comp (hfm n)
  let H : ι → Set (MaxPair U × ℂ) := fun n =>
    {y | y.2 ∈ points (Aq n.1.1) ∧
      R (Aq n.1.1) (restrictField (Aq n.1.1) y.1.2) y.2 (J n y.1)}
  have hHm : ∀ n, MeasurableSet (H n) := by
    intro n
    have h1 : Measurable fun y : MaxPair U × ℂ =>
        (restrictField (Aq n.1.1) y.1.2, y.2, J n y.1) :=
      ((N2_3R.measurable_restrictField (hAle n)).comp measurable_fst.snd).prodMk
        (measurable_snd.prodMk ((hJm n).comp measurable_fst))
    exact (measurable_snd (Aq n.1.1).2.measurableSet).inter (h1 (hr.1 _ (hAd n)))
  let E : ι → Set (MaxPair U) := fun n =>
    {x | (J n x).Simple ∧ volume (Prod.mk x ⁻¹' H n) = 0}
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (N4_5I.measurableSet_simple.preimage (hJm n)).inter
      (measurable_measure_prodMk_left (hHm n) (measurableSet_singleton 0))
  -- the bad base points form null sets
  let Nb : ι → Set ℂ := fun n => {w | μ0 ((fun x => (x, w)) ⁻¹' (H n ∩ E n ×ˢ univ)) ≠ 0}
  have hNb : ∀ n, volume (Nb n) = 0 := by
    intro n
    set S := H n ∩ E n ×ˢ (univ : Set ℂ) with hS
    have hSm : MeasurableSet S := (hHm n).inter ((hEm n).prod MeasurableSet.univ)
    have h1 : (μ0.prod (volume : Measure ℂ)) S = 0 := by
      rw [Measure.prod_apply hSm]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      by_cases hx : x ∈ E n
      · exact measure_mono_null (preimage_mono inter_subset_left) hx.2
      · have : Prod.mk x ⁻¹' S = ∅ := by
          ext w
          simp [hS, hx]
        rw [this, measure_empty]
    rw [Measure.prod_apply_symm hSm,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)] at h1
    exact ae_iff.1 h1
  set G : Set ℂ := points U \ ⋃ n, Nb n with hG
  have hdense : points U ⊆ closure G := by
    intro w hw
    rw [_root_.mem_closure_iff]
    intro O hO hwO
    by_contra hne
    have hsub : O ∩ points U ⊆ ⋃ n, Nb n := by
      intro y hy
      by_contra hc
      exact hne ⟨y, hy.1, hy.2, hc⟩
    haveI : Countable ι := Subtype.countable
    exact (hO.inter U.2).measure_ne_zero volume ⟨w, hwO, hw⟩
      (measure_mono_null hsub (measure_iUnion_null hNb))
  haveI : Nonempty G := (closure_nonempty_iff.1 ⟨0, hdense h0⟩).to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq G
  set z : ℕ → ℂ := fun i => Nat.casesOn i 0 (fun j => ((d j : G) : ℂ)) with hzdef
  have hz0 : z 0 = 0 := rfl
  have hz : ∀ i, z i ∈ points U := by
    intro i
    cases i with
    | zero => exact h0
    | succ j => exact (d j).2.1
  have hzG : ∀ j, z (j+1) ∈ G := fun j => (d j).2
  have hzd : denseList U (fun i : ℕ => z (i+1)) := by
    refine ⟨?_, hdense.trans (closure_minimal (fun w hw => ?_) isClosed_closure)⟩
    · rintro w ⟨i, rfl⟩
      exact hz (i+1)
    have h1 : (⟨w, hw⟩ : G) ∈ closure (range d) := hd _
    have h2 := map_mem_closure (t := range fun i : ℕ => z (i+1)) continuous_subtype_val h1
      (by
        rintro y ⟨i, rfl⟩
        exact ⟨i, rfl⟩)
    exact h2
  obtain ⟨L, P, hLm, hLg, hOF, hnull, hfst, hlaw, hclause⟩ :=
    exists_seed_family hk hU h0 z hz0 hz
  haveI := hLm
  have toP : ∀ {Q : MaxPair U → Prop}, (∀ᵐ x ∂μ0, Q x) → ∀ᵐ ω ∂P, Q ω.1 := by
    intro Q hQ
    have h1 : ∀ᵐ x ∂P.map Prod.fst, Q x := by rwa [hfst]
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  -- no helper signals on a silent subarc
  have hkey : ∀ (j : ℕ) (n : ι), z (j+1) ∈ points (Aq n.1.1) →
      ∀ᵐ ω ∂P, ω.1 ∈ E n → ∀ m,
        ¬ Runs (Aq n.1.1) ((Ray.code (around U (z (j+1))) (ω.2 j) m).map (translate (z (j+1))))
          (J n ω.1) := by
    intro j n hwA
    set A := Aq n.1.1 with hA
    set w := z (j+1) with hw
    set W := around U w with hW
    set μ := maximal p W (fun _ => 0) with hμ
    set T : Fld U → Fld W := moveField W w 0 with hT
    have hwU : w ∈ points U := hz (j+1)
    haveI : IsProbabilityMeasure μ := (helper_frame hk hU hwU).2.2.1
    have hTm : Measurable T := N25_1.measurable_moveField w 0 (fun y hy => points_around_iff.1 hy)
    obtain ⟨K, hK, hiff⟩ := hr.2 U A hU (hAd n) n.2.2.1 w hwA 0
    rw [zero_mul] at hK hiff
    set c : MaxPair W → OpenPath := hK.2.1.mk _ with hc
    have hcm : Measurable c := hK.2.1.measurable_mk
    have hcae : (fun y : MaxPair W => Ray.code W y.1) =ᵐ[μ] c := hK.2.1.ae_eq_mk
    have hkern := given_eq_map_kernel (μ := μ) (S := Prod.snd) (R := Prod.fst)
      measurable_snd measurable_fst (L (j+1))
      (map_swap_of_given measurable_snd measurable_fst _ (hLg (j+1)).2.2.2.2)
      (C := c) hcm hcae hK
    have hmap : μ.map Prod.snd = μ0.map (T ∘ Prod.snd) := by
      rw [← Measure.map_map hTm measurable_snd, maximal_field hk hU h0]
      exact (helper_frame hk hU hwU).2.2.2
    have hae : ∀ᵐ x ∂μ0,
        K (T x.2) = (L (j+1) (T x.2)).map (fun g => c (g, T x.2)) ∧
        ∀ J' : Curve, J'.Simple → J'.Nontrivial → (R A (moveField A (-w) 0 (T x.2)) w J' ↔
          0 < K (T x.2) {a | ∃ m, Runs A ((a m).map (translate w)) J'}) := by
      have h := hkern.and hiff
      rw [hmap] at h
      exact ae_of_ae_map (hTm.comp measurable_snd).aemeasurable h
    have hwG : ∀ᵐ x ∂μ0, x ∈ E n → (x, w) ∉ H n := by
      have h1 : μ0 ((fun x => (x, w)) ⁻¹' (H n ∩ E n ×ˢ univ)) = 0 := by
        by_contra hne
        exact (hzG j).2 (mem_iUnion.2 ⟨n, hne⟩)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hE hH
      exact hx ⟨hH, hE, mem_univ _⟩
    set S : Set (MaxPair U × Ray) := {y | y.1 ∈ E n ∧ ∃ m, (J n y.1).Simple ∧
      Runs A ((c (y.2, T y.1.2) m).map (translate w)) (J n y.1)} with hS
    have hSm : MeasurableSet S := by
      have h1 : ∀ m, Measurable fun y : MaxPair U × Ray =>
          ((c (y.2, T y.1.2) m, w, J n y.1) : Curve × ℂ × Curve) := by
        intro m
        refine ((measurable_pi_apply m).comp (hcm.comp (measurable_snd.prodMk
          (hTm.comp measurable_fst.snd)))).prodMk (measurable_const.prodMk ?_)
        exact (hJm n).comp measurable_fst
      have h2 : S = Prod.fst ⁻¹' E n ∩ ⋃ m, (fun y : MaxPair U × Ray =>
          ((c (y.2, T y.1.2) m, w, J n y.1) : Curve × ℂ × Curve)) ⁻¹'
            {x | x.2.2.Simple ∧ Runs A (x.1.map (translate x.2.1)) x.2.2} := by
        ext y
        simp only [hS, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion]
      rw [h2]
      exact ((hEm n).preimage measurable_fst).inter
        (MeasurableSet.iUnion fun m => h1 m (measurableSet_runs A))
    have hzero : ∀ᵐ x ∂μ0, L (j+1) (T x.2) (Prod.mk x ⁻¹' S) = 0 := by
      filter_upwards [hae, hwG] with x hx hxG
      by_cases hE : x ∈ E n
      · have hsimp : (J n x).Simple := hE.1
        have hnt : (J n x).Nontrivial :=
          ⟨(J n x).run 0, ⟨0, by simp, rfl⟩, (J n x).run 1, ⟨1, by simp, rfl⟩,
            fun h => zero_ne_one (hsimp (by simp) (by simp) h)⟩
        have hnR : ¬ R A (restrictField A x.2) w (J n x) := fun h => hxG hE ⟨hwA, h⟩
        have h := hx.2 (J n x) hsimp hnt
        have hres : moveField A (-w) 0 (T x.2) = restrictField A x.2 :=
          moveField_restrict (hAle n) w x.2
        rw [hres] at h
        have hK0 : K (T x.2) {a | ∃ m, Runs A ((a m).map (translate w)) (J n x)} = 0 := by
          by_contra hne
          exact hnR (h.2 (pos_iff_ne_zero.2 hne))
        rw [hx.1] at hK0
        have hm : Measurable fun g : Ray => c (g, T x.2) := hcm.comp measurable_prodMk_right
        refine measure_mono_null (t := (fun g => c (g, T x.2)) ⁻¹'
          {a | ∃ m, Runs A ((a m).map (translate w)) (J n x)}) (fun g hg => ?_)
          (nonpos_iff_eq_zero.1 ((Measure.le_map_apply hm.aemeasurable _).trans hK0.le))
        obtain ⟨-, m, -, hm'⟩ := hg
        exact ⟨m, hm'⟩
      · have : Prod.mk x ⁻¹' S = ∅ := by
          ext g
          simp [hS, hE]
        rw [this, measure_empty]
    have h1 := hclause j S hSm hzero
    have h2 : ∀ᵐ ω ∂P, Ray.code W (ω.2 j) = c (ω.2 j, T ω.1.2) := by
      have hl := hlaw j
      have h3 : ∀ᵐ y ∂μ, Ray.code W y.1 = c y := hcae
      rw [hμ, ← hl.2] at h3
      exact ae_of_ae_map hl.1 h3
    filter_upwards [h1, h2] with ω h1 h2 hE m hm
    refine h1 ⟨hE, m, hE.1, ?_⟩
    rwa [← h2]
  have hkey' : ∀ᵐ ω ∂P, ∀ (j : ℕ) (n : ι), z (j+1) ∈ points (Aq n.1.1) → ω.1 ∈ E n → ∀ m,
      ¬ Runs (Aq n.1.1) ((Ray.code (around U (z (j+1))) (ω.2 j) m).map (translate (z (j+1))))
        (J n ω.1) := by
    haveI : Countable ι := Subtype.countable
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun n => ?_
    by_cases h : z (j+1) ∈ points (Aq n.1.1)
    · exact (hkey j n h).mono fun ω hω _ => hω
    · exact ae_of_all _ fun ω h' => absurd h' h
  -- regular rays
  have hreg0 : ∀ᵐ x ∂μ0, N27_1.Q025.Items.Transfer.regular U 0 x.1 := by
    have hp : p.good := (helper_frame hk hU h0).1
    have hprop := (helper_frame hk hU h0).2.1
    have h := ae_regular_maximal hk (U := U) (z := 0) hp hprop
    have key : ∀ W : Window, W = U →
        (maximal p W (fun _ => 0)).map Prod.fst = μ0.map Prod.fst := by
      rintro W rfl
      rfl
    rw [← hpdef, key _ (around_zero U)] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hreg1 : ∀ᵐ ω ∂P, ∀ j, N27_1.Q025.Items.Transfer.regular U (z (j+1)) (ω.2 j) := by
    refine ae_all_iff.2 fun j => ?_
    have hwU : z (j+1) ∈ points U := hz (j+1)
    have h := ae_regular_maximal hk (U := U) (z := z (j+1)) (helper_frame hk hU hwU).1
      (helper_frame hk hU hwU).2.1
    have hl := hlaw j
    have h1 := ae_of_ae_map measurable_fst.aemeasurable h
    rw [← hl.2] at h1
    exact ae_of_ae_map hl.1 h1
  have hpiece : ∀ᵐ x ∂μ0, ∀ n : ι, N27_1.Q025.Items.Transfer.regular U 0 x.1 →
      (n.1.2.2 : ℝ) ∈ (Passage.ray U 0 x.1 k 0).I →
      (Passage.ray U 0 x.1 k 0).piece (n.1.2.1 : ℝ) (n.1.2.2 : ℝ) = J n x ∧
        ∀ u : unitInterval, f n x u = pt ((Passage.ray U 0 x.1 k 0).pos
          ((n.1.2.1 : ℝ) + ((n.1.2.2 : ℝ) - (n.1.2.1 : ℝ)) * (u : ℝ))) := by
    haveI : Countable ι := Subtype.countable
    exact ae_all_iff.2 hfae
  have hshort := hs (Background.proper U (fun _ => 0)) P z 0 _ _ hOF hzd
  have hmain : ∀ᵐ ω ∂P, ∀ A, QBall A → insideCompactly A U →
      ∀ t, (Passage.ray U 0 ω.1.1 k 0).fresh t →
        (Passage.ray U 0 ω.1.1 k 0).pos t ∈ points A →
        Visible R (restrictField A ω.1.2) (Passage.ray U 0 ω.1.1 k 0) t := by
    filter_upwards [hkey', toP hreg0, hreg1, toP hpiece, hshort]
      with ω hkeyω hr0 hr1 hpc hsh
    intro A hQ hAU t htf htA
    obtain ⟨qu, qv, qr, hqr, hpts⟩ := hQ
    have hAeq : A = Aq (qu, qv, qr) := TopologicalSpace.Opens.ext hpts
    subst hAeq
    set a := Passage.ray U 0 ω.1.1 k 0 with ha
    obtain ⟨α, β, r, s, hαr, hrt, hts, hsβ, hfr, hc, hinj, hmaps⟩ :=
      exists_fresh_window htf (Aq (qu, qv, qr)).2 htA
    have hrs : (r : ℝ) < s := hrt.trans hts
    let n : ι := ⟨((qu, qv, qr), r, s), hqr, hAU, hrs.le⟩
    have hsub : Icc (r : ℝ) s ⊆ Icc α β := Icc_subset_Icc hαr.le hsβ.le
    have hsI : (s : ℝ) ∈ a.I := hfr.2.1 (hsub ⟨hrs.le, le_rfl⟩)
    obtain ⟨hJa, hfval⟩ := hpc n hr0 hsI
    have hmem : ∀ u : unitInterval, (r : ℝ) + ((s : ℝ) - r) * (u : ℝ) ∈ Icc (r : ℝ) s := by
      intro u
      have h1 := mul_nonneg (sub_nonneg.2 hrs.le) u.2.1
      have h2 := mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.2 hrs.le)
      exact ⟨by linarith, by linarith⟩
    have hfinj : Function.Injective (f n ω.1) := by
      intro u v huv
      rw [hfval u, hfval v] at huv
      have h1 := hinj (hsub (hmem u)) (hsub (hmem v)) (OnePoint.coe_injective huv)
      have h2 : ((s : ℝ) - r) * (u : ℝ) = ((s : ℝ) - r) * (v : ℝ) := by
        linarith
      exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hrs).ne' h2)
    have hsimp : (J n ω.1).Simple := N4_5B.simple_ofRaw hfinj
    refine ⟨r, s, hrt, hts, hsub.trans hfr.2.1, hmaps.mono_left hsub, hinj.mono hsub, ?_⟩
    by_contra hvol
    rw [not_lt, nonpos_iff_eq_zero] at hvol
    have hE : ω.1 ∈ E n := by
      refine ⟨hsimp, ?_⟩
      have hoff : a.offset = 0 := by
        simp [ha, Passage.ray, Passage.fromRay, Passage.project, Passage.logLine]
      rw [hoff, neg_zero, N25_2Pin.shift_zero, hJa] at hvol
      exact hvol
    set O : Set ℂ := points (Aq (qu, qv, qr)) \ a.pos '' Icc (r : ℝ) s with hOdef
    have hOo : IsOpen O := (Aq (qu, qv, qr)).2.sdiff
      (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isClosed
    have hαβ : α ∈ Icc α β := ⟨le_rfl, hfr.1.le⟩
    have hαO : a.pos α ∈ O := by
      refine ⟨hmaps hαβ, fun ⟨y, hy, he⟩ => ?_⟩
      have h1 := hinj (hsub hy) hαβ he
      rw [h1] at hy
      exact absurd hy.1 (not_le.2 hαr)
    obtain ⟨i, hi0, hconf⟩ := hsh α r β hαr (hrt.trans (hts.trans hsβ)) hfr O (hOo.mem_nhds hαO)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hzA : z (j+1) ∈ points (Aq (qu, qv, qr)) := by
      obtain ⟨-, -, t', ht', -, -, -, hO', -⟩ := hconf
      have hls := (N27_1.ArcSample (z := z (j+1)) (hr1 j).2.2.2.2 k 0).1
      refine (hO' ?_ : z (j+1) ∈ O).1
      refine mem_closure_of_tendsto hls.2.2.2.2.1 ?_
      filter_upwards [eventually_le_atBot t'] with u hu
      exact mem_image_of_mem _ ⟨hls.2.2.1 t' ht' hu, hu⟩
    have hrun := helper_runs (hr1 j) hαr hrs hsβ hfr hc hmaps (O := O) diff_subset
      disjoint_sdiff_left hconf
    obtain ⟨m, hm⟩ := hrun.exists
    rw [hJa] at hm
    exact hkeyω j n hzA hE m hm
  refine ae_iff.2 (hnull _ ?_)
  exact ae_iff.1 hmain

end IGBlueprint.Lib.N27_5
