import IGBlueprint.Lib.N27_3GeoDefs
import IGBlueprint.Lib.N27_3BoundsDefs
import IGBlueprint.Lib.N27_3GeoStage
import IGBlueprint.Lib.N27_4_CutMap
import IGBlueprint.Lib.N27_3MeanReflect
import IGBlueprint.Lib.N42_1WordField
import InteractingSLE.Spec.Sec7.ColCovIncoming
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Sec2.MartingaleFinalImage
import InteractingSLE.Spec.Supplement.GB6LifeBase

/-! The `ChartHeights` clause of `geo_time` in node 27.3 for the restarted word:
the values of the recorded word near the image of the incoming start and on the
slit side of the receiver. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE InteractingSLE.MartChar.RealFlow

theorem sum_get_ofFn {n : ℕ} (f : Fin n → ℝ × ℝ) (F : ℝ × ℝ → ℝ) :
    ∑ i : Fin (List.ofFn f).length, F ((List.ofFn f).get i) = ∑ i, F (f i) := by
  rw [← List.sum_ofFn, ← List.sum_ofFn]
  congr 1
  change List.ofFn (F ∘ (List.ofFn f).get) = List.ofFn (F ∘ f)
  rw [← List.map_ofFn, List.ofFn_get, List.map_ofFn]

/-- The height of a word at a point of one side that is not a mark of that side. -/
theorem word_side_heights (w : Word) (e : Side) (k u : ℝ) (hu : 0 < e.sign * u)
    (hne : ∀ j : Fin (w.atSide e).length, ((w.atSide e).get j).1 ≠ u) :
    w.heights k u = e.sign * lam k *
      (1 + ∑ j : Fin (w.atSide e).length,
        if e.sign * ((w.atSide e).get j).1 < e.sign * u then ((w.atSide e).get j).2 else 0) := by
  cases e
  · have hu0 : u < 0 := by simpa [Side.sign] using hu
    have hs : ∑ i ∈ Finset.univ.filter (fun i => u < w.xL i), w.ρL i =
        ∑ j : Fin w.left.length, if u < (w.left.get j).1 then (w.left.get j).2 else 0 := by
      rw [Finset.sum_filter]
      rfl
    simp only [Word.heights, forceBoundaryData, if_pos hu0, hs, Side.sign, Word.atSide,
      Side.select, neg_one_mul, neg_lt_neg_iff]
    rfl
  · have hu0 : 0 < u := by simpa [Side.sign] using hu
    have hs : ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ u), w.ρR i =
        ∑ j : Fin w.right.length, if (w.right.get j).1 < u then (w.right.get j).2 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (w.right.get j).1 ≠ u := hne j
      change (if (w.right.get j).1 ≤ u then (w.right.get j).2 else 0) = _
      by_cases h : (w.right.get j).1 < u
      · rw [if_pos h, if_pos h.le]
      · rw [if_neg h, if_neg fun h' => h (lt_of_le_of_ne h' hj)]
    simp only [Word.heights, forceBoundaryData, if_neg (not_lt.2 hu0.le), hs, Side.sign,
      Word.atSide, Side.select, one_mul]
    rfl

/-- The height of a gate word away from its marks. -/
theorem word_heights_at {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (x θ : ℝ) {u : ℝ}
    (hu : u ∉ (b.word k x θ).marks) (hux : x + u ∉ b.changes) :
    (b.word k x θ).heights k u = b.value (x + u) + θ * chi k := by
  have hw : IsBoundedHarmonicExtension ((b.word k x θ).heights k) (b.word k x θ).marks
      ((b.word k x θ).mean k) := by
    obtain ⟨f, hf, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      k (b.word k x θ).ρL (b.word k x θ).ρR (b.word k x θ).xL (b.word k x θ).xR
    exact Classical.epsilon_spec ⟨f, hf⟩
  have hs := N42_1WordField.steps_mean_spec hb
  have h1 : Tendsto ((b.word k x θ).mean k) (𝓝[QuantumZipper.H] (u : ℂ))
      (𝓝 ((b.word k x θ).heights k u)) := hw.2.2 u hu
  have h3 : Tendsto b.mean (𝓝[QuantumZipper.H] ((x + u : ℝ) : ℂ)) (𝓝 (b.value (x + u))) :=
    hs.2.2 _ (by simpa using hux)
  have h4 : Tendsto (fun z : ℂ => z + x) (𝓝[QuantumZipper.H] (u : ℂ))
      (𝓝[QuantumZipper.H] ((x + u : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun z : ℂ => z + x) (𝓝 (u : ℂ)) (𝓝 ((u : ℂ) + x)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [show ((x + u : ℝ) : ℂ) = (u : ℂ) + x by push_cast; ring]
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z + (x : ℂ)).im
      have hz' : 0 < z.im := hz
      simpa using hz'
  have h2 : Tendsto (fun z => b.mean (z + x) + θ * chi k) (𝓝[QuantumZipper.H] (u : ℂ))
      (𝓝 (b.value (x + u) + θ * chi k)) := (h3.comp h4).add_const _
  have hne : (𝓝[QuantumZipper.H] (u : ℂ)).NeBot := neBot_nhdsWithin_H u
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (N42_1WordField.word_mean hb hk x θ hz).symm

theorem geo_heights {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ (q : ℚ≥0) (e : Side), Alive k g q h →
      0 < e.sign * (g.y - g.x) →
      (∃ v, QuantumZipper.IsForwardSol (recStage k g h).toDrive.realDriver ((g.y - g.x : ℝ) : ℂ) q v) →
      let a := recStage k g h
      let K := shoreKey k g a q
      let V := fun r => e.sign * a.toDrive.realDriver r
      ∀ yhit : ℝ, 0 < e.sign * (yhit + keyShift K) →
        e.sign * (yhit + keyShift K) < rightImg V 0 (q : ℝ≥0) - V (q : ℝ≥0) →
        ChartHeights K e.opp (weightAt k g e) yhit := by
  filter_upwards [ae_recStage_good hk g hg] with h hh q e hal hX hsw
  intro a K V yhit hy0 hy1
  have hk0 : 0 < k := hk.1
  have hlam : 0 < lam k := by
    change 0 < Real.pi / Real.sqrt k
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk0)
  obtain ⟨hreg, -, ⟨β, hp⟩, -⟩ := N42_1GeomCarrier.good_spec hh.1
  obtain ⟨hfr, -, hW0, -, -⟩ := hreg
  obtain ⟨hWc, hVc, -, -⟩ := hfr
  set w : Word := recWord k g with hw
  set s : ℝ≥0 := (q : ℝ≥0) with hs
  have hsl : (s : ℝ≥0∞) < a.life := hal
  set σ : ℝ := e.sign with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by cases e <;> simp [hσ, Side.sign]
  have hσ2 : σ * σ = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
  set X : ℝ := g.y - g.x with hXd
  set W : ℝ → ℝ := a.toDrive.realDriver with hWd
  have hWcont : Continuous W := hWc.comp continuous_real_toNNReal
  have hVcont : Continuous V := hWcont.const_mul σ
  have hWz : W 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hW0
  have hVz : V 0 = 0 := by
    change σ * W 0 = 0
    rw [hWz, mul_zero]
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2
  have hWs : W (s : ℝ) = a.W s := by
    change a.W ((s : ℝ)).toNNReal = a.W s
    rw [Real.toNNReal_coe]
  have hVs : V (s : ℝ) = σ * a.W s := by
    change σ * W (s : ℝ) = _
    rw [hWs]
  -- the recorded values
  have hvals : keyVals K = (a.W s, fun i => a.V .left i.val s, fun j => a.V .right j.val s) := by
    have ht : keyTime K = s := rfl
    have hn : min ((⌈s⌉₊ : ℚ≥0) : ℝ≥0) s = s := by
      refine min_eq_right ?_
      rw [NNRat.cast_natCast]
      exact Nat.le_ceil s
    unfold keyVals
    rw [ht]
    change (StageLaw.reg a.W (min ((⌈s⌉₊ : ℚ≥0) : ℝ≥0) s),
      (fun i : Fin (recWord k g).left.length =>
        StageLaw.reg (a.V .left i) (min ((⌈s⌉₊ : ℚ≥0) : ℝ≥0) s)),
      fun j : Fin (recWord k g).right.length =>
        StageLaw.reg (a.V .right j) (min ((⌈s⌉₊ : ℚ≥0) : ℝ≥0) s)) = _
    rw [hn, StageLaw.reg_eq hWc]
    congr 1
    congr 1
    · funext i
      rw [StageLaw.reg_eq (hVc _ _)]
    · funext j
      rw [StageLaw.reg_eq (hVc _ _)]
  -- the marks of one side
  have hx0 : ∀ j : Fin (w.atSide e).length, 0 ≤ σ * ((w.atSide e).get j).1 := by
    have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < a.life := lt_of_le_of_lt (by simp) hsl
    obtain ⟨-, hL0, hR0, -, -, -, -, hLw, hwR, -⟩ := hp
    have hW00 : a.W 0 = 0 := hW0
    cases e
    · intro j
      have h1 := hLw 0 h0 j
      rw [hL0 j, hW00] at h1
      change (w.left.get j).1 ≤ 0 at h1
      change 0 ≤ (-1 : ℝ) * (w.left.get j).1
      linarith
    · intro j
      have h1 := hwR 0 h0 j
      rw [hR0 j, hW00] at h1
      change 0 ≤ (w.right.get j).1 at h1
      change 0 ≤ (1 : ℝ) * (w.right.get j).1
      linarith
  set r : Fin (w.atSide e).length → ℝ := fun j => rightImg V (σ * ((w.atSide e).get j).1) s with hr
  have hfrz : ∀ u ∈ Icc (0 : ℝ) (s : ℝ), frozenDrive a.W s u = W u := by
    intro u hu
    change a.W (min u (s : ℝ)).toNNReal = a.W u.toNNReal
    rw [min_eq_left hu.2]
  have hsl' : ENNReal.ofReal (s : ℝ) < a.life := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hsl
  have hforce : ∀ j : Fin (w.atSide e).length, a.V e j.val s = σ * r j := by
    cases e
    · intro j
      have h1 := Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hsl' (le_refl (s : ℝ)) j
      change a.V .left j.val s = _ at h1
      rw [h1]
      change -rightImg (fun u => -frozenDrive a.W s u) (-(w.left.get j).1) s =
        (-1 : ℝ) * rightImg V ((-1) * (w.left.get j).1) s
      rw [neg_one_mul, neg_one_mul]
      congr 1
      refine Supp8.GB6.rightImg_congr hVcont hs0 fun u hu => ?_
      change -frozenDrive a.W s u = (-1 : ℝ) * W u
      rw [hfrz u hu, neg_one_mul]
    · intro j
      have h1 := Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hsl' (le_refl (s : ℝ)) j
      change a.V .right j.val s = _ at h1
      rw [h1]
      change rightImg (frozenDrive a.W s) (w.right.get j).1 s =
        (1 : ℝ) * rightImg V (1 * (w.right.get j).1) s
      rw [one_mul, one_mul]
      refine Supp8.GB6.rightImg_congr hVcont hs0 fun u hu => ?_
      change frozenDrive a.W s u = (1 : ℝ) * W u
      rw [hfrz u hu, one_mul]
  have hkw : (keyWord K).atSide e = List.ofFn fun j : Fin (w.atSide e).length =>
      (a.V e j.val s - a.W s, ((w.atSide e).get j).2) := by
    cases e
    · change List.ofFn (fun i => ((keyVals K).2.1 i - (keyVals K).1, (recWord k g).ρL i)) = _
      rw [hvals]
      rfl
    · change List.ofFn (fun j => ((keyVals K).2.2 j - (keyVals K).1, (recWord k g).ρR j)) = _
      rw [hvals]
      rfl
  -- the image of the incoming start
  have hXpos : 0 < σ * X := hX
  have hal' : MartChar.RealFlow.Alive V (σ * X) s := by
    obtain ⟨v, hv⟩ := hsw
    have hsq : (s : ℝ) = (q : ℝ) := rfl
    rw [← hsq] at hv
    exact N27_4.alive_of_sol_side hWcont hWz hσ1 hs0 hXpos hv
  set G : ℝ := gImg V (σ * X) s with hGd
  have hGX : rightImg V (σ * X) s = G := rightImg_eq_gImg hVcont hs0 hal'
  have hr0G : rightImg V 0 s < G := by
    obtain ⟨y, hy0', hyX, hyal⟩ := Sec7.ColCov.exists_alive_lt hVcont hs0 hal' hXpos
    exact lt_of_le_of_lt (rightImg_le_gImg hVcont hs0 hy0' hyal)
      (Restart.FCAux79.gImg_lt_gImg hVcont hs0 hyal hyX)
  have hVr0 : V s ≤ rightImg V 0 s := le_rightImg hVcont 0 hs0
  have hlt : ∀ j, σ * ((w.atSide e).get j).1 < σ * X → r j < G := by
    intro j hj
    obtain ⟨y, hyp, hyX, hyal⟩ := Sec7.ColCov.exists_alive_lt hVcont hs0 hal' hj
    exact lt_of_le_of_lt (rightImg_le_gImg hVcont hs0 hyp hyal)
      (Restart.FCAux79.gImg_lt_gImg hVcont hs0 hyal hyX)
  have heq : ∀ j, σ * ((w.atSide e).get j).1 = σ * X → r j = G := by
    intro j hj
    simp only [hr, hj, hGX]
  have hgt : ∀ j, σ * X < σ * ((w.atSide e).get j).1 → G < r j := by
    intro j hj
    have hjal := Alive.of_le hVcont hal' hj.le hs0
    have h1 : r j = gImg V (σ * ((w.atSide e).get j).1) s := rightImg_eq_gImg hVcont hs0 hjal
    rw [h1]
    exact Restart.FCAux79.gImg_lt_gImg hVcont hs0 hal' hj
  -- the gate word near the incoming start
  obtain ⟨rf, hrf, hfree⟩ := hg.2.2.2
  set S : ℝ → ℝ := fun t => ∑ j : Fin (w.atSide e).length,
    if σ * ((w.atSide e).get j).1 < t then ((w.atSide e).get j).2 else 0 with hS
  have hne_ev : ∀ᶠ d in 𝓝 (0 : ℝ), |d| < |X| ∧ |d| < rf ∧
      (∀ j, ((w.atSide e).get j).1 ≠ X → |d| < |((w.atSide e).get j).1 - X|) ∧
      (∀ c ∈ g.steps.changes, c ≠ g.y → |d| < |c - g.y|) := by
    have habs : Tendsto (fun d : ℝ => |d|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have hX0 : X ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hXpos
      exact lt_irrefl _ hXpos
    refine (habs.eventually_lt_const (abs_pos.2 hX0)).and ((habs.eventually_lt_const hrf).and
      (Filter.Eventually.and ?_ ?_))
    · refine eventually_all.2 fun j => ?_
      by_cases hj : ((w.atSide e).get j).1 = X
      · exact Eventually.of_forall fun d hd => absurd hj hd
      · filter_upwards [habs.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hj))] with d hd _
        exact hd
    · refine (eventually_all_finset g.steps.changes).2 fun c _ => ?_
      by_cases hc : c = g.y
      · exact Eventually.of_forall fun d hd => absurd hc hd
      · filter_upwards [habs.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hc))] with d hd _
        exact hd
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hne_ev
  have hrec : ∀ d : ℝ, d ≠ 0 → |d| < δ →
      σ * lam k * (1 + S (σ * X + σ * d)) =
        (if d < 0 then -lam k else lam k) + g.height k := by
    intro d hd0 hdδ
    obtain ⟨hdX, hdf, hdj, hdc⟩ := hδP (show dist d 0 < δ by rwa [Real.dist_eq, sub_zero])
    have hsame : 0 < σ * (X + d) := by
      have h1 : |σ * d| = |d| := by rcases hσ1 with h | h <;> simp [h]
      have h2 : |σ * X| = |X| := by rcases hσ1 with h | h <;> simp [h]
      have h3 : σ * X = |X| := by rw [← h2, abs_of_pos hXpos]
      have h4 := (abs_le.1 h1.le).1
      rw [mul_add, h3]
      linarith
    have hjne : ∀ j : Fin (w.atSide e).length, ((w.atSide e).get j).1 ≠ X + d := by
      intro j hj
      by_cases hjX : ((w.atSide e).get j).1 = X
      · exact hd0 (by linarith)
      · have h1 := hdj j hjX
        rw [hj, add_sub_cancel_left] at h1
        exact lt_irrefl _ h1
    have hch : g.x + (X + d) ∉ g.steps.changes := by
      intro hc
      have he : g.x + (X + d) = g.y + d := by simp only [hXd]; ring
      rw [he] at hc
      have h1 := hdc _ hc (fun h => hd0 (by linarith))
      rw [add_sub_cancel_left] at h1
      exact lt_irrefl _ h1
    have hmk : X + d ∉ w.marks := by
      intro hm
      have hm' : X + d = 0 ∨ (∃ i, w.xL i = X + d) ∨ ∃ j, w.xR j = X + d := by
        simpa [Word.marks, forceJumpSet] using hm
      have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < a.life := lt_of_le_of_lt (by simp) hsl
      obtain ⟨-, hL0, hR0, -, -, -, -, hLw, hwR, -⟩ := hp
      have hW00 : a.W 0 = 0 := hW0
      have hL : ∀ i, w.xL i ≤ 0 := fun i => by
        have h1 := hLw 0 h0 i
        rwa [hL0 i, hW00] at h1
      have hR : ∀ j, 0 ≤ w.xR j := fun j => by
        have h1 := hwR 0 h0 j
        rwa [hR0 j, hW00] at h1
      rcases hm' with hm0 | ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [hm0, mul_zero] at hsame
        exact lt_irrefl _ hsame
      · cases e
        · exact hjne i hi
        · have h1 := hL i
          rw [hi] at h1
          change 0 < (1 : ℝ) * (X + d) at hsame
          linarith
      · cases e
        · have h1 := hR j
          rw [hj] at h1
          change 0 < (-1 : ℝ) * (X + d) at hsame
          linarith
        · exact hjne j hj
    have h1 := word_side_heights w e k (X + d) hsame hjne
    rw [← hσ, mul_add σ X d] at h1
    have h2 : w.heights k (X + d) = g.steps.value (g.x + (X + d)) + g.α * chi k :=
      word_heights_at hg.1 hk0 g.x g.α hmk hch
    have he : g.x + (X + d) = g.y + d := by simp only [hXd]; ring
    have h3 := hfree d (abs_lt.1 hdf) hd0
    rw [he, h3] at h2
    change σ * lam k * (1 + S (σ * X + σ * d)) = _
    rw [show σ * lam k * (1 + S (σ * X + σ * d)) = w.heights k (X + d) from h1.symm, h2]
    simp only [GatePair.height]
    ring
  -- some mark of the side sits at the incoming start
  have hexj : ∃ j : Fin (w.atSide e).length, ((w.atSide e).get j).1 = X := by
    by_contra hcon
    push Not at hcon
    have hd2 : (0 : ℝ) < δ / 2 := by positivity
    have h1 := hrec (δ / 2) hd2.ne' (by rw [abs_of_pos hd2]; linarith)
    have h2 := hrec (-(δ / 2)) (neg_ne_zero.2 hd2.ne') (by rw [abs_neg, abs_of_pos hd2]; linarith)
    have hSS : S (σ * X + σ * (δ / 2)) = S (σ * X + σ * -(δ / 2)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := (hδP (show dist (δ / 2) 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hd2]; linarith)).2.2.1 j (hcon j)
      rw [abs_of_pos hd2] at hj
      have hj' : δ / 2 < |σ * ((w.atSide e).get j).1 - σ * X| := by
        rw [← mul_sub, abs_mul]
        rcases hσ1 with h | h <;> simpa [h] using hj
      have hiff : σ * ((w.atSide e).get j).1 < σ * X + σ * (δ / 2) ↔
          σ * ((w.atSide e).get j).1 < σ * X + σ * -(δ / 2) := by
        rcases lt_abs.1 hj' with h | h <;> rcases hσ1 with h' | h' <;> rw [h'] at h ⊢ <;>
          constructor <;> intro <;> linarith
      exact if_congr hiff rfl rfl
    rw [hSS, h2, if_pos (by linarith : -(δ / 2) < 0), if_neg (not_lt.2 hd2.le)] at h1
    linarith
  have hshift : σ * keyShift K = G - V s := by
    obtain ⟨j, hj⟩ := hexj
    have key : ∀ j' : Fin (w.atSide e).length, ((w.atSide e).get j').1 = X →
        σ * (a.V e j'.val s - a.W s) = G - V s := by
      intro j' hj'
      rw [mul_sub, hforce j', ← mul_assoc, hσ2, one_mul, heq j' (by rw [hj']), hVs]
    have hkeyR : ∀ h : ∃ j, (recWord k g).xR j = g.y - g.x,
        keyShift K = a.V .right h.choose.val s - a.W s := by
      intro h
      unfold keyShift
      rw [dif_pos h, hvals]
    cases e
    · have hnR : ¬∃ j, (recWord k g).xR j = g.y - g.x := by
        rintro ⟨j', hj'⟩
        have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < a.life := lt_of_le_of_lt (by simp) hsl
        obtain ⟨-, -, hR0, -, -, -, -, -, hwR, -⟩ := hp
        have h1 := hwR 0 h0 j'
        rw [hR0 j', show a.W 0 = 0 from hW0] at h1
        change (recWord k g).xR j' = X at hj'
        change 0 ≤ (recWord k g).xR j' at h1
        rw [hj'] at h1
        change 0 < (-1 : ℝ) * X at hXpos
        linarith
      have hL : ∃ i, (recWord k g).xL i = g.y - g.x := ⟨j, hj⟩
      have hkeyL : keyShift K = a.V .left hL.choose.val s - a.W s := by
        unfold keyShift
        rw [dif_neg hnR, dif_pos hL, hvals]
      rw [hkeyL]
      exact key hL.choose hL.choose_spec
    · have hR : ∃ j, (recWord k g).xR j = g.y - g.x := ⟨j, hj⟩
      rw [hkeyR hR]
      exact key hR.choose hR.choose_spec
  have hT : 0 < G - V s := by linarith
  -- the recorded word
  have hkey : ∀ u : ℝ, 0 < σ * u → (∀ j, σ * u ≠ r j - V s) →
      (keyWord K).heights k u = σ * lam k *
        (1 + ∑ j : Fin (w.atSide e).length,
          if r j - V s < σ * u then ((w.atSide e).get j).2 else 0) := by
    intro u hu hne
    have hmark : ∀ j : Fin (w.atSide e).length, σ * (a.V e j.val s - a.W s) = r j - V s := by
      intro j
      rw [mul_sub, hforce j, ← mul_assoc, hσ2, one_mul, hVs]
    have h1 := word_side_heights (keyWord K) e k u hu (fun j => by
      intro hc
      have hjl : j.val < (w.atSide e).length := by
        have h := j.isLt
        simp only [hkw, List.length_ofFn] at h
        exact h
      have hget : ((keyWord K).atSide e).get j =
          (a.V e j.val s - a.W s, ((w.atSide e).get ⟨j.val, hjl⟩).2) := by
        simp [hkw]
      rw [hget] at hc
      have h2 := hmark ⟨j.val, hjl⟩
      rw [show a.V e j.val s - a.W s = u from hc] at h2
      exact hne _ h2)
    rw [h1, ← hσ]
    congr 2
    have h3 : ∑ j : Fin ((keyWord K).atSide e).length,
        (fun p : ℝ × ℝ => if σ * p.1 < σ * u then p.2 else 0) (((keyWord K).atSide e).get j) =
        ∑ j : Fin (w.atSide e).length,
          if r j - V s < σ * u then ((w.atSide e).get j).2 else 0 := by
      rw [hkw, sum_get_ofFn (fun j : Fin (w.atSide e).length =>
        (a.V e j.val s - a.W s, ((w.atSide e).get j).2))
        (fun p : ℝ × ℝ => if σ * p.1 < σ * u then p.2 else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hmark j]
    exact h3
  have htilt : tilt k g = -g.height k := by
    simp only [tilt, GatePair.height]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hopp : e.opp.sign = -σ := by cases e <;> simp [hσ, Side.opp, Side.sign]
    rw [hopp]
    have h1 : σ * (yhit + keyShift K) < rightImg V 0 s - V s := hy1
    rw [mul_add, hshift] at h1
    linarith
  · -- near the image of the incoming start
    have hsmall : ∀ᶠ v in 𝓝 (0 : ℝ), |v| < G - V s ∧ |v| < δ ∧
        ∀ j, r j ≠ G → |v| < |r j - G| := by
      have habs : Tendsto (fun d : ℝ => |d|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ))
      refine (habs.eventually_lt_const hT).and ((habs.eventually_lt_const hδ).and
        (eventually_all.2 fun j => ?_))
      by_cases hj : r j = G
      · exact Eventually.of_forall fun d hd => absurd hj hd
      · filter_upwards [habs.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hj))] with d hd _
        exact hd
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv0
    obtain ⟨hvT, hvδ, hvj⟩ := hv
    have hv0' : v ≠ 0 := hv0
    have hσv : |σ * v| = |v| := by rcases hσ1 with h | h <;> simp [h]
    have hσv0 : σ * v ≠ 0 := by
      rcases hσ1 with h | h <;> simp [h, hv0']
    have hu : σ * (v + keyShift K) = (G - V s) + σ * v := by rw [mul_add, hshift]; ring
    have hupos : 0 < σ * (v + keyShift K) := by
      have h1 := (abs_le.1 hσv.le).1
      rw [hu]; linarith
    have hune : ∀ j, σ * (v + keyShift K) ≠ r j - V s := by
      intro j hc
      rw [hu] at hc
      have h1 : r j - G = σ * v := by linarith
      by_cases hj : r j = G
      · rw [hj, sub_self] at h1; exact hσv0 h1.symm
      · have h2 := hvj j hj
        rw [h1, hσv] at h2
        exact lt_irrefl _ h2
    have hS' : (∑ j : Fin (w.atSide e).length,
        if r j - V s < σ * (v + keyShift K) then ((w.atSide e).get j).2 else 0) =
        S (σ * X + σ * v) := by
      refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
      rw [hu]
      have hXj : ((w.atSide e).get j).1 ≠ X → |σ * v| < |σ * ((w.atSide e).get j).1 - σ * X| := by
        intro hj
        have h1 := (hδP (show dist v 0 < δ by rwa [Real.dist_eq, sub_zero])).2.2.1 j hj
        have h2 : |σ * ((w.atSide e).get j).1 - σ * X| = |((w.atSide e).get j).1 - X| := by
          rw [← mul_sub, abs_mul]
          rcases hσ1 with h | h <;> simp [h]
        rwa [h2, hσv]
      rcases lt_trichotomy (σ * ((w.atSide e).get j).1) (σ * X) with h | h | h
      · have h1 := hlt j h
        have h2 := hvj j h1.ne
        have h3 := hXj (fun hc => by rw [hc] at h; exact lt_irrefl _ h)
        rw [abs_of_neg (sub_neg.2 h1), ← hσv] at h2
        rw [abs_of_neg (sub_neg.2 h)] at h3
        have h4 := (abs_le.1 (le_refl |σ * v|)).1
        constructor <;> intro <;> linarith
      · rw [heq j h, h]
        constructor <;> intro <;> linarith
      · have h1 := hgt j h
        have h2 := hvj j h1.ne'
        have h3 := hXj (fun hc => by rw [hc] at h; exact lt_irrefl _ h)
        rw [abs_of_pos (sub_pos.2 h1), ← hσv] at h2
        rw [abs_of_pos (sub_pos.2 h)] at h3
        have h4 := le_abs_self (σ * v)
        constructor <;> intro <;> linarith
    rw [hkey _ hupos hune, hS', hrec v hv0' hvδ, htilt]
    ring
  · -- on the slit side
    have hcont : Tendsto (fun v => σ * (v + keyShift K)) (𝓝 yhit) (𝓝 (σ * (yhit + keyShift K))) :=
      ((continuous_id.add continuous_const).const_mul σ).tendsto yhit
    filter_upwards [hcont.eventually_const_lt hy0, hcont.eventually_lt_const hy1] with v h1 h2
    have hge : ∀ j : Fin (w.atSide e).length, σ * (v + keyShift K) < r j - V s := by
      intro j
      have h3 : rightImg V 0 s ≤ r j := rightImg_mono_index hVcont hs0 (hx0 j)
      have h4 : σ * (v + keyShift K) < rightImg V 0 s - V s := h2
      linarith
    have h0 : (∑ j : Fin (w.atSide e).length,
        if r j - V s < σ * (v + keyShift K) then ((w.atSide e).get j).2 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (not_lt.2 (hge j).le)
    have hopp : e.opp.sign = -σ := by cases e <;> simp [hσ, Side.opp, Side.sign]
    rw [hkey _ h1 (fun j => (hge j).ne), h0, htilt, hopp]
    have h5 : weightAt k g e = σ * g.height k / lam k - 2 := rfl
    rw [h5]
    have h6 : -σ * lam k * (1 + (σ * g.height k / lam k - 2)) =
        -(σ * σ) * g.height k + σ * lam k := by
      field_simp
      ring
    rw [h6, hσ2]
    ring

end IGBlueprint.Lib.N27_3
