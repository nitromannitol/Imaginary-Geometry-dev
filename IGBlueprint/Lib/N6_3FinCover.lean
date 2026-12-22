import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N6_3FinFront
import IGBlueprint.Lib.N14_1Pocket
import IGBlueprint.Lib.N4_5I

/-!
# Node 6.3, final assembly: the pocket over a far real point

* `strip_small`: a closed set which misses a real segment misses the thin strips around it;
* **`exists_over`**: for a good chord and `M`, every real point `y` far enough and off the chord is in
  the base of a pocket on the right side, whose holder has an interior time after which the chord
  does not visit `[-M, y]` (IG.tex 2371-2379).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

/-- **Thin strips.** -/
theorem strip_small {K : Set Sph} (hK : IsClosed K) {a b : ℝ}
    (h : ∀ x ∈ Icc a b, realPt x ∉ K) :
    ∃ η₀ > 0, ∀ η ≤ η₀, Disjoint K (strip (a - η) (b + η) η) := by
  rcases lt_or_ge b a with hab | hab
  · refine ⟨(a - b) / 4, by linarith, fun η hη => ?_⟩
    rw [disjoint_right]
    rintro _ ⟨z, ⟨-, -, h1, h2⟩, rfl⟩
    linarith
  have hS : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hU : IsOpen (pt ⁻¹' K)ᶜ := (hK.preimage OnePoint.continuous_coe).isOpen_compl
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hU (by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx)
  refine ⟨δ / 2, by positivity, fun η hη => ?_⟩
  rw [disjoint_right]
  rintro _ ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩ hz
  have hη0 : 0 ≤ η := h1.trans h2
  set x : ℝ := max a (min b z.re) with hx
  have hxI : x ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hxz : |z.re - x| ≤ η := by
    rw [hx, abs_le]
    rcases le_total b z.re with h5 | h5
    · rw [min_eq_left h5, max_eq_right hab]; constructor <;> linarith
    · rw [min_eq_right h5]
      rcases le_total a z.re with h6 | h6
      · rw [max_eq_right h6]; constructor <;> linarith
      · rw [max_eq_left h6]; constructor <;> linarith
  refine hsub ?_ hz
  refine mem_cthickening_of_dist_le z (x : ℂ) δ _ ⟨x, hxI, rfl⟩ ?_
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (z - (x : ℂ)).re = z.re - x := by simp
  have e2 : (z - (x : ℂ)).im = z.im := by simp
  rw [e1, e2, abs_of_nonneg h1]
  linarith

theorem tame_of_good {c : Curve} (hc : N4_5I.Good c) : Tame c := by
  obtain ⟨hs, h0, h1, hin, hrec⟩ := hc
  refine ⟨h0, hin, fun t ht he => ?_, fun t ht he => ?_, hrec⟩
  · exact ht.2.ne (hs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (he.trans h1.symm))
  · exact ht.1.ne' (hs ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (he.trans h0.symm))

/-- After a time before the end, a good chord does not visit a bounded real segment. -/
theorem exists_last {c : Curve} (h1 : c.run 1 = pole) (M : ℝ) :
    ∃ L ∈ Ico (0 : ℝ) 1, ∀ s ∈ I, L < s → ∀ x ∈ Icc (-M) M, c.run s ≠ realPt x := by
  have hcl : IsClosed (realPt '' Icc (-M) M) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hK : IsCompact (I ∩ c.run ⁻¹' (realPt '' Icc (-M) M)) :=
    isCompact_Icc.of_isClosed_subset
      ((continuousOn_run c).preimage_isClosed_of_isClosed isClosed_Icc hcl) inter_subset_left
  rcases (I ∩ c.run ⁻¹' (realPt '' Icc (-M) M)).eq_empty_or_nonempty with h | h
  · refine ⟨0, ⟨le_rfl, one_pos⟩, fun s hs _ x hx he => ?_⟩
    exact (eq_empty_iff_forall_notMem.1 h) s ⟨hs, x, hx, he.symm⟩
  · obtain ⟨L, hL, hmax⟩ := hK.exists_isGreatest h
    refine ⟨L, ⟨hL.1.1, lt_of_le_of_ne hL.1.2 fun he => ?_⟩, fun s hs hLs x hx he => ?_⟩
    · obtain ⟨x, -, hx⟩ := hL.2
      rw [he, h1] at hx
      exact OnePoint.coe_ne_infty _ hx
    · exact not_lt.2 (hmax ⟨hs, x, hx, he.symm⟩) hLs

/-- A compact part of a curve off the pole is bounded. -/
theorem exists_bound {c : Curve} {L : ℝ} (hL : L ≤ 1) (h : ∀ s ∈ Icc 0 L, c.run s ≠ pole) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ s ∈ Icc 0 L, ∀ x : ℝ, c.run s = realPt x → |x| < y₀ := by
  have hK : IsCompact (c.run '' Icc 0 L) :=
    isCompact_Icc.image_of_continuousOn ((continuousOn_run c).mono fun t ht => ⟨ht.1, ht.2.trans hL⟩)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => pt '' ball (0 : ℂ) ((n : ℝ) + 1))
    (fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) (by
      rintro _ ⟨s, hs, rfl⟩
      have h1 := h s hs
      induction hq : c.run s using OnePoint.rec with
      | infty => exact absurd hq h1
      | coe z =>
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        exact mem_iUnion.2 ⟨n, z, mem_ball_zero_iff.2 (by linarith), rfl⟩)
    (directed_of_isDirected_le fun i j hij => image_mono (ball_subset_ball (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith)))
  refine ⟨n + 1, by positivity, fun s hs x hx => ?_⟩
  obtain ⟨z, hz, he⟩ := hn (mem_image_of_mem _ hs)
  have e : z = (x : ℂ) := OnePoint.coe_injective (he.trans hx)
  rw [e, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hz

/-- The exit of a pocket on the right side is beyond every base point. -/
theorem exit_far {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right) {y : ℝ}
    (hy : realPt y ∈ p.base) : ∃ y' > y, c.run p.last ∈ flk .right y' := by
  obtain ⟨_, ⟨ρ, hρ, rfl⟩, he⟩ := hy
  obtain ⟨hcont, -, -, -, hreal⟩ := N5_2L.pocket_chart hp
  have hρ0 : 0 < ρ := by rw [hs] at hρ; simpa [Side.ray, Side.sign] using hρ
  have hray : ∀ x : ℝ, 0 < x → x ∈ p.side.ray := fun x hx => by
    rw [hs]; simpa [Side.ray, Side.sign] using hx
  have hyρ : p.atReal ρ = y :=
    Complex.ofReal_injective (OnePoint.coe_injective ((hreal ρ hρ).symm.trans he))
  have hm := atReal_mono hp
  refine ⟨p.atReal (ρ + 1), ?_, ?_⟩
  · rw [← hyρ]
    exact hm hρ (hray _ (by linarith)) (by linarith)
  have hlim : Tendsto (fun n : ℕ => realPt (ρ + 1 + (n : ℝ))) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h2 : (fun n : ℕ => ‖((ρ + 1 + (n : ℝ) : ℝ) : ℂ)‖) = fun n : ℕ => ρ + 1 + (n : ℝ) := by
      funext n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    show Tendsto (fun n : ℕ => ‖((ρ + 1 + (n : ℝ) : ℝ) : ℂ)‖) atTop atTop
    rw [h2]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hpole : pole ∈ closure half := ray_closure_half .right (pole_closure .right)
  have hlim' : Tendsto (fun n : ℕ => p.chart (realPt (ρ + 1 + (n : ℝ)))) atTop
      (𝓝 (p.chart pole)) :=
    (hcont pole hpole).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun n => N9_8.realPt_mem_closure_half _⟩)
  have hend : p.chart pole = c.run p.last := hp.2.2.2.2.1.1.2.2
  rw [← hend]
  refine (isClosed_flk _ _).mem_of_tendsto hlim' (Eventually.of_forall fun n => ?_)
  rw [hreal _ (hray _ (by positivity)), realPt_mem_flk]
  simp only [Side.sign, one_mul]
  exact hm.monotoneOn (hray _ (by linarith)) (hray _ (by positivity)) (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)

/-- **The pocket over a far real point.** -/
theorem exists_over {c : Curve} (hc : N4_5I.Good c) {M : ℝ} (hM : 0 < M) :
    ∃ y₀ : ℝ, ∀ y, y₀ < y → realPt y ∉ c.trace →
      ∃ p : Pocket, p.ofChord c ∧ p.side = .right ∧ realPt y ∈ p.base ∧
        ∃ s₀ ∈ Ioo p.first p.last, ∀ s ∈ Icc s₀ 1, ∀ x ∈ Icc (-M) y, c.run s ≠ realPt x := by
  have ht := tame_of_good hc
  obtain ⟨hs, h0, h1, hin, hrec⟩ := hc
  obtain ⟨L, hL, hLm⟩ := exists_last h1 M
  obtain ⟨y₀, hy₀, hbd⟩ := exists_bound hL.2.le fun s hs' =>
    ht.2.2.1 s ⟨hs'.1, hs'.2.trans_lt hL.2⟩
  refine ⟨y₀, fun y hy hyc => ?_⟩
  obtain ⟨A, hA, hw⟩ := N14_1.exists_comp_near hyc
  obtain ⟨p, hp, rfl⟩ := N4_5H.all_pocket hs h0 h1 hin hrec hA
  have hy0 : 0 < y := hy₀.trans hy
  have hside : p.side = .right :=
    N14_1.side_eq_of_ray (N14_1.side_of_near hp hyc hw) (by simpa [Side.ray, Side.sign] using hy0)
  have hclo : realPt y ∈ closure (onSphere p.dom) := by
    rw [mem_closure_iff_nhds]
    intro t ht'
    have hpre : ((↑) : ℂ → Sph) ⁻¹' t ∈ 𝓝 (y : ℂ) :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ht'
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 hpre
    obtain ⟨w, hwb, -, hwd⟩ := hw r hr
    exact ⟨pt w, hrt hwb, w, hwd, rfl⟩
  have hbase : realPt y ∈ p.base := by
    rcases N6_6Region.closed_cases hp hclo with h | h | ⟨t, ht', h⟩
    · exact absurd (N6_6Region.dom_in hp h).1 (N4_5B.realPt_mem_frontier y).2
    · exact h
    · exact absurd ⟨t, ⟨hp.1.trans ht'.1, ht'.2.trans hp.2.2.1⟩, h⟩ hyc
  obtain ⟨y', hy', hexit⟩ := exit_far hp hside hbase
  have hfl := hp.2.1
  have hf0 := hp.1
  have hl1 := hp.2.2.1
  have hlast : L < p.last := by
    by_contra hle
    push Not at hle
    rcases hexit with h | ⟨e, he, hee⟩
    · exact ht.2.2.1 p.last ⟨hf0.trans hfl.le, hle.trans_lt hL.2⟩ h
    · have h2 := hbd p.last ⟨hf0.trans hfl.le, hle⟩ e hee.symm
      have h3 : y' ≤ e := by simpa [Side.sign] using he
      have := le_abs_self e
      linarith
  refine ⟨p, hp, hside, hbase, (max L p.first + p.last) / 2, ⟨?_, ?_⟩, fun s hs' x hx he => ?_⟩
  · have := le_max_right L p.first; linarith
  · have := max_lt hlast hfl; linarith
  have hsL : L < s := by
    have h2 := le_max_left L p.first
    have h3 := max_lt hlast hfl
    linarith [hs'.1]
  have hsf : p.first < s := by
    have h2 := le_max_right L p.first
    have h3 := max_lt hlast hfl
    linarith [hs'.1]
  have hsI : s ∈ I := ⟨hL.1.trans hsL.le, hs'.2⟩
  have hxM : M < x := by
    by_contra hle
    push Not at hle
    exact hLm s hsI hsL x ⟨hx.1, hle⟩ he
  rcases lt_trichotomy s p.last with h | h | h
  · have h2 : c.run s ∈ bank p.chart p.side.opp := by
      rw [hp.2.2.2.2.2.2.2.1]
      rw [show (p.arc c).openTrace = _ from N4_5B.openTrace_part hs hf0 hfl hl1]
      have hd : 0 < p.last - p.first := sub_pos.2 hfl
      refine ⟨(s - p.first) / (p.last - p.first), ⟨div_pos (sub_pos.2 hsf) hd,
        (div_lt_one hd).2 (by linarith)⟩, ?_⟩
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    refine arc_off ht hp (Or.inr h1) h2 ?_
    rw [he, hside, realPt_mem_flk]
    simp only [Side.sign, one_mul]
    linarith
  · rw [h] at he
    rw [he, realPt_mem_flk] at hexit
    simp only [Side.sign, one_mul] at hexit
    linarith [hx.2]
  · have hs1 : s < 1 := by
      refine lt_of_le_of_ne hs'.2 fun h2 => ?_
      rw [h2, h1] at he
      exact OnePoint.coe_ne_infty _ he.symm
    rcases hexit with h2 | ⟨e, he', hee⟩
    · exact ht.2.2.1 p.last ⟨hf0.trans hfl.le, h.trans hs1⟩ h2
    · have h3 : y' ≤ e := by simpa [Side.sign] using he'
      have he0 : 0 < e := by linarith
      have hx0 : 0 < x := hM.trans hxM
      have h4 := hrec p.last s e x (hf0.trans_lt hfl) h hs1 hee.symm he (mul_pos he0 hx0)
      rw [abs_of_pos he0, abs_of_pos hx0] at h4
      linarith [hx.2]

end IGBlueprint.Lib.N6_3Fin
