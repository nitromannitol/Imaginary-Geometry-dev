import IGBlueprint.Lib.N62_6FinWcl
import IGBlueprint.Lib.N62_6FinDefsC

/-!
# Node 62.6: the arrival from the west, for one sample

`west_close`: from `west_arc` to the structures `West` and `Passes`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ φ c₀ l b : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {pr : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : Rec × ℝ → ℝ} {h g F : HField} {i : Idx} {R' ε : ℝ} {B : Set ℂ} {J : Set ℝ} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ}

/-- The weights of the word. -/
theorem word_total (l r : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : ((two l r).word k ξ φ).total .right = (r + φ * chi k) / lam k - 1 ∧
    ((two l r).word k ξ φ).total .left = -(l + φ * chi k) / lam k - 1 := by
  rw [two_word_pos l r hξ]
  constructor
  · show ∑ i : Fin 1, _ = _
    simp [Word.atSide, Side.select]
  · by_cases h : l = r
    · subst h
      rw [ite_eq_left rfl]
      show ∑ i : Fin 1, _ = _
      simp [Word.atSide, Side.select]
    · rw [ite_eq_right h]
      show ∑ i : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      show (-(r + φ * chi k) / lam k - 1) + (r - l) / lam k = _
      ring

/-- **The arrival for one sample.** -/
theorem west_close (hk : 0 < k) (hR : Read k θ d z G pr p x t Z) (hh : h ∈ G) (hl : Loc d Φ p x .left i (pr h))
    (hg : restrictField (capW (i.2.2.2/2)) g = cFld k θ p .left (i.2.2.2/2) (pr h, Z h)) (hR' : 2 / (i.2.2.2 : ℝ) ≤ R')
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) (hA : Adm Φ p x R' ε (pr h)) (hε : 0 < ε)
    (hεq : |x (pr h) - i.2.1| + 2 * ε ≤ i.2.2.1) (Ho : Host k φ c₀ d B F U d₀ J h) (hB : IsOpen B) (hcl : closedBall (x (pr h) : ℂ) ε ⊆ B)
    {v : ℚ} (hvJ : (v:ℝ) ∈ J) (hvx : (v:ℝ) < x (pr h)) {ξ : ℝ} (hξ : 0 < ξ) (hv : westF p (pr h) ξ = ((v:ℝ):ℂ))
    (hT : ∀ u < p .left (pr h), T (pr h, (hf (pr h).1 u).re) = u) {q : ℕ → ℝ} {D : HeldStage} (Dw : D.w = (two l c₀).word k ξ φ) (Dh : D.h = mvf k ξ φ (invM k g))
    (Dl : D.X.life = ⊤) (Dp : ∀ n, (p .left (pr h) - T (pr h, q n))⁻¹ - ξ ∈ range D.probes) (hc : Good D.X.path) (far : D.X.path ∈ Far ξ (R' + 1))
    (run : ∀ s : ℚ, (s:ℝ) ∈ Ico (0:ℝ) 1 → pt (westF p (pr h) (ξ + value (D.X.path.run s))) ∈ (d.line k v φ h).trace)
    (hφ : φ = θ + ((⟨k,θ,d,z,h⟩ : Arrival).cornerShift .right - b) / chi k) (hφ' : φ * chi k = θ * chi k + ((⟨k,θ,d,z,h⟩ : Arrival).cornerShift .right - b))
    (hc₀ : (c₀ + φ * chi k) / lam k - 1 = low ⟨k,θ,d,z,h⟩ b) (hl₀ : l + φ * chi k = lam k - b) :
    ∃ E ρ t₀ t₁ τ, West ⟨k,θ,d,z,h⟩ b q v D E ρ t₀ t₁ τ ∧ Passes ⟨k,θ,d,z,h⟩ b v τ := by
  have Fr := frame_rec hR hh hl hg hR'
  obtain ⟨-, hR0, h1R⟩ := frame_west hR hh hl hg hR'
  obtain ⟨cΓ, iΓ, hmem, hΓK, hL0, τ, hτ, hlk, hLτ⟩ := west_arc Fr hR hh hΦ hR0 h1R hA Ho hB hcl hvJ hv hc far run
  obtain ⟨-, -, -, key⟩ := westT_facts hR hh hR0 h1R
  set a : Arrival := ⟨k,θ,d,z,h⟩ with ha
  set L := d.line k v φ h with hLdef
  have hprobe : probe a .right b v = L := by
    show d.line k v (θ + (a.cornerShift .right - (1:ℝ) * b) / chi k) h = _
    rw [one_mul, ← hφ]
  have hax : a.x = x (pr h) := hR.land h hh
  have hLs : L.Simple := (Ho.rider v hvJ).simple
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Γ : ℝ → Sph := fun s => westT a (translate (ξ:ℂ) (D.X.path.run s)) with hΓ
  -- the radius
  have hξR : R' + 1 ≤ ξ := by
    have h1 := far ⟨0, h01, rfl⟩
    rw [show D.X.path.run 0 = pt 0 from hc.2.1] at h1
    have h2 : R' + 1 ≤ ‖(0:ℂ) + (ξ:ℂ)‖ := h1.resolve_left (OnePoint.coe_ne_infty _)
    rwa [zero_add, Complex.norm_real, Real.norm_of_nonneg hξ.le] at h2
  set r : ℝ := 1 / (2 * ξ) with hr
  have hr0 : 0 < r := by positivity
  have hrξ : r * ξ < 1 := by rw [hr]; field_simp; norm_num
  have hrR : r < 1 / R' := one_div_lt_one_div_of_lt hR0 (by linarith)
  have hrR2 : r ≤ i.2.2.2 / 2 := by
    refine hrR.le.trans ?_
    have h1 := one_div_le_one_div_of_le (by have := hl.pos; positivity) hR'
    rwa [one_div_div] at h1
  have hsec := chE_sector hξ hr0 hrξ
  have hbase : ∀ q ∈ EndChart.base r, q ∈ closure half ∧ ∃ u : ℂ, ‖u‖ < 1 / R' ∧ q = pt u := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := N27_4Fin.closure_halfDisk_sub hu
    exact ⟨N10_8Fin.mem_closed.2 h1.1, u, h1.2.trans_lt hrR, rfl⟩
  obtain ⟨k1, k2⟩ := key (EndChart.base r) (fun q hq => (hbase q hq).1) fun q hq => (hbase q hq).2
  have hinv : ∀ q ∈ (chE ξ).f '' EndChart.base r, fromWest a (chE ξ) r q = westT a (translate (ξ:ℂ) q) := by
    rintro _ ⟨q, hq, rfl⟩
    show a.place .right (translate (-a.width) ((chE ξ).inv r ((chE ξ).f q))) = a.place .right (translate (-a.width) (exchange (translate (ξ:ℂ) (translate (-(ξ:ℂ)) (exchange q)))))
    rw [inv_of (chE_inj ξ).injOn hq, trn_forth, N3_2.exchange_exchange]
  -- the time after which the path is near the pole
  obtain ⟨t₀, ht₀, hnear⟩ : ∃ t₀ ∈ Ioo (0:ℝ) 1, ∀ s ∈ Icc t₀ 1, D.X.path.run s ∈ (chE ξ).f '' EndChart.base r := by
    have h1 : (chE ξ).f '' EndChart.base r ∈ 𝓝[closure half] (D.X.path.run 1) := by rw [show D.X.path.run 1 = pole from hc.2.2.1]; exact hsec.2.2.2.2.1
    have h2 : Tendsto D.X.path.run (𝓝[Icc 0 1] 1) (𝓝[closure half] (D.X.path.run 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨N1_2.continuousOn_run _ 1 h11, eventually_mem_nhdsWithin.mono fun s hs => run_upper hc hs⟩
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 h1)
    have h4 : max (1/2) (1 - δ/2) < 1 := max_lt (by norm_num) (by linarith)
    have h5 : (1/2:ℝ) ≤ max (1/2) (1 - δ/2) := le_max_left _ _
    refine ⟨max (1/2) (1 - δ/2), ⟨by linarith, h4⟩, fun s hs => h3 ⟨?_, by linarith [hs.1], hs.2⟩⟩
    have h6 := (le_max_right (1/2) (1 - δ/2)).trans hs.1
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2]
  have hcL := N1_2.continuousOn_run L
  obtain ⟨t₁, ht₁, lk1, lk2⟩ := hlk.cut cΓ iΓ (hcL.mono (Icc_subset_Icc le_rfl hτ.2.le)) (hLs.mono (Icc_subset_Icc le_rfl hτ.2.le)) ⟨ht₀.1.le, ht₀.2.le⟩
  have ht₁0 : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun e => by
    have h1 : Γ t₀ = Γ 0 := by rw [lk1.top, lk1.bot, ← e]
    exact ht₀.1.ne' (iΓ ⟨ht₀.1.le, ht₀.2.le⟩ h01 h1)
  have ht₁τ : t₁ < τ := lt_of_le_of_ne ht₁.2 fun e => by
    have h1 : Γ t₀ = Γ 1 := by rw [lk2.bot, lk2.top, e]
    exact ht₀.2.ne (iΓ ⟨ht₀.1.le, ht₀.2.le⟩ h11 h1)
  have htr : (D.X.path.part t₀ 1).trace = D.X.path.run '' Icc t₀ 1 := N15_1.trace_part _ ht₀.1.le ht₀.2.le le_rfl
  have hsub : (D.X.path.part t₀ 1).trace ⊆ (chE ξ).f '' EndChart.base r := by
    rw [htr]; rintro _ ⟨s, hs, rfl⟩; exact hnear s hs
  have hsI : ∀ s ∈ Icc t₀ 1, s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨ht₀.1.le.trans hs.1, hs.2⟩
  have hfw : ∀ s ∈ Icc t₀ 1, (fromWest a (chE ξ) r ∘ D.X.path.run) s = Γ s := fun s hs => hinv _ (hnear s hs)
  have hvK : |(v:ℝ) - x (pr h)| ≤ ε := by
    obtain ⟨w, hw, h1⟩ := hΓK 0 h01
    have h2 : (w : ℂ) = ((v:ℝ):ℂ) := OnePoint.coe_injective (h1.trans (hlk.bot.trans hL0))
    rw [h2, mem_closedBall_iff_norm, ← Complex.ofReal_sub, Complex.norm_real] at hw
    exact hw
  have hdis : ∀ y : ℝ, |y - x (pr h)| ≤ 3/2 * ε → y ∉ d.changes := fun y hy hch => by
    have hy2 : y ∈ ball (i.2.1 : ℝ) i.2.2.1 := by
      rw [mem_ball, Real.dist_eq]
      calc |y - i.2.1| ≤ |y - x (pr h)| + |x (pr h) - i.2.1| := abs_sub_le _ _ _
        _ < i.2.2.1 := by linarith
    exact disjoint_left.1 hl.flat hy2 hch
  have hc₁ : a.port .left = p .left (pr h) := hR.port h hh .left
  have hst : a.stem = (pr h).1 := congrArg Prod.fst (hR.record h hh)
  have S : Slit a.stem a.z a.x a.port a.seam := (hR.known h hh).slit
  refine ⟨chE ξ, r, t₀, t₁, τ, ⟨by rw [hax]; exact hvx, hdis v (by linarith), ?_, Dl, hsec, ?_, fun y hy hq => ⟨hy, ?_⟩, k1, k2, by rw [hprobe]; exact hLs, ht₀, ht₁0, ht₁τ, hτ.2,
    hsub, ?_, by rw [hprobe]; exact hLτ⟩, ⟨by rw [hax]; exact hvx, by rw [hprobe]; exact hLs, hτ, by rw [hprobe]; exact hLτ, 3/2 * ε, by linarith, ?_, ?_, fun s hs => ?_⟩⟩
  · obtain ⟨w1, w2⟩ := word_total (k := k) (φ := φ) l c₀ hξ
    have hla := (N9_5Fin.lam_pos hk).ne'
    refine ⟨by rw [Dw, w1, hc₀], ?_⟩
    show D.w.total .left = b / lam k - 2
    rw [Dw, w2, hl₀]
    field_simp; ring
  · rw [Dh]
    exact chE_field hR hh hrR2 hg hφ'
  · -- the probes
    obtain ⟨w, ⟨n, rfl⟩, h1⟩ := hq
    have h2 : a.place .right (realPt (-a.width - y)) = a.stem.hydroChart (realPt (a.port .left - y)) := by
      show a.stem.hydroChart (pt (((-a.width - y : ℝ) : ℂ) + (a.port .right : ℂ))) = _
      congr 2
      rw [← Complex.ofReal_add]; congr 1
      show -(a.corners.2 - a.corners.1) - y + a.corners.2 = a.corners.1 - y; ring
    have h3 : a.stem.hydroChart (realPt (a.port .left - y)) = pt (hf a.stem ((a.port .left - y : ℝ) : ℂ)) := S.f_real _
    have h4 : hf a.stem ((a.port .left - y : ℝ) : ℂ) = ((q n : ℝ) : ℂ) := OnePoint.coe_injective (h3.symm.trans (h2.symm.trans h1.symm))
    have h5 := hT (p .left (pr h) - y) (by linarith [hy.1])
    rw [← hst, ← hc₁, h4, Complex.ofReal_re, hc₁] at h5
    obtain ⟨m, hm⟩ := Dp n
    rw [h5, sub_sub_cancel] at hm
    refine ⟨D.probes m, ⟨m, rfl⟩, ?_⟩
    show realPt (D.probes m) = (chE ξ).f (realPt (-1 * y))
    rw [hm, neg_one_mul, chE_real ξ (neg_ne_zero.2 hy.1.ne'), inv_neg, neg_neg]
  · rw [hprobe]
    refine part_of_lk (ψ := fromWest a (chE ξ) r) ⟨lk2.les, lk2.let_, (hfw t₀ ⟨le_rfl, ht₀.2.le⟩).trans lk2.bot, (hfw 1 ⟨ht₀.2.le, le_rfl⟩).trans lk2.top,
      (image_congr hfw).trans lk2.image⟩ ht₀.1.le ht₀.2 le_rfl ht₁0.le ht₁τ hτ.2.le ?_ (fun s hs s' hs' e => ?_) hLs
    · refine ContinuousOn.congr (f := fun q => westT a (translate (ξ:ℂ) q)) ?_ (by rintro _ ⟨s, hs, rfl⟩; exact hinv _ (hnear s hs))
      refine (westT_facts hR hh hR0 h1R).1.comp (N5_2.continuous_translate _).continuousOn ?_
      rintro _ ⟨s, hs, rfl⟩; exact hmem s (hsI s hs)
    · rw [hfw s hs, hfw s' hs'] at e
      exact iΓ (hsI s hs) (hsI s' hs') e
  · rw [hax]; linarith [(abs_le.1 hvK).1]
  · rw [hax]
    refine disjoint_left.2 fun y hy hch => hdis y ?_ hch
    rwa [mem_closedBall, Real.dist_eq] at hy
  · rw [hprobe, hax]
    have h1 : L.run s ∈ Γ '' Icc 0 1 := by rw [hlk.image]; exact ⟨s, hs, rfl⟩
    obtain ⟨s', hs', h2⟩ := h1
    rw [← h2]
    exact image_mono (closedBall_subset_closedBall (by linarith)) (hΓK s' hs')

end IGBlueprint.Lib.N62_6Fin
