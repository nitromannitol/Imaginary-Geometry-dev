import IGBlueprint.Lib.RingStrandsLocDef

/-!
# Localisation: the estimate over one past

`trial_near`, `win_loc`, `exists_loc_reader` and `locRec` are local forms of `trial_of_sees`, `win_joined`,
`exists_win_reader` and `rec_bound`: the fixed disc around `0` is replaced by a small disc around the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N27_1Fin (Bk ph Ar hdk Sees Lands Reads)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)
open IGBlueprint.Lib.N21_2Fin (planeField)

/-- `trial_of_sees` for any open set which contains the image of the window. -/
theorem trial_near {k θ Λ : ℝ} {d : Side} {e b : PlaneRay} {y : ℂ} (hk : flowing k) (hrec : e.absolute 0 = b.absolute 0) (hb : Nice b) (hf : N29_7Fin.Fine b)
    (i : ℤ) (h : Win0 Λ d e y.re y.im) {O : Set ℂ} (hO : IsOpen O)
    (hC : ∀ v : ℂ, 0 ≤ v.im → ‖v‖ ≤ 2 * y.im → cexp (Psi e 0 (y.re + v)) ∈ O) {w : ℂ} {γ' g : Ray}
    (hγ : N28_2Fin.Fine (around ⊤ w) γ') (hg : N28_2Fin.Fine (around hWin I) g) (hL : Lands k d (univ \ badx d e y) g)
    (hS : Sees k ⊤ w θ (hCap 2) (wf e y.re y.im) (fun v => wa e y.re y.im v + i * (2 * π)) g γ') :
    (Passage.ray ⊤ 0 (b.addIndex i).sequence k θ).trial (Passage.ray ⊤ w γ' k θ) k d 0 O := by
  have ha := h.pos
  have h4 := h.four
  have hbk : ∀ x : ℝ, |x| ≤ 4 * y.im → y.re + x ∈ Bk d e 0 := fun x hx =>
    h.bank x (hx.trans (mul_le_mul_of_nonneg_right h.big ha.le))
  have hbase : ∀ x ∈ Ioo (-(2 * y.im)) (2 * y.im), (y.re - i * (2 * π)) + x ∈ Bk d (b.addIndex i) 0 := fun x hx => by
    rw [bk_tr hrec i d, show y.re - i * (2 * π) + x + i * (2 * π) = y.re + x by ring]
    exact hbk x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine bankTrial hk (N := {t | t ∈ Bk d (b.addIndex i) 0 ∧ ¬ Iso (b.addIndex i) 0 t}) (y₀ := y.re - i * (2 * π))
    (a := y.im) (reads_seq hb hf i 0) (hf.addIndex i) hγ hg ha (by linarith) hbase
    (fun t ht => by_contra fun hn => ht.2 ⟨ht.1, hn⟩) hO (fun _ _ => trivial) (fun v hv => ?_)
    (N31_1FinN1.Lands.mono (fun x hx => ?_) hL) ?_
  · rw [ph_tr hrec i, add_zero]
    exact hC v hv.1 hv.2.le
  · refine fun hn => hx.2 ?_
    have e1 : y.re - i * (2 * π) + y.im * x + i * (2 * π) = y.re + y.im * x := by ring
    have h1 := (bk_tr hrec i d _).1 hn.1
    have h2 := fun hh => hn.2 ((iso_tr hrec i _).2 hh)
    rw [e1] at h1 h2
    exact ⟨h1, h2⟩
  · have hff : (fun u : ℂ => ph (b.addIndex i) 0 (y.re - i * (2 * π)) (y.im * u) + 0) = wf e y.re y.im := by
      funext u; rw [ph_tr hrec i, add_zero]; rfl
    have hI : Ar (b.addIndex i) 0 (y.re - i * (2 * π)) (y.im * I) (y.im * I) = wa e y.re y.im I + i * (2 * π) :=
      ar_tr h.fine.gen hrec i y.re (by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact ha)
    rw [hff]
    obtain ⟨ω, h1, h2, h3, h4, h5, G, g1, g2, g3, g5⟩ := hS
    exact ⟨ω, h1, h2, h3, h4, h5, G, g1, g2, g3.trans hI.symm, g5⟩

theorem mat_base {x y : ℝ → ℂ} {s t : ℝ} (h : Mat x y s t) : y t = x s := by
  obtain ⟨e, he⟩ := h
  have := he ⟨s, self_mem_Ici⟩
  rwa [iso_base e] at this

/-- **The local join in one window.** -/
theorem win_loc {k θ Λ ε : ℝ} {F : WPField (sd k).r → PlaneRay} {Y : ℕ → ℂ} {J : PlaneField → ℤ} {T : ℕ → PlaneField → Ray}
    {d : Side} {e : PlaneRay} {y : ℂ} (hk : flowing k) {h : PlaneField} (hG : GoodL hk F θ Y J T h)
    (hrec : e.absolute 0 = (ray F θ 0 h).absolute 0) (hw : Win0 Λ d e y.re y.im)
    (hpl : ∀ v : ℂ, 0 ≤ v.im → ‖v‖ ≤ 2 * y.im → cexp (Psi e 0 (y.re + v)) ∈ ball (e.η 0) ε)
    (htm : ∀ x : ℝ, |x| ≤ 2 * y.im → ∃ r ∈ Icc (-ε) 0, Psi e 0 ((y.re + x : ℝ) : ℂ) = e.tipLog r) {n : ℕ} {g : Ray}
    (hg : N28_2Fin.Fine (around hWin I) g) (hL : Lands k d (univ \ badx d e y) g)
    (hS : Sees k ⊤ (Y n) θ (hCap 2) (wf e y.re y.im) (fun v => wa e y.re y.im v + J h * (2 * π)) g (T n h)) :
    LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε := by
  have hsp := N27_1Q14.same_of_absolute hrec (s := 0) le_rfl
  have hη : ∀ r ≤ 0, ln F θ 0 h r = e.η r := fun r hr => (add_zero ((ray F θ 0 h).η r)).trans (hsp.η hr).symm
  -- the compact image of the closed half window
  set D : Set ℂ := {v | 0 ≤ v.im} ∩ closedBall 0 (2 * y.im) with hD
  set f : ℂ → ℂ := fun v => cexp (Psi e 0 (y.re + v)) with hf
  have hDc : IsCompact D := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hDv : ∀ v ∈ D, Vis e 0 (y.re + v) := fun v hv => by
    rcases (show 0 ≤ v.im from hv.1).eq_or_lt with h0 | h0
    · obtain ⟨T, hT, -, -⟩ := N27_1Fin.exists_times hw.fine 0
      have hre : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0.symm)
      have h1 : |v.re| ≤ Λ * y.im := (Complex.abs_re_le_norm v).trans ((mem_closedBall_zero_iff.1 hv.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [hw.big]) hw.pos.le))
      have h2 := (hT (y.re + v.re) (N27_1Fin.bk_sub (hw.bank v.re h1))).1
      rw [hre]
      push_cast at h2
      exact h2
    · refine N29_7Fin.vis_of_pos hw.fine.gen 0 ?_
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h0
  have hfc : ContinuousOn f D := fun v hv => by
    have h1 := (N29_7Fin.Psi_cont hw.fine.gen (hDv v hv)).cexp
    refine ContinuousWithinAt.comp (f := fun v : ℂ => (y.re : ℂ) + v) (t := {z | 0 ≤ z.im}) h1 (by fun_prop) fun u hu => ?_
    show 0 ≤ ((y.re : ℂ) + u).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu.1
  have hKc : IsClosed (f '' D) := (hDc.image_of_continuousOn hfc).isClosed
  -- the trial in any open set which contains it
  have key : ∀ O : Set ℂ, IsOpen O → f '' D ⊆ O → _ := fun O hO hKO =>
    hG.trial n d O (trial_near hk hrec hG.good.nice hG.good.fine (J h) hw hO
      (fun v h1 h2 => hKO (mem_image_of_mem f ⟨h1, mem_closedBall_zero_iff.2 h2⟩)) (hG.good.smp n).fine hg hL hS)
  obtain ⟨s, hs, t, hm, hiso, hfirst, -⟩ := key univ isOpen_univ (subset_univ _)
  have hin : ∀ r ≤ t, ln F θ (Y n) h r ∈ f '' D := fun r hr => by
    by_contra hn
    obtain ⟨s', hs', t', hm', -, hfirst', hO⟩ := key {ln F θ (Y n) h r}ᶜ isOpen_compl_singleton
      (fun u hu hur => hn ((mem_singleton_iff.1 hur) ▸ hu))
    have h1 : t ≤ t' := by
      by_contra h2
      exact hfirst t' (not_le.1 h2) ⟨s', hs'.le, (mat_base hm').symm⟩
    exact hO r (hr.trans h1) rfl
  have hball : f '' D ⊆ ball (ln F θ 0 h 0) ε := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hη 0 le_rfl]; exact hpl v hv.1 (mem_closedBall_zero_iff.1 hv.2)
  -- the time of the meeting point
  have hst : s ∈ Icc (0 - ε) 0 := by
    obtain ⟨v, hv, hfv⟩ := hin t le_rfl
    rw [mat_base hm] at hfv
    rcases (show 0 ≤ v.im from hv.1).eq_or_lt with h0 | h0
    · have hre : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0.symm)
      obtain ⟨r, hr, hr2⟩ := htm v.re ((Complex.abs_re_le_norm v).trans (mem_closedBall_zero_iff.1 hv.2))
      have h1 : ln F θ 0 h r = ln F θ 0 h s := by
        rw [← hfv, hη r hr.2, hf]
        show _ = cexp (Psi e 0 (y.re + v))
        rw [hre, ← Complex.ofReal_add, hr2, hw.fine.exp]
      have h2 : r = s := by
        by_contra hne
        refine hiso {r}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne)) ?_
        rw [← h1]
        exact subset_closure ⟨r, ⟨hr.2, fun h => h rfl⟩, rfl⟩
      rw [← h2, zero_sub]; exact hr
    · exfalso
      have h1 : 0 < ((y.re : ℂ) + v).im := by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h0
      refine N27_1Fin.exp_new hw.fine h1 (t := 0) ?_
      show f v ∈ _
      rw [hfv, hη s hs.le]
      exact Or.inr ⟨s, hs.le, rfl⟩
  exact ⟨s, hst, t, hm, fun r hr => ball_subset_closedBall (hball (hin r hr))⟩

/-- The reader of a window, for the local join. -/
theorem exists_loc_reader {k : ℝ} (hk : flowing k) (d : Side) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ {Λ : ℝ} {e : PlaneRay} {y : ℂ}, Win0 Λ d e y.re y.im →
      volume {t ∈ Bk d e 0 | ¬ Iso e 0 t} = 0 →
      LQGMetric.ZBAdmissible (ow e) →
      (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) = gffLaw (ow e) (e.extMean (sd k) 0) →
      (∀ v ∈ halfDisk 4, |e.extMean (sd k) 0 (wf e y.re y.im v) - chi k * wa e y.re y.im v - d.sign * lam k| ≤ v.im) →
      ∃ G : Fld (hCap 2) → ℝ≥0∞, Measurable G ∧ (∀ u, G u ≤ 1) ∧
        p ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => d.sign * lam k) ∧
        ∀ {F : WPField (sd k).r → PlaneRay} {θ ε : ℝ} {Y : ℕ → ℂ} {J : PlaneField → ℤ} {T : ℕ → PlaneField → Ray}
          {n : ℕ} {μ : Measure PlaneField}, Measurable J → Measurable (T n) →
          (∀ᵐ h ∂μ, GoodL hk F θ Y J T h) → (∀ᵐ h ∂μ, e.absolute 0 = (ray F θ 0 h).absolute 0) →
          μ.map (fun h => restrictField (ow e) (lft k θ (J h) h)) =
            (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) →
          (∀ v : ℂ, 0 ≤ v.im → ‖v‖ ≤ 2 * y.im → cexp (Psi e 0 (y.re + v)) ∈ ball (e.η 0) ε) →
          (∀ x : ℝ, |x| ≤ 2 * y.im → ∃ r ∈ Icc (-ε) 0, Psi e 0 ((y.re + x : ℝ) : ℂ) = e.tipLog r) →
          cexp (Psi e 0 y) = Y n →
          ∀ᵐ h ∂μ, G (wrd k e y (restrictField (ow e) (lft k θ (J h) h))) ≠ 0 →
            LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε := by
  obtain ⟨p, hp, hW⟩ := N31_1FinN1.wallTrialSet hk d isOpen_univ (mem_univ (0 : ℝ))
  refine ⟨p, hp, fun {Λ e y} hw hnull hadm hfl hmean => ?_⟩
  obtain ⟨R, hRa, hRF, hRp⟩ := hW (badx d e y) (badx_null hw.pos hnull)
  have hpt : points (hCap 2) = halfDisk 2 := N27_1Q3.points_hCap 2
  have hc4 : points (hCap 2) ⊆ halfDisk 4 := hpt.subset.trans hd24
  have hI2 : I ∈ halfDisk 2 := ⟨show 0 < I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  obtain ⟨G, hGm, hG1, hGp, hGr⟩ := exists_reader_top hk (d.sign * lam k) (N31_1FinN1.cap_le 2) (hpt ▸ hI2)
    (hpt ▸ N31_1FinN1.disc_sc) (by rw [hpt]; exact isBounded_ball.subset inter_subset_right) hRa
    fun g hg => (hRF g hg).1
  refine ⟨G, hGm, hG1, hRp.trans hGp, ?_⟩
  intro F θ ε Y J T n μ hJ hT hgood hrec hlaw hpl htm hseat
  have hm : MapsTo (wf e y.re y.im) (halfDisk 4) (points (ow e)) := fun v hv => by
    rw [points_ow hw.fine.gen]; exact (hw.ext hv).1
  have hrm : Measurable (wrd k e y : Fld (ow e) → Fld (hCap 2)) := measurable_wrd hw hm
  have hlm : Measurable fun h : PlaneField => restrictField (ow e) (lft k θ (J h) h) :=
    (N25_2.measurable_restrictField le_top).comp (measurable_lft_J k θ hJ)
  have hred : ∀ i : ℤ, ∀ᵐ h ∂μ, J h = i → G (wrd k e y (restrictField (ow e) (lft k θ (J h) h))) ≠ 0 →
      LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε := fun i => by
    have hset : MeasurableSet {h | J h = i} := hJ (measurableSet_singleton i)
    refine (ae_restrict_iff' hset).1 ?_
    have hlift : Lift (points (hCap 2)) (wf e y.re y.im) fun v => wa e y.re y.im v + i * (2 * π) :=
      ⟨(hw.lift.1.mono hc4).add continuousOn_const, fun v hv => N59_2Fin.argOf_add_int (hw.lift.2 v (hc4 hv)) i⟩
    have hfI : wf e y.re y.im I = Y n := by
      rw [← hseat]
      unfold wf N27_1Fin.ph
      rw [Complex.re_add_im]
    have hac : (μ.restrict {h | J h = i}).map
        (coordField (hCap 2) (wf e y.re y.im) (fun v => (wa e y.re y.im v + i * (2 * π)) - θ) (chi k)) ≪
          (gffLaw hWin fun _ => d.sign * lam k).map (restrictField (hCap 2)) := by
      have h1 : (μ.restrict {h | J h = i}).map
          (coordField (hCap 2) (wf e y.re y.im) (fun v => (wa e y.re y.im v + i * (2 * π)) - θ) (chi k)) =
          (μ.restrict {h | J h = i}).map (fun h => wrd k e y (restrictField (ow e) (lft k θ (J h) h))) := by
        refine Measure.map_congr ((ae_restrict_iff' hset).2 (Eventually.of_forall fun h hh => ?_))
        show _ = wrd k e y (restrictField (ow e) (lft k θ (J h) h))
        rw [show J h = i from hh, wrd_lft hk hw]
      rw [h1]
      refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.map (hrm.comp hlm)).trans ?_
      have h2 := Measure.map_map (μ := μ) hrm hlm
      have hmp : Measurable (planeField (ow e) e (sd k) 0 : DiskField → Fld (ow e)) := by
        have hWe : points (ow e) ⊆ e.exterior 0 := (points_ow hw.fine.gen).subset
        exact N27_1Q8.meas_pull (N21_2Fin.jd hw.fine.gen hWe) (N21_2Fin.ji hw.fine.gen hWe) (N21_2Fin.jm hw.fine.gen hWe)
          (N21_2Fin.contOn_chartTerm hw.fine.gen (sd k) hWe)
      have h3 := Measure.map_map (μ := gffLaw dWin (wM k e)) hrm hmp
      have h4 : (wrd k e y : Fld (ow e) → Fld (hCap 2)) ∘ planeField (ow e) e (sd k) 0 =
          pullAdd (hCap 2) (wch y) (wL k e y) :=
        funext fun D => wrd_disc hw (points_ow hw.fine.gen).subset hm D
      rw [h4] at h3
      show μ.map ((wrd k e y : Fld (ow e) → Fld (hCap 2)) ∘ fun h => restrictField (ow e) (lft k θ (J h) h)) ≪ _
      rw [← h2, hlaw, h3]
      exact wrd_ac hw hadm hfl hmean
    have h5 := hGr (w := Y n) (θ := θ) (S := T n) (f := wf e y.re y.im) (α := fun v => wa e y.re y.im v + i * (2 * π)) hT
      (hw.diff.mono hc4) (hw.inj.mono hc4) hfI hlift (μ := μ.restrict {h | J h = i})
      (ae_restrict_of_ae (hgood.mono fun h hh => hh.good.smp n)) hac
    filter_upwards [h5, ae_restrict_mem hset, ae_restrict_of_ae hgood, ae_restrict_of_ae hrec] with h h6 h7 h8 h9 h0
    have h7' : J h = i := h7
    rw [h7', wrd_lft hk hw] at h0
    obtain ⟨g, hg, hs⟩ := h6 h0
    rw [← h7'] at hs
    exact win_loc hk h8 h9 hw hpl htm (hRF g hg).1 (hRF g hg).2 hs
  filter_upwards [ae_all_iff.2 hred] with h hh using hh (J h) rfl

/-- **Piece 1d.** -/
theorem locRec : LocRec := by
  intro k hk
  obtain ⟨p₁, hp₁, h₁⟩ := exists_loc_reader hk Side.left
  obtain ⟨p₂, hp₂, h₂⟩ := exists_loc_reader hk Side.right
  obtain ⟨p', c, C₁, Λ₀, hp', hp1, hc, hC₁, hΛ₀, hW⟩ := windowTrials (min p₁ p₂) (lt_min hp₁ hp₂)
  obtain ⟨Λ₂, hΛ₂, hB⟩ := bankMean hk
  refine ⟨p', c, C₁, max 4 (max Λ₀ Λ₂), hp', hp1, hc, hC₁, le_max_of_le_left (by norm_num), ?_⟩
  intro Λ ε hΛ _ m d e y n F θ Y J T μ hfe hnear hnull hJ hT hgood hrec hlaw
  have hap := hnear.apart
  have hbk := hnear.bank
  have hΛ4 : 4 ≤ Λ := (le_max_left _ _).trans hΛ
  have hw : ∀ j, Win0 Λ d e (y j).re (y j).im := fun j => ⟨hfe, hap.pos j, hΛ4, hap.small j, hbk j⟩
  have hmean := fun j => hB e hfe d (y j).re (y j).im Λ (hap.pos j) ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
    (hap.small j) (hbk j)
  have hadm : LQGMetric.ZBAdmissible (ow e) := adm_exterior hfe.gen 0
  have hfl : (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) = gffLaw (ow e) (e.extMean (sd k) 0) :=
    fieldLaw_full hfe.gen (sd k) 0
  -- the readers
  have hG : ∀ j : Fin m, ∃ G : Fld (hCap 2) → ℝ≥0∞, Measurable G ∧ (∀ u, G u ≤ 1) ∧
      min p₁ p₂ ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => d.sign * lam k) ∧
      ∀ᵐ h ∂μ, G (wrd k e (y j) (restrictField (ow e) (lft k θ (J h) h))) ≠ 0 →
        LocJoin (ln F θ 0 h) (ln F θ (Y (n j)) h) 0 ε := fun j => by
    cases d with
    | left =>
      obtain ⟨G, g1, g2, g3, g4⟩ := h₁ (hw j) hnull hadm hfl (hmean j).2
      exact ⟨G, g1, g2, (min_le_left _ _).trans g3,
        g4 hJ (hT (n j)) hgood hrec hlaw (hnear.place j) (hnear.time j) (hnear.seat j)⟩
    | right =>
      obtain ⟨G, g1, g2, g3, g4⟩ := h₂ (hw j) hnull hadm hfl (hmean j).2
      exact ⟨G, g1, g2, (min_le_right _ _).trans g3,
        g4 hJ (hT (n j)) hgood hrec hlaw (hnear.place j) (hnear.time j) (hnear.seat j)⟩
  choose G hGm hG1 hGp hGj using hG
  have hm : ∀ j, MapsTo (wf e (y j).re (y j).im) (halfDisk 4) (points (ow e)) := fun j v hv => by
    rw [points_ow hfe.gen]; exact ((hw j).ext hv).1
  let Φ : Fld (ow e) → ℝ≥0∞ := fun g => ∏ j, (1 - G j (wrd k e (y j) g))
  have hΦ : Measurable Φ := Finset.measurable_fun_prod _ fun j _ =>
    measurable_const.sub ((hGm j).comp (measurable_wrd (hw j) (hm j)))
  have hlm : Measurable fun h : PlaneField => restrictField (ow e) (lft k θ (J h) h) :=
    (N25_2.measurable_restrictField le_top).comp (measurable_lft_J k θ hJ)
  have hWe : points (ow e) ⊆ e.exterior 0 := (points_ow hfe.gen).subset
  have hmp : Measurable (planeField (ow e) e (sd k) 0 : DiskField → Fld (ow e)) :=
    N27_1Q8.meas_pull (N21_2Fin.jd hfe.gen hWe) (N21_2Fin.ji hfe.gen hWe) (N21_2Fin.jm hfe.gen hWe)
      (N21_2Fin.contOn_chartTerm hfe.gen (sd k) hWe)
  have s1 : μ {h | ∀ i, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y i) h) 0 ε} ≤
      μ {h | 1 ≤ Φ (restrictField (ow e) (lft k θ (J h) h))} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_all_iff.2 hGj] with h hh hbad
    show 1 ≤ ∏ j, (1 - G j (wrd k e (y j) (restrictField (ow e) (lft k θ (J h) h))))
    have : ∀ j, G j (wrd k e (y j) (restrictField (ow e) (lft k θ (J h) h))) = 0 := fun j =>
      by_contra fun h0 => hbad (n j) (hh j h0)
    simp [this]
  have s2 : μ {h | 1 ≤ Φ (restrictField (ow e) (lft k θ (J h) h))} ≤
      ∫⁻ h, Φ (restrictField (ow e) (lft k θ (J h) h)) ∂μ := by
    have := mul_meas_ge_le_lintegral₀ (μ := μ) (hΦ.comp hlm).aemeasurable 1
    rwa [one_mul] at this
  have s3 : ∫⁻ h, Φ (restrictField (ow e) (lft k θ (J h) h)) ∂μ =
      ∫⁻ D, ∏ j, (1 - G j (pullAdd (hCap 2) (wch (y j)) (wL k e (y j)) D)) ∂gffLaw dWin (wM k e) := by
    rw [← lintegral_map (μ := μ) hΦ hlm, hlaw, lintegral_map hΦ hmp]
    refine lintegral_congr fun D => Finset.prod_congr rfl fun j _ => ?_
    rw [wrd_disc (hw j) hWe (hm j) D]
  refine s1.trans (s2.trans (s3.le.trans ?_))
  refine hW Λ ((le_max_left _ _).trans ((le_max_right _ _).trans hΛ)) m y hap (wM k e)
    (N21_3.harmonicOnNhd_harmonic _ _ _) (fun _ => d.sign * lam k) (fun j => wL k e (y j)) (fun j => wL_cont (hw j))
    (fun j => ?_) (fun j v hv => ?_) G hGm hG1 hGp
  · intro v hv
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ((hmean j).1 v hv)
    filter_upwards [(N26_2.isOpen_halfDisk 4).mem_nhds hv] with u hu using wL_mean (hw j) hu
  · rw [wL_mean (hw j) hv]
    exact (hmean j).2 v hv

end IGBlueprint.Lib.RingStrands
