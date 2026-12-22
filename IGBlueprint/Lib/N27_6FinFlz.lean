import IGBlueprint.Lib.N27_6FinFlo

/-!
# Node 27.6: the value on the side of the path

`flank_bank`: near each point of the flank the sector is a `BankArc` of a fine plane ray at a rational time. Part 3 itself is `flank` in `N27_6FinFla`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall Rig nst mem_H
open IGBlueprint.Lib.N28_2Fin (isOpen_alive)

variable {p : Seed} {U : Window} {m : ℂ → ℝ} {W : WallCollar} {γ : Ray} {j : ℤ} {x R : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}
  {ω : ℝ → ℝ} {f : ℂ → ℂ}

theorem fp_add (e : Side) (w x : ℝ) : fp e w + (x : ℂ) = fp e (w + e.sign * x) := by
  unfold fp
  rw [← Complex.ofReal_add, mul_add, ← mul_assoc, sign_sq, one_mul]

theorem sign_lt (e : Side) {x ε : ℝ} (h : x ∈ Ioo (-ε) ε) : e.sign * x ∈ Ioo (-ε) ε := by
  cases e
  · simp only [Side.sign, neg_mul, one_mul]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · simpa [Side.sign] using h

/-- The points near the flank. -/
theorem flank_near (F : Flk W U γ j e S.r S.f ω) (hSm : MapsTo S.f (halfDisk S.r) (halfDisk W.r)) {w₀ ε : ℝ}
    (hsub : Ioo (w₀ - ε) (w₀ + ε) ⊆ Ioo 0 S.r) (hw₀ : 0 < w₀) (hε : 0 < ε) :
    (∀ z ∈ halfDisk ε, fp e w₀ + z ∈ halfDisk S.r) ∧
    (∀ x ∈ Ioo (-ε) ε, w₀ + e.sign * x ∈ Ioo (w₀ - ε) (w₀ + ε)) ∧
      ∀ z ∈ hdk ε, fp e w₀ + z ∈ closure (halfDisk S.r) ∧ S.f (fp e w₀ + z) ∈ halfDisk W.r := by
  have h0 : ∀ x ∈ Ioo (-ε) ε, w₀ + e.sign * x ∈ Ioo (w₀ - ε) (w₀ + ε) := fun x hx => by
    have := sign_lt e hx; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h1 : ∀ z ∈ halfDisk ε, fp e w₀ + z ∈ halfDisk S.r := fun z hz => by
    have h2 : w₀ + ε ≤ S.r := by
      by_contra hn
      push Not at hn
      have h3 : max w₀ S.r ∈ Ioo (w₀ - ε) (w₀ + ε) := ⟨by linarith [le_max_left w₀ S.r], max_lt (by linarith) hn⟩
      linarith [(hsub h3).2, le_max_right w₀ S.r]
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · have : 0 < z.im := hz.1
      show 0 < (fp e w₀ + z).im
      unfold fp
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact this
    · have h3 := mem_ball_zero_iff.1 hz.2
      have h4 : ‖fp e w₀‖ = w₀ := by unfold fp; rw [Complex.norm_real, Real.norm_eq_abs, sign_abs, abs_of_pos hw₀]
      linarith [norm_add_le (fp e w₀) z]
  refine ⟨h1, h0, fun z hz => ?_⟩
  rcases hdk_cases hz with h | ⟨x, hx, rfl⟩
  · exact ⟨subset_closure (h1 z h), hSm (h1 z h)⟩
  · rw [fp_add]
    exact ⟨fp_mem e (hsub (h0 x hx)), F.mem _ (hsub (h0 x hx))⟩

theorem line_logArc {r : PlaneRay} (hr : N29_7Fin.Fine r) : LogArc univ r.tipLog :=
  ⟨isOpen_univ, fun _ _ => subset_univ _, hr.line.cont.continuousOn, hr.line.inj.injOn, hr.line.lo⟩

/-- The logarithm of the plane map in the sector. -/
def flog (ℓ : ℂ → ℂ) (S : Sector) (e : Side) (j : ℤ) (w₀ : ℝ) (z : ℂ) : ℂ :=
  deck (e.select 0 1) (ℓ (S.f (fp e w₀ + z)) - (j * fullTurn : ℝ) * Complex.I)

def fturn (W : WallCollar) (ℓ : ℂ → ℂ) (S : Sector) (e : Side) (j : ℤ) (w₀ : ℝ) (z w : ℂ) : ℝ :=
  W.turn (S.f (fp e w₀ + z)) (S.f (fp e w₀ + w)) + S.turn (fp e w₀ + z) (fp e w₀ + w) -
    expTurn (flog ℓ S e j w₀ z) (flog ℓ S e j w₀ w)

/-- **The sector near a point of the flank.** -/
theorem flank_bank (F : Flk W U γ j e S.r S.f ω) (hp : Plane U γ) (hW : W.good p U m) (hN : Nice U γ) (hU : properData U m)
    (hl : W.lands U p γ j x) (hnp : ¬ Ray.lands U 0 γ pole) (hS : W.sector U p γ j x e S α) {j' : ℤ}
    (hj : (W.arm U p γ j).terminalIndex x j') {ℓ : ℂ → ℂ} (hℓd : DifferentiableOn ℂ ℓ (halfDisk W.r))
    (hℓe : ∀ z ∈ halfDisk W.r, Complex.exp (ℓ z) = W.f z) (hℓb : ∀ z ∈ halfDisk W.r, (ℓ z).im = W.branch z)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo 0 S.r) :
    ∃ (q : ℚ) (r : PlaneRay) (ε : ℝ), 0 < ε ∧ N29_7Fin.Fine r ∧ (q : ℝ) ∈ Alive U γ ∧ Ray.atClock U γ q = r.absolute q ∧
      (∀ z ∈ halfDisk ε, fp e w₀ + z ∈ halfDisk S.r) ∧
      BankArc r q ε (flog ℓ S e j w₀) (fturn W ℓ S e j w₀)
        (fun z => W.arg (S.f (fp e w₀ + z)) + α (fp e w₀ + z) - (flog ℓ S e j w₀ z).im)
        (fun x => ω (w₀ + e.sign * x)) (j - j') e := by
  have hF := hN.fine
  have hS' := hS
  obtain ⟨hr2, hα, hT, hSi, hSc, hS0, hSd, hSm, -⟩ := hS'
  have hr0 : 0 < S.r := by linarith
  obtain ⟨ε₀, hε₀, hsub₀, hidx⟩ := F.index hW hN hU hl hnp hS hj hw₀
  -- the times
  set w₁ := w₀ - ε₀ / 2 with hw₁
  have hw₁m : w₁ ∈ Ioo 0 S.r := hsub₀ ⟨by linarith, by linarith⟩
  have ho := isOpen_alive hF.walks
  obtain ⟨q', hq1, hq2⟩ : ∃ q' : ℚ, ω w₁ < q' ∧ (q' : ℝ) ∈ Alive U γ := by
    obtain ⟨d, hd, h1⟩ := Metric.isOpen_iff.1 ho _ (F.alive w₁ hw₁m)
    obtain ⟨r, h2, h3⟩ := exists_rat_btwn (show ω w₁ < ω w₁ + d by linarith)
    exact ⟨r, h2, h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  obtain ⟨q, hq3, hq4⟩ := exists_rat_btwn hq1
  obtain ⟨r, hr, hclk⟩ := hp q' hq2
  have hqA : (q : ℝ) ∈ Alive U γ := N28_2Fin.low_alive hq2 hq4.le
  have hclq := clock_lower hF.walks hq4.le hq2 hclk
  have htl : ∀ t ≤ (q : ℝ), lg U γ t = r.tipLog t := fun t ht => by
    unfold lg
    rw [Function.comp_apply, N29_7Fin.deck_zero', log_clock hF.walks hqA hclq ht]
  -- the size
  have hy0K : fp e w₀ ∈ closure (halfDisk S.r) := fp_mem e hw₀
  have hℓc := hℓd.continuousOn
  obtain ⟨ε, hε, hεle, hosc⟩ : ∃ ε > 0, ε ≤ ε₀ / 2 ∧ ∀ z ∈ hdk ε, ‖flog ℓ S e j w₀ z - flog ℓ S e j w₀ 0‖ < eo / 2 := by
    have hnear := flank_near F hSm (hsub₀) hw₀.1 hε₀
    have h1 : ContinuousOn (flog ℓ S e j w₀) (hdk ε₀) := by
      refine (((hℓc.comp (hSc.comp (by fun_prop) fun z hz => (hnear.2.2 z hz).1) fun z hz => (hnear.2.2 z hz).2).sub
        continuousOn_const).add continuousOn_const : _)
    have h0 : (0 : ℂ) ∈ hdk ε₀ := ⟨by simp, by simpa using hε₀⟩
    obtain ⟨d, hd, h2⟩ := Metric.mem_nhdsWithin_iff.1 ((h1 0 h0).tendsto (ball_mem_nhds _ (half_pos eo_pos)))
    refine ⟨min d (ε₀ / 2), lt_min hd (by linarith), min_le_right _ _, fun z hz => ?_⟩
    have h3 := h2 ⟨mem_ball_zero_iff.2 (hz.2.trans_le (min_le_left _ _)), hz.1, hz.2.trans_le ((min_le_right _ _).trans (by linarith))⟩
    exact mem_ball_iff_norm.1 h3
  have hosc' : ∀ z ∈ hdk ε, ∀ w ∈ hdk ε, ‖flog ℓ S e j w₀ w - flog ℓ S e j w₀ z‖ < eo := fun z hz w hw => by
    have h1 := hosc z hz
    have h2 := hosc w hw
    have h3 := norm_sub_le (flog ℓ S e j w₀ w - flog ℓ S e j w₀ 0) (flog ℓ S e j w₀ z - flog ℓ S e j w₀ 0)
    rw [sub_sub_sub_cancel_right] at h3
    linarith
  have hsubI : Ioo (w₀ - ε) (w₀ + ε) ⊆ Ioo (w₀ - ε₀ / 2) (w₀ + ε₀ / 2) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hsubII : Ioo (w₀ - ε) (w₀ + ε) ⊆ Ioo (w₀ - ε₀) (w₀ + ε₀) := Ioo_subset_Ioo (by linarith) (by linarith)
  obtain ⟨hn1, hn2, hn3⟩ := flank_near F hSm (hsubII.trans hsub₀) hw₀.1 hε
  have hexp : ∀ z ∈ hdk ε, Complex.exp (flog ℓ S e j w₀ z) = W.f (S.f (fp e w₀ + z)) := fun z hz => by
    unfold flog
    rw [N29_7Fin.exp_deck', ← hℓe _ (hn3 z hz).2, show ℓ (S.f (fp e w₀ + z)) - (j * fullTurn : ℝ) * Complex.I =
      deck (-j) (ℓ (S.f (fp e w₀ + z))) by unfold deck; push_cast; ring, N29_7Fin.exp_deck']
  have hinj : InjOn (flog ℓ S e j w₀) (hdk ε) := fun z hz w hw h => by
    have h1 : W.f (S.f (fp e w₀ + z)) = W.f (S.f (fp e w₀ + w)) := by rw [← hexp z hz, ← hexp w hw, h]
    exact add_left_cancel (hSi (hn3 z hz).1 (hn3 w hw).1 (hW.1.2.2.1 (hn3 z hz).2 (hn3 w hw).2 h1))
  have htr : ContinuousOn (fun z : ℂ => fp e w₀ + z) (hdk ε) := by fun_prop
  have hScm : ContinuousOn (fun z => S.f (fp e w₀ + z)) (hdk ε) := hSc.comp htr fun z hz => (hn3 z hz).1
  have hcont : ContinuousOn (flog ℓ S e j w₀) (hdk ε) :=
    ((hℓc.comp hScm fun z hz => (hn3 z hz).2).sub continuousOn_const).add continuousOn_const
  have hsp : ∀ z ∈ hdk ε, ∀ w ∈ hdk ε, z ≠ w → S.f (fp e w₀ + z) ≠ S.f (fp e w₀ + w) := fun z hz w hw hzw h =>
    hzw (add_left_cancel (hSi (hn3 z hz).1 (hn3 w hw).1 h))
  have hold : ∀ x ∈ Ioo (-ε) ε, ω (w₀ + e.sign * x) < q := fun x hx => by
    refine lt_trans (F.anti hw₁m (hsub₀ (hsubII (hn2 x hx))) ?_) hq3
    exact (hsubI (hn2 x hx)).1
  have hwall : ∀ x ∈ Ioo (-ε) ε, flog ℓ S e j w₀ x = deck (e.select 0 1) (lg U γ (ω (w₀ + e.sign * x))) := fun x hx => by
    have hw := hsub₀ (hsubII (hn2 x hx))
    have hmw : S.f (fp e (w₀ + e.sign * x)) ∈ halfDisk W.r := F.mem _ hw
    unfold flog
    rw [fp_add]
    congr 1
    have h1 : (ℓ (S.f (fp e (w₀ + e.sign * x)))).im = (lg U γ (ω (w₀ + e.sign * x))).im + j * fullTurn := by
      rw [hℓb _ hmw]; exact F.log _ hw
    have h2 : Real.exp (ℓ (S.f (fp e (w₀ + e.sign * x)))).re = Real.exp (lg U γ (ω (w₀ + e.sign * x))).re := by
      rw [← Complex.norm_exp, ← Complex.norm_exp, hℓe _ hmw, lg_exp hF (F.alive _ hw)]
      exact congrArg _ (F.val _ hw)
    refine Complex.ext ?_ ?_
    · rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero]; exact Real.exp_injective h2
    · rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, h1]; ring
  refine ⟨q, r, ε, hε, hr, hqA, hclq, hn1, hr, hε, ?_, hcont, hinj, ⟨?_, ?_⟩, ?_, fun z hz => ?_, ?_, hold, fun x hx => ?_, ?_, ?_⟩
  · -- differentiable
    have h1 : DifferentiableOn ℂ (fun z => S.f (fp e w₀ + z)) (halfDisk ε) := hSd.comp (by fun_prop) hn1
    exact ((hℓd.comp h1 fun z hz => hSm (hn1 z hz)).sub_const _).add_const _
  · -- the turning is continuous
    set P : Set (ℂ × ℂ) := {z | z.1 ∈ hdk ε ∧ z.2 ∈ hdk ε ∧ z.1 ≠ z.2}
    have p1 : ContinuousOn (fun z : ℂ × ℂ => S.f (fp e w₀ + z.1)) P := hScm.comp continuousOn_fst fun z hz => hz.1
    have p2 : ContinuousOn (fun z : ℂ × ℂ => S.f (fp e w₀ + z.2)) P := hScm.comp continuousOn_snd fun z hz => hz.2.1
    have c1 := hW.2.2.1.1.comp (f := fun z : ℂ × ℂ => (S.f (fp e w₀ + z.1), S.f (fp e w₀ + z.2))) (p1.prodMk p2)
      fun z hz => ⟨(hn3 _ hz.1).2, (hn3 _ hz.2.1).2, hsp _ hz.1 _ hz.2.1 hz.2.2⟩
    have c2 := hT.1.comp (f := fun z : ℂ × ℂ => (fp e w₀ + z.1, fp e w₀ + z.2)) (s := P) (by fun_prop)
      fun z hz => ⟨(hn3 _ hz.1).1, (hn3 _ hz.2.1).1, fun h => hz.2.2 (add_left_cancel h)⟩
    have c3 := N27_1Q5.expTurn_cont (hcont.comp continuousOn_fst fun z (hz : z ∈ P) => hz.1)
      (hcont.comp continuousOn_snd fun z (hz : z ∈ P) => hz.2.1) fun z hz => eo_im (hosc' _ hz.1 _ hz.2.1)
    exact (c1.add c2).sub c3
  · -- its values
    intro z hz w hw hzw
    have a0 := hsp z hz w hw hzw
    have a1 := hW.2.2.1.2 _ (hn3 z hz).2 _ (hn3 w hw).2 a0
    have a2 := hT.2 _ (hn3 z hz).1 _ (hn3 w hw).1 fun h => hzw (add_left_cancel h)
    have a3 := N27_1Q5.argOf_expTurn (eo_im (hosc' z hz w hw))
    have hne : flog ℓ S e j w₀ z ≠ flog ℓ S e j w₀ w := fun h => hzw (hinj hz hw h)
    constructor
    · have a4 := N29_7Fin.argOf_div (N29_1.argOf_product a1.1 a2.1) a3
      have b1 := dd_exp_mul hne
      rw [hexp z hz, hexp w hw] at b1
      rw [← b1, add_sub_add_left_eq_sub] at a4
      have b2 := a3.1
      have b3 : S.f (fp e w₀ + w) - S.f (fp e w₀ + z) ≠ 0 := sub_ne_zero.2 (Ne.symm a0)
      have b4 : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
      have b5 : (flog ℓ S e j w₀ w - flog ℓ S e j w₀ z) * N4_2.dd Complex.exp (flog ℓ S e j w₀ z) (flog ℓ S e j w₀ w) /
          (S.f (fp e w₀ + w) - S.f (fp e w₀ + z)) * ((S.f (fp e w₀ + w) - S.f (fp e w₀ + z)) / (w - z)) /
            N4_2.dd Complex.exp (flog ℓ S e j w₀ z) (flog ℓ S e j w₀ w) =
          (flog ℓ S e j w₀ w - flog ℓ S e j w₀ z) / (w - z) := by field_simp
      rw [b5] at a4
      exact a4
    · unfold fturn
      rw [a1.2, a2.2, expTurn_symm (hosc' z hz w hw)]
  · -- the diagonal
    intro z hz
    have hz' := half_hdk hz
    have hO : IsOpen (halfDisk ε) := (halfDisk_simply hε).1
    have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ halfDisk ε ∧ w ≠ z :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz)) self_mem_nhdsWithin
    have hat : Tendsto (fun w : ℂ => fp e w₀ + w) (𝓝[≠] z) (𝓝[≠] (fp e w₀ + z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun w : ℂ => fp e w₀ + w).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hev] with w hw h using hw.2 (add_left_cancel h)
    have hSat : Tendsto (fun w : ℂ => S.f (fp e w₀ + w)) (𝓝[≠] z) (𝓝[≠] (S.f (fp e w₀ + z))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := (hSd.continuousOn.continuousAt ((halfDisk_simply hr0).1.mem_nhds (hn1 z hz))).tendsto
        exact h1.comp (hat.mono_right nhdsWithin_le_nhds)
      · filter_upwards [hev] with w hw using hsp w (half_hdk hw.1) z hz' hw.2
    have l1 := (hW.2.2.2.1 _ (hSm (hn1 z hz))).comp hSat
    have l2 := (hα.2 _ (hn1 z hz)).comp hat
    have l3 : Tendsto (fun w => expTurn (flog ℓ S e j w₀ z) (flog ℓ S e j w₀ w)) (𝓝[≠] z) (𝓝 (flog ℓ S e j w₀ z).im) := by
      have c := N27_1Q5.expTurn_cont (S := halfDisk ε) (a := fun _ => flog ℓ S e j w₀ z) (b := flog ℓ S e j w₀) continuousOn_const
        (hcont.mono fun w hw => half_hdk hw) fun w hw => eo_im (hosc' z hz' w (half_hdk hw))
      have c' := (c.continuousAt (hO.mem_nhds hz)).tendsto
      rw [N27_1Q5.expTurn_self] at c'
      exact c'.mono_left nhdsWithin_le_nhds
    exact (l1.add l2).sub l3
  · rw [hexp z (half_hdk hz)]
    exact F.out hW hF hS hr hq4 hq2 hclk hw₁m hq3 _ (hn1 z hz)
  · exact F.cont.comp (by fun_prop) fun x hx => hsub₀ (hsubII (hn2 x hx))
  · rw [hwall x hx, htl _ (hold x hx).le]
  · -- the direction
    have hm : ∀ x ∈ Ioo (-ε) ε, w₀ + e.sign * x ∈ Ioo 0 S.r := fun x hx => hsub₀ (hsubII (hn2 x hx))
    cases e
    · show StrictMonoOn _ _
      intro u hu v hv huv
      exact F.anti (hm v hv) (hm u hu) (by simp only [Side.sign]; linarith)
    · show StrictAntiOn _ _
      intro u hu v hv huv
      exact F.anti (hm u hu) (hm v hv) (by simp only [Side.sign]; linarith)
  · -- the index
    intro u hu v hv huv
    have hmu := hsub₀ (hsubII (hn2 u hu))
    have hmv := hsub₀ (hsubII (hn2 v hv))
    have hsec : ∀ {s t : ℝ}, s < t → t < q → logSecants (Alive U γ) (lg U γ) s t = N29_7Fin.arc r s t := fun hst ht =>
      N27_3K8.secants_eq (hF.logArc 0) (line_logArc hr) hqA (mem_univ _) htl hst ht.le
    have hts := expTurn_symm (hosc' u (mem_hdk hu) v (mem_hdk hv))
    have hdu := hwall u hu
    have hdv := hwall v hv
    have hne : (u : ℂ) ≠ v := by exact_mod_cast huv.ne
    have hWs := (hW.2.2.1.2 _ (hn3 u (mem_hdk hu)).2 _ (hn3 v (mem_hdk hv)).2 (hsp _ (mem_hdk hu) _ (mem_hdk hv) hne)).2
    have hSs := (hT.2 _ (hn3 u (mem_hdk hu)).1 _ (hn3 v (mem_hdk hv)).1 fun h => hne (add_left_cancel h)).2
    rw [fp_add, fp_add] at hWs hSs
    unfold fturn
    rw [fp_add, fp_add]
    have pu : S.f (fp e (w₀ + e.sign * u)) = W.inv (posAt U γ (ω (w₀ + e.sign * u))) := F.pos _ hmu
    have pv : S.f (fp e (w₀ + e.sign * v)) = W.inv (posAt U γ (ω (w₀ + e.sign * v))) := F.pos _ hmv
    have hiu := hsubII (hn2 u hu)
    have hiv := hsubII (hn2 v hv)
    have hou := hold u hu
    have hov := hold v hv
    cases e
    · have hlt : w₀ + Side.left.sign * v < w₀ + Side.left.sign * u := by simp only [Side.sign]; linarith
      have h1 := hidx _ hiv _ hiu hlt
      rw [arm_arg hF (F.alive _ hmu) (F.alive _ hmv), ← pu, ← pv, hsec (F.anti hmv hmu hlt) hov] at h1
      rw [h1, hdu, hdv, N29_1.expTurn_deck]
      show _ = N29_7Fin.arc r _ _ + _
      have e1 : ((Side.left.select 0 1 : ℤ) : ℝ) = 0 := by simp [Side.select]
      have e2 : (Side.left.select 0 π : ℝ) = 0 := rfl
      rw [e1, e2]; push_cast; ring
    · have hlt : w₀ + Side.right.sign * u < w₀ + Side.right.sign * v := by simp only [Side.sign]; linarith
      have h1 := hidx _ hiu _ hiv hlt
      rw [arm_arg hF (F.alive _ hmv) (F.alive _ hmu), ← pu, ← pv, hsec (F.anti hmu hmv hlt) hou] at h1
      rw [hts, hWs, hSs, h1, hdu, hdv, N29_1.expTurn_deck]
      show _ = N29_7Fin.arc r _ _ - π + _
      have e1 : ((Side.right.select 0 1 : ℤ) : ℝ) = 1 := by simp [Side.select]
      have e2 : (Side.right.select 0 π : ℝ) = π := rfl
      rw [e1, e2]; unfold fullTurn; push_cast; ring

end IGBlueprint.Lib.N27_6Fin
