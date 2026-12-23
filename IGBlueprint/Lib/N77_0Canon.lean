import IGBlueprint.Lib.N77_0DilB
import IGBlueprint.Lib.N73_1FinSym

/-! Node 77.0: the canonical pair has both winding rates `β`. Its inner rate is an input; the
outer rate follows "by scaling" (IG.tex, conclusion of the proof of the ordered mixture theorem),
since the law of one ray of the pair is invariant under dilations. -/

open MeasureTheory Set Filter Topology
open scoped unitInterval Real ENNReal

namespace IGBlueprint.Lib.N77_0

open IGBlueprint IGBlueprint.Lib

/-- **The outer winding value is the inner one**, for a first curve with a scale invariant law
whose inner value is deterministic. -/
theorem inner_value (p : PairParameters) (j0 : ℝ) (P : Measure DirectedPair)
    [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ ∃ j1, x.1.windingEnds p j0 j1)
    (hdil : ∀ a > 0, P.map (fun x => dilC a x.1) = P.map Prod.fst) :
    ∀ᵐ x ∂P, x.1.windingEnds p j0 j0 := by
  set γ := AnnularCut.γ p with hγ
  -- the windings read from the first curve
  let F : ℝ → DirectedPair → ℝ := fun r x => x.1.firstRadius r
  let L : ℝ → DirectedPair → ℝ := fun r x => x.1.lastRadius r
  have hF : ∀ r, Measurable fun c : Curve => c.firstRadius r := measurable_firstRadius
  have hL : ∀ r, Measurable fun c : Curve => c.lastRadius r := measurable_lastRadius
  let X : ℝ → DirectedPair → ℝ := fun r x => wind x.1 (F 1 x) (F r x)
  let Y : ℝ → DirectedPair → ℝ := fun r x => wind x.1 (L 1 x) (L r x)
  let Z : ℝ → DirectedPair → ℝ := fun r x => wind x.1 (F r x) (L r x)
  have mX : ∀ r, Measurable (X r) := fun r => (measurable_wind (hF 1) (hF r)).comp measurable_fst
  have mY : ∀ r, Measurable (Y r) := fun r => (measurable_wind (hL 1) (hL r)).comp measurable_fst
  have mZ : ∀ r, Measurable (Z r) := fun r => (measurable_wind (hF r) (hL r)).comp measurable_fst
  set e : ℕ → ℝ := fun n => Real.exp n with he
  set d : ℕ → ℝ := fun n => Real.exp (-(n : ℝ)) with hd
  have e0 : ∀ n, 0 < e n := fun n => Real.exp_pos _
  have d0 : ∀ n, 0 < d n := fun n => Real.exp_pos _
  have ed : ∀ n, d n * e n = 1 := fun n => by
    simp only [he, hd, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let f : ℕ → DirectedPair → ℝ := fun n x => -γ * X (e n) x / n
  let g : ℕ → DirectedPair → ℝ := fun n x => -γ * X (d n) x / -(n : ℝ)
  let h1 : ℕ → DirectedPair → ℝ := fun n x => -γ * Y (e n) x / n
  let h2 : ℕ → DirectedPair → ℝ := fun n x => γ * Z (e n) x / n
  let h3 : ℕ → DirectedPair → ℝ := fun n x => -γ * Z 1 x / n
  let J : DirectedPair → ℝ := fun x => limUnder atTop fun n => h1 n x
  have mf : ∀ n, Measurable (f n) := fun n => ((mX _).const_mul _).div_const _
  have mg : ∀ n, Measurable (g n) := fun n => ((mX _).const_mul _).div_const _
  -- limits almost everywhere
  have hae : ∀ᵐ x ∂P, Tendsto (fun n => g n x) atTop (𝓝 j0) ∧
      Tendsto (fun n => h1 n x) atTop (𝓝 (J x)) ∧ x.1.windingEnds p j0 (J x) := by
    filter_upwards [hP] with x ⟨hx, j1, θ, hθ, t0, t1⟩
    suffices h : Tendsto (fun n => g n x) atTop (𝓝 j0) ∧
        Tendsto (fun n => h1 n x) atTop (𝓝 j1) by
      have hJ : J x = j1 := h.2.limUnder_eq
      rw [hJ]
      exact ⟨h.1, h.2, θ, hθ, t0, t1⟩
    have hFw : ∀ r s : ℝ, 0 < r → 0 < s →
        wind x.1 (F r x) (F s x) = θ (F s x) - θ (F r x) := fun r s hr hs =>
      wind_eq hθ (first_mem hx hr).2 (first_mem hx hs).2
    have hLw : ∀ r s : ℝ, 0 < r → 0 < s →
        wind x.1 (L r x) (L s x) = θ (L s x) - θ (L r x) := fun r s hr hs =>
      wind_eq hθ (last_mem hx hr).2 (last_mem hx hs).2
    constructor
    · have hd0 : Tendsto d atTop (𝓝[>] 0) :=
        Real.tendsto_exp_atBot_nhdsGT.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hA : Tendsto (fun n => -γ * θ (F (d n) x) / -(n : ℝ)) atTop (𝓝 j0) :=
        (t0.comp hd0).congr fun n => by
          simp only [Function.comp_def, hd, Real.log_exp]; rfl
      have hB : Tendsto (fun n : ℕ => -γ * θ (F 1 x) / -(n : ℝ)) atTop (𝓝 0) := by
        refine (tendsto_natCast_div_zero (γ * θ (F 1 x))).congr fun n => ?_
        rw [neg_mul, neg_div_neg_eq]
      have h := hA.sub hB
      rw [sub_zero] at h
      refine h.congr fun n => ?_
      simp only [g, X, hFw 1 (d n) one_pos (d0 n)]
      ring
    · have he0 : Tendsto e atTop atTop := Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
      have hA : Tendsto (fun n => -γ * θ (L (e n) x) / n) atTop (𝓝 j1) :=
        (t1.comp he0).congr fun n => by
          simp only [Function.comp_def, he, Real.log_exp]; rfl
      have h := hA.sub (tendsto_natCast_div_zero (-γ * θ (L 1 x)))
      rw [sub_zero] at h
      refine h.congr fun n => ?_
      simp only [h1, Y, hLw 1 (e n) one_pos (e0 n)]
      ring
  have h3ae : ∀ᵐ x ∂P, Tendsto (fun n => h3 n x) atTop (𝓝 0) :=
    ae_of_all _ fun x => tendsto_natCast_div_zero (-γ * Z 1 x)
  have T1 : TendstoInMeasure P h1 atTop J :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (((mY _).const_mul _).div_const _).aestronglyMeasurable) (hae.mono fun x h => h.2.1)
  have T3 : TendstoInMeasure P h3 atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (((mZ _).const_mul _).div_const _).aestronglyMeasurable) h3ae
  have Tg : TendstoInMeasure P g atTop (fun _ => j0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (mg n).aestronglyMeasurable)
      (hae.mono fun x h => h.1)
  -- invariance
  have hinv : ∀ n : ℕ, ∀ᵐ x ∂P, Z (e n) x = Z 1 (dil (d n) x) ∧ g n (dil (d n) x) = f n x := by
    intro n
    filter_upwards [hP] with x ⟨hx, _, θ, hθ, _⟩
    have hx' : (dil (d n) x).1 ∈ properCurves := proper_dil (d0 n) hx
    obtain ⟨k⟩ := exists_clock (d0 n).ne' x.1
    obtain ⟨θ', hθ', hk⟩ := k.lift (d0 n) hx hθ
    have pick : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ y : I, (y : ℝ) = t := fun t ht =>
      ⟨⟨t, ht.1.le, ht.2.le⟩, rfl⟩
    obtain ⟨u, hu⟩ := pick _ (first_mem hx (e0 n)).2
    obtain ⟨v, hv⟩ := pick _ (last_mem hx (e0 n)).2
    obtain ⟨w, hw⟩ := pick _ (first_mem hx one_pos).2
    have hui : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := hu ▸ (first_mem hx (e0 n)).2
    have hvi : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := hv ▸ (last_mem hx (e0 n)).2
    have hwi : (w : ℝ) ∈ Ioo (0 : ℝ) 1 := hw ▸ (first_mem hx one_pos).2
    have Fu : (dilC (d n) x.1).firstRadius 1 = k.φ u := by
      rw [← ed n]; exact k.first (d0 n) hx (e0 n) u hu
    have Lv : (dilC (d n) x.1).lastRadius 1 = k.φ v := by
      rw [← ed n]; exact k.last (d0 n) hx (e0 n) v hv
    have Fw : (dilC (d n) x.1).firstRadius (d n) = k.φ w := by
      have := k.first (d0 n) hx one_pos w hw
      rwa [mul_one] at this
    have wind' : ∀ a b : I, (a : ℝ) ∈ Ioo (0 : ℝ) 1 → (b : ℝ) ∈ Ioo (0 : ℝ) 1 →
        wind (dilC (d n) x.1) (k.φ a) (k.φ b) = θ b - θ a := by
      intro a b ha hb
      rw [wind_eq hθ' (k.interior (d0 n).ne' hx ha) (k.interior (d0 n).ne' hx hb),
        hk a ha, hk b hb]
    constructor
    · change wind x.1 (x.1.firstRadius (e n)) (x.1.lastRadius (e n))
        = wind (dilC (d n) x.1) ((dilC (d n) x.1).firstRadius 1)
          ((dilC (d n) x.1).lastRadius 1)
      rw [Fu, Lv, wind' u v hui hvi, ← hu, ← hv, wind_eq hθ hui hvi]
    · change -γ * wind (dilC (d n) x.1) ((dilC (d n) x.1).firstRadius 1)
          ((dilC (d n) x.1).firstRadius (d n)) / -(n : ℝ)
        = -γ * wind x.1 (x.1.firstRadius 1) (x.1.firstRadius (e n)) / n
      rw [Fu, Fw, wind' u w hui hwi, ← hu, ← hw, wind_eq hθ hwi hui, div_neg, ← neg_div]
      ring
  have hmeas : ∀ (n : ℕ) (T : Set Curve), MeasurableSet T →
      P (dil (d n) ⁻¹' (Prod.fst ⁻¹' T)) = P (Prod.fst ⁻¹' T) := by
    intro n T hT
    have hm : Measurable fun x : DirectedPair => dilC (d n) x.1 :=
      (measurable_dilC (d0 n)).comp measurable_fst
    have h := congrArg (fun μ : Measure Curve => μ T) (hdil _ (d0 n))
    simp only [Measure.map_apply hm hT, Measure.map_apply measurable_fst hT] at h
    exact h
  have T2 : TendstoInMeasure P h2 atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have T3' := tendstoInMeasure_iff_dist.1 T3 ε hε
    refine T3'.congr fun n => ?_
    have hS : MeasurableSet {A : Curve | ε ≤ dist (-γ * wind A (A.firstRadius 1)
        (A.lastRadius 1) / n) 0} :=
      measurableSet_le measurable_const
        (((measurable_wind (hF 1) (hL 1)).const_mul _).div_const _ |>.dist measurable_const)
    change P {x | ε ≤ dist (h3 n x) 0} = _
    rw [show P {x | ε ≤ dist (h3 n x) 0} = P (dil (d n) ⁻¹' {x | ε ≤ dist (h3 n x) 0}) from
      (hmeas n _ hS).symm]
    refine measure_congr ?_
    filter_upwards [hinv n] with x hx
    refine propext ?_
    change ε ≤ dist (-γ * Z 1 (dil (d n) x) / n) 0 ↔ ε ≤ dist (γ * Z (e n) x / n) 0
    rw [hx.1, neg_mul, neg_div, dist_zero_right, dist_zero_right, norm_neg]
  have Tf1 : TendstoInMeasure P f atTop J := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hε3 : 0 < ε/3 := by positivity
    have a1 := tendstoInMeasure_iff_dist.1 T1 _ hε3
    have a2 := tendstoInMeasure_iff_dist.1 T2 _ hε3
    have a3 := tendstoInMeasure_iff_dist.1 T3 _ hε3
    have hsum := (a1.add a2).add a3
    rw [add_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => zero_le) fun n => ?_
    refine le_trans (measure_mono_ae ?_) (le_trans (measure_union_le _ _)
      (add_le_add (measure_union_le _ _) le_rfl))
    filter_upwards [hP] with x ⟨hx, _, θ, hθ, _⟩ hmem
    have hsplit : f n x = h1 n x + h2 n x + h3 n x := by
      have a := (first_mem hx (e0 n)).2
      have b := (last_mem hx (e0 n)).2
      have c := (first_mem hx one_pos).2
      have d' := (last_mem hx one_pos).2
      simp only [f, h1, h2, h3, X, Y, Z, F, L]
      rw [wind_eq hθ c a, wind_eq hθ d' b, wind_eq hθ a b, wind_eq hθ c d']
      ring
    change ε ≤ dist (f n x) (J x) at hmem
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    change ¬ ε/3 ≤ dist (h1 n x) (J x) at c1
    change ¬ ε/3 ≤ dist (h2 n x) 0 at c2
    change ¬ ε/3 ≤ dist (h3 n x) 0 at c3
    rw [not_le, Real.dist_eq, abs_lt] at c1 c2 c3
    rw [hsplit, Real.dist_eq, le_abs] at hmem
    rcases hmem with h | h <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  have Tf0 : TendstoInMeasure P f atTop (fun _ => j0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine (tendstoInMeasure_iff_dist.1 Tg ε hε).congr fun n => ?_
    have hS : MeasurableSet {A : Curve | ε ≤ dist (-γ * wind A (A.firstRadius 1)
        (A.firstRadius (d n)) / -(n : ℝ)) j0} :=
      measurableSet_le measurable_const
        (((measurable_wind (hF 1) (hF (d n))).const_mul _).div_const _ |>.dist measurable_const)
    rw [show P {x | ε ≤ dist (g n x) j0} = P (dil (d n) ⁻¹' {x | ε ≤ dist (g n x) j0}) from
      (hmeas n _ hS).symm]
    refine measure_congr ?_
    filter_upwards [hinv n] with x hx
    refine propext ?_
    change ε ≤ dist (g n (dil (d n) x)) j0 ↔ ε ≤ dist (f n x) j0
    rw [hx.2]
  filter_upwards [tendstoInMeasure_ae_unique Tf0 Tf1, hae] with x hx h
  have hx' : j0 = J x := hx
  have h' := h.2.2
  rwa [← hx'] at h'


/-- The canonical pair has the two resampling properties. -/
def Resample : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  OrderedResampling p (canonicalPair p β)

/-- The law of the first ray of the canonical pair. -/
def Marg : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  (canonicalPair p β).map Prod.fst = wpTrace p.q p.ρ (-β / Real.sqrt p.q)

/-- Both rays of the canonical pair have winding limits, with inner value `β` and a common
outer value (which may depend on the sample). -/
def PairEnds : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  ∀ᵐ x ∂canonicalPair p β, ∃ j : ℝ, x.1.windingEnds p β j ∧ x.2.windingEnds p β j

/-- The outer winding value of a proper curve does not depend on the choice of the argument. -/
theorem outer_unique {p : PairParameters} {A : Curve} (hA : A ∈ properCurves) {a b c d : ℝ}
    (h : A.windingEnds p a b) (h' : A.windingEnds p c d) : b = d := by
  obtain ⟨θ, hθ, _, t1⟩ := h
  obtain ⟨θ', hθ', _, t1'⟩ := h'
  set γ := AnnularCut.γ p
  set C := θ (A.lastRadius 1) - θ' (A.lastRadius 1) with hC
  have e : ∀ᶠ r in atTop, -γ * θ (A.lastRadius r) / Real.log r
      - -γ * θ' (A.lastRadius r) / Real.log r = -γ * C / Real.log r := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have h1 := wind_eq hθ (last_mem hA one_pos).2 (last_mem hA hr).2
    have h2 := wind_eq hθ' (last_mem hA one_pos).2 (last_mem hA hr).2
    have : θ (A.lastRadius r) - θ' (A.lastRadius r) = C := by rw [hC]; linarith
    rw [← this]; ring
  have h0 : Tendsto (fun r => -γ * C / Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h1 := (t1.sub t1').congr' e
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h0)

theorem canon_of (hR : Resample) (hM : Marg) (hE : PairEnds) : Canon := by
  intro p hp β
  have hP := hR p hp β
  haveI := hP.1
  have hq : 0 < p.q ∧ p.q < 4 := hp.1
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq.1)
    have e : p.ρ = p.r / lam p.q - 2 := by
      simp only [PairParameters.ρ, PairParameters.left, PairParameters.right]; ring
    have : 0 < p.r / lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
    linarith
  have hdil : ∀ a > 0, (canonicalPair p β).map (fun x => dilC a x.1)
      = (canonicalPair p β).map Prod.fst := by
    intro a ha
    have h1 : (fun x : DirectedPair => dilC a x.1) = dilC a ∘ Prod.fst := rfl
    have h2 : dilC a = N73_1Fin.sc (Real.log a) := by
      funext c; simp only [dilC, N73_1Fin.sc, Real.exp_log ha]
    rw [h1, ← Measure.map_map (measurable_dilC ha) measurable_fst, hM p hp β, h2,
      N73_1Fin.wpTrace_sc hq hρ]
  have hE' := hE p hp β
  have h1 : ∀ᵐ x ∂canonicalPair p β, x.1.windingEnds p β β := by
    refine inner_value p β _ ?_ hdil
    filter_upwards [hP.2.1, hE'] with x hx ⟨j, hj, _⟩
    exact ⟨hx.1, j, hj⟩
  refine ⟨hP, ?_⟩
  filter_upwards [hP.2.1, hE', h1] with x hx ⟨j, hj, hj'⟩ h
  have : j = β := outer_unique hx.1 hj h
  exact ⟨h, this ▸ hj'⟩

end IGBlueprint.Lib.N77_0
