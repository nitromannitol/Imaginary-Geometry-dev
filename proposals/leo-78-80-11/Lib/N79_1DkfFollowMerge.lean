import IGBlueprint.Lib.N79_1DkfFollowRoot
import IGBlueprint.Lib.N28_4FinTwin
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N28_2FinOne
import IGBlueprint.Lib.N28_2Closing
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N27_5FinAsmB
import IGBlueprint.Lib.N27_5FinMark
import IGBlueprint.Lib.N27_5FinHRDet
import IGBlueprint.Lib.N27_5Closed

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1FollowMerge.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-!
# The merging at every visit of the plane line

`partMerge_all`: `PartMerge`. For `ρ < q/2 - 2` from the short ordinary helpers of the plane line, and
otherwise, where the line is fresh at every time, from the conical helpers.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin
  IGBlueprint.Lib.N22_1Fin

noncomputable section

/-- The disc with rational data, seen from `w`. -/
abbrev dw (c : ℚ × ℚ) (d : ℚ) (w : ℂ) : Window := around (win (ball (ratC c) (d : ℝ))) w

theorem points_disc_win (c : ℂ) (d : ℝ) : points (win (ball c d)) = ball c d := isOpen_ball.interior_eq

theorem points_dw (c : ℚ × ℚ) (d : ℚ) (w : ℂ) : points (dw c d w) = ball (ratC c - w) (d : ℝ) := by
  ext v
  rw [dw, N25_1Fin.mem_around, points_disc_win, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
    show v + w - ratC c = v - (ratC c - w) by ring]

theorem pr_dw {c : ℚ × ℚ} {d e : ℚ} {w : ℂ} (hw : w ∈ ball (ratC c) (d : ℝ)) (hde : (d : ℝ) < e) :
    Pr (dw c d w) (dw c e w) := by
  have hd : (0 : ℝ) < d := pos_of_mem_ball hw
  have he : (0 : ℝ) < e := hd.trans hde
  have hcl : closure (points (dw c d w)) = closedBall (ratC c - w) (d : ℝ) := by
    rw [points_dw, closure_ball _ hd.ne']
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [points_dw, mem_ball, dist_comm, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact mem_ball.1 hw
  · rw [points_dw]
    exact (convex_ball _ _).isConnected (nonempty_ball.2 hd)
  · rw [points_dw]
    exact (convex_ball _ _).isConnected (nonempty_ball.2 he)
  · rw [hcl]
    exact isCompact_closedBall _ _
  · rw [hcl, points_dw]
    exact closedBall_subset_ball hde
  · rw [points_dw, closure_ball _ he.ne']
    exact isCompact_closedBall _ _

theorem inside_dw {c : ℚ × ℚ} {e : ℚ} {w : ℂ} {ρ : ℝ} (he : (0 : ℝ) < e) (heρ : (e : ℝ) < ρ) :
    insideCompactly (dw c e w) (around (ballWin (ratC c) ρ) w) := by
  have hcl : closure (points (dw c e w)) = closedBall (ratC c - w) (e : ℝ) := by
    rw [points_dw, closure_ball _ he.ne']
  refine ⟨by rw [hcl]; exact isCompact_closedBall _ _, fun v hv => ?_⟩
  rw [hcl, mem_closedBall, dist_eq_norm] at hv
  rw [N25_1Fin.mem_around]
  change v + w ∈ points (win (ball (ratC c) ρ))
  rw [points_disc_win, mem_ball, dist_eq_norm, show v + w - ratC c = v - (ratC c - w) by ring]
  exact hv.trans_lt heρ

/-- The helper test: the ray is fine and its exit curves from rational discs are read by the plane maps. -/
def mb {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) : HelperTest := fun V w _ =>
  {y | IsCompact (closure (points V)) → N25_1Fin.Rg (sd q) (around V w) y.1 ∧ Fine (around V w) y.1 ∧
    ∀ i : (ℚ × ℚ) × ℚ × ℚ, Pr (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) →
      insideCompactly (dw i.1 i.2.2 w) (around V w) →
      lg hq hG (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) (reduceField (sd q).r (restrictField (dw i.1 i.2.2 w) y.2)) =
        (Ray.stop (around V w) (dw i.1 i.2.1 w) y.1).exitPath (dw i.1 i.2.1 w)}

theorem typical_mb {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) : typicalHelper q (mb hq hG) := by
  intro V w θ hw hV hVc
  by_cases hcpt : IsCompact (closure (points V))
  swap
  · exact ae_of_all _ fun _ h => absurd h hcpt
  have hVt : V ≠ ⊤ := by
    rintro rfl
    rw [show points (⊤ : Window) = univ from rfl, closure_univ] at hcpt
    exact noncompact_univ ℂ hcpt
  set c := θ * chi q with hc
  have hm : Harmonic (points V) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  have hU := N30_2Around.properData_around (m := 0) (z := w) c hV hVt hVc hm hw
  have em : (fun u : ℂ => (0 : ℂ → ℝ) (u + w) + c) = fun _ => c := by
    funext u; exact zero_add c
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hq) hU
  rw [em] at hU E
  have hid : HasLawOn (maximal (sd q) (around V w) fun _ => c)
      (fun y : MaxPair (around V w) => (y.1, y.2)) (maximal (sd q) (around V w) fun _ => c) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := N25_1Fin.rg_proper E (γ := Prod.fst) (X := Prod.snd) hid
  have h2 : ∀ᵐ y ∂maximal (sd q) (around V w) (fun _ => c), ∀ n,
      (y.1 n).ordinaryTo (Ray.endTime (around V w) y.1 n) := ae_all_iff.2 fun n => by
    have h5 := (N23_1Fin.n23_1 (sd q) (good hq) hq.2).2.1 _ (exhauster (around V w) n) _ hU
      (E.ex.1 n).1
    rw [← (E.max.2.2 n).2] at h5
    exact ae_of_ae_map (E.max.2.2 n).1 h5
  have h3 : ∀ᵐ y ∂maximal (sd q) (around V w) (fun _ => c), ∀ i : (ℚ × ℚ) × ℚ × ℚ,
      Pr (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) → insideCompactly (dw i.1 i.2.2 w) (around V w) →
      lg hq hG (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) (reduceField (sd q).r (restrictField (dw i.1 i.2.2 w) y.2)) =
        (Ray.stop (around V w) (dw i.1 i.2.1 w) y.1).exitPath (dw i.1 i.2.1 w) := by
    rw [ae_all_iff]; intro i
    by_cases h : Pr (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) ∧ insideCompactly (dw i.1 i.2.2 w) (around V w)
    · have hW : exitWindow (dw i.1 i.2.1 w) (around V w) := ⟨h.1.1, h.1.2.1, h.1.2.2.2.1.1,
        h.1.2.2.2.1.2.trans (subset_closure.trans h.2.2)⟩
      have h4 := N25_1Fin.law_stop E (γ := Prod.fst) (X := Prod.snd) hid hW
      have h5 := ae_exit_local hq hG hU h.1 h.2
      rw [← h4.2] at h5
      exact (ae_of_ae_map h4.1 h5).mono fun _ h6 _ _ => h6
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  show ∀ᵐ y ∂maximal (sd q) (around V w) (fun _ => c), _
  filter_upwards [h1, h2, h3] with y y1 y2 y3 _
  exact ⟨y1, ⟨walks_of_rg y1, y2, y1.ex.2⟩, y3⟩

/-- An arc of an ordinary ray is part of each of its prefixes which contains it. -/
theorem arc_subarc_prefix {e : PlaneRay} (h0 : Tendsto e.η atBot (𝓝 0)) (hc : Continuous e.η) {T u v : ℝ}
    (huv : u < v) (hvT : v ≤ T) :
    (Curve.ofFun fun r => pt (e.η (u + (v - u) * r))).subarc (e.prefixTo T) := by
  set g : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (T + Real.log t) with hg
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    rcases lt_trichotomy t 0 with h | h | h
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (if_pos (le_of_lt hs)).symm
    · subst h
      refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
      · exact (continuousWithinAt_const (b := (0 : ℂ))).congr (fun s hs => if_pos hs) (if_pos le_rfl)
      · refine continuousWithinAt_Ioi_iff_Ici.1 ?_
        have h1 : Tendsto (fun s => e.η (T + Real.log s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          h0.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
        have h2 : g 0 = 0 := if_pos le_rfl
        rw [ContinuousWithinAt, h2]
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (if_neg (not_le.2 hs)).symm
    · have h1 : ContinuousAt (fun s => e.η (T + Real.log s)) t :=
        hc.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (if_neg (not_le.2 hs)).symm
  have hpre : e.prefixTo T = Curve.ofFun fun t => pt (g t) := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [g, apply_ite pt]
  set a : ℝ := Real.exp (u - T) with ha
  set b : ℝ := Real.exp (v - T) with hb
  have ha0 : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.2 (by linarith)
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hF : Continuous fun t => pt (g t) := OnePoint.continuous_coe.comp hgc
  have hwin := IGBlueprint.Lib.N79_1SubarcKit.ofFun_window_subarc hF.continuousOn ha0.le hab.le hb1
  rw [hpre]
  have heq : (Curve.ofFun fun t => pt (g (a + (b - a) * t))) =
      Curve.ofFun fun r => pt (e.η (u + (v - u) * r)) := by
    set G : ℝ → Sph := fun r => pt (e.η (u + (v - u) * r)) with hG
    set φ : ℝ → ℝ := fun t => (T + Real.log (a + (b - a) * t) - u) / (v - u) with hφ
    have hvu : 0 < v - u := sub_pos.2 huv
    have hin : ∀ t ∈ unitInterval, a ≤ a + (b - a) * t ∧ a + (b - a) * t ≤ b := by
      intro t ht
      have h1 := mul_nonneg (sub_pos.2 hab).le ht.1
      have h2 := mul_le_mul_of_nonneg_left ht.2 (sub_pos.2 hab).le
      exact ⟨by linarith, by linarith⟩
    have hpos : ∀ t ∈ unitInterval, 0 < a + (b - a) * t := fun t ht => ha0.trans_le (hin t ht).1
    have hla : Real.log a = u - T := Real.log_exp _
    have hlb : Real.log b = v - T := Real.log_exp _
    have hmap : ∀ t ∈ unitInterval, φ t ∈ unitInterval := by
      intro t ht
      have h1 := Real.log_le_log ha0 (hin t ht).1
      have h2 := Real.log_le_log (hpos t ht) (hin t ht).2
      rw [hla] at h1
      rw [hlb] at h2
      exact ⟨div_nonneg (by linarith) hvu.le, (div_le_one hvu).2 (by linarith)⟩
    have hφc : ContinuousOn φ unitInterval := by
      refine ContinuousOn.div_const (ContinuousOn.sub (continuousOn_const.add ?_) continuousOn_const) _
      exact (by fun_prop : Continuous fun t : ℝ => a + (b - a) * t).continuousOn.log fun t ht => (hpos t ht).ne'
    have hφm : MonotoneOn φ unitInterval := by
      intro s hs t ht hst
      have h1 := mul_le_mul_of_nonneg_left hst (sub_pos.2 hab).le
      have h2 := Real.log_le_log (hpos s hs) (show a + (b - a) * s ≤ a + (b - a) * t by linarith)
      exact div_le_div_of_nonneg_right (by linarith) hvu.le
    have h00 : φ 0 = 0 := by
      simp only [φ, mul_zero, add_zero, hla]
      rw [show T + (u - T) - u = 0 by ring, zero_div]
    have h11 : φ 1 = 1 := by
      simp only [φ, mul_one]
      rw [add_sub_cancel, hlb, show T + (v - T) - u = v - u by ring, div_self hvu.ne']
    have hGc : Continuous G := OnePoint.continuous_coe.comp (hc.comp (by fun_prop))
    have h1 : (Curve.ofFun fun t => pt (g (a + (b - a) * t))) = Curve.ofFun (G ∘ φ) := by
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun t ht => ?_
      have h2 : g (a + (b - a) * t) = e.η (T + Real.log (a + (b - a) * t)) :=
        if_neg (not_le.2 (hpos t ht))
      have h3 : u + (v - u) * φ t = T + Real.log (a + (b - a) * t) := by
        simp only [φ]
        rw [mul_div_cancel₀ _ hvu.ne']
        ring
      simp only [Function.comp, G, h2, h3]
    rw [h1]
    exact IGBlueprint.Lib.N5_2.ofFun_comp hGc.continuousOn hmap hφc hφm h00 h11
  rwa [heq] at hwin

theorem integrable_mul_test {W : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (φ : Test W) :
    Integrable (fun z => g z * φ z) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).1 ?_
  · exact fun z hz => subset_tsupport _ (right_ne_zero_of_mul hz)
  · exact ((hg.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport

/-- The helper field, moved back, is the field of the plane line near the visit. -/
theorem move_cfield (p : PairParameters) {V O E : Window} (hOV : O ≤ V) (hEO : E ≤ O) (w : ℂ) (l : Sheet)
    (hl : ContinuousOn l.log (points O)) (m : ℤ) (h : PlaneField) (y : Fld (around V w))
    (hf : moveField O (-w) (-((m : ℝ) * (planeSeed p).r)) y = l.field O (planeSeed p) h) :
    moveField (around E w) w 0 (cfield p l.log m h E) = restrictField (around E w) y := by
  have hEV : around E w ≤ around V w := fun v hv =>
    N25_1Fin.mem_around.2 (hOV (hEO (N25_1Fin.mem_around.1 hv)))
  have hmaps : ∀ u ∈ points (around E w), u + w ∈ points E := fun _ => N25_1Fin.mem_around.1
  have hO' : ∀ v ∈ points O, v + -w ∈ points (around V w) := fun v hv => maps_around v (hOV hv)
  refine N25_2.fld_ext fun φ => ?_
  set ψ : Test E := bk w hmaps φ with hψ
  set χ : Test O := InteractingSLE.GFF.testIncl E O ψ with hχ
  have hχψ : ∀ z, χ z = ψ z := fun z => congrFun (InteractingSLE.GFF.coe_testIncl hEO ψ) z
  set g : ℂ → ℝ := fun ζ => -(planeSeed p).A * (l.log ζ).im + m * (planeSeed p).r with hg
  have hins : ContinuousOn (l.insertion (planeSeed p)) (points O) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl)
    · exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl)
  have hgc : ContinuousOn g (points E) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hl.mono hEO))).add continuousOn_const
  -- the field of the plane line on the disc
  have h1 : cfield p l.log m h E ψ = h (InteractingSLE.GFF.testIncl E ⊤ ψ) + ∫ z, g z * ψ z := by
    have hp : N21_2Fin.IsPush (fun ζ : ℂ => ζ) E ψ (InteractingSLE.GFF.testIncl E ⊤ ψ) := by
      refine ⟨fun z hz => ?_, fun z _ => ?_⟩
      · rw [congrFun (InteractingSLE.GFF.coe_testIncl (U := E) (D := ⊤) le_top ψ) z]
        exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨z, ψ.tsupport_subset h, rfl⟩
      · rw [show deriv (fun ζ : ℂ => ζ) z = 1 from deriv_id z, norm_one, one_pow, mul_one]
        exact congrFun (InteractingSLE.GFF.coe_testIncl (U := E) (D := ⊤) le_top ψ) z
    exact hp.apply (g := g) differentiableOn_id (fun _ _ _ _ h => h) (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) hgc h
  -- the helper field
  have h2 := congrArg (fun T : Fld O => T χ) hf
  have e1 : bk (-w) hO' χ = InteractingSLE.GFF.testIncl (around E w) (around V w) φ := by
    ext v
    rw [bk_apply, sub_neg_eq_add, hχψ, hψ, bk_apply, add_sub_cancel_right]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hEV φ) v).symm
  have e2 : InteractingSLE.GFF.testIncl O ⊤ χ = InteractingSLE.GFF.testIncl E ⊤ ψ := by
    ext z
    refine (congrFun (InteractingSLE.GFF.coe_testIncl (U := O) (D := ⊤) le_top χ) z).trans ?_
    rw [hχψ]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl (U := E) (D := ⊤) le_top ψ) z).symm
  have e3 : mass χ = mass φ := by
    have : mass χ = mass ψ := by
      unfold mass
      exact integral_congr_ae (ae_of_all _ hχψ)
    rw [this, hψ, mass_bk]
  have e4 : l.field O (planeSeed p) h χ =
      h (InteractingSLE.GFF.testIncl O ⊤ χ) + ∫ z, l.insertion (planeSeed p) z * χ z := by
    change restrictField O h χ + regular O (l.insertion (planeSeed p)) χ = _
    rw [N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply,
      N25_2.regular_apply (hins.locallyIntegrableOn O.isOpen.measurableSet)]
  have e5 : (∫ z, g z * ψ z) = (∫ z, l.insertion (planeSeed p) z * χ z) + (m : ℝ) * (planeSeed p).r * mass φ := by
    have h3 : ∀ z, g z * ψ z = l.insertion (planeSeed p) z * χ z + (m : ℝ) * (planeSeed p).r * ψ z := by
      intro z
      have hb : (planeSeed p).b = 0 := rfl
      simp only [g, Sheet.insertion, hb, hχψ]
      ring
    have h4 : Integrable (fun z => ψ z) := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    rw [integral_congr_ae (ae_of_all _ h3), integral_add (integrable_mul_test hins χ) (h4.const_mul _),
      integral_const_mul]
    have h5 : (∫ z, ψ z) = mass φ := by
      have : mass ψ = mass φ := by rw [hψ, mass_bk]
      exact this
    rw [h5]
  rw [moveField_apply hmaps, zero_mul, add_zero, ← hψ, h1, N25_2.restrictField_eq hEV,
    InteractingSLE.GFF.restrictDist_apply]
  simp only [moveField_apply hO'] at h2
  rw [e1, e3, e4, e2] at h2
  rw [e5]
  linarith

theorem moveField_zero_zero (h : PlaneField) : moveField (⊤ : Window) 0 0 h = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply (maps_top 0), zero_mul, add_zero]
  congr 1
  ext v
  rw [bk_apply, sub_zero]

/-- One short ordinary helper at a visit gives the merging at that visit. -/
theorem merge_of_helper (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (η : ℝ → ℂ) (S : Ray) (m : ℤ) (hpos : (Passage.fromRay ⊤ 0 S (planeSeed p) 0 m).pos = η) (h : PlaneField)
    (c : ℚ × ℚ) (ρ : ℚ) (N : ℤ) (hρ0 : 0 < ρ) (h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ)) (s : ℝ) (i : ℕ)
    (hhelp : HelperIn (U := (⊤ : Window)) h S (planeSeed p) 0 s m (mb (q := p.q) ⟨hp.1.1, hp.1.2⟩ hG) (ballWin (ratC c) ρ)
      (ballWin (ratC c) ((ρ : ℝ) / 2)) (discSheet 0 (ratC c) N) (w i)) :
    ∃ (d e : ℚ) (r t : ℝ), 0 < d ∧ d < e ∧ e < ρ / 2 ∧ w i ∈ ball (ratC c) (d : ℝ) ∧ r < s ∧ s < t ∧
      (Curve.ofFun fun u => pt (η (r + (t - r) * u))).subarc
        (rd (q := p.q) ⟨hp.1.1, hp.1.2⟩ hG (w i) (ratC c) d e
          (cfield p (discSheet 0 (ratC c) N).log m h (win (ball (ratC c) (e : ℝ))))) := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hs : (planeSeed p).good := planeSeed_good hp
  have hk : (planeSeed p).q < 4 := hp.1.2
  obtain ⟨hO, y, hy, hfield, r, t, u, v, hrs, hst, -, hfr, hear, hag⟩ := hhelp
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hOp : points (ballWin (ratC c) ((ρ : ℝ) / 2)) = ball (ratC c) ((ρ : ℝ) / 2) := points_disc_win _ _
  have hOV : (ballWin (ratC c) ((ρ : ℝ) / 2)) ≤ (ballWin (ratC c) ρ) := by
    change points (ballWin (ratC c) ((ρ : ℝ) / 2)) ⊆ points (ballWin (ratC c) ρ)
    rw [hOp, show points (ballWin (ratC c) ρ) = ball (ratC c) (ρ : ℝ) from points_disc_win _ _]
    exact ball_subset_ball (by linarith)
  have hVcpt : IsCompact (closure (points (ballWin (ratC c) ρ))) := by
    rw [show points (ballWin (ratC c) ρ) = ball (ratC c) (ρ : ℝ) from points_disc_win _ _, closure_ball _ hρr.ne']
    exact isCompact_closedBall _ _
  obtain ⟨hrg, hfi, hread⟩ := hy hVcpt
  set cr := Passage.ray (ballWin (ratC c) ρ) (w i) y.1 (planeSeed p).q (0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ) with hcr
  have hvI : v ∈ cr.I := hfr.2.1 ⟨hfr.1.le, le_rfl⟩
  have hcpos : ∀ q ∈ cr.I, cr.pos q = N25_6Fin.posAt (around (ballWin (ratC c) ρ) (w i)) y.1 q + w i := fun q hq =>
    hfi.pos_eq hq
  -- a smaller disc which holds the seed and the past of the helper
  set K : Set ℂ := insert (w i) (cr.earlier v) with hKdef
  have hKsub : K ⊆ ball (ratC c) ((ρ : ℝ) / 2) := by
    rw [← hOp]
    exact insert_subset hO hear
  have hKc : IsCompact K := by
    refine (Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_ball.subset
      ((subset_insert _ _).trans hKsub))).insert _
    exact isClosed_closure
  obtain ⟨y0, hy0, hmax⟩ := hKc.exists_isMaxOn (insert_nonempty _ _)
    (continuous_id.dist (continuous_const (y := ratC c))).continuousOn
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show dist y0 (ratC c) < (ρ : ℝ) / 2 from mem_ball.1 (hKsub hy0))
  obtain ⟨e, he1, he2⟩ := exists_rat_btwn hd2
  have hd0 : (0 : ℝ) < d := dist_nonneg.trans_lt hd1
  have he0 : (0 : ℝ) < e := hd0.trans he1
  have hwD : w i ∈ ball (ratC c) (d : ℝ) := mem_ball.2 ((hmax (mem_insert _ _)).trans_lt hd1)
  have hPr : Pr (dw c d (w i)) (dw c e (w i)) := pr_dw hwD he1
  have hEV : insideCompactly (dw c e (w i)) (around (ballWin (ratC c) ρ) (w i)) := inside_dw he0 (by linarith)
  have hDV : insideCompactly (dw c d (w i)) (around (ballWin (ratC c) ρ) (w i)) := inside_dw hd0 (by linarith)
  have h0D : (0 : ℂ) ∈ points (dw c d (w i)) := hPr.1
  -- the exit curve of the helper from the smaller disc
  set e1 := Ray.stop (around (ballWin (ratC c) ρ) (w i)) (dw c d (w i)) y.1 with he1def
  obtain ⟨M, hM⟩ := N25_1Fin.exists_level hrg.ex hDV
  have hadm := hrg.adm_stop h0D hDV
  have hstop : e1 = (y.1 M).exitRay (dw c d (w i)) := hrg.stop_eq h0D hDV (subset_closure.trans hM)
  have hNl := (hrg.adm M).leaves
  have hNout : (y.1 M).η ((y.1 M).exitTime (exhauster (around (ballWin (ratC c) ρ) (w i)) M)) ∉ points (dw c d (w i)) :=
    fun h1 => hNl.1 (hM (subset_closure h1))
  have hNW : Leaves (dw c d (w i)) (y.1 M) :=
    leaves_of h0D (hrg.adm M).tendsto (hrg.adm M).continuous_η ⟨_, hNout⟩
  set T := (y.1 M).exitTime (dw c d (w i)) with hT
  have hTe : T ≤ Ray.endTime (around (ballWin (ratC c) ρ) (w i)) y.1 M := exitTime_le h0D (hrg.adm M).tendsto hNout
  have hT1 : e1.exitTime (dw c d (w i)) = T := by
    rw [hstop]
    exact N22_1Fin.exitTime_congr (SamePast.absolute (y.1 M) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt (around (ballWin (ratC c) ρ) (w i)) y.1 q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (y.1 M).η (min T q) = _
    rw [min_eq_right hq]
  have hTI : Iic T ⊆ cr.I := fun q hq => ⟨M, (show q ≤ T from hq).trans hTe⟩
  have hvT : v < T := by
    by_contra hcon
    have h1 : cr.pos T ∈ cr.earlier v := subset_closure ⟨T, ⟨hTI (mem_Iic.2 le_rfl), not_lt.1 hcon⟩, rfl⟩
    have h2 : cr.pos T ∈ ball (ratC c) (d : ℝ) :=
      mem_ball.2 ((hmax (mem_insert_of_mem _ h1)).trans_lt hd1)
    rw [hcpos T (hTI (mem_Iic.2 le_rfl)), (hfi.walks.read hTe).2] at h2
    refine hNW.1 (N25_1Fin.mem_around.2 ?_)
    rw [points_disc_win]
    exact h2
  have hde : d < e := by exact_mod_cast he1
  have heρ : e < ρ / 2 := by
    have : (e : ℝ) < ((ρ / 2 : ℚ) : ℝ) := by push_cast; exact he2
    exact_mod_cast this
  refine ⟨d, e, r, t, by exact_mod_cast hd0, hde, heρ, hwD, hrs, hst, ?_⟩
  -- the field read on the smaller disc is the helper field
  have hEO : win (ball (ratC c) (e : ℝ)) ≤ (ballWin (ratC c) ((ρ : ℝ) / 2)) := by
    change points (win (ball (ratC c) (e : ℝ))) ⊆ points (ballWin (ratC c) ((ρ : ℝ) / 2))
    rw [hOp, points_disc_win]
    exact ball_subset_ball he2.le
  have hOhalf : points (ballWin (ratC c) ((ρ : ℝ) / 2)) ⊆ points (ballWin (ratC c) ρ) := hOV
  have hlc : ContinuousOn (discSheet 0 (ratC c) N).log (points (ballWin (ratC c) ((ρ : ℝ) / 2))) := by
    have hc0 : ratC c ≠ 0 := fun h => h0 (by rw [h]; exact mem_closedBall_self hρr.le)
    have hcρ : (ρ : ℝ) < ‖ratC c‖ := by
      have := mt mem_closedBall'.2 h0
      rw [dist_zero_right] at this
      exact not_le.1 this
    have hslit : ∀ z ∈ points (ballWin (ratC c) ((ρ : ℝ) / 2)), (z - 0) / (ratC c - 0) ∈ Complex.slitPlane := by
      intro z hz
      rw [hOp] at hz
      rw [sub_zero, sub_zero]
      refine Or.inl ?_
      have h1 : ‖z / ratC c - 1‖ < 1 := by
        rw [div_sub_one hc0, norm_div, div_lt_one (norm_pos_iff.2 hc0), ← dist_eq_norm]
        exact (mem_ball.1 hz).trans (by linarith)
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (z / ratC c - 1))).1
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith
    change ContinuousOn (fun z => Complex.log (ratC c - 0) + Complex.log ((z - 0) / (ratC c - 0)) +
      fullTurn * N * Complex.I) (points (ballWin (ratC c) ((ρ : ℝ) / 2)))
    refine (continuousOn_const.add ?_).add continuousOn_const
    exact ((continuousOn_id.sub continuousOn_const).div_const _).clog hslit
  have hfield' : moveField (ballWin (ratC c) ((ρ : ℝ) / 2)) (-(w i)) (-((m : ℝ) * (planeSeed p).r)) y.2 =
      (discSheet 0 (ratC c) N).field (ballWin (ratC c) ((ρ : ℝ) / 2)) (planeSeed p) h := by
    have hσ : (planeSeed p).σ ≠ 0 := σ_ne hs hk
    have e6 : -(0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ) * chi (planeSeed p).q =
        -((m : ℝ) * (planeSeed p).r) := by
      change -(0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ) * (planeSeed p).σ = _
      rw [zero_add, neg_mul, div_mul_cancel₀ _ hσ]
    rw [← e6]
    exact hfield
  have hmv := move_cfield p hOV hEO (w i) (discSheet 0 (ratC c) N) hlc m h y.2 hfield'
  have hrd : rd hq hG (w i) (ratC c) d e
      (cfield p (discSheet 0 (ratC c) N).log m h (win (ball (ratC c) (e : ℝ)))) =
      (e1.exitPath (dw c d (w i))).map (translate (w i)) := by
    unfold rd
    rw [hmv]
    exact congrArg (fun c' : Curve => c'.map (translate (w i))) (hread (c, d, e) hPr hEV)
  have hec : Continuous e1.η := hadm.continuous_η
  have hpiece : (Curve.ofFun fun z => pt (η (r + (t - r) * z))) =
      (Curve.ofFun fun z => pt (e1.η (u + (v - u) * z))).map (translate (w i)) := by
    have hcont : Continuous fun z => pt (e1.η (u + (v - u) * z)) :=
      OnePoint.continuous_coe.comp (hec.comp (by fun_prop))
    rw [IGBlueprint.Lib.N5_2.map_ofFun hcont.continuousOn (IGBlueprint.Lib.N5_2.continuous_translate _)]
    have h1 := hag.1
    unfold Passage.piece at h1
    rw [hpos] at h1
    refine h1.trans (IGBlueprint.Lib.N5_2.ofFun_congr fun z hz => ?_)
    have h2 : u + (v - u) * z ≤ T := by
      have := mul_le_mul_of_nonneg_left hz.2 (sub_pos.2 hfr.1).le
      linarith
    change pt (cr.pos (u + (v - u) * z)) = pt (e1.η (u + (v - u) * z) + w i)
    rw [hcpos _ (hTI (mem_Iic.2 h2)), heη _ h2]
  rw [hrd, hpiece]
  refine IGBlueprint.Lib.N60_1Fin.subarc_map ?_ (IGBlueprint.Lib.N5_2.continuous_translate _).continuousOn
  exact arc_subarc_prefix hadm.tendsto hec hfr.1 (hvT.le.trans_eq hT1.symm)

/-- At the visits of a time at which the plane line is fresh everywhere there is a short ordinary helper. -/
theorem helper_fresh (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (S : PlaneField → Ray)
    (hS : RaySample (.plane (planeSeed p).r) (planeSeed p) (plaw (planeSeed p)) 0 0 id S)
    (hz : denseList (⊤ : Window) w) (c : ℚ × ℚ) (ρ : ℚ) (N m : ℤ) (hρ0 : 0 < ρ)
    (h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ)) :
    ∀ᵐ h ∂plaw (planeSeed p), ∀ s,
      (∀ t, (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 m).fresh t) →
      (discSheet 0 (ratC c) N).marked ⊤ (S h) s m →
      (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 m).pos s ∈ ball (ratC c) ((ρ : ℝ) / 4) →
      ∃ n, HelperIn (U := (⊤ : Window)) h (S h) (planeSeed p) 0 s m (mb (q := p.q) ⟨hp.1.1, hp.1.2⟩ hG)
        (ballWin (ratC c) ρ) (ballWin (ratC c) ((ρ : ℝ) / 2)) (discSheet 0 (ratC c) N) (w n) := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hs : (planeSeed p).good := planeSeed_good hp
  have hk : (planeSeed p).q < 4 := hp.1.2
  have := isProb_plaw hs
  have hr := N21_2.seed_r_pos hs
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  set V : Window := ballWin (ratC c) ρ with hVd
  set O : Window := ballWin (ratC c) ((ρ : ℝ) / 2) with hOd
  set l : Sheet := discSheet 0 (ratC c) N with hld
  set β : ℝ := 0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ with hβ
  obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := ratC c) hρr
  have hOV : insideCompactly O V := N28_2Fin.inside_disc (by linarith)
  have hOV' : O ≤ V := fun v hv => hOV.2 (subset_closure hv)
  have hOne : (points O).Nonempty := (N28_2Fin.disc_facts (q := ratC c) (half_pos hρr)).1.1
  have hVU : V ≤ (⊤ : Window) := le_top
  have hlV : l.over V :=
    N28_2Fin.discSheet_over hρr (fun h => h0 (ball_subset_closedBall h)) N
  obtain ⟨z, hz', hzz⟩ := N28_2Fin.exists_seeds hz hVU g1.1
  have hfit : (Background.plane (planeSeed p).r).fits (planeSeed p) :=
    ⟨Or.inr ⟨rfl, rfl, hr⟩, isConnected_univ, fun _ => rfl⟩
  have hlaw : HasLawOn (plaw (planeSeed p)) (id : PlaneField → Fld (Background.plane (planeSeed p).r).U)
      (Background.plane (planeSeed p).r).law := ⟨aemeasurable_id, Measure.map_id⟩
  have hOS : OnSheet (plaw (planeSeed p)) p.q (Background.plane (planeSeed p).r) (planeSeed p) 0 id S V l :=
    ⟨hs, rfl, hfit, hlaw, hS, hVU, hlV⟩
  have hFA : AEMeasurable (fun h : PlaneField => l.field O (planeSeed p) h) (plaw (planeSeed p)) :=
    ((N25_2.measurable_add_fld _).comp
      (N25_2.measurable_restrictField (U := (⊤ : Window)) (hOV'.trans hVU))).aemeasurable
  have acA := N28_2Fin.field_ac hs hfit hlaw g1 hVU hOne hOV.1 hOV.2 hlV
  obtain ⟨Λ, J, hΛ, -, -, -, j3, j4, κ, hκ, F', hF', k1, k2, k3⟩ :=
    IGBlueprint.Lib.N27_5Fin.exists_cast hq g1 g2 g3 hOV' (z := z) (fun i => hz'.1 (mem_range_self _))
      (fun _ => β) hFA acA
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
  have hR : Measurable fun e : Std V => restrictField O e.1 :=
    (N25_2.measurable_restrictField hOV').comp measurable_fst
  have eR : Λ.map (fun e : Std V => restrictField O e.1) = (gffLaw V 0).map (restrictField O) := by
    rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
  have hread : ∀ᵐ h ∂plaw (planeSeed p), ∀ᵐ e ∂κ (l.field O (planeSeed p) h),
      restrictField O e.1 = l.field O (planeSeed p) h := by
    have h1 : ∀ᵐ e ∂plaw (planeSeed p) ⊗ₘ κ.comap F' hF',
        restrictField O e.2.1 = l.field O (planeSeed p) e.1 := by
      rw [← k3]; exact j3
    filter_upwards [Measure.ae_ae_of_ae_compProd h1, k2] with h hh hh'
    rw [Kernel.comap_apply, ← hh'] at hh
    exact hh
  have htyp : ∀ᵐ e ∂Λ, ∀ i, (raysOf e i, moveField (around V (z i)) (z i) (β * chi p.q) e.1) ∈
      mb hq hG V (z i) β := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨-, -, h1⟩ := hΛ.2.2.2.2.1 i
    have h2 : HasLawOn Λ (fun e : Std V => (raysOf e i, moveField (around V (z i)) (z i) (β * chi p.q) e.1))
        (maximal (sd p.q) (around V (z i)) fun v => (0 : ℂ → ℝ) (v + z i) + β * chi p.q) := by
      have h4 := h1
      dsimp only at h4
      rw [ite_eq_right (show (Background.proper V 0).U ≠ ⊤ from g2)] at h4
      exact h4
    have e0 : (fun v : ℂ => (0 : ℂ → ℝ) (v + z i) + β * chi p.q) = fun _ => β * chi p.q := by
      funext v; exact zero_add _
    rw [e0] at h2
    have h3 := typical_mb hq hG V (z i) β (hz'.1 (mem_range_self _)) g1 g3
    rw [← h2.2] at h3
    exact ae_of_ae_map h2.1 h3
  have hfine := N27_5Fin.ae_fine_all hΛ
  have hall := ae_of_all (plaw (planeSeed p)) fun _ : PlaneField => trivial
  have hallA := N27_5Fin.ae_fiber hFA hR (by rw [eR]; exact acA) k1 (htyp.and hfine)
  have hcon : N27_5Fin.ConicHelp p.q :=
    N27_5Fin.conicHelp_of (N27_5FinHR.heightRead hq) (N27_5Fin.conicPath_of (N27_5Closed.conicPathG hq))
  have hangle : -(0 : ℝ) * (planeSeed p).σ - m * (planeSeed p).r = -β * chi p.q := by
    have hσ : (planeSeed p).σ ≠ 0 := N28_2Fin.σ_ne hs hk
    change _ = -β * (planeSeed p).σ
    rw [hβ, zero_add, neg_mul (((m : ℝ) * (planeSeed p).r) / (planeSeed p).σ), div_mul_cancel₀ _ hσ]
    ring
  have cA := hcon (plaw (planeSeed p)) (Background.plane (planeSeed p).r) (planeSeed p) 0 id S l (ratC c) ρ Λ z
    (fun _ => β) κ inferInstance hρr hOS hΛ hκ k1 (fun i => i) β m (fun _ _ h => h) (fun _ => rfl) hz' hangle
  have hfa := N28_2Fin.ae_fine @N22_1Fin.n22_1_of @N23_1Fin.n23_1 hs hk hfit hS
  filter_upwards [hread, hallA, cA, hfa] with h x1 x2 x3 x4
  intro s hfr hm hpos
  set a := Passage.fromRay (⊤ : Window) 0 (S h) (planeSeed p) 0 m with ha
  obtain ⟨e, y1, ⟨y2, y3⟩, y4⟩ := (x1.and (x2.and x3)).exists
  have pa : N28_2Fin.IsPath a := x4.isPath
  obtain ⟨α, β', hα, hβ', i1, i2⟩ := N27_5Fin.exists_stay (hfr s) isOpen_ball hpos
  have hquarter : ball (ratC c) ((ρ : ℝ) / 4) ⊆ points O := by
    rw [hOd, N28_2Fin.points_ball]; exact ball_subset_ball (by linarith)
  have hmA : ∀ s' ∈ Icc α β', l.marked (⊤ : Window) (S h) s' m := fun s' hs' =>
    x4.marked_persist (p := planeSeed p) (θ := 0) (N28_2Fin.over_mono hOV' hlV) isPreconnected_Icc i1
      (fun r hr => hquarter (i2 ⟨r, hr, rfl⟩)) ⟨hα.le, hβ'.le⟩ hs' hm
  have hHelp := y4 α β' (hα.trans hβ') i1
    (i2.trans (by rw [show ball (ratC c) ((ρ : ℝ) / 2) = points O from (N28_2Fin.points_ball _ _).symm]
                  exact hquarter)) hmA
  set r : ℝ := α + (s - α) / 3 with hr'
  set u : ℝ := α + 2 * (s - α) / 3 with hu'
  set v : ℝ := (s + β') / 2 with hv'
  have hαr : α < r := by rw [hr']; linarith
  have hru : r < u := by rw [hr', hu']; linarith
  have hus : u < s := by rw [hu']; linarith
  have hsv : s < v := by rw [hv']; linarith
  have hvβ : v < β' := by rw [hv']; linarith
  have hsub : Icc r v ⊆ Icc α β' := Icc_subset_Icc hαr.le hvβ.le
  have hfresh : a.freshInterval r v :=
    ⟨hru.trans (hus.trans hsv), hsub.trans i1, fun t _ => hfr t⟩
  have hO : ball (ratC c) ((ρ : ℝ) / 4) ∈ 𝓝 (a.pos r) :=
    isOpen_ball.mem_nhds (i2 ⟨r, hsub ⟨le_rfl, (hru.trans (hus.trans hsv)).le⟩, rfl⟩)
  obtain ⟨i, s1, hs1, σ, T, -, hear, hfc, -⟩ := hHelp r u v hαr hvβ hru (hus.trans hsv) hfresh _ hO
  have hs1s : s1 < s := hs1.2.trans hus
  have hs1v : s1 < v := hs1s.trans hsv
  have pc : N28_2Fin.IsPath (N27_5Fin.psg V z (fun _ => β) p.q (raysOf e) i) := (y3 i).isPath
  set cr := Passage.ray V (z i) (raysOf e i) (planeSeed p).q β with hcr
  have hsub1 : Icc s1 v ⊆ Icc α β' := Icc_subset_Icc (hαr.trans hs1.1).le hvβ.le
  have hfr' : cr.freshInterval (σ s1) (σ v) := hfc
  have h1I : σ s1 ∈ cr.I := hfr'.2.1 ⟨le_rfl, hfr'.1.le⟩
  have h2I : σ v ∈ cr.I := hfr'.2.1 ⟨hfr'.1.le, le_rfl⟩
  have hear1 : cr.earlier (σ s1) ⊆ ball (ratC c) ((ρ : ℝ) / 4) := hear
  have hzO : z i ∈ points O := hquarter (hear1 ((y3 i).seed_mem h1I))
  have hearv : cr.earlier (σ v) ⊆ points O := by
    have pcr : N28_2Fin.IsPath cr := pc
    rw [N27_5FinHR.earlier_split pcr h1I h2I hfr'.1.le]
    refine union_subset (hear1.trans hquarter) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hs1v.le T.cont hy
    have h3 : cr.pos (σ x) = a.pos x := T.pos x hx
    rw [h3]
    exact hquarter (i2 ⟨x, hsub1 hx, rfl⟩)
  have hfield : moveField O (-(z i)) (-β * chi p.q) (moveField (around V (z i)) (z i) (β * chi p.q) e.1) =
      l.field O (planeSeed p) h := by
    rw [neg_mul, N28_2Fin.move_back hOV']
    exact y1
  have hag : a.agreesOn cr p.q s1 v (σ s1) (σ v) :=
    N28_2Fin.agreesOn_of_track pa pc hs1v (hsub1.trans i1) T hfr'
  have key : HelperIn (U := (⊤ : Window)) h (S h) (planeSeed p) 0 s m (mb hq hG) V O l (z i) :=
    ⟨hzO, _, y2 i, hfield, s1, v, σ s1, σ v, hs1s, hsv, hsub1.trans i1, hfr', hearv, hag⟩
  obtain ⟨n, hn⟩ := hzz i
  exact ⟨n, hn ▸ key⟩

/-- **The plane line runs along short ordinary rays at every visit**, -/
theorem partMerge_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (hw : DenseRange w) : PartMerge p w ⟨hp.1.1, hp.1.2⟩ hG := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hs : (planeSeed p).good := planeSeed_good hp
  have hk : (planeSeed p).q < 4 := hp.1.2
  have hFex : ∃ F, PlaneVersion (planeSeed p) F := by
    obtain ⟨α, hα, hpe⟩ := IGBlueprint.Lib.N29_1.seed_eq_flow hs
    have h := (IGBlueprint.Lib.N28_4Fin.n28_3_of (@N27_5Closed.n27_5) (@IGBlueprint.Lib.N28_2Proof.n28_2)
      (planeSeed p).q α (planeSeed p).b ⟨hs.1, hk⟩ hα).2.2.2.1
    rw [← hpe] at h
    exact h
  obtain ⟨F, hF⟩ := hFex
  obtain ⟨S, -, hS, hSeq⟩ := exists_sample hs hF 0 0
  have := isProb_plaw hs
  have hr := N21_2.seed_r_pos hs
  have hlaw : (entrance (planeSeed p)).map (fun x => x.2.rep) = plaw (planeSeed p) := by
    rw [show (fun x : PlanePair (planeSeed p) => x.2.rep) = ModField.rep ∘ Prod.snd from rfl,
      ← Measure.map_map (N21_2.measurable_rep hr) measurable_snd, N22_1Fin.entrance_snd hs, plaw,
      IGBlueprint.Lib.N28_3.plane_background_law hs]
  have hm : AEMeasurable (fun x : PlanePair (planeSeed p) => x.2.rep) (entrance (planeSeed p)) :=
    ((N21_2.measurable_rep hr).comp measurable_snd).aemeasurable
  have hz : denseList (⊤ : Window) w := by
    refine ⟨fun _ _ => trivial, fun z _ => ?_⟩
    exact hw z
  have hPe : Persistence p.q := IGBlueprint.Lib.N28_2Closing.persistence_open hq
    (IGBlueprint.Lib.N28_2Proof.cone_land hq) (IGBlueprint.Lib.N28_2P9.gate_ahead hq)
  have hfit : (Background.plane (planeSeed p).r).fits (planeSeed p) :=
    ⟨Or.inr ⟨rfl, rfl, hr⟩, isConnected_univ, fun _ => rfl⟩
  have key : ∀ᵐ h ∂plaw (planeSeed p), ∀ i : (ℚ × ℚ) × ℚ × ℤ × ℤ, 0 < i.2.1 →
      (0 : ℂ) ∉ closedBall (ratC i.1) (i.2.1 : ℝ) → ∀ s ∈ N25_6Fin.Alive (around ⊤ 0) (S h),
        (avoid p.q ≤ p.ρ → ∀ t, (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 i.2.2.2).fresh t) →
        (discSheet 0 (ratC i.1) i.2.2.1).marked ⊤ (S h) s i.2.2.2 →
        (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 i.2.2.2).pos s ∈ ball (ratC i.1) ((i.2.1 : ℝ) / 4) →
        ∃ n, HelperIn h (S h) (planeSeed p) 0 s i.2.2.2 (mb hq hG) (ballWin (ratC i.1) i.2.1)
          (ballWin (ratC i.1) ((i.2.1 : ℝ) / 2)) (discSheet 0 (ratC i.1) i.2.2.1) (w n) := by
    rw [ae_all_iff]
    rintro ⟨c, ρ, N, m⟩
    by_cases h : 0 < ρ ∧ (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ)
    swap
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast h.1
    rcases le_or_gt (avoid p.q) p.ρ with hav | hρ
    · filter_upwards [helper_fresh p w hp hG S hS hz c ρ N m h.1 h.2] with f hf _ _ s _ h3 h4 h5
      exact hf s (h3 hav) h4 h5
    have h1 := local_reps @N22_1Fin.n22_1_of @N23_1Fin.n23_1 (@N27_5Closed.n27_5) hs hk hρ hPe
      (N27_5Cnl.conicalHelpers hq) (b := Background.plane (planeSeed p).r) hfit
      (P := plaw (planeSeed p)) (θ := 0) (h := id) (γ := S) ⟨aemeasurable_id, Measure.map_id⟩ hS hz
      (typical_mb hq hG) (q := ratC c) (ρ := (ρ : ℝ)) hρ0 (fun _ _ => trivial)
      (fun h0 => h.2 (ball_subset_closedBall h0)) N m
    exact h1.mono fun _ h2 _ _ s hs' _ => h2 s hs'
  rw [← hlaw] at key hSeq
  have hinj : ∀ᵐ x ∂entrance (planeSeed p), avoid p.q ≤ p.ρ → Function.Injective x.1.η := by
    by_cases hav : avoid p.q ≤ p.ρ
    swap
    · exact ae_of_all _ fun _ h => absurd h hav
    have h1 := N23_1.ae_simple_lift_of_avoid hs hk (show avoid (planeSeed p).q ≤ (planeSeed p).ρ from hav)
    rw [← N24_5.Closed.map_fst_entrance hs] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun y hy _ => hy.2.1
  unfold PartMerge
  filter_upwards [ae_of_ae_map hm key, ae_of_ae_map hm hSeq, hF.2, ae_nice hs hk, hinj] with x x1 x2 x3 x4 x5
  intro j0 hj0 c ρ N m hρ0 h0 s hmk hball
  have hSx : S x.2.rep = (x.1.addIndex j0).sequence := by
    have h1 : nf (planeSeed p).r 0 (0 * (planeSeed p).σ) x.2.rep = x.2 := by
      rw [zero_mul]
      change reduceField (planeSeed p).r (moveField ⊤ 0 0 x.2.rep) = x.2
      rw [moveField_zero_zero]
      obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N21_2Fin.exists_mass_one (V := (⊤ : Window)) ⟨0, trivial⟩
      exact (IGBlueprint.Lib.N21_2.rep_spec_window hr hφ x.2).1
    have h2 := x2 j0
    rw [h1, x3, zero_mul, moveField_zero_zero] at h2
    exact h2 hj0
  have hA : s ∈ N25_6Fin.Alive (around ⊤ 0) (S x.2.rep) := by
    rw [hSx, x4.alive]
    trivial
  have hpos : (Passage.fromRay ⊤ 0 (S x.2.rep) (planeSeed p) 0 m).pos = x.1.η := by
    funext t
    rw [hSx, x4.pos_eq]
    exact add_zero _
  have hfresh : avoid p.q ≤ p.ρ → ∀ t, (Passage.fromRay ⊤ 0 (S x.2.rep) (planeSeed p) 0 m).fresh t := by
    intro hav t
    rw [hSx, x4.fresh_iff]
    refine fr_of_ridge (x4.ridge 0) (x4.ne_seed t) fun r hr he => ?_
    exact hr.ne (x5 hav (add_right_cancel (show _ + (0 : ℂ) = _ + 0 from he)))
  have h1 : ∃ n, HelperIn (U := (⊤ : Window)) x.2.rep (S x.2.rep) (planeSeed p) 0 s m (mb hq hG) (ballWin (ratC c) ρ)
      (ballWin (ratC c) ((ρ : ℝ) / 2)) (discSheet 0 (ratC c) N) (w n) :=
    x1 (c, ρ, N, m) hρ0 h0 s hA hfresh (by rw [hSx]; exact hmk) (by rw [hpos]; exact hball)
  obtain ⟨i, hi⟩ := h1
  exact ⟨i, merge_of_helper p w hp hG x.1.η (S x.2.rep) m hpos x.2.rep c ρ N hρ0 h0 s i hi⟩

end

end IGBlueprint.QLines
