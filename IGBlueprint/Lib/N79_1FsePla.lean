import IGBlueprint.Lib.N79_1ForPd

/-!
# Node 79.1, second line: rays of the plane field run along short rays from any dense family

`ae_merge`: for almost every plane field, near every time the ray from the fixed point `z` runs along a ray from a point of the dense family `Z`, stopped at the exit from a
small disc with rational data. From `N79_1ForP.partMerge_all` for the parameters whose plane line is the ray of angle 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fse

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ForP IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle
open IGBlueprint.Lib.N28_4Fin (Nice Ridge ln sd pos nf plaw good law_rep_nf measurable_nf nf_nf ae_nice ae_entrance_aligned lg)
open IGBlueprint.Lib.N28_2Fin (ratC discSheet exists_marked)

variable {q : ℝ} {e : PlaneRay} {z : ℂ}

/-- The clock of a stopped ray. -/
def pfx (e : PlaneRay) (z : ℂ) (T : ℝ) (r : ℝ) : Sph := if r ≤ 0 then pt z else pt (pos e z (T + Real.log r))

theorem continuous_pfx (hR : Ridge (pos e z) z) (T : ℝ) : Continuous (pfx e z T) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  rcases lt_trichotomy r 0 with h | rfl | h
  · refine (continuousAt_const (y := pt z)).congr ?_
    filter_upwards [Iio_mem_nhds h] with u hu
    exact (ite_eq_left (le_of_lt (mem_Iio.1 hu))).symm
  · have h0 : pfx e z T 0 = pt z := ite_eq_left le_rfl
    rw [ContinuousAt, h0, ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
    refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
    · exact mem_of_superset self_mem_nhdsWithin fun u hu => (ite_eq_left hu).symm
    · have h1 : Tendsto (fun u : ℝ => T + Real.log u) (𝓝[>] (0 : ℝ)) atBot := tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
      refine ((OnePoint.continuous_coe.tendsto z).comp (hR.bot.comp h1)).congr' ?_
      exact mem_of_superset self_mem_nhdsWithin fun u hu => (ite_eq_right (not_le.2 hu)).symm
  · have h1 : ContinuousAt (fun u => pt (pos e z (T + Real.log u))) r :=
      (OnePoint.continuous_coe.comp hR.cont).continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds h] with u hu
    exact (ite_eq_right (not_le.2 (mem_Ioi.1 hu))).symm

theorem pfx_add (z v : ℂ) (T : ℝ) : pfx e (z + v) T = translate v ∘ pfx e z T := by
  funext r
  simp only [Function.comp, pfx]
  split_ifs
  · rfl
  · show pt (e.η _ + (z + v)) = pt (e.η _ + z + v)
    rw [add_assoc]

theorem seen_eq (he : Nice e) (z : ℂ) (T : ℝ) : seen e z T = Curve.ofFun (pfx e z T) := by
  have h0 := continuous_pfx (he.ridge 0) T
  have e1 : e.prefixTo T = Curve.ofFun (pfx e 0 T) := by
    unfold PlaneRay.prefixTo
    congr 1; funext r
    simp only [pfx, pos, add_zero]
  rw [seen, e1, N5_2.map_ofFun h0.continuousOn (N5_2.continuous_translate z), ← pfx_add, zero_add]

theorem seen_add (he : Nice e) (z v : ℂ) (T : ℝ) : (seen e z T).map (translate v) = seen e (z + v) T := by
  rw [seen_eq he, seen_eq he, N5_2.map_ofFun (continuous_pfx (he.ridge z) T).continuousOn (N5_2.continuous_translate v), pfx_add]

/-- A ray stopped earlier is a piece of the ray stopped later. -/
theorem seen_mono (he : Nice e) (z : ℂ) {T T' : ℝ} (h : T ≤ T') : (seen e z T).subarc (seen e z T') := by
  have h1 := N79_1SubarcKit.ofFun_window_subarc (continuous_pfx (he.ridge z) T').continuousOn (α := 0) (β := Real.exp (T - T')) le_rfl (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith))
  rw [seen_eq he, seen_eq he]
  have e1 : (fun u => pfx e z T' (0 + (Real.exp (T - T') - 0) * u)) = pfx e z T := by
    funext u
    have hp := Real.exp_pos (T - T')
    simp only [pfx, zero_add, sub_zero]
    by_cases hu : u ≤ 0
    · rw [ite_eq_left hu, ite_eq_left (mul_nonpos_of_nonneg_of_nonpos hp.le hu)]
    · have hu' : 0 < u := not_le.1 hu
      rw [ite_eq_right hu, ite_eq_right (not_le.2 (mul_pos hp hu')), Real.log_mul hp.ne' hu'.ne', Real.log_exp]
      congr 2; ring
  rwa [e1] at h1

theorem exit_mono (he : Nice e) {a a' : ℂ} {d d' : ℝ} (h0 : (0 : ℂ) ∈ ball a d) (h : ball a d ⊆ ball a' d') :
    e.exitTime (win (ball a d)) ≤ e.exitTime (win (ball a' d')) := by
  have hd : 0 < d' := pos_of_mem_ball (h h0)
  have h1 := he.full.lv (win (ball a' d')) (by rw [N79_1.points_disc]; exact h h0)
    (by rw [N79_1.points_disc, closure_ball a' hd.ne']; exact isCompact_closedBall _ _)
  refine N22_1Fin.exitTime_le (by rw [N79_1.points_disc]; exact h0) ((he.ridge 0).bot.congr fun t => add_zero _) fun hm => h1.1 ?_
  rw [N79_1.points_disc] at hm ⊢
  exact h hm

/-! ### The merging for the ray of angle 0 -/

/-- `PartMerge` with the seed as a variable. -/
def MergeAt (hq : flowing q) (hG : PlaneGraph (sd q)) (w : ℕ → ℂ) (S : Seed) : Prop :=
  ∀ᵐ x ∂entrance S, ∀ j0 : ℤ, (x.1.addIndex j0).aligned S x.2.rep →
    ∀ (c : ℚ × ℚ) (ρ : ℚ) (N m : ℤ), 0 < ρ → (0 : ℂ) ∉ closedBall (ratC c) ρ → ∀ s : ℝ,
      (discSheet 0 (ratC c) N).marked ⊤ (x.1.addIndex j0).sequence s m → x.1.η s ∈ ball (ratC c) ((ρ : ℝ) / 4) →
      ∃ (i : ℕ) (d e : ℚ) (r t : ℝ), 0 < d ∧ d < e ∧ e < ρ / 2 ∧ w i ∈ ball (ratC c) (d : ℝ) ∧ r < s ∧ s < t ∧
        (Curve.ofFun fun u => pt (x.1.η (r + (t - r) * u))).subarc
          (rd hq hG (w i) (ratC c) d e (pullAdd (win (ball (ratC c) (e : ℝ))) (fun ζ => ζ)
            (fun ζ => -S.A * ((discSheet 0 (ratC c) N).log ζ).im + m * S.r) x.2.rep))

theorem merge_flow (hq : flowing q) (hG : PlaneGraph (sd q)) {w : ℕ → ℂ} (hw : DenseRange w) :
    ∀ᵐ x ∂entrance (sd q), ∀ c : ℚ × ℚ, ∀ ρ : ℚ, 0 < ρ → (0 : ℂ) ∉ closedBall (ratC c) ρ → ∀ s : ℝ, x.1.η s ∈ ball (ratC c) ((ρ : ℝ) / 4) →
      ∃ (i : ℕ) (d f : ℚ) (r t : ℝ) (m : ℤ), 0 < d ∧ d < f ∧ f < ρ / 2 ∧ w i ∈ ball (ratC c) (d : ℝ) ∧ r < s ∧ s < t ∧
        (Curve.ofFun fun u => pt (x.1.η (r + (t - r) * u))).subarc
          (rd hq hG (w i) (ratC c) d f (shift (restrictField (win (ball (ratC c) (f : ℝ))) x.2.rep) (m * (sd q).r))) := by
  have hq0 : 0 < q := hq.1
  have hl : 0 < lam q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq0)
  let p : PairParameters := ⟨q, (4 - q) * lam q, (4 - q) * lam q / 2⟩
  have h4 : 0 < (4 - q) * lam q := mul_pos (by linarith [hq.2]) hl
  have hp : p.good := ⟨⟨hq.1, hq.2⟩, ⟨half_pos h4, half_lt_self h4⟩⟩
  have hs : planeSeed p = sd q := by
    have h1 : p.ρ = 2 - q + fullTurn * 0 / lam q := by
      show ((4 - q) * lam q - (4 - q) * lam q / 2) / lam q - 2 + ((4 - q) * lam q / 2 / lam q - 2) + 2 = _
      field_simp
      ring
    show (⟨q, p.ρ, 0⟩ : Seed) = ⟨q, 2 - q + fullTurn * 0 / lam q, 0⟩
    rw [h1]
  have key : MergeAt hq hG w (planeSeed p) := partMerge_all p w hp hG hw
  rw [hs] at key
  unfold MergeAt at key
  filter_upwards [key, ae_entrance_aligned (good hq), ae_nice (good hq) hq.2] with x hx ⟨j0, hj0⟩ hn c ρ hρ h0 s hsb
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hat : Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s = x.1.η s := by
    change N25_6Fin.posAt (around ⊤ 0) (x.1.addIndex j0).sequence s + 0 = x.1.η s
    rw [hn.posAt, add_zero]
  obtain ⟨n, hn'⟩ := exists_marked (z := 0) (q := ratC c) hρ0 (fun h => h0 (ball_subset_closedBall h)) (hn.fine j0 0) (t := s) (by rw [hn.alive]; trivial)
    (by rw [hat, N28_2Fin.points_ball]; exact ball_subset_ball (by linarith) hsb) 0
  obtain ⟨i, d, f, r, t, h1, h2, h3, h4, h5, h6, h7⟩ := hx j0 hj0 c ρ n 0 hρ h0 s hn' hsb
  refine ⟨i, d, f, r, t, 0, h1, h2, h3, h4, h5, h6, ?_⟩
  have e1 : pullAdd (win (ball (ratC c) (f : ℝ))) (fun ζ => ζ) (fun ζ => -(sd q).A * ((discSheet 0 (ratC c) n).log ζ).im + ((0 : ℤ) : ℝ) * (sd q).r) x.2.rep =
      shift (restrictField (win (ball (ratC c) (f : ℝ))) x.2.rep) (((0 : ℤ) : ℝ) * (sd q).r) := by
    rw [← pull_const_shift, pull_restrict (φ := fun ζ => ζ) le_top differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const]
    refine N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun ζ _ => ?_
    rw [show (sd q).A = 0 from N25_6Fin.flow_A hq0]; simp
  rw [← e1]
  exact h7

/-- The short curve of `merge_flow` is a stopped ray. -/
theorem rd_seen (hq : flowing q) (hG : PlaneGraph (sd q)) {F : WPField (sd q).r → PlaneRay} (hF : PlaneVersion (sd q) F) {w a : ℂ} {d f : ℝ} (hw : w ∈ ball a d)
    (hdf : d < f) :
    ∀ᵐ h ∂plaw (sd q), ∀ m : ℤ, rd hq hG w a d f (shift (restrictField (win (ball a f)) h) (m * (sd q).r)) =
      seen (N28_4Fin.ray F 0 w h) w ((N28_4Fin.ray F 0 w h).exitTime (around (win (ball a d)) w)) := by
  have hne : (points (win (ball a f))).Nonempty := ⟨w, by rw [N79_1.points_disc]; exact ball_subset_ball hdf.le hw⟩
  filter_upwards [ae_read_plane hq hG hF 0 0 (zero_mul _) hw hdf (X := win (ball a f)) hne le_rfl] with h hh m
  rw [← hh]
  have e1 : ∀ v : Fld (win (ball a f)), rd hq hG w a d f v = N79_1Angle.read hq hG 0 a w d f v := fun v => by
    unfold rd N79_1Angle.read
    rw [N21_2.restrictField_self]
  rw [e1]
  have : Fact (points (win (ball a f))).Nonempty := ⟨hne⟩
  refine read_congr hq hG 0 _ _ _ _ hne ?_
  rw [reduce_shift_mul]
  exact (N21_2Fin.reduce_rep (r_pos hq) _).symm

/-- **Near every time a ray runs along a short ray from the dense family.** -/
theorem ae_merge (hq : flowing q) (hG : PlaneGraph (sd q)) {F : WPField (sd q).r → PlaneRay} (hF : PlaneVersion (sd q) F) {Z : ℕ → ℂ} (hZ : DenseRange Z) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd q), ∀ τ : ℝ, ∀ N ∈ 𝓝 (ln F 0 z h τ), ∃ (i : ℕ) (c : ℂ) (δ η ε : ℚ) (r t : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ ball c (ε : ℝ) ⊆ N ∧ Z i ∈ ball c (δ : ℝ) ∧
      r < τ ∧ τ < t ∧ (Curve.ofFun fun u => pt (ln F 0 z h (r + (t - r) * u))).subarc
        (seen (N28_4Fin.ray F 0 (Z i) h) (Z i) ((N28_4Fin.ray F 0 (Z i) h).exitTime (around (win (ball c (δ : ℝ))) (Z i)))) := by
  have hr := r_pos hq
  have hw : DenseRange fun i => Z i - z := by
    have := (Homeomorph.addRight (-z)).surjective.denseRange.comp hZ (Homeomorph.addRight (-z)).continuous
    simpa [Function.comp_def, sub_eq_add_neg] using this
  have h1 := N28_4Fin.ae_read (good hq) hF z 0 (merge_flow hq hG hw)
  have hm : Measurable fun h : PlaneField => (nf (sd q).r z 0 h).rep := (N21_2.measurable_rep hr).comp (measurable_nf _ _ _)
  have h2 : ∀ᵐ h ∂plaw (sd q), ∀ (i : ℕ) (c : ℚ × ℚ) (d f : ℚ), Z i - z ∈ ball (ratC c) (d : ℝ) → (d : ℝ) < f → ∀ m : ℤ,
      rd hq hG (Z i - z) (ratC c) d f (shift (restrictField (win (ball (ratC c) (f : ℝ))) (nf (sd q).r z 0 h).rep) (m * (sd q).r)) =
      seen (N28_4Fin.ray F 0 (Z i - z) (nf (sd q).r z 0 h).rep) (Z i - z)
        ((N28_4Fin.ray F 0 (Z i - z) (nf (sd q).r z 0 h).rep).exitTime (around (win (ball (ratC c) (d : ℝ))) (Z i - z))) := by
    simp only [ae_all_iff]
    intro i c d f h3 h4
    have h5 := rd_seen hq hG hF h3 h4
    rw [← law_rep_nf (good hq) z 0] at h5
    exact ae_all_iff.1 (ae_of_ae_map hm.aemeasurable h5)
  filter_upwards [h1, h2, N28_4Fin.ae_ray hq hF 0 z, ae_all_iff.2 fun i => N28_4Fin.ae_ray hq hF 0 (Z i)] with h x1 x2 hn hni τ N hN
  have hray : N28_4Fin.ray F 0 z h = F (nf (sd q).r z 0 h) := by unfold N28_4Fin.ray; rw [zero_mul]
  rw [← hray] at x1
  set E := N28_4Fin.ray F 0 z h with hE
  have hx : ln F 0 z h τ = E.η τ + z := rfl
  have hne : 0 < ‖E.η τ‖ := norm_pos_iff.2 fun h0 => hn.ne_seed (z := z) τ (by show E.η τ + z = z; rw [h0, zero_add])
  obtain ⟨κ, hκ, hκN⟩ := Metric.mem_nhds_iff.1 hN
  rw [hx] at hκN
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_rat_btwn (show (0 : ℝ) < min κ ‖E.η τ‖ / 2 from half_pos (lt_min hκ hne))
  have hρκ : (ρ : ℝ) < κ / 2 := hρ1.trans_le (by linarith [min_le_left κ ‖E.η τ‖])
  have hρe : (ρ : ℝ) < ‖E.η τ‖ / 2 := hρ1.trans_le (by linarith [min_le_right κ ‖E.η τ‖])
  obtain ⟨c, hc⟩ := exists_ratC (E.η τ) (show (0 : ℝ) < ρ / 8 by linarith)
  obtain ⟨c', hc'⟩ := exists_ratC (ratC c + z) (show (0 : ℝ) < ρ / 8 by linarith)
  have h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ) := fun h0 => by
    have h3 := dist_triangle (E.η τ) (ratC c) 0
    rw [dist_zero_right, dist_comm (E.η τ)] at h3
    have h4 := mem_closedBall'.1 h0
    linarith
  obtain ⟨i, d, f, r, t, m, k1, k2, k3, k4, k5, k6, k7⟩ := x1 c ρ (by exact_mod_cast hρ0) h0 τ (by rw [mem_ball, dist_comm]; linarith)
  have k3' : (f : ℝ) < ρ / 2 := by have := (Rat.cast_lt (K := ℝ)).2 k3; push_cast at this; exact this
  have k2' : (d : ℝ) < f := by exact_mod_cast k2
  have hρq : (0 : ℚ) < ρ := by exact_mod_cast hρ0
  have hZr : N28_4Fin.ray F 0 (Z i - z) (nf (sd q).r z 0 h).rep = N28_4Fin.ray F 0 (Z i) h := by
    unfold N28_4Fin.ray
    rw [nf_nf hr, sub_add_cancel]
  rw [x2 i c d f k4 k2' m, hZr] at k7
  have hsub : ball (ratC c + z) (d : ℝ) ⊆ ball (ratC c') ((5 * ρ / 8 : ℚ) : ℝ) := by
    refine ball_subset_ball' ?_
    rw [dist_comm]; push_cast; linarith
  have hin : Z i ∈ ball (ratC c + z) (d : ℝ) := by
    rw [mem_ball, dist_eq_norm] at k4 ⊢
    rwa [show Z i - (ratC c + z) = Z i - z - ratC c by ring]
  refine ⟨i, ratC c', 5 * ρ / 8, 3 * ρ / 4, ρ, r, t, ⟨c'.1, c'.2, by apply Complex.ext <;> simp [ratC]⟩, by linarith, by linarith, ?_, hsub hin, k5, k6, ?_⟩
  · refine Subset.trans (ball_subset_ball' ?_) hκN
    have h3 := dist_triangle (ratC c') (ratC c + z) (E.η τ + z)
    rw [dist_add_right] at h3
    linarith
  · have h3 := N60_1Fin.subarc_map k7 (N5_2.continuous_translate z).continuousOn
    have hc3 : Continuous fun u : ℝ => pt (E.η (r + (t - r) * u)) :=
      OnePoint.continuous_coe.comp (hn.cont.comp (by fun_prop : Continuous fun u : ℝ => r + (t - r) * u))
    rw [seen_add (hni i), sub_add_cancel, N5_2.map_ofFun hc3.continuousOn (N5_2.continuous_translate z)] at h3
    refine N63_1Fin.subarc_trans h3 (seen_mono (hni i) _ ?_)
    rw [N79_1.around_disc, N79_1.around_disc, show ratC c - (Z i - z) = ratC c + z - Z i by ring]
    refine exit_mono (hni i) ?_ fun y hy => ?_
    · rw [mem_ball_iff_norm, zero_sub, norm_neg, norm_sub_rev]; exact mem_ball_iff_norm.1 hin
    · have h4 : y + Z i ∈ ball (ratC c + z) (d : ℝ) := by
        rw [mem_ball_iff_norm] at hy ⊢
        rwa [show y + Z i - (ratC c + z) = y - (ratC c + z - Z i) by ring]
      have h5 := hsub h4
      rw [mem_ball_iff_norm] at h5 ⊢
      rwa [show y - (ratC c' - Z i) = y + Z i - ratC c' by ring]

end IGBlueprint.Lib.N79_1Fse
