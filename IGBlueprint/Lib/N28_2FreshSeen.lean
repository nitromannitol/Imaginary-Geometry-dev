import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N27_5PlaneSignals
import IGBlueprint.Lib.N27_5ExitLight
import IGBlueprint.Lib.N27_5Travel
import IGBlueprint.Lib.N27_5PlainLight
import IGBlueprint.Lib.N27_5OpenLight
import IGBlueprint.Lib.N27_5SeedLight
import IGBlueprint.S25Interior

/-! The positive test is read at every fresh time of the plane ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

theorem exit_light_of {k : ℝ} {R : N27_5.Test} (hk : flowing k) (hr : Sites k R)
    (hs : ShortHelpers k) : ExitLight k R :=
  have ht := travelLight hk hr
  exitLight hk hr ht (openLight hk (plainLight hk hr (seedLight hk hr hs) ht))
    (IGBlueprint.n25_6 k hk).1

/-- The joint entrance is a view of its own field and aligned ray on every sheet at zero. -/
theorem plane_view {p : Seed} (hp : p.good) :
    ∃ S : PlanePair p → Ray,
      (∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
        S x = (x.1.addIndex i).sequence) ∧
      ∀ (O : Window) (l : Sheet), l.z = 0 → l.«over» O →
        (View.mk (.plane p.r) p l 0 (fun x : PlanePair p => x.2.rep) S).valid
          (entrance p) p.q O := by
  have hr := N21_2.seed_r_pos hp
  have hH : Measurable (fun x : PlanePair p => x.2.rep) :=
    (N21_2.measurable_rep hr).comp measurable_snd
  have hreg : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => e.generated ∧ Continuous e.X)
      measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun e he => ⟨he.1, he.2.1⟩
  obtain ⟨S, hSm, hS⟩ := N29_2.exists_measurable_alignedSequence hp Prod.fst
    (fun x : PlanePair p => x.2.rep) measurable_fst hH hreg
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hlaw : HasLawOn (entrance p) (fun x : PlanePair p => x.2.rep)
      (Background.plane p.r).law := by
    refine ⟨hH.aemeasurable, ?_⟩
    rw [N28_3.plane_background_law hp, ← N24_5.map_snd_entrance hp,
      Measure.map_map (N21_2.measurable_rep hr) measurable_snd]
    rfl
  refine ⟨S, hS, fun O l hz ho => ⟨hp, rfl, hfits, hlaw, ?_, fun _ _ => trivial, ho⟩⟩
  change RaySample (.plane p.r) p (entrance p) l.z 0 (fun x : PlanePair p => x.2.rep) S
  rw [hz]
  refine ⟨by change (0 : ℂ) ∈ (univ : Set ℂ); exact mem_univ _, hSm.aemeasurable, ?_⟩
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true, zero_mul]
  change ∃ e : PlanePair p → PlaneRay,
    HasLawOn (entrance p) (fun x => (e x, reduceField p.r (moveField (U := ⊤) ⊤ 0 0 x.2.rep)))
      (entrance p) ∧
    ∀ᵐ x ∂entrance p, ∃ j : ℤ, ((e x).addIndex j).aligned p (moveField (U := ⊤) ⊤ 0 0 x.2.rep) ∧
      S x = ((e x).addIndex j).sequence
  simp only [N29_1.moveField_plane_zero, N25_2Pin.shift_zero, N21_2.reduce_rep hr]
  refine ⟨Prod.fst, ⟨measurable_id.aemeasurable, Measure.map_id⟩, ?_⟩
  filter_upwards [hS, N28_3.ae_entrance_aligned hp] with x hx ⟨j, hj⟩
  exact ⟨j, hj, hx j hj⟩

/-- A logarithm on the disks around `c` which avoid zero. -/
def ballSheet (c : ℂ) (n : ℤ) : Sheet :=
  ⟨0, fun w => deck n (Complex.log (w / c) + Complex.log c)⟩

theorem ballSheet_over {c : ℂ} {T : ℝ} (hc : c ≠ 0) (hT : T ≤ ‖c‖) {O : Window}
    (hO : points O = Metric.ball c T) (n : ℤ) : (ballSheet c n).«over» O := by
  have hs : ∀ w ∈ points O, w / c ∈ Complex.slitPlane := by
    intro w hw
    rw [hO, Metric.mem_ball, dist_eq_norm] at hw
    refine Complex.ball_one_subset_slitPlane ?_
    rw [Metric.mem_ball, dist_eq_norm, div_sub_one hc, norm_div, div_lt_one (norm_pos_iff.2 hc)]
    exact hw.trans_le hT
  refine ⟨?_, fun w hw => ?_⟩
  · exact (((differentiableOn_id.div_const c).clog hs).add_const (Complex.log c)).add_const _
  · have hw0 : w ≠ 0 := by
      rintro rfl
      exact Complex.slitPlane_ne_zero (hs 0 hw) (zero_div c)
    change Complex.exp (deck n (Complex.log (w / c) + Complex.log c)) = w - 0
    rw [N29_1.exp_deck, Complex.exp_add, Complex.exp_log (div_ne_zero hw0 hc),
      Complex.exp_log hc, div_mul_cancel₀ _ hc, sub_zero]

theorem fresh_seen_of {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hr : Sites p.q R) (hs : ShortHelpers p.q) :
    ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      ∀ s, (strand p x i 0).fresh s → AtPlane R p x i s := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have he : ExitLight p.q R := exit_light_of hf hr hs
  haveI := N24_5.isProb_entrance hp
  obtain ⟨S, hS, hval⟩ := plane_view hp
  have hsig : ∀ᵐ x ∂entrance p, ∀ (a b r t : ℚ) (n : ℤ), 0 < (r : ℝ) → (r : ℝ) < t →
      (t : ℝ) ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ → ∀ (m : ℤ) (s : ℝ),
      (Passage.fromRay ⊤ 0 (S x) p 0 m).fresh s →
      (Passage.fromRay ⊤ 0 (S x) p 0 m).pos s ∈
        Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ) →
      (ballSheet ((a : ℂ) + (b : ℂ) * Complex.I) n).marked ⊤ (S x) s m →
      N27_5.Visible R ((ballSheet ((a : ℂ) + (b : ℂ) * Complex.I) n).field
        (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ))) p x.2.rep)
        (Passage.fromRay ⊤ 0 (S x) p 0 m) s := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro t
    rw [ae_all_iff]; intro n
    set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    by_cases hh : 0 < (r : ℝ) ∧ (r : ℝ) < t ∧ (t : ℝ) ≤ ‖c‖
    · obtain ⟨h1, h2, h3⟩ := hh
      have hc : c ≠ 0 := norm_pos_iff.1 ((h1.trans h2).trans_le h3)
      have hD := disk_win_ball c h1
      have hDO : insideCompactly (win (Metric.ball c (r : ℝ))) (win (Metric.ball c (t : ℝ))) :=
        insideCompactly_ball c (by
          rw [points_win_ball]
          exact Metric.closedBall_subset_ball h2)
      have hov := ballSheet_over hc h3 (points_win_ball c (t : ℝ)) n
      have h := planeSignals hf he (entrance p) inferInstance (win (Metric.ball c (t : ℝ))) _
        (hval _ (ballSheet c n) rfl hov) rfl _ hD hDO
      filter_upwards [h] with x hx _ _ _ m s h4 h5 h6
      have h7 := hx m s h4 (by rw [points_win_ball]; exact h5) h6
      have e := restrict_sheet (U := ⊤) (ballSheet c n) p hov le_top
        (fun w hw => hDO.2 (subset_closure hw)) x.2.rep
      rw [← e]
      exact h7
    · exact ae_of_all _ fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh
  filter_upwards [hS, hsig, plane_reg hp hk] with x hSx hx hreg i hi s hfr
  intro j ε hε
  have hSi := hSx i hi
  have hη : 0 < ‖x.1.η s‖ := norm_pos_iff.2 (hreg.ne s)
  have hpt : Ray.atPoint ⊤ 0 (x.1.addIndex i).sequence s = x.1.η s := hreg.point i s
  obtain ⟨hI, hpos, hloc⟩ := hreg.strand i j
  obtain ⟨hI0, hpos0, -⟩ := hreg.strand i 0
  have hfj : (strand p x i j).fresh s := by
    obtain ⟨-, h2, h3⟩ := hfr
    refine ⟨hloc s, ?_, ?_⟩
    · rw [hI, ← hI0]; exact h2
    · rw [hpos, hI, ← hpos0, ← hI0]; exact h3
  -- a rational disk around the point
  obtain ⟨δ, hδ, hδε, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * δ ≤ ε ∧ 8 * δ ≤ ‖x.1.η s‖ :=
    ⟨min ε ‖x.1.η s‖ / 8, by have := lt_min hε hη; linarith,
      by have := min_le_left ε ‖x.1.η s‖; linarith,
      by have := min_le_right ε ‖x.1.η s‖; linarith⟩
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
    (show (x.1.η s).re - δ / 2 < (x.1.η s).re + δ / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
    (show (x.1.η s).im - δ / 2 < (x.1.η s).im + δ / 2 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ < 2 * δ by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show 2 * δ < 3 * δ by linarith)
  have hx' := hx a b r t
  set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hcdef
  have hdist : ‖x.1.η s - c‖ < δ := by
    have h1 : (x.1.η s - c).re = (x.1.η s).re - a := by simp [hcdef]
    have h2 : (x.1.η s - c).im = (x.1.η s).im - b := by simp [hcdef]
    have h3 : |(x.1.η s).re - a| < δ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : |(x.1.η s).im - b| < δ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h5 := Complex.norm_le_abs_re_add_abs_im (x.1.η s - c)
    rw [h1, h2] at h5
    linarith
  have hcn : ‖x.1.η s‖ - ‖c‖ ≤ ‖x.1.η s - c‖ := norm_sub_norm_le _ _
  have hr0 : 0 < (r : ℝ) := hδ.trans hr1
  have hrt : (r : ℝ) < t := hr2.trans ht1
  have htc : (t : ℝ) ≤ ‖c‖ := by linarith
  have hc : c ≠ 0 := norm_pos_iff.1 (by linarith)
  have hmem : x.1.η s ∈ Metric.ball c (r : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist.trans hr1
  -- the branch with the wanted mark
  have he1 : Complex.exp (deck j (Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence s)) =
      x.1.η s := by
    have h := congrFun hpos s
    change Complex.exp (deck j (Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence s)) + 0 =
      x.1.η s at h
    rwa [add_zero] at h
  have he2 : Complex.exp (Complex.log (x.1.η s / c) + Complex.log c) = x.1.η s := by
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hreg.ne s) hc), Complex.exp_log hc,
      div_mul_cancel₀ _ hc]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he1.trans he2.symm)
  have hmark : (ballSheet c n).marked ⊤ (x.1.addIndex i).sequence s j := by
    change deck n (Complex.log (Ray.atPoint ⊤ 0 (x.1.addIndex i).sequence s / c) +
      Complex.log c) = deck j (Ray.logPath (around ⊤ 0) (x.1.addIndex i).sequence s)
    rw [hpt, hn]
    simp only [deck, fullTurn]
    push_cast
    ring
  refine ⟨win (Metric.ball c (r : ℝ)), ballSheet c n,
    ⟨a, b, r, by exact_mod_cast hr0, points_win_ball c _⟩,
    insideCompactly_ball c (fun _ _ => trivial), ?_, ?_, rfl,
    ballSheet_over hc (hrt.le.trans htc) (points_win_ball c _) n, hmark, ?_⟩
  · rw [points_win_ball, hpt]; exact hmem
  · rw [points_win_ball, hpt]
    refine Metric.ball_subset_ball' ?_
    rw [dist_comm, dist_eq_norm]
    linarith
  · have h := hx' n hr0 hrt htc j s
    rw [hSi] at h
    refine h hfj ?_ hmark
    change (strand p x i j).pos s ∈ _
    rw [hpos]
    exact hmem

end IGBlueprint.Lib.N28_2
