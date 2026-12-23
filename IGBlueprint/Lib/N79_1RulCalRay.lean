import IGBlueprint.Lib.N79_1RulCalOff
import IGBlueprint.Lib.N79_1RulMetRay

/-!
# Node 79.1, `CalStep`: the heights of an interior ray along a graph line

`Sees`: each lift of a ray which fits the field has the absolute flow line heights at every time. `Hold … t m`: near the time `t` the angular field has the flow
line heights of the graph line on both sides, with `m` whole turns too many. `ae_ray_hold`: where a graph line runs along a local ray, this holds near each
time with one whole number `m`, and `m` is the difference of the two turns there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet
open IGBlueprint.Lib.N79_1Plane
open IGBlueprint.Lib.N79_1Pos (subarc_eq part_time)
open IGBlueprint.Lib.N79_1 (points_disc)
open IGBlueprint.Lib.N28_4 (Tame)
open IGBlueprint.Lib.N62_8Fin (Banked Carries)
open IGBlueprint.Lib.N66_1Fin (reoff Sided)

variable {q θ : ℝ} {z : ℂ} {F : WPField (sd q).r → PlaneRay} {G : PlaneField}

/-- Each lift which fits the field has the absolute heights at every time. -/
def Sees (F : WPField (sd q).r → PlaneRay) (θ : ℝ) (z : ℂ) (G : PlaneField) : Prop :=
  Nice (ray F θ z G) ∧ ∀ i, Turned F θ z G i → Tame (lay F θ z G i) ∧ ∀ t, Banked q G (lay F θ z G i) t ∧ Sided univ (lay F θ z G i) t

theorem ae_sees (hq : flowing q) (hF : PlaneVersion (sd q) F) (θ : ℝ) (z : ℂ) : ∀ᵐ G ∂plaw (sd q), Sees F θ z G := by
  have hprob := isProb_plaw (good hq)
  have hid : HasLawOn (plaw (sd q)) (id : PlaneField → PlaneField) (Background.plane (sd q).r).law := ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨S, -, hS, hS'⟩ := N28_4Fin.exists_sample (good hq) hF z θ
  have hf : SameField (.plane (sd q).r) q (plaw (sd q)) (fun _ : Unit => z) (fun _ => θ) (id : PlaneField → PlaneField) (fun G _ => S G) :=
    ⟨hq, fits_plane hq, hprob, hid, fun _ => hS⟩
  filter_upwards [ae_ray hq hF θ z, hS', ae_good hq hF θ θ z z, N66_1Fin.ray_seat hf] with G h1 h2 h3 h4
  refine ⟨h1, fun i hi => ⟨h3.tame₁ i hi, fun t => ?_⟩⟩
  have e : S G = ((ray F θ z G).addIndex i).sequence := h2 i hi
  have h5 := (h4 ()).2
  rw [e] at h5
  have h6 : t ∈ (lay F θ z G i).I := by rw [(h3.tame₁ i hi).all]; trivial
  have h7 := (h5 t h6).self_of_nhds
  exact ⟨h7.1, h7.2.up (subset_univ _)⟩

/-- The property does not change when the field moves by whole periods. -/
theorem Sees.shift (hq : flowing q) (h : Sees F θ z G) (n : ℤ) : Sees F θ z (IGBlueprint.shift G (n * (sd q).r)) := by
  have l1 : ∀ i, lay F θ z (IGBlueprint.shift G (n * (sd q).r)) i = lay F θ z G i := fun i => by unfold lay; rw [ray_shift]
  refine ⟨by rw [ray_shift]; exact h.1, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 _ (turned_shift h.1 hi)
  rw [l1]
  have h3 := lay_tame n h1
  refine ⟨h3, fun t => ?_⟩
  have T := lay_twin F θ z G i n t
  obtain ⟨ε, hε, h4⟩ : ∃ ε > 0, ∀ r ∈ Ioo (t - ε) (t + ε), ∀ w ∈ Ioo (t - ε) (t + ε), r < w →
      (lay F θ z G i).arg r w = (lay F θ z G (i - n)).arg r w + fullTurn * n := by
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 T.arg
    refine ⟨ε, hε, fun r hr w hw => h5 (r, w) ?_⟩
    rw [← ball_prod_same, Real.ball_eq_Ioo]; exact ⟨hr, hw⟩
  have hr : (sd q).r = fullTurn * chi q := N29_11Fin.sd_r hq
  have C : Carries q (-((n : ℝ) * (sd q).r)) (points (⊤ : Window)) id (fun _ _ => 0) (lay F θ z G i) (lay F θ z G (i - n)) (Ioo (t - ε) (t + ε)) id := by
    refine ⟨fun r _ => by rw [h3.all]; trivial, fun r _ => by rw [h1.all]; trivial, strictMonoOn_id, continuousOn_id, fun r _ => ⟨trivial, ?_⟩, fun r hr' w hw hrw => ?_⟩
    · show (lay F θ z G (i - n)).pos r = (lay F θ z G i).pos r
      rw [lay_pos h.1, lay_pos h.1]
    · rw [h4 r hr' w hw hrw, hr]
      show (lay F θ z G i).offset + _ + _ = (lay F θ z G i).offset + _
      simp only [id]
      ring
  have hI : Ioo (t - ε) (t + ε) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨banked_ride (U := ⊤) (W := ⊤) (O := ⊤) le_top le_top ?_ C hI (h2 t).1, sided_ride C hI (h2 t).2⟩
  rw [N21_2.restrictField_self, N21_2.restrictField_self, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

/-! ### Along a graph line -/

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {A : Curve} {h : Fld I.window} {t : ℝ} {m n : ℤ}

/-- Near the time `t` the angular field has the flow line heights of the graph line, with `m` whole turns too many. -/
def Hold (p : PairParameters) (I : AnnularCut) (s : Bool) (A : Curve) (h : Fld I.window) (t : ℝ) (m : ℤ) : Prop :=
  ∃ w r, ball w r ⊆ I.openStrip ∧ 2 * r < π ∧ N79_1Cross.ext A t ∈ ball w r ∧
    Banked p.q (I.angularField p h (win (ball w r))) (reoff (full p s 0 A) (-(if s then p.d else 0) - m * (fullTurn * chi p.q))) t

theorem full_pos (t : ℝ) : (full p s 0 A).pos t = N79_1Cross.ext A t := deck_zero _

/-- **The whole number is unique.** -/
theorem Hold.unique (hp : p.good) (hI : I.marked) (h₁ : Hold p I s A h t m) (h₂ : Hold p I s A h t n) (hs : Sided univ (full p s 0 A) t) : m = n := by
  obtain ⟨w, r, a1, a2, a3, a4⟩ := h₁
  obtain ⟨w', r', b1, b2, b3, b4⟩ := h₂
  have hχ : 0 < chi p.q := chi_pos' (show flowing p.q from hp.1)
  set O : Window := win (ball w r ∩ ball w' r') with hO
  have hOp : points O = ball w r ∩ ball w' r' := (isOpen_ball.inter isOpen_ball).interior_eq
  have o₁ : O ≤ win (ball w r) := by change points _ ⊆ points _; rw [hOp, points_disc]; exact inter_subset_left
  have o₂ : O ≤ win (ball w' r') := by change points _ ⊆ points _; rw [hOp, points_disc]; exact inter_subset_right
  have := N79_1RulCal.off_eq o₁ o₂ (by
    rw [angular_restrict hI o₁ (by rw [points_disc]; exact a1) (by rw [points_disc]; exact inj_disc hI a2 a1),
      angular_restrict hI o₂ (by rw [points_disc]; exact b1) (by rw [points_disc]; exact inj_disc hI b2 b1)]) (by rw [full_pos, hOp]; exact ⟨a3, b3⟩) a4 b4 hs
  have h2 : ((m : ℝ) - n) * (fullTurn * chi p.q) = 0 := by linarith
  have h3 : fullTurn * chi p.q ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hχ.ne'
  have h4 : (m : ℝ) = n := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3)
  exact_mod_cast h4

/-- **One graph line along one ray.** -/
theorem ray_hold (hp : p.good) {M : ℝ} {W : ℂ} (g : Graph M A W) {F : WPField (sd p.q).r → PlaneRay} {G : PlaneField} {c z : ℂ} {η : ℝ}
    (hU : ball c η ⊆ I.openStrip) (hη : 2 * η < π) (S : Sees F (AnnularCut.pathAngle p s) z G)
    (he : restrictField (win (ball c η)) G = I.angularField p h (win (ball c η))) {i : ℤ} (hi : Turned F (AnnularCut.pathAngle p s) z G i)
    {a b : ℝ} {f : ℝ → ℝ} (f1 : ContinuousOn f (Ioo a b)) (f2 : StrictMonoOn f (Ioo a b))
    (f3 : ∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z G (f u)) (f4 : ∀ u ∈ Ioo a b, N79_1Cross.ext A u ∈ ball c η)
    (ht : t ∈ Ioo a b) : ∃ m : ℤ, (∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), q.1 < q.2 →
        (full p s 0 A).arg q.1 q.2 = (lay F (AnnularCut.pathAngle p s) z G i).arg (f q.1) (f q.2) + fullTurn * m) ∧
      ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u := by
  obtain ⟨T, hB⟩ := S.2 i hi
  set L := lay F (AnnularCut.pathAngle p s) z G i with hL
  have hf : Tame (full p s 0 A) := line_tame (g.line s 0)
  have hpos : ∀ u ∈ Ioo a b, L.pos (f u) = (full p s 0 A).pos u := fun u hu => by rw [hL, lay_pos S.1, full_pos, f3 u hu]
  obtain ⟨ε, hε, h1⟩ := near_Ioo ht
  obtain ⟨τ, m, h2, h3⟩ := N34_4.twin_of_germ hf T hε (f1.mono h1) (f2.mono h1) fun r hr => hpos r (h1 hr)
  have hτ : Continuous τ := τ.toHomeomorph.continuous
  -- the clock of the germ is the given clock
  obtain ⟨d, hd, -, -, hinj, -⟩ := T.arcs (f t)
  have hN : Icc (f t - d) (f t + d) ∈ 𝓝 (f t) := Icc_mem_nhds (by linarith) (by linarith)
  have hab : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have heq : ∀ᶠ r in 𝓝 t, τ r = f r := by
    have h4 : ∀ᶠ r in 𝓝 t, τ r ∈ Icc (f t - d) (f t + d) := hτ.continuousAt.eventually (by rw [h2]; exact hN)
    have h5 : ∀ᶠ r in 𝓝 t, f r ∈ Icc (f t - d) (f t + d) := (f1.continuousAt hab).eventually hN
    filter_upwards [h4, h5, h3.pos, hab] with r r1 r2 r3 r4
    exact hinj r1 r2 (r3.symm.trans (hpos r r4).symm)
  have harg : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), q.1 < q.2 → (full p s 0 A).arg q.1 q.2 = L.arg (f q.1) (f q.2) + fullTurn * m := by
    filter_upwards [h3.arg, heq.prod_nhds heq] with q q1 q2 hq
    rw [q1 hq, q2.1, q2.2]
  refine ⟨m, harg, ?_⟩
  obtain ⟨ε', hε', h6⟩ := Metric.eventually_nhds_iff_ball.1 harg
  have hI : Ioo (t - ε') (t + ε') ∩ Ioo a b ∈ 𝓝 t := inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) hab
  have hχ : AnnularCut.pathAngle p s * chi p.q = if s then p.d else 0 := by
    have hσ' : chi p.q ≠ 0 := (chi_pos' (show flowing p.q from hp.1)).ne'
    unfold AnnularCut.pathAngle
    split_ifs
    · field_simp
    · ring
  have C : Carries p.q 0 (points (win (ball c η))) id (fun _ _ => 0) (reoff (full p s 0 A) (-(if s then p.d else 0) - m * (fullTurn * chi p.q))) L
      (Ioo (t - ε') (t + ε') ∩ Ioo a b) f := by
    refine ⟨fun r _ => trivial, fun r _ => by rw [T.all]; trivial, f2.mono inter_subset_right, f1.mono inter_subset_right, fun r hr => ⟨?_, hpos r hr.2⟩,
      fun r hr w hw hrw => ?_⟩
    · rw [hpos r hr.2, full_pos, points_disc]; exact f4 r hr.2
    · have h7 := h6 (r, w) (by rw [← ball_prod_same, Real.ball_eq_Ioo]; exact ⟨hr.1, hw.1⟩) hrw
      show -(if s then p.d else 0) - m * (fullTurn * chi p.q) + 0 + chi p.q * (full p s 0 A).arg r w =
        -AnnularCut.pathAngle p s * chi p.q - ((0 : ℤ) : ℝ) * (sd p.q).r + chi p.q * (L.arg (f r) (f w) + 0)
      dsimp only at h7
      rw [h7, neg_mul, hχ]; push_cast; ring
  filter_upwards [eventually_mem_nhds_iff.2 hI] with u hu
  have hu' := mem_of_mem_nhds hu
  refine ⟨⟨c, η, hU, hη, f4 u hu'.2, banked_ride (U := win (ball c η)) (W := ⊤) (O := win (ball c η)) le_top le_rfl ?_ C hu (hB _).1⟩, ?_⟩
  · rw [N21_2Fin.shift_zero, N21_2.restrictField_self]; exact he
  · obtain ⟨σ, r, Φ, Λ, α, ρ, S', hS'⟩ := sided_ride C hu (hB _).2
    exact ⟨σ, r, Φ, Λ, α, ρ, N66_1Fin.reoff_chart S' (full p s 0 A).offset, hS'⟩

end IGBlueprint.Lib.N79_1RulCal
