import IGBlueprint.Lib.N79_1RulRpkDet
import IGBlueprint.Lib.N79_1RulLocTop
import IGBlueprint.Lib.N79_1RulHldEnd

/-!
# `PickStep` from `NearLines`

At a time `t₁ < t` close to `t` the line follows a ray from a rational point `z` in a tiny disc which does not contain the point at time `t`.
The ray from the same `z` in a disc around that point is the ray of `PickStep` (`ae_two`, `along_of`). It cannot touch the line at `t` before
the merging, also for `q > 8/3`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Clo IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Pos (ApartRays ae_apart)

attribute [-instance] curveTopology

/-- A rational point. -/
def rp (x y : ℚ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

variable {p : PairParameters} {I : AnnularCut}

/-- The ray with the data `(c, z, δ, η, ε)`. -/
def lr (p : PairParameters) (I : AnnularCut) (s : Bool) (c z : ℂ) (δ η ε : ℚ) (h : Fld I.window) : Curve :=
  I.localRay p s (win (ball c (δ:ℝ))) (win (ball c (η:ℝ))) (win (ball c (ε:ℝ))) z h

/-- The conditions on the data of a ray. -/
def Ok (I : AnnularCut) (c z : ℂ) (δ η ε : ℚ) : Prop :=
  z ∈ ball c (δ:ℝ) ∧ (δ:ℝ) < η ∧ (η:ℝ) < ε ∧ 2 * (ε:ℝ) < π ∧ ball c (ε:ℝ) ⊆ I.openStrip

theorem ae_all_two (hp : p.good) (hI : I.marked) (s : Bool) : ∀ᵐ h ∂I.gaussian p, ∀ (x y x' y' u v δ η ε δ' η' ε' : ℚ),
    Ok I (rp x y) (rp u v) δ η ε → Ok I (rp x' y') (rp u v) δ' η' ε' → ball (rp x' y') (ε':ℝ) ⊆ ball (rp x y) (δ:ℝ) →
      Two (rp x y) (rp x' y') δ δ' (lr p I s (rp x y) (rp u v) δ η ε h) (lr p I s (rp x' y') (rp u v) δ' η' ε' h) := by
  simp only [ae_all_iff]
  intro x y x' y' u v δ η ε δ' η' ε' a b hs
  exact ae_two hp hI s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 b.1 b.2.1 b.2.2.1 hs

theorem ae_all_apart (hp : p.good) (hI : I.marked) (s : Bool) : ∀ᵐ h ∂I.gaussian p, ∀ (x y u v x' y' u' v' δ η ε δ' η' ε' : ℚ),
    Ok I (rp x y) (rp u v) δ η ε → Ok I (rp x' y') (rp u' v') δ' η' ε' →
      ApartRays (lr p I s (rp x y) (rp u v) δ η ε h) (lr p I s (rp x' y') (rp u' v') δ' η' ε' h) := by
  simp only [ae_all_iff]
  intro x y u v x' y' u' v' δ η ε δ' η' ε' a b
  exact ae_apart hp hI s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2

theorem sub_strip {c : ℂ} {ε : ℝ} (h : onSphere (win (ball c ε)) ⊆ I.strip) : ball c ε ⊆ I.openStrip := fun w hw => by
  obtain ⟨w', h1, h2⟩ := h (mem_image_of_mem pt (by rw [N79_1.points_disc]; exact hw))
  rw [← OnePoint.coe_injective h2]; exact h1

/-- A piece of a ray with rational data near a time, in a given neighborhood. -/
theorem near_ok {h : Fld I.window} {s : Bool} {A : Curve} (hF : FollowsNear p I h s A) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hst : A.run t ∈ I.strip)
    {N : Set ℂ} (hN : N ∈ 𝓝 (value (A.run t))) : ∃ (x y u v δ η ε : ℚ) (a b : ℝ), Ok I (rp x y) (rp u v) δ η ε ∧ ball (rp x y) (ε:ℝ) ⊆ N ∧
      0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ (A.part a b).subarc (lr p I s (rp x y) (rp u v) δ η ε h) := by
  obtain ⟨c, z, δ, η, ε, a, b, ⟨x, y, rfl⟩, ⟨u, v, rfl⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hF.1 t ht hst N hN
  rw [N79_1.points_disc] at h6
  exact ⟨x, y, u, v, δ, η, ε, a, b, ⟨h6, by exact_mod_cast h3, by exact_mod_cast h4, h5, sub_strip h7⟩, h8, h9, h10, h11, h12, h13⟩

/-- **One field.** -/
theorem pick_one {h : Fld I.window} {s : Bool} {A : Curve} (hG : I.graphAt p h s A) (hF : FollowsNear p I h s A)
    (H1 : ∀ (x y x' y' u v δ η ε δ' η' ε' : ℚ),
      Ok I (rp x y) (rp u v) δ η ε → Ok I (rp x' y') (rp u v) δ' η' ε' → ball (rp x' y') (ε':ℝ) ⊆ ball (rp x y) (δ:ℝ) →
        Two (rp x y) (rp x' y') δ δ' (lr p I s (rp x y) (rp u v) δ η ε h) (lr p I s (rp x' y') (rp u v) δ' η' ε' h))
    (H2 : ∀ (x y u v x' y' u' v' δ η ε δ' η' ε' : ℚ), Ok I (rp x y) (rp u v) δ η ε → Ok I (rp x' y') (rp u' v') δ' η' ε' →
      ApartRays (lr p I s (rp x y) (rp u v) δ η ε h) (lr p I s (rp x' y') (rp u' v') δ' η' ε' h))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hst : A.run t ∈ I.strip) :
    ∃ D : Data, D.ok I ∧ ∃ (u v : ℝ) (τ : ℝ → ℝ), 0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ 1 ∧ Along I A (D.ray p I s h) u v τ := by
  have hA := hG.1
  have hAc := N17_2Window.continuous_run A
  obtain ⟨w, hw, ew⟩ := id hst
  have hw : w ∈ I.openStrip := hw
  -- the large disc
  obtain ⟨c, δ, η, ε, ⟨x, y, rfl⟩, b2, b3, b4, b5⟩ := N79_1Pos.exists_disc (D := I.openStrip ∩ ball w 1)
    (((isOpen_Ioo.preimage Complex.continuous_re : IsOpen I.openStrip)).inter isOpen_ball) ⟨hw, mem_ball_self one_pos⟩
  change w ∈ ball (rp x y) (δ:ℝ) at b2
  change closedBall (rp x y) (ε:ℝ) ⊆ _ at b5
  have hδε : (δ:ℝ) < ε := b3.trans b4
  have hε0 : (0:ℝ) < ε := (pos_of_mem_ball b2).trans hδε
  have hsmall : 2 * (ε:ℝ) < π := by
    have hm : ∀ s : ℝ, |s| ≤ ε → rp x y + (s:ℂ) ∈ ball w 1 := fun s hs => (b5 (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real]; exact hs)).2
    have m1 := mem_ball.1 (hm ε (abs_of_pos hε0).le)
    have m2 := mem_ball.1 (hm (-ε) (by rw [abs_neg, abs_of_pos hε0]))
    have m3 := dist_triangle_right (rp x y + ((ε:ℝ):ℂ)) (rp x y + ((-(ε:ℝ) : ℝ):ℂ)) w
    rw [dist_add_left, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at m3
    linarith [Real.pi_gt_three]
  have hU : closedBall (rp x y) (ε:ℝ) ⊆ I.openStrip := b5.trans inter_subset_left
  have hUδ : closedBall (rp x y) (δ:ℝ) ⊆ I.openStrip := (closedBall_subset_closedBall hδε.le).trans hU
  have hstrip : ∀ {q : Sph}, q ∈ pt '' ball (rp x y) (δ:ℝ) → q ∈ I.strip := fun hq =>
    image_mono (ball_subset_closedBall.trans hUδ) hq
  -- an earlier time
  obtain ⟨d, hd, hdt⟩ := Metric.eventually_nhds_iff.1 (hAc.continuousAt.eventually ((isOpen_pt isOpen_ball).mem_nhds
    (show A.run t ∈ pt '' ball (rp x y) (δ:ℝ) from ⟨w, b2, ew⟩)))
  obtain ⟨t₁, g1, g2⟩ := exists_between (max_lt ht.1 (show t - d < t by linarith))
  have ht₁ : t₁ ∈ Ioo (0:ℝ) 1 := ⟨(le_max_left _ _).trans_lt g1, g2.trans ht.2⟩
  have hnear : ∀ s ∈ Icc t₁ t, A.run s ∈ pt '' ball (rp x y) (δ:ℝ) := fun s hs => hdt (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, le_max_right 0 (t - d)])
  obtain ⟨w₁, hw₁, ew₁⟩ := hnear t₁ ⟨le_rfl, g2.le⟩
  have hne : w₁ ≠ w := fun e => g2.ne (hA ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (by rw [← ew₁, ← ew, e]))
  -- the small disc
  obtain ⟨x', y', u, v, δ', η', ε', a, b, k1, k2, k3, k4, k5, k6, k7⟩ := near_ok hF ht₁ (hstrip ⟨w₁, hw₁, ew₁⟩)
    (N := ball (rp x y) (δ:ℝ) ∩ {w}ᶜ) (by rw [← ew₁]; exact (isOpen_ball.inter isOpen_compl_singleton).mem_nhds ⟨hw₁, hne⟩)
  have k2' : ball (rp x' y') (ε':ℝ) ⊆ ball (rp x y) (δ:ℝ) := k2.trans inter_subset_left
  have hcl : closedBall (rp x' y') (δ':ℝ) ⊆ ball (rp x' y') (ε':ℝ) := closedBall_subset_ball (k1.2.1.trans k1.2.2.1)
  have ok : Ok I (rp x y) (rp u v) δ η ε :=
    ⟨k2' (ball_subset_ball (k1.2.1.trans k1.2.2.1).le k1.1), b3, b4, hsmall, ball_subset_closedBall.trans hU⟩
  have hT := H1 x y x' y' u v δ η ε δ' η' ε' ok k1 k2'
  have hsm := trace_closed hT.2.2.2.1
  refine ⟨((x, y), (u, v), δ, η, ε), ⟨b3, b4, hsmall, ok.1, ok.2.2.2.2⟩, ?_⟩
  refine along_of (c := rp x y) (c' := rp x' y') (δ := δ) (δ' := δ') hA ?_ (by linarith) hUδ hT (hcl.trans k2') k3.le (k4.trans k5) k6.le k7
    (k4.trans g2) ht.2 (fun s hs => ?_) ?_ fun s hs hsb => ?_
  · rintro hq
    obtain ⟨z, hz, e⟩ := hstrip hq
    obtain ⟨z', hz', e'⟩ := hG.2.2.1
    have h1 : z = z' := OnePoint.coe_injective (e.trans e'.symm)
    have h2 : z.re < I.modulus := hz.2
    have h3 : z'.re = I.modulus := hz'
    rw [h1, h3] at h2
    exact lt_irrefl _ h2
  · rcases le_total t₁ s with h1 | h1
    · exact hnear s ⟨h1, hs.2⟩
    · obtain ⟨p₁, hp₁, q₁, hq₁, e⟩ := k7
      have h2 : A.run s ∈ (A.part a b).trace := by
        rw [N15_1.trace_part A k3.le (k4.trans k5).le k6.le]; exact ⟨s, ⟨hs.1, h1.trans k5.le⟩, rfl⟩
      rw [← e, N15_1.trace_part _ hp₁.1 hq₁.1 hq₁.2] at h2
      obtain ⟨r, hr, e2⟩ := h2
      rw [← e2]
      exact image_mono (hcl.trans k2') (hsm r ⟨hp₁.1.trans hr.1, hr.2.trans hq₁.2⟩)
  · rintro ⟨z, hz, e⟩
    have h1 : z = w := OnePoint.coe_injective (e.trans ew.symm)
    exact (k2 (hcl hz)).2 h1
  · obtain ⟨x₂, y₂, u₂, v₂, δ₂, η₂, ε₂, a₂, b₂, l1, -, l3, l4, l5, l6, l7⟩ := near_ok hF hs (hstrip hsb) univ_mem
    exact ⟨a₂, b₂, _, l3.le, l4, l5, l6.le, l7, H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ l1 ok⟩

/-- **`PickStep` from `NearLines`.** -/
theorem pickStep_of (h : Loc.NearLines) : PickStep := by
  intro p hp hL I hI hs _ second
  filter_upwards [N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI (!second)),
    ae_restrict_of_ae (Loc.nearGraphs_of h p I hp hL hI hs), ae_restrict_of_ae (ae_all_two hp hI (!second)),
    ae_restrict_of_ae (ae_all_apart hp hI (!second))] with g h1 h2 h3 h4 _ t ht hst
  exact pick_one h1 (h2 _ _ h1) h3 h4 ht hst

end IGBlueprint.Lib.N79_1Rul.Rpk

example (h : IGBlueprint.Lib.N79_1Rul.Loc.NearLines) : IGBlueprint.Lib.N79_1Rul.Ray.PickStep := IGBlueprint.Lib.N79_1Rul.Rpk.pickStep_of h
#print axioms IGBlueprint.Lib.N79_1Rul.Rpk.pickStep_of
