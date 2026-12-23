import IGBlueprint.Lib.N62_6FinSte
import IGBlueprint.Lib.N62_6FinHld
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 62.6: the receiver at the wall

`exists_wall`: at a point `y < 0` of the frame, whose image lies on a piece of an older passage `P`, the frame map gives a receiver of 62.8 for the stage of a line of the
frame, with `P` as the wall. `wall_goes`: so 62.8 carries this line through its contact with the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N65_1Fin (points_hv hv_le)

variable {k φ : ℝ} {Ψ : SphereMap} {F : ℂ → ℂ} {A : ℂ → ℝ} {O : Set ℂ} {g h : HField}

/-- The rim is the closed half disc. -/
theorem rim_pts {R : Receiver} {p : Sph} (hp : p ∈ R.rim) : ∃ z : ℂ, 0 ≤ z.im ∧ ‖z - R.center‖ ≤ R.radius ∧ p = pt z := by
  have hc : IsCompact ({z : ℂ | 0 ≤ z.im} ∩ closedBall (R.center : ℂ) R.radius) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have h1 : R.rim ⊆ pt '' ({z : ℂ | 0 ≤ z.im} ∩ closedBall (R.center : ℂ) R.radius) := by
    refine closure_minimal ?_ (hc.image OnePoint.continuous_coe).isClosed
    rintro _ ⟨z, hz, rfl⟩
    rw [N62_8Fin.cap_points] at hz
    exact ⟨z, ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), ball_subset_closedBall hz.2⟩, rfl⟩
  obtain ⟨z, ⟨h2, h3⟩, rfl⟩ := h1 hp
  exact ⟨z, h2, by rwa [← dist_eq_norm], rfl⟩

/-- The left weight of a line of the two-step data beyond the step. -/
theorem two_left (hk : 0 < k) (l r ξ : ℝ) {x : ℝ} (hx : x < 0) (hxξ : x + ξ < 0) :
    ((two l r).word k ξ φ).cum .left |x| = -(l + φ * chi k) / lam k - 1 := by
  have h1 := N5_2Fin.cum_left_lim hk (two_valid l r) ξ φ (abs_nonneg x)
  rw [abs_of_neg hx, neg_neg, two_limL, ite_eq_left hxξ.le] at h1
  rw [abs_of_neg hx]
  have hla := (N9_5Fin.lam_pos hk).ne'
  field_simp
  linarith

/-- The receiver at the wall point `y`. -/
def rcvW (Ψ : SphereMap) (A : ℂ → ℝ) (ξ y δ : ℝ) : Receiver := ⟨y - ξ, δ, .left, Ψ ∘ translate (ξ:ℂ), fun z => A (z + ξ)⟩

/-- **The receiver at the wall.** -/
theorem exists_wall (hk : 0 < k) (Fr : Frame k Ψ F A O .right g h) {ξ y l r : ℝ} (hξ : 0 < ξ) (hy : (y:ℂ) ∈ O) (hy0 : y < 0) (hl : l + φ * chi k < lam k) {P : Passage}
    (hb : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ u ∈ P.I, ∃ v ∈ P.I, u < v ∧ Icc u v ⊆ P.I ∧ InjOn P.pos (Icc u v) ∧
      Curve.ofFun (fun s : ℝ => Ψ (realPt (y + δ - 2 * δ * s))) = P.piece u v) (X : Stage) :
    ∃ δ > 0, ∃ q, -2 < q ∧ (rcvW Ψ A ξ y δ).meets P ((two l r).word k ξ φ) q ∧
      (rcvW Ψ A ξ y δ).transports k φ h (heldOf ((two l r).word k ξ φ) X (mvf k ξ φ g)) := by
  have hla := N9_5Fin.lam_pos hk
  obtain ⟨δ₀, hδ₀, hb⟩ := hb
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 Fr.op _ hy
  set δ := min (δ₀ / 2) (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hδ2 : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  have hsub : ∀ z : ℂ, ‖z - (y:ℂ)‖ ≤ δ → z ∈ O := fun z hz => hεO (by rw [mem_ball, dist_eq_norm]; exact hz.trans_lt hδ2)
  have hyδ : y + δ < 0 := by
    by_contra hn
    have h1 : δ < -y ∨ -y ≤ δ := lt_or_ge _ _
    have h2 : -y ≤ δ := by linarith [not_lt.1 hn]
    exact Fr.off (hsub 0 (by rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hy0]; exact h2))
  set R := rcvW Ψ A ξ y δ with hR
  have hc : R.center = y - ξ := rfl
  have hr : R.radius = δ := rfl
  -- the rim is moved into the frame
  have hrim : ∀ p ∈ R.rim, ∃ z : ℂ, 0 ≤ z.im ∧ z + ξ ∈ {z : ℂ | 0 ≤ z.im} ∩ O ∧ p = pt z := fun p hp => by
    obtain ⟨z, h1, h2, rfl⟩ := rim_pts hp
    refine ⟨z, h1, ⟨by simpa using h1, hsub _ ?_⟩, rfl⟩
    rw [hc, hr] at h2
    rwa [show z + (ξ:ℂ) - y = z - ((y - ξ : ℝ) : ℂ) by push_cast; ring]
  have hF : ∀ z : ℂ, 0 ≤ z.im → z + ξ ∈ O → R.F (pt z) = pt (F (z + ξ)) := fun z h1 h2 => Fr.val _ h2 (by simpa using h1)
  have hshut : MapsTo (translate (ξ:ℂ)) R.rim (shut O) := fun p hp => by
    obtain ⟨z, h1, h2, rfl⟩ := hrim p hp
    exact ⟨_, h2, rfl⟩
  obtain ⟨s1, s2, -⟩ := Fr.sphere
  -- the cap
  set W : Window := R.cap with hW
  have hWp : points W = H ∩ ball ((y - ξ : ℝ) : ℂ) δ := N62_8Fin.cap_points R
  have hWO : MapsTo (fun z : ℂ => z + (ξ:ℂ)) (points W) (H ∩ O) := fun z hz => by
    rw [hWp] at hz
    refine ⟨(N27_3K4.add_mem ξ).2 hz.1, hsub _ ?_⟩
    have := hz.2; rw [mem_ball, dist_eq_norm] at this
    rw [show z + (ξ:ℂ) - y = z - ((y - ξ : ℝ) : ℂ) by push_cast; ring]; exact this.le
  have hWH : points W ⊆ H := by rw [hWp]; exact inter_subset_left
  have hjd : Differentiable ℂ fun z : ℂ => z + (ξ:ℂ) := by fun_prop
  have hji : InjOn (fun z : ℂ => z + (ξ:ℂ)) (points W) := fun _ _ _ _ e => add_right_cancel e
  have hloc : EqOn (localCoord R.F) (fun z => F (z + ξ)) (points W) := fun z hz => by
    show value (R.F (pt z)) = _
    rw [hF z (le_of_lt (hWH hz)) (hWO hz).2]; rfl
  have hdc : DifferentiableOn ℂ (fun z => F (z + ξ)) (points W) := Fr.hol.comp hjd.differentiableOn hWO
  have hop : points (win (H ∩ O)) = H ∩ O := points_hv Fr.op
  refine ⟨δ, hδ0, -(l + φ * chi k) / lam k - 1, ?_, ⟨hδ0, ⟨isOpen_Ioo, isConnected_Ioo (by rw [hc, hr]; linarith), fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_, ?_, ⟨?_, fun z hz => ?_⟩, ?_⟩, ?_, ?_⟩
  · have h1 : -1 < -(l + φ * chi k) / lam k := by rw [lt_div_iff₀ hla]; linarith
    linarith
  · have h1 : x < y - ξ + δ := hx.2
    show 0 < Side.left.sign * x
    show 0 < (-1:ℝ) * x
    linarith
  · have h1 : x < y - ξ + δ := hx.2
    exact two_left hk l r ξ (by linarith) (by linarith)
  · exact s1.comp (N5_2.continuous_translate _).continuousOn hshut
  · exact s2.comp (N5_2L.translate_injective _).injOn hshut
  · exact hdc.congr hloc
  · exact Fr.lift.1.comp hjd.continuous.continuousOn hWO
  · have h1 : localCoord R.F =ᶠ[𝓝 z] fun z => F (z + ξ) := by filter_upwards [W.isOpen.mem_nhds hz] with u hu using hloc hu
    rw [h1.deriv_eq, deriv_comp_add_const]
    exact Fr.lift.2 _ (hWO hz)
  · obtain ⟨u, hu, v, hv, huv, hI, hi, e⟩ := hb δ ⟨hδ0, hδ1⟩
    refine ⟨u, hu, v, hv, huv, hI, hi, ?_⟩
    rw [← e]
    have hm : ∀ s ∈ Icc (0:ℝ) 1, translate (ξ:ℂ) (realPt ((R.center - R.s.sign * R.radius) + s * (R.center + R.s.sign * R.radius - (R.center - R.s.sign * R.radius)))) =
        realPt (y + δ - 2 * δ * s) := fun s _ => by
      rw [trn_real]; congr 1
      show ξ + ((y - ξ - -1 * δ) + s * (y - ξ + -1 * δ - (y - ξ - -1 * δ))) = _
      ring
    have hmF : ∀ s ∈ Icc (0:ℝ) 1, R.F (realPt ((R.center - R.s.sign * R.radius) + s * (R.center + R.s.sign * R.radius - (R.center - R.s.sign * R.radius)))) =
        Ψ (realPt (y + δ - 2 * δ * s)) := fun s hs => by
      show Ψ (translate (ξ:ℂ) _) = _
      rw [hm s hs]
    have hcr : Continuous fun s : ℝ => realPt ((R.center - R.s.sign * R.radius) + s * (R.center + R.s.sign * R.radius - (R.center - R.s.sign * R.radius))) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have hcl : ContinuousOn (fun s : ℝ => Ψ (realPt (y + δ - 2 * δ * s))) (Icc 0 1) := by
      refine s1.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn fun s hs => ⟨((y + δ - 2 * δ * s : ℝ) : ℂ), ⟨(Complex.ofReal_im _).ge, hsub _ ?_⟩, rfl⟩
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
    show (Curve.ofFun _).map R.F = _
    rw [N62_7Fin.map_ofFun hcr.continuousOn (hcl.congr hmF)]
    exact N1_2.ofFun_congr hmF
  · intro p hp
    obtain ⟨z, h1, h2, rfl⟩ := hrim p hp
    rw [hF z h1 h2.2]
    refine ⟨F (z + ξ), ?_, rfl⟩
    show 0 < (F (z + ξ)).im
    rcases (show 0 ≤ z.im from h1).eq_or_lt with h3 | h3
    · obtain ⟨z', h4, h5, h6⟩ := rim_pts hp
      obtain rfl : z = z' := OnePoint.coe_injective h6
      have e : z + (ξ:ℂ) = ((z.re + ξ : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h3])
      rw [e]
      refine Fr.bank _ (e ▸ h2.2) ?_
      rw [hc, hr] at h5
      have h7 := (Complex.abs_re_le_norm _).trans h5
      rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h7
      show (1:ℝ) * (z.re + ξ) < 0
      linarith [h7.2]
    · exact Fr.up _ h2.2 (by simpa using h3)
  · show restrictField W (mvf k ξ φ g) = coordField W (localCoord R.F) R.arg (chi k) (shift h (φ * chi k))
    have hmv : MapsTo (fun z : ℂ => z + (ξ:ℂ)) (points hWin) (points hWin) := fun z hz => (N27_3K4.add_mem ξ).2 hz
    have hWO' : MapsTo (fun z : ℂ => z + (ξ:ℂ)) (points W) (points (win (H ∩ O))) := by rw [hop]; exact hWO
    have hcA : ContinuousOn (fun w => -chi k * A (w + ξ)) (points W) := continuousOn_const.mul (Fr.lift.1.comp hjd.continuous.continuousOn hWO)
    have hWi : InjOn (localCoord R.F) (points W) := (Fr.inj'.comp hji hWO).congr hloc.symm
    have hWm : MapsTo (localCoord R.F) (points W) (points hWin) := fun z hz => by rw [hloc hz]; exact Fr.maps (hWO hz)
    have e1 : restrictField W (mvf k ξ φ g) = pullAdd W (fun z => F (z + ξ)) (fun w => -chi k * A (w + ξ) + φ * chi k) h := by
      unfold mvf
      rw [N27_5FinHR.restrict_pull (U := hWin) (A := W) (B := hWin) hWH hjd.differentiableOn (fun _ _ _ _ e => add_right_cancel e) hmv continuousOn_const,
        N37_4Fin.pull_restrict hjd.differentiableOn hji continuousOn_const (hv_le Fr.op) hWO', Fr.field,
        N4_6FieldCompose.pullAdd_comp (U := hWin) (V := win (H ∩ O)) (W := W) (by rw [hop]; exact Fr.hol) (by rw [hop]; exact Fr.inj')
          (by rw [hop]; exact Fr.maps) (by rw [hop]; exact Fr.cor) hjd.differentiableOn hji hWO' continuousOn_const]
      rfl
    rw [e1]
    unfold coordField
    rw [N21_2Fin.pullAdd_shift (U := hWin) (V := W) (g := fun w => -chi k * A (w + ξ) + φ * chi k) (hdc.congr hloc) hWi hWm (hcA.add continuousOn_const) (φ * chi k) (φ * chi k)
      (fun z _ => by show -chi k * A (z + ξ) = _; ring), sub_self, N25_2Pin.shift_zero]
    exact N4_6FieldRead.pullAdd_congr_on _ (fun z hz => (hloc hz).symm) fun z _ => rfl

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin in
/-- What 62.8 says about one sample `h`, one older passage `P`, and all good stages. -/
def Held (E : Set (Word × (Stage × HField))) (k φ : ℝ) (d : Steps) (d₀ : ℕ → ℂ) (h : HField) (P : Passage) : Prop :=
  ∀ j, ∀ p ∈ E, ∀ r : Receiver, ∀ q, -2 < q → r.meets P p.1 q → r.transports k φ h (heldOf p.1 p.2.1 p.2.2) →
    ∀ t ∈ Ioo (0 : ℝ) 1, p.2.1.path.run t ∈ realPt '' r.base → ∀ u ∈ (Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ).I,
      (Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ).localArc u →
        r.F (p.2.1.path.run t) = pt ((Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ).pos u) →
          r.continues p.2.1.path (Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ) t u

/-- **The line goes on at the wall.** -/
theorem wall_goes (hk : 0 < k) (Fr : Frame k Ψ F A O .right g h) {ξ y l r : ℝ} (hξ : 0 < ξ) (hy : (y:ℂ) ∈ O) (hy0 : y < 0) (hl : l + φ * chi k < lam k) {P : Passage}
    (hb : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ u ∈ P.I, ∃ v ∈ P.I, u < v ∧ Icc u v ⊆ P.I ∧ InjOn P.pos (Icc u v) ∧
      Curve.ofFun (fun s : ℝ => Ψ (realPt (y + δ - 2 * δ * s))) = P.piece u v) {E : Set (Word × (Stage × HField))} {d : Steps} {d₀ : ℕ → ℂ} (hE : Held E k φ d d₀ h P)
    {X : Stage} {L : Curve} (hX : ((two l r).word k ξ φ, (X, mvf k ξ φ g)) ∈ E) (hc : Good X.path) (R : Rider k φ d d₀ h L) (hd : ∀ i, d₀ i ∈ H)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hin : ∀ r ∈ Icc 0 s, translate (ξ:ℂ) (X.path.run r) ∈ shut O) (hsy : translate (ξ:ℂ) (X.path.run s) = realPt y) :
    Goon (img Ψ ξ X.path) L s := by
  obtain ⟨δ, hδ, q, hq, h1, h2⟩ := exists_wall (r := r) hk Fr hξ hy hy0 hl hb X
  have hsy' : X.path.run s = realPt (y - ξ) := by rw [← trn_real', ← hsy, trn_back]
  refine goon_wall Fr hc R hd hs hin hy (by show (1:ℝ) * y < 0; linarith) hsy (r := rcvW Ψ A ξ y δ) hδ rfl (fun p _ => rfl) h1.2.2.1 h1.2.2.2.1 fun j u hu hlo he => ?_
  exact hE j _ hX _ q hq h1 h2 s hs ⟨y - ξ, ⟨by show y - ξ - δ < y - ξ; linarith, by show y - ξ < y - ξ + δ; linarith⟩, hsy'.symm⟩ u hu hlo he

end IGBlueprint.Lib.N62_6Fin
