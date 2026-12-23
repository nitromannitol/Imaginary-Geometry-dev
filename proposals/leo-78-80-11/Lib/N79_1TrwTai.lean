import IGBlueprint.Lib.N79_1TrwSml
import IGBlueprint.Lib.N79_1FedTaiEnd
import IGBlueprint.Lib.N79_1FedSnfRdr

/-!
# Second line of node 79.1: the arc before a contact is the end of a ray of the half-plane

`tailAt_of`: `N79_1Fed.TailStep` for the second line, from `DiskFollowAt true`. The half-plane field has the steps `stp p I c ε`, the data of the edge plus `p.d`, and gives in
the half disc the field of the edge plus `p.d`. So the rays of the angle `pathAngle p true` are its rays of the angle 0, and the path has its heights with the offset 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N28_2Fin (Fine Co neg Fol LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N62_8Fin (Banked Carries banked_carry)
open IGBlueprint.Lib.N66_1Fin (reoff)
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half E)
open IGBlueprint.Lib.N79_1RulCal (Hold full_pos)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N79_1FedSnf (stp stp_valid shift_neg meas_shift)

variable {p : PairParameters} {I : AnnularCut}

/-- **The heights of the second line in the half disc**, for a field with the constant `p.d`. -/
theorem hold_bankedS {c ε : ℝ} (hI : I.marked) (hε : 2 * ε < min π I.modulus) {h : Fld I.window} {G : HField}
    (hG : restrictField (halfDisc c ε) G = shift (I.edgeField p h c ε) p.d) {A : Curve} {r : ℝ} (hA : Continuous (N79_1Cross.ext A)) (hH : Hold p I true A h r 0)
    (hin : N79_1Cross.ext A r ∈ stripHalf c ε) : Banked p.q G (halfPass A) r := by
  obtain ⟨w, ρ, b1, b2, b3, b4⟩ := hH
  set v₀ := N79_1Cross.ext A r with hv₀
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (isOpen_stripHalf c ε)) v₀ ⟨b3, hin⟩
  have hb1 : ball v₀ η ⊆ ball w ρ := fun x hx => (hb hx).1
  have hb2 : ball v₀ η ⊆ stripHalf c ε := fun x hx => (hb hx).2
  have hpt : points (win (ball v₀ η)) = ball v₀ η := N79_1.points_disc _ _
  have hpt' : points (win (ball w ρ)) = ball w ρ := N79_1.points_disc _ _
  have hle : win (ball v₀ η) ≤ win (ball w ρ) := by
    change points _ ⊆ points _
    rw [hpt, hpt']; exact hb1
  have hhalf : MapsTo (fun v => Complex.I * v) (points (win (ball v₀ η))) (points (halfDisc c ε)) := fun v hv => maps_half (hb2 (hpt ▸ hv))
  have hpair : PairLift (points (win (ball v₀ η))) (fun v => Complex.I * v) fun _ _ => π / 2 := by
    refine ⟨continuousOn_const, fun z _ z' _ hz => ⟨?_, rfl⟩⟩
    have h1 : (Complex.I * z' - Complex.I * z) / (z' - z) = Complex.I := by
      rw [← mul_sub, mul_div_assoc, div_self (sub_ne_zero.2 (Ne.symm hz)), mul_one]
    rw [h1]
    have h2 : ArgOf Complex.I.arg Complex.I := N27_1Fin.argOf_arg Complex.I_ne_zero
    rwa [Complex.arg_I] at h2
  set J : Set ℝ := N79_1Cross.ext A ⁻¹' ball v₀ η with hJ
  have hJr : J ∈ 𝓝 r := hA.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hη))
  have C : Carries p.q (-p.d) (points (win (ball v₀ η))) (fun v => Complex.I * v) (fun _ _ => π / 2) (halfPass A)
      (reoff (full p true 0 A) (-(if true then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q))) J id := by
    refine ⟨fun t _ => trivial, fun t _ => trivial, strictMonoOn_id, continuousOn_id, fun t ht => ⟨?_, ?_⟩, fun t _ t' _ _ => ?_⟩
    · show (full p true 0 A).pos t ∈ _
      rw [full_pos, hpt]; exact ht
    · show Complex.I * (full p true 0 A).pos t = _
      rw [full_pos]; rfl
    · show (0 : ℝ) + -p.d + chi p.q * (logSecants univ (N79_1Cross.ext A) t t' + π / 2) =
        (-(if true then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q)) + chi p.q * (logSecants univ (N79_1Cross.ext A) t t' + π / 2)
      simp
  refine banked_carry (W := win (ball w ρ)) (h' := I.angularField p h (win (ball w ρ))) (β := fun _ => π / 2) hle (by fun_prop) (mul_inj _)
    (hhalf.mono_right (N79_1Clo.halfDisc_le c ε)) continuousOn_const hpair (fun _ _ => tendsto_const_nhds) ?_ C hJr rfl b4
  have hG' : pullAdd (win (ball v₀ η)) (fun v => Complex.I * v) (turnA p) G =
      shift (I.angularField p h (win (ball v₀ η))) p.d := by
    rw [← N27_5.pullAdd_restrict_left (N79_1Clo.halfDisc_le c ε) (by fun_prop) (mul_inj _) hhalf (turnA_cont p _), hG,
      pull_shift (by fun_prop) (mul_inj _) hhalf (turnA_cont p _), turn_edge hI hε hb2]
  have hG2 : coordField (win (ball v₀ η)) (fun v => Complex.I * v) (fun _ => π / 2) (chi p.q) G =
      pullAdd (win (ball v₀ η)) (fun v => Complex.I * v) (turnA p) G := by
    unfold coordField
    refine N4_6FieldRead.pullAdd_congr_on _ (fun v _ => rfl) (fun v _ => ?_)
    simp only [turnA]; ring
  rw [N79_1RulMet.angular_restrict hI hle (by rw [hpt']; exact b1) (by rw [hpt']; exact N79_1RulMet.inj_disc hI b2 b1), hG2, hG', shift_neg]

/-- **The ray of the second line**, read from the field of the edge plus `p.d`. -/
theorem rayIn_edgeS {c ε : ℝ} (hp : p.good) (hI : I.marked) (hε : 2 * ε < min π I.modulus) {c₁ z : ℂ} {δ η ε₁ : ℝ} (hb : ball c₁ η ⊆ stripHalf c ε)
    (h : Fld I.window) : rayIn p c₁ z δ η ε₁ (shift (I.edgeField p h c ε) p.d) =
      I.localRay p true (win (ball c₁ δ)) (win (ball c₁ η)) (win (ball c₁ ε₁)) z h := by
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  have hm : MapsTo (fun w => w + z) (points (around (win (ball c₁ η)) z)) (points (win (ball c₁ η))) := by
    rw [N79_1.around_disc, N79_1.points_disc, N79_1.points_disc]
    intro v hv
    rw [mem_ball, dist_eq_norm] at hv ⊢
    rwa [show v + z - c₁ = v - (c₁ - z) by ring]
  unfold rayIn localRay
  rw [pull_shift (by fun_prop) (mul_inj _) (fun v hv => maps_half (hb (hpt ▸ hv))) (turnA_cont p _), turn_edge hI hε hb, N29_12Fin.move_shift hm,
    ← move_const hm, angle_true hp]
  rfl

/-- `N79_1Fed.TailStep` for the second line. -/
def TailTrue : Prop := ∀ T : PairParameters → AnnularCut → ℚ → ℚ → Set HField,
  (∀ p I (c ε : ℚ), p.good → 0 < ε → ∀ᵐ G ∂(stp p I c ε).law, G ∈ T p I c ε) →
    InRefsAt true fun p I x h A => ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
        (∀ u ∈ Ico a t, Hold p I true A h u 0) →
          ∃ G ∈ T p I c ε, restrictField (halfDisc c ε) G = shift (I.edgeField p h c ε) p.d ∧
            ∃ z ∈ H, ratPoint z ∧ ∃ u ∈ Ico a t, Along p.q (stp p I c ε) G z (halfPass A) u t

/-- **`TailTrue`**, from the ray statement in the disk. -/
theorem tailTrue_ref (hD : DiskRefAt true) : TailTrue := by
  intro T hT p I hp hI hs ht x hx L hL
  have hq : flowing p.q := hp.1
  -- a half-plane field in the prescribed set, with the almost sure facts
  have h1 : ∀ᵐ y ∂L (refWordAt p I true), ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
        ∃ G ∈ T p I c ε, Tidy p (stp p I c ε) G ∧ restrictField (halfDisc c ε) G = shift (I.edgeField p h c ε) p.d := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases hc : 0 < ε ∧ 2 * (ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < mid I x
    · obtain ⟨c1, c2, c3⟩ := hc
      have h2 := edge_transferS hp hI hs ht hx hL true (c := c) c1 c2 c3
        (P := fun φ => ∃ G ∈ T p I c ε, Tidy p (stp p I c ε) G ∧ restrictField (halfDisc c ε) G = shift φ p.d) (by
          have e : (stp p I c ε).law = (I.edgeSteps p c ε).law.map fun g => shift g p.d :=
            (N63_3Fin.law_shift (N79_1PosSta.edgeSteps_spec p I c ε).1 p.d).symm
          have k1 := hT p I c ε hp c1
          have k2 := ae_tidy hq (stp_valid p I c ε)
          rw [e] at k1 k2
          filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable k1, ae_of_ae_map (meas_shift _).aemeasurable k2] with G g1 g2
          exact ⟨shift G p.d, g1, g2, N29_12Fin.restrict_shift (N79_1Clo.halfDisc_le c ε) G p.d⟩)
      exact h2.mono fun y hy _ _ _ => hy
    · exact ae_of_all _ fun y a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [h1, follows_smallR true hD p I hp hI hs ht x hx L hL] with y y1 y2 A hA h hh c ε e0 e1 e2 a t ha hat ht1 _ hin hdisc hold
  obtain ⟨G, hGT, hG, he⟩ := y1 c ε e0 e1 e2 h hh
  refine ⟨G, hGT, he, ?_⟩
  have g := line_graphS hx.1 hA
  have hAs : A.Simple := hA.1
  have hε : (0:ℝ) < ε := by exact_mod_cast e0
  have hc : Continuous (N79_1Cross.ext A) := g.proper.cont
  have m01 : ∀ r ∈ Ico a t, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨ha.trans_le hr.1, hr.2.trans ht1⟩
  have hev : ∀ r ∈ Ico a t, N79_1Cross.ext A r = value (A.run r) := fun r hr => Graph.ext_mid (Ioo_subset_Icc_self (m01 r hr))
  -- the points before the contact are in the half disc
  have hhalf : ∀ r ∈ Ico a t, A.run r = pt (N79_1Cross.ext A r) ∧ N79_1Cross.ext A r ∈ stripHalf c ε := fun r hr => by
    obtain ⟨w, h2, h3⟩ := hin r hr
    obtain ⟨w', h4, h5⟩ := hdisc r ⟨hr.1, hr.2.le⟩
    obtain rfl : w = w' := OnePoint.coe_injective (h3.trans h5.symm)
    have h6 : N79_1Cross.ext A r = w := by rw [hev r hr, ← h3]; rfl
    exact ⟨by rw [h6, ← h3], by rw [h6]; exact ⟨(show w.re ∈ Ioo 0 I.modulus from h2).1, mem_ball_iff_norm.1 h4⟩⟩
  have hsub : Ioo a t ⊆ Ico a t := Ioo_subset_Ico_self
  have hrides : ∀ r ∈ Ioo a t, ∃ z ∈ H, ratPoint z ∧ ∃ τ ∈ Lv p.q 0 (stp p I c ε) z G,
      Germ (fun x => Complex.I * N79_1Cross.ext A x) (Xr p.q 0 (stp p I c ε) z G) r τ := fun r hr => by
    obtain ⟨h2, h3⟩ := hhalf r (hsub hr)
    obtain ⟨c₁, z, δ, η, ε₁, a', b', q1, q2, q3, q4, -, q5, -, q6, q7, q8, q9, q10, q11⟩ :=
      y2 A hA h hh r (m01 r (hsub hr)) (hin r (hsub hr)) (stripHalf c ε) (isOpen_stripHalf _ _) ⟨_, h3, h2.symm⟩
    have hηε : (η : ℝ) < ε₁ := by exact_mod_cast q4
    have hδη : (δ : ℝ) < η := by exact_mod_cast q3
    have hb1 : ball c₁ (η : ℝ) ⊆ stripHalf c ε := (ball_subset_ball hηε.le).trans (ball_subset_closedBall.trans q6)
    have hb2 : ball c₁ (ε₁ : ℝ) ⊆ {w : ℂ | 0 < w.re} := fun v hv => (q6 (ball_subset_closedBall hv)).1
    obtain ⟨c', k1, k2⟩ := hG.rot c₁ z δ η ε₁ q1 q2 q5 q3 q4 hb2
    rw [← rayIn_edgeS hp hI e1 hb1 h, ← he, rayIn_restrict hb1, k2] at q11
    have hzH : Complex.I * z ∈ H := by
      show 0 < (Complex.I * z).im
      have : 0 < z.re := hb2 (ball_subset_ball (hδη.trans hηε).le q5)
      simpa using this
    have hzr : ratPoint (Complex.I * z) := by
      obtain ⟨u, v, rfl⟩ := q2
      exact ⟨-v, u, by push_cast; linear_combination (v : ℂ) * Complex.I_mul_I⟩
    obtain ⟨τ, hτ, g1⟩ := germ_turn hAs (hG.fine _ hzH hzr) k1 q7.le q10.le ⟨q8, q9⟩ q11
    refine ⟨_, hzH, hzr, τ, hτ, Germ.trans (N43_2Fin.germ_of_eq ?_) g1⟩
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    show Complex.I * _ = Complex.I * _
    rw [hev s (hsub hs)]
  have hinj : Function.Injective fun r => Complex.I * N79_1Cross.ext A r := fun r r' e => g.proper.inj (mul_left_cancel₀ Complex.I_ne_zero e)
  obtain ⟨z, hz, hzr, u, hu, f, f1, f2, f3⟩ := along_of hG (X := fun x => Complex.I * N79_1Cross.ext A x) hat
    (fun r _ => ⟨1, one_pos, (continuous_const.mul hc).continuousOn, hinj.injOn⟩)
    (fun r hr => N79_1Clo.halfDisc_le c ε (maps_half (hhalf r (hsub hr)).2)) hrides
  exact ⟨z, hz, hzr, u, hsub hu, ⟨f, f1, f2, fun r hr => ⟨(f3 r hr).1, (f3 r hr).2.symm⟩⟩,
    fun r hr => hold_bankedS hI e1 he hc (hold r ⟨hu.1.le.trans hr.1.le, hr.2⟩) (hhalf r ⟨hu.1.le.trans hr.1.le, hr.2⟩).2⟩

theorem tailTrue_of (hD : DiskFollowAt true) : TailTrue := tailTrue_ref (disk_ref true hD)

end IGBlueprint.Lib.N79_1Trw
