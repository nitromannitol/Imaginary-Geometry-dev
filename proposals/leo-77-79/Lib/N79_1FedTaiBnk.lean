import IGBlueprint.Lib.N79_1FedRepHit
import IGBlueprint.Lib.N79_1FedStyTrn

/-!
# `follows_edge` of node 79.1, `TailStep`: the heights in the coordinate of the half disc

`hold_banked`: if the field of the strip has the flow line heights of the path near a time, then the field of the half-plane has the flow line heights of the
path in the coordinate `ζ = i w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half E)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N79_1RulCal (Hold full_pos)
open IGBlueprint.Lib.N79_1RulOrd (full)
open IGBlueprint.Lib.N62_8Fin (Banked Carries banked_carry)
open IGBlueprint.Lib.N66_1Fin (reoff)

variable {p : PairParameters} {I : AnnularCut} {c ε : ℝ}

/-- **The field of the strip is the turned field of the half disc.** -/
theorem turn_edge (hI : I.marked) (hε : 2 * ε < min π I.modulus) {c₁ : ℂ} {η : ℝ} (hb : ball c₁ η ⊆ stripHalf c ε) (h : Fld I.window) :
    pullAdd (win (ball c₁ η)) (fun v => Complex.I * v) (turnA p) (I.edgeField p h c ε) = I.angularField p h (win (ball c₁ η)) := by
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hpt : points (win (ball c₁ η)) = ball c₁ η := N79_1.points_disc _ _
  rcases (ball c₁ η).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
  · have h1 : win (ball c₁ η) = ⊥ := TopologicalSpace.Opens.ext (by rw [show ((win (ball c₁ η) : Window) : Set ℂ) = ball c₁ η from hpt, he]; rfl)
    refine N25_2.fld_ext fun φ => ?_
    have h2 : φ = 0 := by
      ext x
      by_contra hx
      have h3 := φ.tsupport_subset (subset_tsupport _ (Function.mem_support.2 hx))
      have h4 : x ∈ ball c₁ η := hpt ▸ h3
      rw [he] at h4; exact h4
    rw [h2, map_zero, map_zero]
  have h0 : 0 < ε := (norm_nonneg _).trans_lt (hb hv₀).2
  have hball : points (halfBall (-c) ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := N79_1RulMet.corr_cont p hI
  have hcoe : points (halfDisc c ε) = points (halfBall (-c) ε) := by rw [halfDisc_eq]
  have e1 : I.edgeField p h c ε = pullAdd (halfDisc c ε) (fun ζ => E I (-Complex.I*ζ))
      (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h := rfl
  have hcont : ContinuousOn (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) (points (halfDisc c ε)) := by
    rw [hcoe]
    exact (hang.comp (by fun_prop) fun ζ hζ => N79_1PosSta.in_strip hm (hball hζ)).add continuousOn_const
  rw [e1, N4_6FieldCompose.pullAdd_comp (g := fun v => Complex.I * v)
    (by rw [hcoe]; exact (N79_1PosSta.edge_diff hI hm).mono hball) (by rw [hcoe]; exact (N79_1PosSta.edge_inj hI hε).mono hball)
    (by rw [hcoe]; exact fun ζ hζ => N79_1PosSta.maps_window hI (N79_1PosSta.in_strip hm (hball hζ)))
    hcont (by fun_prop) (mul_inj _) (fun v hv => maps_half (hb (hpt ▸ hv))) (turnA_cont p _) h]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun v _ => ?_) (fun v _ => ?_)
  · show E I (-Complex.I * (Complex.I * v)) = _
    rw [turn_back]; rfl
  · simp only [turn_back, turnA]; ring

/-- **The heights of the path in the half disc.** -/
theorem hold_banked (hI : I.marked) (hε : 2 * ε < min π I.modulus) {h : Fld I.window} {G : HField}
    (hG : restrictField (halfDisc c ε) G = I.edgeField p h c ε) {A : Curve} {r : ℝ} (hA : Continuous (N79_1Cross.ext A)) (hH : Hold p I false A h r 0)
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
  have C : Carries p.q 0 (points (win (ball v₀ η))) (fun v => Complex.I * v) (fun _ _ => π / 2) (halfPass A)
      (reoff (full p false 0 A) (-(if false then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q))) J id := by
    refine ⟨fun t _ => trivial, fun t _ => trivial, strictMonoOn_id, continuousOn_id, fun t ht => ⟨?_, ?_⟩, fun t _ t' _ _ => ?_⟩
    · show (full p false 0 A).pos t ∈ _
      rw [full_pos, hpt]; exact ht
    · show Complex.I * (full p false 0 A).pos t = _
      rw [full_pos]; rfl
    · show (0 : ℝ) + 0 + chi p.q * (logSecants univ (N79_1Cross.ext A) t t' + π / 2) =
        (-(if false then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q)) + chi p.q * (logSecants univ (N79_1Cross.ext A) t t' + π / 2)
      simp
  refine banked_carry (W := win (ball w ρ)) (h' := I.angularField p h (win (ball w ρ))) (β := fun _ => π / 2) hle (by fun_prop) (mul_inj _)
    (hhalf.mono_right (N79_1Clo.halfDisc_le c ε)) continuousOn_const hpair (fun _ _ => tendsto_const_nhds) ?_ C hJr rfl b4
  rw [N79_1RulMet.angular_restrict hI hle (by rw [hpt']; exact b1) (by rw [hpt']; exact N79_1RulMet.inj_disc hI b2 b1), N25_2Pin.shift_zero,
    ← turn_edge hI hε hb2, ← hG, N27_5.pullAdd_restrict_left (N79_1Clo.halfDisc_le c ε) (by fun_prop) (mul_inj _) hhalf (turnA_cont p _)]
  unfold coordField
  refine N4_6FieldRead.pullAdd_congr_on _ (fun v _ => rfl) (fun v _ => ?_)
  simp only [turnA]; ring

end IGBlueprint.Lib.N79_1Fed
