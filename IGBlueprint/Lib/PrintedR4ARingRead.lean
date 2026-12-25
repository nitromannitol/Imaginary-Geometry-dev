import IGBlueprint.Lib.N30_4FinCutRd
import IGBlueprint.Lib.N28_2FinOne
import IGBlueprint.Lib.RingStrandsDef

/-! # An ordinary ray up to the exit from a disc, as one function of the field near the disc

One measurable function of the field on a slightly larger disc gives, for every coupling of every larger domain, the
path of the ray from a point of the disc up to its exit. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)
open IGBlueprint.Lib.RingStrands (ExitAt)

theorem points_disc (o : ℂ) (r : ℝ) : points (ballWin o r) = ball o r := isOpen_ball.interior_eq

private theorem compact_round {U : Window} {z : ℂ} (h : IsCompact (closure (points U))) :
    IsCompact (closure (points (around U z))) := by
  refine (h.image (continuous_id.sub continuous_const : Continuous fun w : ℂ => w - z)).of_isClosed_subset
    isClosed_closure (closure_minimal (fun w hw => ?_) (h.image (continuous_id.sub continuous_const)).isClosed)
  exact ⟨w + z, subset_closure (mem_around.1 hw), add_sub_cancel_right w z⟩

private theorem inside_round {W U : Window} {z : ℂ} (h : insideCompactly W U) :
    insideCompactly (around W z) (around U z) := by
  refine ⟨compact_round h.1, fun w hw => mem_around.2 (h.2 ?_)⟩
  have h1 : MapsTo (fun v : ℂ => v + z) (points (around W z)) (points W) := fun v hv => mem_around.1 hv
  exact h1.closure (continuous_id.add continuous_const) hw

private theorem connected_round {W : Window} {z : ℂ} (h : IsConnected (points W)) :
    IsConnected (points (around W z)) := by
  have e : points (around W z) = (fun w : ℂ => w - z) '' points W := by
    ext w
    rw [mem_around]
    exact ⟨fun hw => ⟨w + z, hw, add_sub_cancel_right w z⟩, fun ⟨v, hv, e⟩ => by
      rw [← e]; simpa using hv⟩
  rw [e]
  exact h.image _ (continuous_id.sub continuous_const).continuousOn

/-- A ray of a coupling in a proper domain is regular almost surely. -/
theorem ae_rg_ray {k : ℝ} (hk : flowing k) (θ : ℝ) {b : Background} {z : ℂ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld b.U} {γ : Ω → Ray} (hb : b.fits (sd k)) (hU : b.U ≠ ⊤)
    (hs : RaySample b (sd k) P z θ h γ) : ∀ᵐ x ∂P, Rg (sd k) (around b.U z) (γ x) := by
  rcases N25_1Fin.bg_cases hb with ⟨hU', U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · obtain ⟨hzU, -, hs⟩ := hs
    have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
        (maximal (sd k) (around U z) fun w => m (w + z) + θ * (sd k).σ) :=
      Eq.mp (ite_eq_right (c := U = ⊤) hU') hs
    have hV := N30_2Around.properData_around (θ * (sd k).σ) h1 hU' h3 h2 hzU
    exact N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (N28_4Fin.good hk) hV) hs'
  · exact absurd rfl hU

/-- A regular ray agrees with its stopped plane ray up to the exit of the latter. -/
theorem path_agree {p : Seed} {U V : Window} {z : ℂ} {g : Ray} (hg : Rg p (around U z) g) (h0 : (0 : ℂ) ∈ points V)
    (hV : insideCompactly V (around U z)) :
    ∃ τ, (Ray.stop (around U z) V g).η τ ∉ points V ∧ (∀ s < τ, (Ray.stop (around U z) V g).η s ∈ points V) ∧
      ∀ s ≤ τ, Ray.atPoint U z g s = (Ray.stop (around U z) V g).η s + z := by
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level hg.ex hV
  have hsub := subset_closure.trans hn
  rw [hg.stop_eq h0 hV hsub]
  have A := (hg.adm n).restrict h0 hsub
  have hT := (hg.adm n).exitTime_restrict h0 hsub
  have hle := (hg.adm n).le_exit h0 hsub
  refine ⟨((g n).exitRay V).exitTime V, A.leaves.1, A.leaves.2, fun s hs => ?_⟩
  have hs' : s ≤ (g n).exitTime V := hs.trans hT.le
  have hw := N28_2Fin.walks_of_rg hg
  have e1 : ((g n).exitRay V).η s = (g n).η s := by
    show (g n).η (min ((g n).exitTime V) s) = _
    rw [min_eq_right hs']
  rw [e1]
  show N25_6Fin.posAt (around U z) g s + z = _
  rw [(hw.read (n := n) (hs'.trans hle)).2]

/-- **The plane ray of the seed `z`, up to the exit from the disc `ball o ρ`, is one function of the field on
`ball o ρm`.** The same function serves every coupling on every domain which contains the larger disc compactly. -/
theorem ray_read_disc {k : ℝ} (hk : flowing k) (θ : ℝ) {o z : ℂ} {ρ ρm : ℝ} (hρ : ρ < ρm) (hz : z ∈ ball o ρ) :
    ∃ T : Fld (ballWin o ρm) → PlaneRay, Measurable T ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {h : Ω → Fld b.U} {γ : Ω → Ray},
        b.fits (sd k) → b.U ≠ ⊤ → RaySample b (sd k) P z θ h γ → insideCompactly (ballWin o ρm) b.U →
        ∀ᵐ x ∂P, ∃ τ, ExitAt (fun t => (T (restrictField (ballWin o ρm) (h x))).η t + z) (ball o ρ) τ ∧
          ∀ s ≤ τ, Ray.atPoint b.U z (γ x) s = (T (restrictField (ballWin o ρm) (h x))).η s + z := by
  have hr : 0 < ρ := dist_nonneg.trans_lt (mem_ball.1 hz)
  have hD := N28_2Fin.disc_facts (q := o) hr
  have hDO : insideCompactly (ballWin o ρ) (ballWin o ρm) := N28_2Fin.inside_disc hρ
  have h0 : (0 : ℂ) ∈ points (around (ballWin o ρ) z) := mem_around.2 (by rw [zero_add, points_disc]; exact hz)
  have hVc : IsConnected (points (around (ballWin o ρ) z)) := connected_round hD.2.2
  have hin : insideCompactly (around (ballWin o ρ) z) (around (ballWin o ρm) z) := inside_round hDO
  obtain ⟨G, hG, -, hGr⟩ := N30_4FinCut.exists_turnread hk h0 hVc hin
  refine ⟨fun f => G (moveField (around (ballWin o ρm) z) z (θ * (sd k).σ) f),
    hG.comp (N28_2Fin.measurable_moveField N28_2Fin.around_maps), ?_⟩
  intro Ω _ P b h γ hb hU hs hOU
  have hOU' : ballWin o ρm ≤ b.U := subset_closure.trans hOU.2
  have hOb : N27_3K8.Ob b z (around (ballWin o ρ) z) (ballWin o ρm) :=
    ⟨by rw [points_disc]; exact ball_subset_ball hρ.le hz, h0, hVc, hin, hOU⟩
  have hDU : insideCompactly (ballWin o ρ) b.U := ⟨hDO.1, hDO.2.trans hOU'⟩
  have hVU : insideCompactly (around (ballWin o ρ) z) (around b.U z) := inside_round hDU
  filter_upwards [N27_3K8.upper (N28_4Fin.good hk) hb hs hOb hGr, ae_rg_ray hk θ hb hU hs] with x hx hg
  have hx' : Ray.stop (around b.U z) (around (ballWin o ρ) z) (γ x) =
      G (N27_3K8.seen b (sd k) z θ (ballWin o ρm) (h x)) := hx
  rw [N30_4FinCut.seen_eq hOU'] at hx'
  obtain ⟨τ, h1, h2, h3⟩ := path_agree hg h0 hVU
  rw [hx'] at h1 h2 h3
  refine ⟨τ, ⟨fun hc => h1 (mem_around.2 (by rwa [points_disc])), fun r hr => ?_⟩, h3⟩
  have := mem_around.1 (h2 r hr)
  rwa [points_disc] at this

end IGBlueprint.PrintedIV.R4A
