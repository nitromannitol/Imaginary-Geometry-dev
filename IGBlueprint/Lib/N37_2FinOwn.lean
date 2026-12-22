import IGBlueprint.Lib.N37_2FinTc
import IGBlueprint.Lib.N37_2FinMea
import IGBlueprint.Lib.N30_4FinOwR
import IGBlueprint.Lib.N30_4FinOwH
import IGBlueprint.Lib.N30_4FinOwM

/-!
# Node 37.2: the own stops of one ray are good

`own_gd`: at an own optional time of a ray in a proper window, the tip is good at all levels which the ray has not left. The next
piece comes from `proper_cn` and the heights on the banks from `N30_4Fin.reads_level`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinCur IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint.Lib.N25_1Fin (Rg bg_cases around_top)
open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_4FinSMe

variable {n : ℕ}

/-- **An own optional time is an own stop.** The proof is that of `N30_4FinOwR.ownRight`. -/
theorem own_stop (d : Survey n) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
    (hs : d.samples P h γ) (i : Fin n) {T : Ω → ℝ} (hT : AEMeasurable T P)
    (hK : ∀ t : ℝ, Known P (observed (ownPast d γ i t)) {x | T x < t}) : OwnStop d P γ i T := by
  refine ⟨hT, fun t => ?_⟩
  have : NeZero n := ⟨i.pos.ne'⟩
  have hr : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := (ae_rays' hs).mono fun x hx => hx i
  have key : ∀ s > t, Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) s) {x | T x ≤ t} := fun s hst => by
    have h1 : {x | T x ≤ t} = ⋂ k : ℕ, {x | T x < min (sq t k) s} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hx k => lt_min (hx.trans_lt (sq_gt t k)) (hx.trans_lt hst), fun hx => ?_⟩
      by_contra hlt
      obtain ⟨k, hk⟩ := (sq_lt (not_le.1 hlt)).exists
      exact absurd ((hx k).trans_le (min_le_left _ _)) (not_lt.2 hk.le)
    rw [h1]
    exact N21_2Fin.known_iInter fun k => hist_mono hr (min_le_right _ _) (own_iff.1 (hK _))
  rw [own_iff]
  obtain ⟨b, p, z, th⟩ := d
  obtain ⟨hp, -, -, hf⟩ := hs
  change p.good at hp
  change RayFamily b p P z th h γ at hf
  rcases bg_cases hf.1 with ⟨-, U, m, hb, h1, h2, h3⟩ | ⟨-, rfl⟩
  · change b = .proper U m at hb
    subst hb
    have hU : U ≠ ⊤ := by
      rcases bg_cases hf.1 with ⟨hU', -⟩ | ⟨-, hb⟩
      · exact hU'
      · exact absurd hb (by simp [Background.proper, Background.plane])
    exact proper_case hp ⟨h1, h3, hU, h2⟩ (hf.2.2.2.1 i) hr key
  · have := hf.2.1
    obtain ⟨e, I, S⟩ := N30_2FinB2.exists_smp hp hf.2.2.1.1 (hf.2.2.2.1 i)
    have h0 : around ⊤ (z i) = ⊤ := around_top rfl _
    change ∀ s > t, Known P (observed fun x => Ray.history (around ⊤ (z i)) (γ x i) s) _ at key
    show Known P (observed fun x => Ray.history (around ⊤ (z i)) (γ x i) t) _
    rw [h0] at key ⊢
    exact plane_case S key

/-- **The own stops are good.** -/
theorem own_gd (d : Survey n) (hU : d.b.U ≠ ⊤) (hC : CapVersion d.p.q (capGraph d.p.q)) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) (i : Fin n) {T : Ω → ℝ}
    (hT : AEMeasurable T P) (hK : ∀ t : ℝ, Known P (observed (ownPast d γ i t)) {x | T x < t}) :
    ∀ᵐ x ∂P, ∀ k, T x < Ray.endTime (around d.b.U (d.z i)) (γ x i) k →
      Gd d.p (d.z i) (d.θ i) (γ x i k) (h x) (T x) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hO := own_stop d hs i hT hK
  have hr : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := (ae_rays' hs).mono fun x hx => hx i
  have hK' : ∀ t, Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) t) {x | T x ≤ t} :=
    fun t => own_iff.1 (hO.2 t)
  have hp : d.p.good := hs.1
  have hq : d.p.q < 4 := hs.2.1
  have hz : d.z i ∈ points d.b.U := (hs.2.2.2.2.2.2.1 i).1
  have h1 : ∀ k, ∀ᵐ x ∂P, T x < Ray.endTime (around d.b.U (d.z i)) (γ x i) k →
      Cn d.p (γ x i k) (moveField (around d.b.U (d.z i)) (d.z i) (d.θ i * d.p.σ) (h x)) (T x) := by
    obtain ⟨b, p, z, th⟩ := d
    obtain ⟨-, -, -, hf⟩ := hs
    change RayFamily b p P z th h γ at hf
    rcases bg_cases hf.1 with ⟨-, U, m, hb, a1, a2, a3⟩ | ⟨hU', -⟩
    · change b = .proper U m at hb
      subst hb
      exact fun k => proper_cn hp hq hC ⟨a1, a3, hU, a2⟩ (hf.2.2.2.1 i) hr hK' k
    · exact absurd hU' hU
  have h2 := fun k => reads_level randBank (ownMean d) hp hs i hO k
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, hr] with x h3 h4 hγ k hlt hX
  have h5 := h3 k hlt
  have h6 := h4 k hlt.le
  have hr' : Rr (γ x i k) (T x) := by
    have := rr_level (s := T x) hγ hlt.le (le_refl _)
    rwa [show (γ x i k).absolute (Ray.endTime (around d.b.U (d.z i)) (γ x i) k) = γ x i k from
      N30_4FinOwP.stage_self hγ k] at this
  have hη := N30_4FinOwP.stage_mem' hγ hlt
  have hgeo : (γ x i k).geometricTo (T x) := (hγ.adm k).geometricTo_le hlt.le
  have hV : ∀ w ∈ points (around d.b.U (d.z i)), w + d.z i ∈ points d.b.U := fun w hw => N25_1Fin.mem_around.1 hw
  filter_upwards [h5, ev_fs (p := d.p) hX, ev_eight, ev_valid hp hr'.X_mem,
    ev_maps (B := around d.b.U (d.z i)) (z := 0) hr' d.p (by rw [add_zero]; exact hη)] with j b1 b2 b3 b4 b5
  have hmove := N30_4FinOwG.capField_move (θ := d.θ i) hr'.tip.1 (rad_pos j) b3 b5 hV (h x)
  refine cq_iff.1 (b1 b2) _ (congrArg _ hmove) ?_
  refine h6 j b4.1 b4.2 fun w hw => ⟨?_, ?_⟩
  · have := hV _ (b5 w (mem_hCap.2 hw))
    rwa [add_zero] at this
  · have h7 := (capMap_conf (p := d.p) hgeo (rad_pos j) b3).2.2 hw
    exact fun h => connectedComponentIn_subset _ _ h7 ⟨_, h, rfl⟩

end IGBlueprint.Lib.N37_2Fin
