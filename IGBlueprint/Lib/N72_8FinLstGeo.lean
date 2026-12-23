import IGBlueprint.Lib.N72_8FinLstBnk
import IGBlueprint.Lib.N72_8FinLstFld
import IGBlueprint.Lib.N72_8FinLstInv
import IGBlueprint.Lib.N62_8FinInc
import IGBlueprint.Lib.N72_8FinLanAng
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 72.8, `LandStage`: the half disc of the receiver

`cap_pts`, `rim_sub`: the points of the cap and of the rim of a receiver. `emb_ball`: near a real point which goes over the disc, the closed half-plane goes to a small ball of the cover
where the projection is injective. `recv`: the receiver with the chart `embed` after a move by `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good shape banks T)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (seam Cur)
open IGBlueprint.Lib.N72_7Fin.Fnr
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_4Fin (rad fut)
open Goi (plane)
open Lan (turn_deriv turn_inj)
open QuantumZipper (H Hbar)

theorem win_pts {U : Set ℂ} (h : IsOpen U) : points (win U) = U := h.interior_eq

theorem cap_pts (R : Receiver) : points R.cap = H ∩ ball (R.center : ℂ) R.radius := win_pts (QuantumZipper.isOpen_H.inter isOpen_ball)

theorem rim_sub (R : Receiver) : R.rim ⊆ pt '' {z : ℂ | 0 ≤ z.im ∧ ‖z - R.center‖ ≤ R.radius} := by
  have hc : IsClosed {z : ℂ | 0 ≤ z.im ∧ ‖z - R.center‖ ≤ R.radius} :=
    (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hK : IsCompact {z : ℂ | 0 ≤ z.im ∧ ‖z - R.center‖ ≤ R.radius} :=
    (isCompact_closedBall (R.center : ℂ) R.radius).of_isClosed_subset hc fun z hz => by rw [mem_closedBall, dist_eq_norm]; exact hz.2
  refine closure_minimal ?_ (hK.image OnePoint.continuous_coe).isClosed
  show pt '' points R.cap ⊆ _
  rw [cap_pts]
  refine image_mono fun z hz => ⟨le_of_lt hz.1, ?_⟩
  have := hz.2; rw [mem_ball, dist_eq_norm] at this; exact this.le

/-- The projection is injective near each point of the cover. -/
theorem proj_ball {P : ℂ} (hP : P ∈ H) : ∃ δ > 0, ball P δ ⊆ H ∧ InjOn (localCoord coneProjection) (ball P δ) := by
  have c1 : ContinuousAt coverTurn P := (turn_deriv hP).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 (QuantumZipper.isOpen_H.mem_nhds hP)).and (c1.eventually (ball_mem_nhds _ one_pos)))
  refine ⟨δ, hδ, fun z hz => (h z hz).1, fun z hz w hw e => ?_⟩
  rw [Goi.proj_plane (h z hz).1, Goi.proj_plane (h w hw).1] at e
  exact turn_inj (N29_1.exp_injOn_ball _ (h z hz).2 (h w hw).2 e)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

theorem emb_ball (hd : d.record p x) {y : ℝ} (hy : d.embed (realPt y) ∈ half) : ∃ V : Window, points V ⊆ H ∧ InjOn (localCoord coneProjection) (points V) ∧
    ∃ ρ > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z - y‖ < ρ → d.embed (pt z) ∈ onSphere V := by
  obtain ⟨P, hP, eP⟩ := hy
  obtain ⟨δ, hδ, h1, h2⟩ := proj_ball hP
  refine ⟨win (ball P δ), by rw [win_pts isOpen_ball]; exact h1, by rw [win_pts isOpen_ball]; exact h2, ?_⟩
  have ho : IsOpen (onSphere (win (ball P δ))) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (win _).isOpen
  have hm : d.embed (realPt y) ∈ onSphere (win (ball P δ)) := by
    rw [← eP]; exact ⟨P, by rw [win_pts isOpen_ball]; exact mem_ball_self hδ, rfl⟩
  have c1 : ContinuousOn (fun z : ℂ => d.embed (pt z)) {z : ℂ | 0 ≤ z.im} := (emb_cont hd).comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
  have c2 := (c1 (y : ℂ) (by simp)).eventually (ho.mem_nhds hm)
  rw [eventually_nhdsWithin_iff] at c2
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 c2
  exact ⟨ρ, hρ, fun z hz hzy => h3 z (by rw [mem_ball, dist_eq_norm]; exact hzy) hz⟩

/-- **The receiver** with the chart `embed` after a move by `z`. -/
def recv (x : DiskPair) (T : ℝ≥0) (d : IGBlueprint.ConeCollision) (z a r : ℝ) : Receiver := ⟨a, r, .left, d.embed ∘ translate (z : ℂ), fun u => tw x.1.W T (u + z)⟩

theorem recv_facts (hg : Good p x.1) (hp : Fit p) (hd : d.record p x) (s : Side) {z a r ρ : ℝ} (haR : |a| + r < rad z) {V : Window}
    (hV : points V ⊆ H) (hVi : InjOn (localCoord coneProjection) (points V)) (hρ : r < ρ) (hF : ∀ w : ℂ, 0 ≤ w.im → ‖w - (a + z : ℝ)‖ < ρ → d.embed (pt w) ∈ onSphere V)
    {G : HField} (hG : restrictField (hCap (rad z)) G = coordField (hCap (rad z)) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s z)) :
    let R := recv x (T p x.1) d z a r
    ContinuousOn R.F R.rim ∧ InjOn R.F R.rim ∧ DifferentiableOn ℂ (localCoord R.F) (points R.cap) ∧ Lift (points R.cap) (localCoord R.F) R.arg ∧
      MapsTo R.F R.rim (onSphere V) ∧ restrictField R.cap G = coordField R.cap (localCoord R.F) R.arg (chi (dual p.K)) (shift (plane p x V) (s.θ * chi (dual p.K))) := by
  intro R
  have gW := hg.sound.gen
  have r1 : ∀ q ∈ R.rim, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w - a‖ ≤ r ∧ q = pt w := fun q hq => by
    obtain ⟨w, hw, rfl⟩ := rim_sub R hq; exact ⟨w, hw.1, hw.2, rfl⟩
  have r2 : R.rim ⊆ closure half := fun q hq => by obtain ⟨w, h1, -, rfl⟩ := r1 q hq; exact N4_5.pt_mem_closure_half h1
  have m1 : MapsTo (translate (z : ℂ)) R.rim (closure half) := fun q hq => N5_2L.translate_closure (Complex.ofReal_im z) (r2 hq)
  have hcap : ∀ w ∈ points R.cap, w ∈ H ∧ ‖w - a‖ < r := fun w hw => by
    rw [cap_pts] at hw; exact ⟨hw.1, by have := hw.2; rw [mem_ball, dist_eq_norm] at this; exact this⟩
  have hcz : ∀ w ∈ points R.cap, w + (z : ℂ) ∈ H := fun w hw => by
    have : 0 < w.im := (hcap w hw).1
    show 0 < (w + (z : ℂ)).im
    simpa using this
  have e1 : EqOn (localCoord R.F) (fun w => Fm x.1.W (T p x.1) (w + z)) (points R.cap) := fun w hw => emb_val hg hd (le_of_lt (hcz w hw))
  have hop : IsOpen (points R.cap) := R.cap.isOpen
  have l1 := tw_lift (T := T p x.1) gW hcz
  have mF : ∀ w : ℂ, 0 ≤ w.im → ‖w - a‖ ≤ r → d.embed (pt (w + z)) ∈ onSphere V := fun w h1 h2 => hF _ (by simpa using h1) (by
    have : w + (z : ℂ) - ((a + z : ℝ) : ℂ) = w - a := by push_cast; ring
    rw [this]; exact h2.trans_lt hρ)
  refine ⟨((emb_cont hd).comp (N5_2.continuous_translate _).continuousOn m1), ?_, ?_, ?_, ?_, ?_⟩
  · exact (N72_6Fin.emb_inj hg hd).comp (N5_2L.translate_injective _).injOn m1
  · exact ((fm_diff gW).comp (by fun_prop) hcz).congr e1
  · refine ⟨l1.1, fun w hw => ?_⟩
    rw [(e1.eventuallyEq_of_mem (hop.mem_nhds hw)).deriv_eq]; exact l1.2 w hw
  · intro q hq
    obtain ⟨w, h1, h2, rfl⟩ := r1 q hq
    exact mF w h1 h2
  · have hB : points R.cap ⊆ points (hCap (rad z)) := fun w hw => by
      rw [N27_1Q3.points_hCap]
      refine ⟨(hcap w hw).1, mem_ball_zero_iff.2 ?_⟩
      have h1 := (hcap w hw).2
      have h2 : ‖w‖ ≤ ‖w - a‖ + ‖(a : ℂ)‖ := by simpa using norm_add_le (w - a) (a : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      linarith
    have hm : MapsTo (fun w : ℂ => Fm x.1.W (T p x.1) (w + z)) (points R.cap) (points V) := fun w hw => by
      obtain ⟨v, hv, e⟩ := mF w (le_of_lt (hcap w hw).1) (hcap w hw).2.le
      have h3 : Fm x.1.W (T p x.1) (w + z) = v := by rw [← emb_val hg hd (le_of_lt (hcz w hw)), ← e]; rfl
      show Fm x.1.W (T p x.1) (w + z) ∈ _; rw [h3]; exact hv
    rw [fld_eq hp gW s (rad_lt z) hB hV hVi hm hG]
    exact N14_1.pullAdd_congrOn e1.symm (fun _ _ => rfl) _

end IGBlueprint.Lib.N72_8Fin.Lst
