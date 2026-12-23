import IGBlueprint.Lib.N31_1FinDefs

/-!
# Node 31.1: a trial with gap zero joins the two paths

`ae_joined_of_trial`: almost surely, if the ray from `w` is a trial with gap zero for the ray from `z` stopped at the
time `q`, and the past of the receiver and the window of the trial are in `K`, then the two paths are joined in `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N28_2Fin (Co)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem ae_joined_of_trial (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ : ℝ) {z w : ℂ} {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence)
    (hT : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) w θ id T)
    (hT' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F θ w h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), ∀ (d : Side) (q : ℝ) (O K : Set ℂ),
      (Passage.ray ⊤ z (S h) k θ).trial (Passage.ray ⊤ w (T h) k θ) k d q O →
      (∀ r < q, ln F θ z h r ∈ K) → O ⊆ K → Joined (ln F θ z h) (ln F θ w h) K := by
  have hG := (graph28_3 h27 h28 hk).1
  filter_upwards [ae_fresh_local h27 hk hF θ hS hS' hT hT', ae_contact h27 h28 hk hG hF θ z w, hS', hT',
    ae_ray hk hF θ z, ae_ray hk hF θ w] with h h1 h2 ⟨i, hi⟩ ⟨j, hj⟩ hx hy d q O K htr hz hO
  obtain ⟨s, t, ⟨hq, hsq, hiso, hfr, hst, -⟩, hear, hsg, -⟩ := htr
  have hpa : ∀ r, (Passage.ray ⊤ z (S h) k θ).pos r = ln F θ z h r := fun r => by
    show (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = _
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.ray ⊤ w (T h) k θ).pos r = ln F θ w h r := fun r => by
    show (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos r = _
    rw [hj]; exact hy.pos_eq r
  have hIb : (Passage.ray ⊤ w (T h) k θ).I = univ := by
    show (Passage.fromRay ⊤ w (T h) (sd k) θ 0).I = univ
    rw [hj]; exact hy.dom
  have hfs : (Passage.ray ⊤ z (S h) k θ).fresh s := by
    refine ⟨hiso.1, ⟨hiso.2.1.1, mem_Iic.2 le_rfl⟩, fun N hN hc => hiso.2.2 N hN ?_⟩
    exact closure_mono (image_mono (sdiff_subset_sdiff_left
      (inter_subset_inter_right _ (Iic_subset_Iic.2 hsq.le)))) hc
  obtain ⟨W, H, hrule⟩ := h1 s t ⟨hfs, hfr, hst⟩
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hco : Co (ln F θ z h) (ln F θ w h) s t := by
    have := co_of_trial hfx.isPath hfy.isPath hsA htA hsg hrule
    rwa [show (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h from funext hpa,
      show (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos = ln F θ w h from funext hpb] at this
  refine ⟨s, t, mat_of_rule (hx.ridge z) (hy.ridge w) (fun s t hst => (h2 s t hst).1) hco,
    fun r hr => hz r (hr.trans_lt hsq), fun r hr => hO (hear (subset_closure ⟨r, ⟨?_, hr⟩, hpb r⟩))⟩
  rw [hIb]; trivial

end IGBlueprint.Lib.N31_1Fin
