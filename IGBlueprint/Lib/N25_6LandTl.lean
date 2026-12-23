import IGBlueprint.Lib.N25_6LandRigC
import IGBlueprint.Lib.N25_6LandLaw

/-!
# Node 25.6, landing: the tips of the exit rays after a fixed time

`exists_tail`: the inward radial rays of the exit rays from a window satisfy the hypotheses `Tail` of the tracking theorem, and
they are read by the exterior chart. The proofs are the ones of node 27.1 (`exists_tips`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N25_6Land

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N25_6Fin hiding good_flow
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N27_1Fin (inward_tip_spec inward_tip_move)

variable {V : Window} {γ : Ray}

theorem past_U (h : N25_6Fin.Walks V γ) {i j : ℕ} (hij : i ≤ j) :
    EqOn (γ i).U (γ j).U (Iic (Ray.endTime V γ i)) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ j hij ih =>
    intro t ht
    rw [ih ht]
    set τ := (γ (j + 1)).exitTime (exhauster V j)
    have he : (γ (j + 1)).absolute τ = γ j := (h.cons j).2
    have hτ : Ray.endTime V γ j ≤ τ := by
      by_contra! hlt
      have h1 := (h.cons j).1.2.1 τ hlt
      have h2 : ∀ u, (γ j).η u = (γ (j + 1)).η (min τ u) := fun u =>
        (congrArg (fun a : PlaneRay => a.η u) he).symm
      apply (h.cons j).1.1
      change (γ j).η (Ray.endTime V γ j) ∈ _
      rw [h2, min_eq_left hlt.le, ← min_self τ, ← h2]
      exact h1
    have h3 : (γ j).U t = (γ (j + 1)).U (min τ t) := (congrArg (fun a : PlaneRay => a.U t) he).symm
    rw [h3, min_eq_right ((mem_Iic.1 ht).trans ((h.past hij).1.trans hτ))]

theorem trace_past (h : N25_6Fin.Walks V γ) {i j : ℕ} (hij : i ≤ j) {t : ℝ} (ht : t ≤ Ray.endTime V γ i) :
    (γ i).trace t = (γ j).trace t := by
  show insert 0 _ = insert 0 _
  rw [((h.past hij).2.mono (Iic_subset_Iic.2 ht)).image_eq]

theorem inward_past (h : N25_6Fin.Walks V γ) {i j : ℕ} (hij : i ≤ j) {s : ℝ} {t : ℝ≥0}
    (ht : s + t ≤ Ray.endTime V γ i) : ((γ i).inward s).tip t = ((γ j).inward s).tip t := by
  have h1 := past_U h hij
  have h0 : (0 : ℝ) ≤ t := t.2
  have hW : EqOn ((γ i).inward s).W ((γ j).inward s).W (Icc 0 t) := by
    intro r hr
    have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr.2
    have h2 : (γ i).U s = (γ j).U s := h1 (mem_Iic.2 (by linarith))
    have h3 : (γ i).U (s + r) = (γ j).U (s + r) := h1 (mem_Iic.2 (by linarith))
    show -fracTurn ((γ i).U s) - _ = -fracTurn ((γ j).U s) - _
    rw [h2, h3]
  exact (N30_1PastRadial.radial_congr_past hW).2.2.2

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}

theorem exists_tail (h : N25_6Fin.Walks V γ) (C : Tip K o G k₀ δ) {τ : ℝ} {n₀ : ℕ}
    (hK : (γ n₀).trace τ = K) (ho : o.a.w = -(γ n₀).U τ)
    (hτ : τ < Ray.endTime V γ n₀) {N : ℕ → Nest} {ι : ℕ → ℕ} (hι : ∀ n, n₀ ≤ ι n)
    (hmaps : ∀ n, MapsTo (localCoord ((γ n₀).inv τ) ∘ o.f) (closure (points (N n).outer.inside))
      (points (exhauster V (ι n)))) :
    Tail o N (fun n => (γ (ι n)).inward τ) (fun n => (Ray.endTime V γ (ι n) - τ).toNNReal) ∧
      ∀ n, ∀ t : ℝ≥0, t ≤ (Ray.endTime V γ (ι n) - τ).toNNReal →
        F K (((γ (ι n)).inward τ).tip t) = (γ (ι n)).η (τ + t) := by
  have hlt : ∀ n, τ < Ray.endTime V γ (ι n) := fun n => hτ.trans_le (h.past (hι n)).1
  have hb : ∀ n, ((Ray.endTime V γ (ι n) - τ).toNNReal : ℝ) = Ray.endTime V γ (ι n) - τ := fun n =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hlt n).le)
  have hle : ∀ n, ∀ t : ℝ≥0, t ≤ (Ray.endTime V γ (ι n) - τ).toNNReal →
      τ + t ≤ Ray.endTime V γ (ι n) := fun n t ht => by
    have h1 : (t : ℝ) ≤ ((Ray.endTime V γ (ι n) - τ).toNNReal : ℝ) := by exact_mod_cast ht
    rw [hb] at h1; linarith
  have htr : ∀ n, (γ (ι n)).trace τ = K := fun n => by rw [← hK]; exact (trace_past h (hι n) hτ.le).symm
  have hF : ∀ n, ∀ t : ℝ≥0, t ≤ (Ray.endTime V γ (ι n) - τ).toNNReal →
      F K (((γ (ι n)).inward τ).tip t) = (γ (ι n)).η (τ + t) := fun n t ht => by
    rw [← htr n]; exact (inward_tip_spec (h.geo (ι n)) (hle n t ht)).2.2
  refine ⟨⟨fun n => Real.toNNReal_pos.2 (sub_pos.2 (hlt n)), fun n => ?_, fun n t ht => ?_, fun n => ?_,
    fun n u w huw hw => ?_, fun n m t hn hm => ?_, fun n => ?_⟩, hF⟩
  · refine (((h.geo (ι n)).2.2.2 τ (hlt n).le).2.2.1).mono fun t ht => ?_
    exact hle n t ht.2
  · exact (inward_tip_spec (h.geo (ι n)) (hle n t ht)).1
  · have h1 := N28_1Fin.inward_W0 (γ (ι n)) τ
    have h2 : radialTip ((γ (ι n)).inward τ).W 0 = cis (((γ (ι n)).inward τ).W 0) :=
      N23_1.radialTip_at_zero (((h.geo (ι n)).2.2.2 τ (hlt n).le).2.2.2 0 (by simpa using (hlt n).le)).1
    show radialTip _ 0 = _
    rw [h2, cis_inward, ho, past_U h (hι n) (mem_Iic.2 hτ.le)]
    simp
  · exact inward_tip_move (h.geo (ι n)) huw (hle n w hw)
  · rcases le_total (ι n) (ι m) with h1 | h1
    · exact inward_past h h1 (hle n t hn)
    · exact (inward_past h h1 (hle m t hm)).symm
  · rintro ⟨p, hp, he⟩
    have h1 := hmaps n hp
    have h2 := hF n _ le_rfl
    have h3 : localCoord ((γ n₀).inv τ) (o.f p) = F K (o.f p) := by
      show N21_3.chart ((γ n₀).inv τ) _ = N21_3.chart (mapOf K) _
      rw [← hK, mapOf_trace (h.geo n₀) hτ.le]
    have h4 : (localCoord ((γ n₀).inv τ) ∘ o.f) p = (γ (ι n)).η (Ray.endTime V γ (ι n)) := by
      show localCoord ((γ n₀).inv τ) (o.f p) = _
      rw [h3, he]
      have h5 : τ + ((Ray.endTime V γ (ι n) - τ).toNNReal : ℝ) = Ray.endTime V γ (ι n) := by rw [hb]; ring
      rw [h5] at h2; exact h2
    rw [h4] at h1
    exact (h.cons (ι n)).1.1 h1

end IGBlueprint.Lib.N25_6Land
