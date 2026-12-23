import IGBlueprint.Lib.N27_1FinEdg
import IGBlueprint.Lib.N27_1FinPln
import IGBlueprint.Lib.N30_1PastRadial
import IGBlueprint.Lib.N28_1FinGood

/-!
# Node 27.1: the tips of the consistent exit rays after a stop

`exists_tips`: after a stop inside the first windows the inward radial rays of the exit rays satisfy
all the hypotheses `Tips` of the tracking theorem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N28_2Fin

local notation "V₀" => around hWin Complex.I

theorem one_lt_norm_f {o : Opening} (hz : 0 < o.z.im) {w : ℂ} (hw : w.im < 0) (hne : w - star o.z ≠ 0) :
    1 < ‖o.f w‖ := by
  have hp : ‖o.poleImage‖ = 1 := N24_1Fin.norm_pole hz
  have h1 : ‖o.f w‖ = ‖w - o.z‖ / ‖w - star o.z‖ := by
    unfold Opening.f; rw [norm_div, norm_mul, hp, one_mul]
  rw [h1, one_lt_div (norm_pos_iff.2 hne), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have h2 : (star o.z).re = o.z.re := rfl
  have h3 : (star o.z).im = -o.z.im := rfl
  simp only [Complex.sub_re, Complex.sub_im, h2, h3]
  nlinarith [mul_pos hz (neg_pos.2 hw)]

section Ray

variable {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
include hg

theorem inward_tip {s : ℝ} {t : ℝ≥0} (ht : s + t ≤ T) :
    (e.inward s).tip t = psi e s (s + t) (cis (-e.U (s + t))) := by
  have h1 : (s + (t : ℝ) - s).toNNReal = t := by rw [add_sub_cancel_left]; exact Real.toNNReal_coe
  show radialInv _ _ (cis _) = _
  rw [cis_inward]; unfold psi; rw [h1]

theorem inward_tip_spec {s : ℝ} {t : ℝ≥0} (ht : s + t ≤ T) :
    ‖(e.inward s).tip t‖ ≤ 1 ∧ (e.inward s).tip t ≠ 0 ∧ F (e.trace s) ((e.inward s).tip t) = e.η (s + t) := by
  have h0 : s ≤ s + t := le_add_of_nonneg_right t.2
  have tr := trans_e hg h0 ht
  have hn := norm_cis' (-e.U (s + t))
  have hc : cis (-e.U (s + t)) ≠ 0 := Complex.exp_ne_zero _
  rw [inward_tip hg ht]
  exact ⟨tr.le hn.le, tr.ne _ hn.le hc, tip_e hg h0 ht⟩

theorem inward_tip_move {s : ℝ} {u w : ℝ≥0} (huw : u < w) (hw : s + w ≤ T) :
    ∃ v ∈ Icc u w, (e.inward s).tip v ≠ (e.inward s).tip u := by
  by_contra h
  push Not at h
  have huw' : (u : ℝ) < w := by exact_mod_cast huw
  have hη : ∀ v ∈ Icc u w, e.η (s + v) = e.η (s + u) := fun v hv => by
    have hv' : (v : ℝ) ≤ w := by exact_mod_cast hv.2
    rw [← (inward_tip_spec hg (by linarith : s + v ≤ T)).2.2, h v hv,
      (inward_tip_spec hg (by linarith : s + u ≤ T)).2.2]
  have htr : e.trace (s + w) = e.trace (s + u) := by
    apply Subset.antisymm
    · refine insert_subset_insert ?_
      rintro _ ⟨r, hr, rfl⟩
      rcases le_total r (s + u) with h1 | h1
      · exact ⟨r, h1, rfl⟩
      · refine ⟨s + u, mem_Iic.2 le_rfl, ?_⟩
        have h2 : (0 : ℝ) ≤ r - s := by have := u.2; have : (0 : ℝ) ≤ u := this; linarith
        have h3 := hη ⟨r - s, h2⟩ ⟨by show (u : ℝ) ≤ r - s; linarith, by
          show r - s ≤ (w : ℝ); have : r ≤ s + w := hr; linarith⟩
        have h4 : s + ((⟨r - s, h2⟩ : ℝ≥0) : ℝ) = r := by show s + (r - s) = r; ring
        exact h3.symm.trans (congrArg e.η h4)
    · exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))
  have h1 := capOf_trace hg hw
  have h2 := capOf_trace hg (by linarith : s + u ≤ T)
  rw [htr, h2] at h1
  linarith

end Ray

variable {γ : Ray}

theorem past_U (h : N25_6Fin.Walks V₀ γ) {i j : ℕ} (hij : i ≤ j) :
    EqOn (γ i).U (γ j).U (Iic (Ray.endTime V₀ γ i)) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ j hij ih =>
    intro t ht
    rw [ih ht]
    set τ := (γ (j + 1)).exitTime (exhauster V₀ j)
    have he : (γ (j + 1)).absolute τ = γ j := (h.cons j).2
    have hτ : Ray.endTime V₀ γ j ≤ τ := by
      by_contra! hlt
      have h1 := (h.cons j).1.2.1 τ hlt
      have h2 : ∀ u, (γ j).η u = (γ (j + 1)).η (min τ u) := fun u =>
        (congrArg (fun a : PlaneRay => a.η u) he).symm
      apply (h.cons j).1.1
      change (γ j).η (Ray.endTime V₀ γ j) ∈ _
      rw [h2, min_eq_left hlt.le, ← min_self τ, ← h2]
      exact h1
    have h3 : (γ j).U t = (γ (j + 1)).U (min τ t) := (congrArg (fun a : PlaneRay => a.U t) he).symm
    rw [h3, min_eq_right ((mem_Iic.1 ht).trans ((h.past hij).1.trans hτ))]

theorem trace_past (h : N25_6Fin.Walks V₀ γ) {i j : ℕ} (hij : i ≤ j) {t : ℝ} (ht : t ≤ Ray.endTime V₀ γ i) :
    (γ i).trace t = (γ j).trace t := by
  show insert 0 _ = insert 0 _
  rw [((h.past hij).2.mono (Iic_subset_Iic.2 ht)).image_eq]

theorem inward_past (h : N25_6Fin.Walks V₀ γ) {i j : ℕ} (hij : i ≤ j) {s : ℝ} {t : ℝ≥0}
    (ht : s + t ≤ Ray.endTime V₀ γ i) : ((γ i).inward s).tip t = ((γ j).inward s).tip t := by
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

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ}

theorem exists_tips (h : N25_6Fin.Walks V₀ γ) (C : Corr K o s G k₀ Q δ) {τ : ℝ} {n₀ : ℕ}
    (hK : (γ n₀).trace τ = K) (ho : o.a.w = -(γ n₀).U τ) (hKs : K ⊆ closedBall 0 (1 / 2))
    (hτ : τ < Ray.endTime V₀ γ n₀) {N : ℕ → Nest} {ι : ℕ → ℕ} (hι : ∀ n, n₀ ≤ ι n)
    (hmaps : ∀ n, MapsTo (localCoord ((γ n₀).inv τ) ∘ o.f) (closure (points (N n).outer.inside))
      (points (exhauster V₀ (ι n)))) :
    Tips o G k₀ δ N (fun n => (γ (ι n)).inward τ) (fun n => (Ray.endTime V₀ γ (ι n) - τ).toNNReal) ∧
      ∀ n, ∀ t : ℝ≥0, t ≤ (Ray.endTime V₀ γ (ι n) - τ).toNNReal →
        F K (((γ (ι n)).inward τ).tip t) = (γ (ι n)).η (τ + t) := by
  have hlt : ∀ n, τ < Ray.endTime V₀ γ (ι n) := fun n => hτ.trans_le (h.past (hι n)).1
  have hb : ∀ n, ((Ray.endTime V₀ γ (ι n) - τ).toNNReal : ℝ) = Ray.endTime V₀ γ (ι n) - τ := fun n =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hlt n).le)
  have hle : ∀ n, ∀ t : ℝ≥0, t ≤ (Ray.endTime V₀ γ (ι n) - τ).toNNReal →
      τ + t ≤ Ray.endTime V₀ γ (ι n) := fun n t ht => by
    have h1 : (t : ℝ) ≤ ((Ray.endTime V₀ γ (ι n) - τ).toNNReal : ℝ) := by exact_mod_cast ht
    rw [hb] at h1; linarith
  have htr : ∀ n, (γ (ι n)).trace τ = K := fun n => by rw [← hK]; exact (trace_past h (hι n) hτ.le).symm
  have hF : ∀ n, ∀ t : ℝ≥0, t ≤ (Ray.endTime V₀ γ (ι n) - τ).toNNReal →
      F K (((γ (ι n)).inward τ).tip t) = (γ (ι n)).η (τ + t) := fun n t ht => by
    rw [← htr n]; exact (inward_tip_spec (h.geo (ι n)) (hle n t ht)).2.2
  refine ⟨⟨fun n => Real.toNNReal_pos.2 (sub_pos.2 (hlt n)), fun n => ?_, fun n t ht => ?_, fun n => ?_,
    fun n u w huw hw => ?_, fun n m t hn hm => ?_, fun n => ?_, ?_⟩, hF⟩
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
    have h4 : (localCoord ((γ n₀).inv τ) ∘ o.f) p = (γ (ι n)).η (Ray.endTime V₀ γ (ι n)) := by
      show localCoord ((γ n₀).inv τ) (o.f p) = _
      rw [h3, he]
      have h5 : τ + ((Ray.endTime V₀ γ (ι n) - τ).toNNReal : ℝ) = Ray.endTime V₀ γ (ι n) := by rw [hb]; ring
      rw [h5] at h2; exact h2
    rw [h4] at h1
    exact (h.cons (ι n)).1.1 h1
  · -- the capacity stays bounded while the ray is seen in the corridor
    refine ⟨Real.log 3 - τ, fun n T hT hall => ?_⟩
    have hz := C.hz
    have hsub : (γ (ι n)).trace (τ + T) ⊆ closedBall 0 3 := by
      have h0 : (γ (ι n)).trace τ ⊆ closedBall 0 3 := by
        rw [htr]; exact hKs.trans (closedBall_subset_closedBall (by norm_num))
      rintro z (rfl | ⟨r, hr, rfl⟩)
      · exact mem_closedBall_self (by norm_num)
      · rcases le_total r τ with h1 | h1
        · exact h0 (Or.inr ⟨r, h1, rfl⟩)
        · let t : ℝ≥0 := ⟨r - τ, sub_nonneg.2 h1⟩
          have ht : t ≤ T := by
            show r - τ ≤ (T : ℝ); have : r ≤ τ + T := hr; linarith
          have h2 := hF n t (ht.trans hT)
          have h3 : τ + (t : ℝ) = r := by show τ + (r - τ) = r; ring
          rw [h3] at h2
          rw [← h2]
          obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hall t ht
          have hn := (inward_tip_spec (h.geo (ι n)) (hle n t (ht.trans hT))).1
          rw [← he]
          rw [← he] at hn
          have hi : 0 ≤ v.im := by
            by_contra h4
            have h4 := not_le.1 h4
            have hvb : v ∈ ball (0 : ℂ) δ := hv.resolve_left fun h5 => lt_asymm h4 h5
            have h5 : (hat G k₀ v).im < 0 := by
              rw [C.chart.hat_ball hvb]
              exact C.chart.flat.down v (by rwa [Complex.ofReal_zero]) h4
            have h6 : 1 < ‖o.f (hat G k₀ v)‖ := one_lt_norm_f hz h5 (C.hat_pole hv)
            linarith
          rcases (C.closure_disc hv hi).2.2.2 with h4 | h4
          · exact closedBall_subset_closedBall (by norm_num) (hKs h4)
          · rw [mem_closedBall_zero_iff]
            have h5 : ‖F K (o.f (hat G k₀ v)) + Complex.I‖ < 2 := h4.2
            calc ‖F K (o.f (hat G k₀ v))‖ = ‖(F K (o.f (hat G k₀ v)) + Complex.I) - Complex.I‖ := by
                  rw [add_sub_cancel_right]
              _ ≤ _ := norm_sub_le _ _
              _ ≤ 3 := by rw [Complex.norm_I]; linarith
    have h1 := (hull_trace (h.geo (ι n)) (hle n T hT)).cap_le hsub
    rw [capOf_trace (h.geo (ι n)) (hle n T hT)] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith

end IGBlueprint.Lib.N27_1Fin
