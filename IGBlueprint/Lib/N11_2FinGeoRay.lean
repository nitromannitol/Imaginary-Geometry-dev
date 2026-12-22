import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N13_2FinSG
import InteractingSLE.WangWu.ChamberCross
import InteractingSLE.Foundations.Harmonic.MaxPrinciple

/-!
# Node 11.2, the step `Geo`: the ray from the tip separates the two banks

`exists_ray`: in a slit chart of a stub whose tip is its first point at distance `L`, the preimage of the ray from
the tip to infinity is a path from `0` to `∞` on which the chart has modulus at least `L`.
`not_joined`: the points `1` and `-1` are not joined in the closed half-plane off this path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_2FinGeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N7_3Fin (map_facts start_mem finish_mem)
open IGBlueprint.Lib.N9_4Fin (kap kap_pt kap_pole kap_shut kap_inj kap_continuousOn mem_shut)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} {L : ℝ}

/-- A finite point is not sent to the pole. -/
theorem ne_pole (hs : Slit b h r) {w : ℂ} (hw : 0 ≤ w.im) : h (pt w) ≠ pole := fun e =>
  OnePoint.coe_ne_infty w (hs.pol _ (mem_shut.2 hw) e)

theorem pt_loc (hs : Slit b h r) {w : ℂ} (hw : 0 ≤ w.im) : pt (localCoord h w) = h (pt w) :=
  pt_value (ne_pole hs hw)

/-- **The preimage of the ray from the tip.** -/
theorem exists_ray (sb : Stub b) (hs : Slit b h r) (hL : 0 < L) (hT : ‖value b.finish‖ = L)
    (hin : ∀ u ∈ Ico (0 : ℝ) 1, ‖value (b.run u)‖ < L) :
    ∃ c : Curve, c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ kor ∧
      ∀ w : ℂ, 0 ≤ w.im → pt w ∈ c.trace → L ≤ ‖localCoord h w‖ := by
  set T := value b.finish with hTd
  have hTb : pt T = b.finish := sb.pt_val ⟨zero_le_one, le_rfl⟩
  have hTH : 0 < T.im := mem_half.1 (hTb ▸ sb.finish_mem)
  have hT0 : T ≠ 0 := by rintro e; rw [e] at hTH; simp at hTH
  have hfine := hs.fine sb
  set g : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (-T⁻¹) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hex : ∀ t < 1, exchange (pt (g t)) = pt (((1 - t)⁻¹ : ℝ) * T) := fun t ht => by
    have h1 : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 ht).ne'
    rw [N6_3.exchange_pt (mul_ne_zero h1 (neg_ne_zero.2 (inv_ne_zero hT0)))]
    congr 1
    show -(((1 - t : ℝ) : ℂ) * (-T⁻¹))⁻¹ = _
    push_cast at h1 ⊢
    field_simp
  have hg1 : g 1 = 0 := by simp [hg]
  have hg0 : ∀ t < 1, 0 < (((1 - t)⁻¹ : ℝ) * T : ℂ).im := fun t ht => by
    rw [Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 (sub_pos.2 ht)) hTH
  have hgH : ∀ t < 1, pt (g t) ∈ half := fun t ht => by
    have h1 : exchange (exchange (pt (g t))) ∈ half := by
      rw [hex t ht]
      exact Fine.exch.up (mem_half.2 (hg0 t ht))
    rwa [exch_exch] at h1
  set e₀ := cv g hgc with he₀
  have t0 : e₀.trace = pt '' (g '' Icc 0 1) := cv_trace _
  have k0 : e₀.trace ⊆ kor := by
    rw [t0]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, hg1]; exact kor_zero
    · exact kor_half (hgH t h1)
  obtain ⟨m1, m2, m3⟩ := map_facts (k0.trans kor_shut) Fine.exch.cont
  set e := e₀.map exchange with he
  have es : e.start = b.finish := by
    rw [m1, he₀, cv_start, hex 0 zero_lt_one, ← hTb]; simp
  have ef : e.finish = pole := by
    rw [m2, he₀, cv_finish, hg1, N7_1C.exchange_zero]
  have et : ∀ p ∈ e.trace, p = pole ∨ ∃ t ∈ Ico (0 : ℝ) 1, p = pt (((1 - t)⁻¹ : ℝ) * T) := by
    rw [m3, t0]
    rintro _ ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · left; rw [h1, hg1, N7_1C.exchange_zero]
    · exact Or.inr ⟨t, ⟨ht.1, h1⟩, hex t h1⟩
  have hn : ∀ t ∈ Ico (0 : ℝ) 1, ‖(((1 - t)⁻¹ : ℝ) * T : ℂ)‖ = (1 - t)⁻¹ * L := fun t ht => by
    rw [norm_mul, hT, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 ht.2))]
  have hle : ∀ t ∈ Ico (0 : ℝ) 1, 1 ≤ (1 - t)⁻¹ := fun t ht =>
    (one_le_inv₀ (sub_pos.2 ht.2)).2 (by linarith [ht.1])
  have hsub : e.trace ⊆ h '' kor := by
    intro p hp
    rcases et p hp with rfl | ⟨t, ht, rfl⟩
    · exact ⟨pole, kor_pole, hs.chart.2.2⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · refine ⟨pt 0, kor_zero, ?_⟩
      rw [hs.chart.2.1, ← hTb, ← h1]; simp
    · have h2 : pt (((1 - t)⁻¹ : ℝ) * T) ∈ half \ b.trace := by
        refine ⟨mem_half.2 (hg0 t ht.2), ?_⟩
        rintro ⟨u, hu, eu⟩
        have h3 : value (b.run u) = ((1 - t)⁻¹ : ℝ) * T := by rw [eu]; rfl
        have h4 : ‖value (b.run u)‖ ≤ L := by
          rcases hu.2.eq_or_lt with h5 | h5
          · rw [h5]; exact hT.le
          · exact (hin u ⟨hu.1, h5⟩).le
        rw [h3, hn t ht] at h4
        have h5 : 1 < (1 - t)⁻¹ := (one_lt_inv₀ (sub_pos.2 ht.2)).2 (by linarith)
        nlinarith
      rw [← hs.chart.1.1.2.2.1.image_eq] at h2
      exact image_mono kor_half h2
  obtain ⟨c1, c2, c3, c4, -⟩ := hfine.lift hsub
  set c := e.map (InverseOn h (closure half)) with hc
  refine ⟨c, ?_, ?_, c1, fun w hw hwc => ?_⟩
  · exact hs.tip _ (kor_shut (c1 (start_mem c))) (c3.trans es)
  · exact hs.pol _ (kor_shut (c1 (finish_mem c))) (c4.trans ef)
  · have h1 : h (pt w) ∈ e.trace := by
      rw [← c2, (map_facts (c1.trans kor_shut) hfine.cont).2.2]; exact ⟨_, hwc, rfl⟩
    rcases et _ h1 with h2 | ⟨t, ht, h2⟩
    · exact absurd h2 (ne_pole hs hw)
    · have h3 : localCoord h w = ((1 - t)⁻¹ : ℝ) * T := by
        show value (h (pt w)) = _
        rw [h2]; rfl
      rw [h3, hn t ht]
      nlinarith [hle t ht]

/-- The closed half-plane off a curve. -/
def off (c : Curve) : Set ℂ := {w | 0 ≤ w.im ∧ pt w ∉ c.trace}

/-- **The path from `0` to `∞` separates `1` from `-1`.** -/
theorem not_joined {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole) (hc : c.trace ⊆ kor) :
    ¬ JoinedIn (off c) 1 (-1) := by
  rintro ⟨q, hq⟩
  have hI : 0 < Complex.I.im := by simp
  have hcs := hc.trans kor_shut
  have k1 : kap Complex.I (pt 1) = -Complex.I := by
    rw [kap_pt, div_eq_iff (N9_4Fin.den_ne hI (by simp))]
    simp only [Complex.conj_I]
    linear_combination Complex.I_sq
  have k2 : kap Complex.I (pt (-1)) = Complex.I := by
    rw [kap_pt, div_eq_iff (N9_4Fin.den_ne hI (by simp))]
    simp only [Complex.conj_I]
    linear_combination -Complex.I_sq
  have k0 : kap Complex.I (pt 0) = -1 := by
    rw [kap_pt, div_eq_iff (N9_4Fin.den_ne hI (by simp))]
    simp
  have hqc : Continuous fun t : ℝ => q.extend t := q.continuous_extend
  have hqm : ∀ t, q.extend t ∈ off c := fun t => by
    show q (projIcc 0 1 zero_le_one t) ∈ _; exact hq _
  obtain ⟨s, hs, t, ht, e⟩ := InteractingSLE.WangWu.disc_crossing
    (P := fun s => kap Complex.I (c.run s)) (Q := fun t => kap Complex.I (pt (q.extend t)))
    ((kap_continuousOn hI).comp (N17_2Window.continuous_run c).continuousOn fun s hs => hcs ⟨s, hs, rfl⟩)
    ((kap_continuousOn hI).comp (OnePoint.continuous_coe.comp hqc).continuousOn
      fun t _ => mem_shut.2 (hqm t).1)
    (fun s hs => kap_shut hI (hcs ⟨s, hs, rfl⟩)) (fun t _ => kap_shut hI (mem_shut.2 (hqm t).1))
    (by show kap Complex.I c.start = _; rw [h0, k0]) (by show kap Complex.I c.finish = _; rw [h1, kap_pole])
    (by simp [k1]) (by simp [k1]) (by simp [k2]) (by simp [k2])
  have h2 := kap_inj hI (hcs ⟨s, hs, rfl⟩) (mem_shut.2 (hqm t).1) e
  exact (hqm t).2 (h2 ▸ ⟨s, hs, rfl⟩)

end IGBlueprint.Lib.N11_2FinGeo
