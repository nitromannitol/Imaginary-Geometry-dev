import IGBlueprint.Lib.N30_4FinSMeC
import IGBlueprint.Lib.N30_4FinSMeK
import IGBlueprint.Lib.N30_1PastRadial
import IGBlueprint.Lib.N25_1FinRays
import IGBlueprint.Lib.N25_1FinCut

/-!
# Node 30.4, starts: stopped rays and comparison of the first pieces

`rr_absolute`: a ray stopped at a time `T` up to which it is geometric is regular (`Rr`) at every earlier
time.  `cut_congr`: two regular rays with the same past up to the exit of the first one from the cap have
the same exit time and the same first piece.  `cut_of_time`: a ray stopped at `t` whose exit time is
`t - s` has the exit time and the first piece of the longer ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin

/-! ### Stopped rays -/

theorem rr_absolute {e : PlaneRay} {s T : ℝ} (he : e ∈ Good) (hg : e.geometricTo T) (hs : s ≤ T) :
    Rr (e.absolute T) s := by
  have hp := SamePast.absolute e T
  have hg' : (e.absolute T).geometricTo T := hp.geometricTo hg
  have hgo := good_absolute he T
  set a := e.absolute T with ha
  set τ : ℝ≥0 := (T - s).toNNReal with hτ
  have hτs : s + (τ : ℝ) = T := by rw [hτ, Real.coe_toNNReal _ (sub_nonneg.2 hs)]; ring
  have hle : ∀ r : ℝ≥0, r ≤ τ → s + (r : ℝ) ≤ T := fun r hr => by
    have : (r : ℝ) ≤ τ := by exact_mod_cast hr
    linarith
  obtain ⟨hlim, -, -, hall⟩ := hg'
  obtain ⟨hX, htip, hcont, hstep⟩ := hall s hs
  have hW : Continuous (a.inward s).W :=
    continuous_const.sub ((hgo.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hU : ∀ v : ℝ≥0, a.U (s + ((τ + v : ℝ≥0) : ℝ)) = a.U T := fun v => by
    show e.U (min T _) = e.U (min T T)
    rw [min_self, min_eq_left]
    have := v.coe_nonneg
    push_cast; linarith
  have hconst : ∀ v, (a.inward s).W (τ + v) = (a.inward s).W τ := fun v => by
    show a.w s - (a.U (s + ((τ + v : ℝ≥0) : ℝ)) - a.U s) = a.w s - (a.U (s + (τ : ℝ)) - a.U s)
    rw [hU, hτs]
  have hgen := gen_stopped hW hconst (fun r hr => (hstep r (hle r hr)).1)
    (hcont.mono fun r hr => hle r hr.2)
  exact ⟨⟨⟨hgo.1, hgo.2.1⟩, hgo.2.2⟩, hlim, hX, htip, hgen.2.continuousOn, fun r _ => hgen.1 r⟩

theorem samePast_trans {a b c : PlaneRay} {T : ℝ} (h : SamePast a b T) (h' : SamePast b c T) : SamePast a c T :=
  ⟨h.U.trans h'.U, h.X.trans h'.X, h.η.trans h'.η⟩

variable {p : Seed} {V : Window} {g : Ray}

/-- Two stages of a ray have the same past as long as both last. -/
theorem levels_past (h : Rg p V g) {a b : ℕ} {s : ℝ} (ha : s ≤ Ray.endTime V g a) (hb : s ≤ Ray.endTime V g b) :
    SamePast (g a) (g b) s := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have h1 := consistent_read h.ex h.cons h.adm hab
  have h2 : (g a).exitTime (exhauster V a) = (g b).exitTime (exhauster V a) := by
    conv_lhs => rw [← h1]
    exact (h.adm b).exitTime_restrict (h.ex.1 a).1.1 (exhausts_mono h.ex hab)
  have h3 : s ≤ (g b).exitTime (exhauster V a) := h2 ▸ ha
  have h4 := ((SamePast.absolute (g b) ((g b).exitTime (exhauster V a))).mono h3).symm
  have h5 : (g b).absolute ((g b).exitTime (exhauster V a)) = g a := h1
  rwa [h5] at h4

/-- The ray read at a live time has the past of any stage which lasts. -/
theorem clock_past (h : Rg p V g) {k : ℕ} {s t : ℝ} (hst : s ≤ t) (ht : Ray.live V g t)
    (hk : s ≤ Ray.endTime V g k) : SamePast (g k) (Ray.atClock V g t) s := by
  have h1 := Rg.clock_le ht
  exact samePast_trans (levels_past h hk (hst.trans h1)) ((SamePast.absolute _ t).mono hst)

theorem rr_clock (h : Rg p V g) {s t : ℝ} (hst : s ≤ t) (ht : Ray.live V g t) : Rr (Ray.atClock V g t) s :=
  rr_absolute (h.adm _).good ((h.adm _).geometricTo_le (Rg.clock_le ht)) hst

theorem rr_level (h : Rg p V g) {k : ℕ} {s T : ℝ} (hs : s ≤ T) (hT : T ≤ Ray.endTime V g k) :
    Rr ((g k).absolute T) s := rr_absolute (h.adm _).good ((h.adm _).geometricTo_le hT) hs

/-! ### Comparison of the first pieces -/

variable {a b : PlaneRay} {s : ℝ}

theorem tipChart_congr (h : SamePast a b s) (p : Seed) (R : ℝ) : a.tipChart p s R = b.tipChart p s R := by
  have hU := h.U (mem_Iic.2 le_rfl)
  have hX := h.X (mem_Iic.2 le_rfl)
  unfold PlaneRay.tipChart PlaneRay.V
  rw [h.lifted le_rfl, hU, hX]

theorem tip_congr {T : ℝ} (hs : s ≤ T) (h : SamePast a b T) {r : ℝ≥0} (hr : s + (r : ℝ) ≤ T) :
    (a.inward s).tip r = (b.inward s).tip r := by
  refine (N30_1PastRadial.radial_congr_past fun v hv => ?_).2.2.2
  have hv' : (v : ℝ) ≤ r := by exact_mod_cast hv.2
  have h1 := h.U (mem_Iic.2 hs)
  have h2 := h.U (mem_Iic.2 (show s + (v : ℝ) ≤ T by linarith))
  show a.w s - (a.U (s + (v : ℝ)) - a.U s) = b.w s - (b.U (s + (v : ℝ)) - b.U s)
  unfold PlaneRay.w
  rw [h1, h2]

/-- **The same past up to the exit gives the same first piece.** -/
theorem cut_congr (ha : Rr a s) (hb : Rr b s) (p : Seed) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1)
    (h : SamePast a b (s + (a.tipChart p s R).time (a.inward s))) :
    (b.tipChart p s R).time (b.inward s) = (a.tipChart p s R).time (a.inward s) ∧
      (b.tipChart p s R).cut (b.inward s) = (a.tipChart p s R).cut (a.inward s) := by
  set τ := (a.tipChart p s R).time (a.inward s) with hτ
  have hs : s ≤ s + (τ : ℝ) := le_add_of_nonneg_right τ.coe_nonneg
  have ho := tipChart_congr (h.mono hs) p R
  have htip : ∀ r ≤ τ, (a.inward s).tip r = (b.inward s).tip r := fun r hr =>
    tip_congr hs h (by have : (r : ℝ) ≤ τ := by exact_mod_cast hr
                       linarith)
  obtain ⟨a1, a2, a3, -⟩ := exit_tip ha p hR hR'
  obtain ⟨b1, b2, b3, -⟩ := exit_tip hb p hR hR'
  rw [← ho] at b1 b2 b3
  rw [← ho]
  have ht : (a.tipChart p s R).time (b.inward s) = τ := by
    rcases lt_trichotomy ((a.tipChart p s R).time (b.inward s)) τ with h1 | h1 | h1
    · have := a2 _ h1
      rw [htip _ h1.le, b3] at this
      exact absurd this (lt_irrefl _)
    · exact h1
    · have := b2 _ h1
      rw [← htip _ le_rfl, a3] at this
      exact absurd this (lt_irrefl _)
  refine ⟨ht, ?_⟩
  unfold Opening.cut Curve.ofFun
  rw [ht, ← hτ]
  congr 2
  funext q
  refine propext (forall_congr' fun u => ?_)
  have hle : ((τ : ℝ) * u).toNNReal ≤ τ :=
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right τ.coe_nonneg u.2.2)
  beta_reduce
  rw [htip _ hle]

/-- **A ray stopped at its exit from the cap.** -/
theorem cut_of_time (ha : Rr a s) (hb : Rr b s) (p : Seed) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) {t T : ℝ}
    (hst : s < t) (h : SamePast a b (min t T)) (hT : s + (a.tipChart p s R).time (a.inward s) ≤ T)
    (ht : (b.tipChart p s R).time (b.inward s) = (t - s).toNNReal) :
    (b.tipChart p s R).cut (b.inward s) = (a.tipChart p s R).cut (a.inward s) := by
  have h1 : s + (((b.tipChart p s R).time (b.inward s) : ℝ≥0) : ℝ) = t := by
    rw [ht, Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]; ring
  rcases le_total (s + ((a.tipChart p s R).time (a.inward s) : ℝ)) t with h2 | h2
  · exact (cut_congr ha hb p hR hR' (h.mono (le_min h2 hT))).2
  · exact (cut_congr hb ha p hR hR' (h.symm.mono (by rw [h1]; exact le_min le_rfl (h2.trans hT)))).2.symm

end IGBlueprint.Lib.N30_4FinSMe
