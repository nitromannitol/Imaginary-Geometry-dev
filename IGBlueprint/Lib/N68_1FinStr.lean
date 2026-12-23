import IGBlueprint.Lib.N47_4FinPin
import IGBlueprint.Lib.N47_4FinUnq
import IGBlueprint.Lib.N64_2FinSlL

/-!
# Node 68.1: the pins of the chosen chart

`stq_strong`: the version of `N47_4Fin.cell_strong` for the band of a target frame: every pin of the chosen chart of the cell is right. It is used in
`Lib/N68_1FinUnq.lean` for the uniqueness of the data of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq)
open IGBlueprint.Lib.N47_2Fin.Pie (root tr_inj tr_half)
open IGBlueprint.Lib.N47_4Fin (OneLift Strong pin_free first_simple esc_uniq SameCell valid_uniq one_fix)
open IGBlueprint.Lib.N64_2Fin (Stq)

variable {K : ℝ} {p : Word × ℝ} {L R : Curve} {n : ℕ} {c : Cod}
variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {S : ℂ → ℂ → ℝ} {ρ : ℝ} {b : Steps}

/-- **The pins of a cell at both sides**, for the band of a frame. -/
theorem stq_strong (h : Stq d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c) (hB : Btw (Z .left) (Z .right) n)
    (hO : OneLift K p (Z .left) (Z .right)) (hL : Wide (Gx d f) l S) (hρ : 0 < ρ) :
    Strong (cellAt d u f S c ρ b) u (Z.projected (d.place u ∘ f)) := by
  intro s t ht v hv x hx y hy hhalf et ev a ha
  have hZs : s.select (Z .left) (Z .right) = Z s := by cases s <;> rfl
  obtain ⟨hs, hh⟩ := h.half_walk s
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hs hh
  set W := vl (Z s) with hW
  set Φ : SphereMap := translate ((root d : ℝ) : ℂ) ∘ f with hΦ
  have hsub : (Z s).trace ⊆ closure half := hh.2.2
  have hPc := (placeStep d u h.u h.e h.e0).1
  have hPcl : closure disc = d.place u '' closure half := (N38_1Fin.frontier_strip (strip_place h.u h.e h.e0)).2.1
  have hoc : ContinuousOn (toOut u) (closure disc) :=
    (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u h.u)).continuousOn
  have e1 : ((Z.projected (d.place u ∘ f)) s).map (toOut u) = (Z s).map Φ := by
    show ((Z s).map (d.place u ∘ f)).map (toOut u) = _
    rw [N17_2Chart.map_map compact_chalf compact_cdisc hsub (hPc.comp h.geo.cont h.geo.maps) (fun x hx => by
      rw [hPcl]; exact mem_image_of_mem _ (h.geo.maps hx)) hoc]
    exact N17_2Chart.map_congr hsub fun x hx => h.out_eq hx
  rw [e1] at hhalf et ev ha
  have hΦc : ContinuousOn Φ (Z s).trace := (N5_2.continuous_translate _).comp_continuousOn (h.geo.cont.mono hsub)
  have hΦi : InjOn Φ (Z s).trace := fun x hx y hy e => h.geo.inj_seen (h.walk_seen s hx) (h.walk_seen s hy) (tr_inj _ e)
  obtain ⟨σ, hσ⟩ := exists_seen hΦc hΦi
  have hrun : ∀ r ∈ Ico (0 : ℝ) 1, Φ ((Z s).run r) = pt (Gx d f (W r)) := fun r hr => by
    have h1 := pt_vl hs hh hr
    rw [← h1]
    show translate _ (f (pt (W r))) = _
    rw [h.pt_loc (cl_iff.2 (p1.up r hr))]; rfl
  have hinjW : ∀ r t, 0 ≤ r → r < t → t < 1 → Gx d f (W r) ≠ Gx d f (W t) := fun r t h1 h2 h3 e => by
    have hr : r ∈ Ico (0 : ℝ) 1 := ⟨h1, h2.trans h3⟩
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h1.trans h2.le, h3⟩
    have h4 : Φ ((Z s).run r) = Φ ((Z s).run t) := by rw [hrun r hr, hrun t ht, e]
    exact h2.ne (hs (Ico_subset_Icc_self hr) (Ico_subset_Icc_self ht)
      (hΦi (run_mem _ (Ico_subset_Icc_self hr)) (run_mem _ (Ico_subset_Icc_self ht)) h4))
  obtain ⟨A, hA1, hA2, hA3⟩ := escape hL p1 p3 hinjW
  obtain ⟨a₀, ha1, ha2⟩ := escape_curve hσ (v := Gx d f ∘ W) (fun r hr => by rw [hrun r hr]; rfl) hA1 hA2
  -- the times
  obtain ⟨t₀, ht₀, rfl⟩ := hσ.surj (y := t) (Ico_subset_Icc_self ht)
  obtain ⟨v₀, hv₀, rfl⟩ := hσ.surj (y := v) ⟨ht.1.trans hv.1.le, hv.2.le⟩
  have htv : t₀ < v₀ := (hσ.mono.lt_iff_lt ht₀ hv₀).1 hv.1
  have hv1 : v₀ < 1 := (hσ.mono.lt_iff_lt hv₀ ⟨zero_le_one, le_rfl⟩).1 (by rw [hσ.one]; exact hv.2)
  have ht' : t₀ ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1, htv.trans hv1⟩
  have hv' : v₀ ∈ Ico (0 : ℝ) 1 := ⟨hv₀.1, hv1⟩
  have hat : ∀ (r x : ℝ), r ∈ Ico (0 : ℝ) 1 → ((Z s).map Φ).run (σ r) = (cellAt d u f S c ρ b).chart u (realPt x) →
      (Z s).run r = pt (c.f ((ρ * x : ℝ) : ℂ)) := fun r x hr e => by
    rw [hσ.run r (Ico_subset_Icc_self hr), hrun r hr, show realPt x = pt ((x : ℝ) : ℂ) from rfl, h.cell_chart hc hρ (real_cl _)] at e
    have h1 := OnePoint.coe_injective e
    have h2 := h.gx_inj (cl_iff.2 (p1.up r hr)) (Stq.code_cl hc (dil_mem hρ (real_cl x))) (by
      rw [show pt (W r) = _ from pt_vl hs hh hr]; exact h.walk_seen s (run_mem _ (Ico_subset_Icc_self hr))) (h.code_seen hc (dil_mem hρ (real_cl x))) h1
    rw [← pt_vl hs hh hr, Complex.ofReal_mul, ← h2]
  have ex := hat t₀ x ht' et
  have ey := hat v₀ y hv' ev
  have hray : ∀ {x : ℝ}, x ∈ s.ray → ρ * x ∈ s.ray := fun {x} hx => by
    have h1 : 0 < s.sign * x := hx
    show 0 < s.sign * (ρ * x)
    rw [mul_left_comm]; exact mul_pos hρ h1
  have ht0 : 0 < t₀ := by
    have h1 := hc.geom.times h.ord.1 h.ord.2.1 s (x := 0) (y := ρ * x) (by simp) (le_of_lt (hray hx)) (by
      rw [abs_zero, abs_pos]
      rintro e
      have : 0 < s.sign * (ρ * x) := hray hx
      rw [e, mul_zero] at this; exact lt_irrefl _ this)
    rw [hZs, ← ex, first_simple hs ht₀] at h1
    exact (N2_9.firstTime_nonneg _ _).trans_lt h1
  have hin : ∀ r ∈ Icc t₀ v₀, (Z s).run r ∈ half := fun r hr => by
    have hr1 : r ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1.trans hr.1, hr.2.trans_lt hv1⟩
    have hrI := Ico_subset_Icc_self hr1
    have h1 : Φ ((Z s).run r) ∈ half := by
      rw [← hσ.run r hrI]
      refine hhalf ?_
      rw [N15_1.trace_part _ ht.1 hv.1.le hv.2.le]
      exact ⟨σ r, ⟨hσ.mono.monotoneOn ht₀ hrI hr.1, hσ.mono.monotoneOn hrI hv₀ hr.2⟩, rfl⟩
    have h2 : f ((Z s).run r) ∈ half := (tr_half _).1 h1
    have h3 := pt_vl hs hh hr1
    rcases (p1.up r hr1).lt_or_eq with h4 | h4
    · rw [← h3]; exact ⟨W r, h4, rfl⟩
    · exfalso
      have h5 : W r = ((W r).re : ℂ) := Complex.ext rfl (by rw [← h4]; simp)
      have h6 : (Z s).run r = realPt (W r).re := by rw [← h3]; show pt (W r) = _; rw [h5]; rfl
      by_cases h7 : (W r).re = 0
      · have h8 : W r = W 0 := by rw [h5, h7, p2]; simp
        exact (ht0.trans_le hr.1).ne' (p1.inj hr1 ⟨le_rfl, zero_lt_one⟩ h8)
      · rw [h6] at h2
        exact h.off s _ h7 (h6 ▸ run_mem _ hrI) (real_img h.geo h7 h2)
  have hh' : halfChord (s.select (Z .left) (Z .right)) := by rw [hZs]; exact hh
  have key := pin_free hO hB hc h.ord.1 h.ord.2.1 s hh' (hray hx) (hray hy) ht₀.1 htv hv1 (by rw [hZs]; exact hin) (by rw [hZs]; exact ex)
    (by rw [hZs]; exact ey)
  rw [hZs] at key
  rw [esc_uniq ha ha1 ht.1 hv.1 hv.2, ha2 _ ht' _ hv', hA3 _ _ ht₀.1 htv hv1]
  show S (W t₀) (W v₀) + br W t₀ (W v₀) = S (c.f (ρ * (x : ℂ))) (c.f (ρ * (y : ℂ))) + c.tn (ρ * (x : ℂ)) (ρ * (y : ℂ)) + _
  have wx : W t₀ = c.f (ρ * (x : ℂ)) := by show value ((Z s).run t₀) = _; rw [ex, Complex.ofReal_mul]; rfl
  have wy : W v₀ = c.f (ρ * (y : ℂ)) := by show value ((Z s).run v₀) = _; rw [ey, Complex.ofReal_mul]; rfl
  rw [← wx, ← wy, show br W t₀ (W v₀) = _ from key, Complex.ofReal_mul, Complex.ofReal_mul, add_assoc]

end IGBlueprint.Lib.N68_1Fin
