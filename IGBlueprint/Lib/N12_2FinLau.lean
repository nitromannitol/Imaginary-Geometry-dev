import IGBlueprint.Lib.N12_2FinPas
import IGBlueprint.Lib.N12_1FinRem
import IGBlueprint.Lib.N13_1FinTwo
import IGBlueprint.Lib.N10_9FinLo

/-!
# Node 12.2: launches of the second pass

* `thn_cht`: a chart of the half-plane keeps sets without a real interval;
* `launch`: next to a launch of an active piece of the second pass there are points of the first path outside of a given set without
  a real interval;
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)
open IGBlueprint.Lib.N10_7Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem thn_cht {f : SphereMap} (hf : Cht f) {A : Set Sph} (hA : A ⊆ closure half) (h : Thn A) : Thn (f '' A) := by
  intro x y hxy
  by_contra hn
  push Not at hn
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set γ : ℝ → Sph := fun t => InverseOn f (closure half) (realPt t) with hγ
  have h0 : ∀ t ∈ Icc x y, γ t ∈ A ∧ f (γ t) = realPt t := fun t ht => by
    obtain ⟨q, hq, e⟩ := hn t ht
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := f) (K := closure half) ⟨q, hA hq, e⟩
    have h3 : γ t = q := hf.inj h1 (hA hq) (h2.trans e.symm)
    exact ⟨h3 ▸ hq, h2⟩
  have hinj : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, γ a = γ b → a = b := fun a ha b hb e =>
    realPt_inj (by rw [← (h0 a ha).2, ← (h0 b hb).2, e])
  have key : ∀ u v, x ≤ u → u < v → v ≤ y → ∃ t ∈ Icc u v, γ t = pole := by
    intro u v hu huv hv
    by_contra hp
    push Not at hp
    have hsub : Icc u v ⊆ Icc x y := Icc_subset_Icc hu hv
    obtain ⟨x', y', h1, h2⟩ := N12_1Fin.interval (γ := γ) huv
      ((N14_1.continuousOn_inverseOn hK hf.cont hf.inj).comp N4_5ZE.continuous_realPt.continuousOn
        fun t ht => ⟨γ t, hA (h0 t (hsub ht)).1, (h0 t (hsub ht)).2⟩)
      (fun a ha b hb e => hinj a (hsub ha) b (hsub hb) e) fun t ht => by
        obtain ⟨h1, h2⟩ := h0 t (hsub ht)
        rcases closed_cases (hA h1) with h3 | h3 | h3
        · exact absurd (h2 ▸ hf.up h3) (realPt_not_half t)
        · exact absurd h3 (hp t ht)
        · exact h3
    obtain ⟨z, hz, h3⟩ := h x' y' h1
    obtain ⟨t, ht, e⟩ := h2 z hz
    exact h3 (e ▸ (h0 t (hsub ht)).1)
  obtain ⟨t, ht, e⟩ := key x (x + (y - x) / 3) le_rfl (by linarith) (by linarith)
  obtain ⟨t', ht', e'⟩ := key (x + 2 * (y - x) / 3) y (by linarith) (by linarith) le_rfl
  have := hinj t ⟨ht.1, by linarith [ht.2]⟩ t' ⟨by linarith [ht'.1], ht'.2⟩ (e.trans e'.symm)
  linarith [ht.2, ht'.1]

variable {r : SideRun} {e : End} {h : HField}

/-- The points of the first path, in the order of the second pass. -/
def sh (r : SideRun) (h : HField) (x : ℝ) : Sph := r.frame h (true, 0) (bp r.s.opp x)

theorem sh_cont (H : RunOK r e h) : Continuous (sh r h) :=
  (H.frame_cht true).cont.comp_continuous (bp_cont _) fun _ => realPt_mem _

theorem bp_inj (s : Side) : Function.Injective (bp s) := fun _ _ h => mul_left_cancel₀ (sign_ne s) (realPt_inj h)

theorem sh_inj (H : RunOK r e h) : Function.Injective (sh r h) := fun _ _ hxy =>
  bp_inj _ ((H.frame_cht true).inj (realPt_mem _) (realPt_mem _) hxy)

theorem sh_eq {y : ℝ} (hy : y ≠ 0) : sh r h y = r.disk.chart ((r.up h).retained.chart (realPt (r.s.sign * y⁻¹))) := by
  show r.disk.chart ((r.up h).retained.chart (exchange (realPt (r.s.opp.sign * y)))) = _
  rw [N13_1Fin.exch_sign hy, N9_3Fin.opp_opp]

/-- **Next to a launch of the second pass.** -/
theorem launch (H : RunOK r e h) {n : ℕ} (h0 : ((psg r h true).cursor n).done = false) (hr : ((psg r h true).cursor n).w.ready)
    {t : ℝ} (ht : Pos (psg r h true) n t) {Q : Set Sph} (hQ : Thn Q) {δ : ℝ} (hδ : 0 < δ) : ∃ x ∈ Ioo t (t + δ), sh r h x ∉ Q := by
  obtain ⟨t', ht', hv⟩ := ready_val (H.ord true) (H.val true) (H.reg true) h0 hr ht
  obtain ⟨m, m0, m1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  have hg := (end_at (H.ord false) (H.val false) (H.reg false) m0 m1).1
  obtain ⟨hrv, -, hS1⟩ := data_of_remaining hg
  have hae := hg.2.2.2.2.2.2.1.2.2
  have hnn := ht.nn
  set b := min t' (t + δ) with hb
  have htb : t < b := lt_min ht' (by linarith)
  set c := (t + b) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hcb : c < b := by rw [hc]; linarith
  have hfin : ((fun m : ℝ × ℝ => m.1) '' {m | m ∈ (r.up h).remaining.steps}).Finite := Set.Finite.image _ (List.finite_toSet _)
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun m : ℝ × ℝ => m.1) '' {m | m ∈ (r.up h).remaining.steps} :=
    compl_mem_ae_iff.2 (hfin.measure_zero _)
  obtain ⟨x, hx, hx1, hx2⟩ := N12_1Fin.ae_pick (hae.and (ae_restrict_of_ae h1)) (inv_nonneg.2 (hc0.trans hcb).le)
    ((inv_lt_inv₀ (hc0.trans hcb) hc0).2 hcb)
  have hx0 : 0 < x := (inv_pos.2 (hc0.trans hcb)).trans hx.1
  have hy1 : c < x⁻¹ := (lt_inv_comm₀ hx0 hc0).1 hx.2
  have hy2 : x⁻¹ < b := (inv_lt_comm₀ (hc0.trans hcb) hx0).1 hx.1
  have hy0 : 0 < x⁻¹ := inv_pos.2 hx0
  have hty : t < x⁻¹ := lt_trans (by rw [hc]; linarith) hy1
  have h2 := hv x⁻¹ ⟨hty, hy2.trans_le (min_le_left _ _)⟩
  have h3 : (r.up h).remaining.flip.val x⁻¹ = -(r.up h).remaining.val (x⁻¹)⁻¹ :=
    flip_val' hrv hy0 fun m hm he => hx2 ⟨m, hm, he.trans (inv_inv x)⟩
  have h2' : 0 < (r.up h).remaining.flip.val x⁻¹ := h2
  rw [h3, inv_inv] at h2'
  have h4 : (r.up h).original x := by
    by_contra hno
    have h5 : (r.up h).remaining.val x = 0 := hx1.trans (ite_eq_right hno)
    rw [h5] at h2'; simp at h2'
  have h5 : ∀ᶠ y in 𝓝 x⁻¹, (r.up h).retained.chart (realPt (r.s.sign * y⁻¹)) ∈ r.s.physicalRay ∧ y ∈ Ioo t b := by
    refine Filter.Eventually.and ?_ (Ioo_mem_nhds hty hy2)
    have h6 : Tendsto (fun y : ℝ => y⁻¹) (𝓝 x⁻¹) (𝓝 x) := by
      have := tendsto_inv₀ hy0.ne'
      rwa [inv_inv] at this
    exact h6.eventually h4
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
  have h7 : ∀ y ∈ Icc (x⁻¹ - ε / 2) (x⁻¹ + ε / 2), y ∈ Metric.ball x⁻¹ ε := fun y hy => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  obtain ⟨u, v, huv, h8⟩ := N12_1Fin.interval (γ := sh r h) (a := x⁻¹ - ε / 2) (b := x⁻¹ + ε / 2) (by linarith)
    (sh_cont H).continuousOn (sh_inj H).injOn fun y hy => by
      obtain ⟨a1, a2⟩ := h6 y (h7 y hy)
      rw [sh_eq (hnn.trans_lt a2.1).ne']
      have a3 : r.disk.chart ((r.up h).retained.chart (realPt (r.s.sign * y⁻¹))) ∈ Rim r.s :=
        H.disk_rim.subset ⟨_, Or.inr (Or.inr a1), rfl⟩
      rcases rim_cases a3 with a4 | ⟨z, -, a4⟩
      · exfalso
        obtain ⟨z, -, hz⟩ := a1
        rw [← hz] at a4
        exact OnePoint.coe_ne_infty _ (H.mid.emb.inj (realPt_mem _) N17_2Chart.pole_mem (a4.trans H.mid.emb.inf.symm))
      · exact ⟨z, a4⟩
  obtain ⟨z, hz, hzQ⟩ := hQ u v huv
  obtain ⟨y, hy, e⟩ := h8 z hz
  obtain ⟨-, a2⟩ := h6 y (h7 y hy)
  exact ⟨y, ⟨a2.1, a2.2.trans_le (min_le_right _ _)⟩, by rw [e]; exact hzQ⟩

end IGBlueprint.Lib.N12_2Fin
