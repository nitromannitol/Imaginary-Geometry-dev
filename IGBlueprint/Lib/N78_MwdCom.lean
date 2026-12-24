import IGBlueprint.Lib.N78_MwdMov
import IGBlueprint.Lib.N78_MwcLft
import IGBlueprint.Lib.N78_SlnFinGeo
import IGBlueprint.Lib.N38_1FinDn

/-!
# Node 78.1, `LensStep`: the lifts of two paths with the same tail

`Clk M m T`: the clock `T` of the path `M` on the parameter of its lifted line `m`; `exists_clk`.
`common_tail`: two paths with the same tail, whose lifts `m`, `m'` lie between the same lines `a` and `c = a + 1`, have lifts with the same tail.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk lineArc_zero lineArc_one lineArc_mid Icc_cases)
open IGBlueprint.Lib.N77_5Second (Triple pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner)

local notation "I" => unitInterval

structure Clk (M : Curve) (m : Passage) (T : ℝ → ℝ) : Prop where
  mono : StrictMonoOn T I
  cont : ContinuousOn T I
  maps : MapsTo T I I
  onto : SurjOn T I I
  zero : T 0 = 0
  one : T 1 = 1
  run : ∀ u ∈ I, M.run (T u) = ex m u

theorem m0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem m1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem exists_clk {M : Curve} {m : Passage} (h : m.lifts M) : ∃ T, Clk M m T := by
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := SeedM.line_clock (pl h.1)
  rw [h.2] at h5
  have key : ∀ (u : ℝ) (hu : u ∈ I), (E (projIcc 0 1 zero_le_one u) : ℝ) = E ⟨u, hu⟩ := fun u hu => by rw [projIcc_of_mem _ hu]
  refine ⟨fun u => E (projIcc 0 1 zero_le_one u), ⟨fun u hu v hv huv => ?_, ?_, fun u _ => (E _).2, fun v hv => ?_, ?_, ?_, fun u hu => ?_⟩⟩
  · simp only [key u hu, key v hv]
    exact h1 (show (⟨u, hu⟩ : I) < ⟨v, hv⟩ from huv)
  · exact (continuous_subtype_val.comp (E.continuous.comp continuous_projIcc)).continuousOn
  · obtain ⟨u, hu⟩ := E.surjective ⟨v, hv⟩
    refine ⟨u, u.2, ?_⟩
    show (E (projIcc 0 1 zero_le_one (u : ℝ)) : ℝ) = v
    rw [key u u.2, Subtype.coe_eta, hu]
  · rw [key 0 m0]; exact congrArg Subtype.val h3
  · rw [key 1 m1]; exact congrArg Subtype.val h4
  · show M.run (E (projIcc 0 1 zero_le_one u)) = _
    rw [key u hu]; exact h5 ⟨u, hu⟩

/-- Equal values of two lifted lines: both times are inner with equal exponentials, or both are the same end. -/
theorem ex_cases {m m' : Passage} {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (h : ex m u = ex m' v) :
    (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo (0 : ℝ) 1 ∧ Complex.exp (m.pos (lt u)) = Complex.exp (m'.pos (lt v))) := by
  rcases Icc_cases hu with rfl | rfl | hu'
  · rcases Icc_cases hv with rfl | rfl | hv'
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [ex_zero, ex_one] at h; exact (OnePoint.coe_ne_infty _ h).elim
    · rw [ex_zero, ex_mid hv'] at h; exact (Complex.exp_ne_zero _ (OnePoint.coe_injective h).symm).elim
  · rcases Icc_cases hv with rfl | rfl | hv'
    · rw [ex_zero, ex_one] at h; exact (OnePoint.infty_ne_coe _ h).elim
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [ex_one, ex_mid hv'] at h; exact (OnePoint.infty_ne_coe _ h).elim
  · rw [ex_mid hu'] at h
    obtain ⟨h1, h2⟩ := inner hv (Complex.exp_ne_zero _) h.symm
    exact Or.inr (Or.inr ⟨hu', h1, h2.symm⟩)

/-- The tail of a path, on its own clock, is constant on no interval. -/
theorem moves_tail {M : Curve} (hne : M.start ≠ M.finish) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : N78_LshFin.Moves fun s => M.run (t + (1 - t) * s) := by
  intro p q hp hpq hq hc
  have hd : 0 < 1 - t := sub_pos.2 h1
  have e1 : t + (1 - t) * p ∈ I := ⟨by nlinarith, by nlinarith⟩
  have e2 : t + (1 - t) * q ∈ I := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨v, hv1, hv2, hv⟩ := N38_1Fin.no_pause hne (s := ⟨_, e1⟩) (t := ⟨_, e2⟩) (show t + (1 - t) * p < t + (1 - t) * q by nlinarith)
  refine hv ?_
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
  have hv1 : t + (1 - t) * p ≤ (v : ℝ) := hv1
  have hv2 : (v : ℝ) ≤ t + (1 - t) * q := hv2
  have e3 : t + (1 - t) * (((v : ℝ) - t) / (1 - t)) = v := by field_simp; ring
  have := hc (((v : ℝ) - t) / (1 - t)) ⟨by rw [le_div_iff₀ hd]; linarith, by rw [div_le_iff₀ hd]; linarith⟩
  simp only [e3] at this
  exact this

/-- **The clocks of two lifts with the same tail.** -/
theorem time_change {M M' : Curve} {m m' : Passage} {T T' : ℝ → ℝ} (C : Clk M m T) (C' : Clk M' m' T') (hne : M.start ≠ M.finish) (hne' : M'.start ≠ M'.finish)
    {σ σ' : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hσ' : σ' ∈ Ico (0 : ℝ) 1) (h : M'.part (T' σ') 1 = M.part (T σ) 1) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc σ 1) ∧ ContinuousOn φ (Icc σ 1) ∧ MapsTo φ (Icc σ 1) (Icc σ' 1) ∧ SurjOn φ (Icc σ 1) (Icc σ' 1) ∧
      ∀ u ∈ Icc σ 1, ex m u = ex m' (φ u) := by
  have mσ : σ ∈ I := ⟨hσ.1, hσ.2.le⟩
  have mσ' : σ' ∈ I := ⟨hσ'.1, hσ'.2.le⟩
  have t0 := (C.maps mσ).1
  have t1 : T σ < 1 := by rw [← C.one]; exact C.mono mσ m1 hσ.2
  have s0 := (C'.maps mσ').1
  have s1 : T' σ' < 1 := by rw [← C'.one]; exact C'.mono mσ' m1 hσ'.2
  have d1 : 0 < 1 - T σ := sub_pos.2 t1
  have d2 : 0 < 1 - T' σ' := sub_pos.2 s1
  obtain ⟨θ, c1, c2, c3, c4, c5, c6⟩ := N78_LshFin.common (N78_LshFin.part_cont M (T σ) 1) (N78_LshFin.part_cont M' (T' σ') 1) (moves_tail hne t0 t1)
    (moves_tail hne' s0 s1) (show M.part (T σ) 1 = M'.part (T' σ') 1 from h.symm)
  obtain ⟨S, b1, b2, b3, b4, b5, b6, b7⟩ := N78_Mwc.back_clock C'.mono C'.cont C'.maps C'.zero C'.one
  have hθs : SurjOn θ I I := fun v hv => intermediate_value_Icc zero_le_one c2 (by rw [c4, c5]; exact hv)
  let α : ℝ → ℝ := fun u => (T u - T σ) / (1 - T σ)
  let β : ℝ → ℝ := fun s => T' σ' + (1 - T' σ') * s
  have sub : Icc σ 1 ⊆ I := Icc_subset_Icc_left hσ.1
  have α1 : MapsTo α (Icc σ 1) I := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 (C.mono.monotoneOn mσ (sub hu) hu.1)) d1.le, (div_le_one d1).2 (by linarith [(C.maps (sub hu)).2])⟩
  have α2 : StrictMonoOn α (Icc σ 1) := fun u hu v hv huv => by
    have := C.mono (sub hu) (sub hv) huv
    exact (div_lt_div_iff_of_pos_right d1).2 (by linarith)
  have α3 : ∀ u, T σ + (1 - T σ) * α u = T u := fun u => by show T σ + (1 - T σ) * ((T u - T σ) / (1 - T σ)) = T u; field_simp; ring
  have β1 : MapsTo β I (Icc (T' σ') 1) := fun s hs => ⟨by show T' σ' ≤ T' σ' + _; nlinarith [hs.1], by show T' σ' + _ ≤ 1; nlinarith [hs.2]⟩
  have β1' : MapsTo β I I := fun s hs => ⟨s0.trans (β1 hs).1, (β1 hs).2⟩
  have β2 : StrictMono β := fun s s' h => by show T' σ' + _ < T' σ' + _; nlinarith
  have hS : ∀ {v}, v ∈ I → S (T' v) = v := fun {v} hv => C'.mono.injOn (b3 (C'.maps hv)) hv (b7 _ (C'.maps hv))
  refine ⟨fun u => S (β (θ (α u))), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u hu v hv huv => b1 (β1' (c3 (α1 hu))) (β1' (c3 (α1 hv))) (β2 (c1 (α1 hu) (α1 hv) (α2 hu hv huv)))
  · have hα : ContinuousOn α (Icc σ 1) := ((C.cont.mono sub).sub continuousOn_const).div_const _
    have hβ : Continuous β := by show Continuous fun s => T' σ' + (1 - T' σ') * s; fun_prop
    exact b2.comp (hβ.comp_continuousOn (c2.comp hα α1)) fun u hu => β1' (c3 (α1 hu))
  · intro u hu
    refine ⟨?_, (b3 (β1' (c3 (α1 hu)))).2⟩
    rw [← hS mσ']
    exact b1.monotoneOn (C'.maps mσ') (β1' (c3 (α1 hu))) (β1 (c3 (α1 hu))).1
  · intro v hv
    have hvI : v ∈ I := ⟨hσ'.1.trans hv.1, hv.2⟩
    have hTv : T' σ' ≤ T' v := C'.mono.monotoneOn mσ' hvI hv.1
    obtain ⟨r, hr, er⟩ := hθs (show (T' v - T' σ') / (1 - T' σ') ∈ I from
      ⟨div_nonneg (sub_nonneg.2 hTv) d2.le, (div_le_one d2).2 (by linarith [(C'.maps hvI).2])⟩)
    have hr' : T σ + (1 - T σ) * r ∈ I := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    obtain ⟨u, hu, eu⟩ := C.onto hr'
    have hu' : u ∈ Icc σ 1 := ⟨(C.mono.le_iff_le mσ hu).1 (by rw [eu]; nlinarith [hr.1]), hu.2⟩
    refine ⟨u, hu', ?_⟩
    have e1 : α u = r := by show (T u - T σ) / (1 - T σ) = r; rw [eu]; field_simp; ring
    show S (β (θ (α u))) = v
    have e2 : β ((T' v - T' σ') / (1 - T' σ')) = T' v := by
      show T' σ' + (1 - T' σ') * ((T' v - T' σ') / (1 - T' σ')) = T' v
      field_simp; ring
    rw [e1, er, e2, hS hvI]
  · intro u hu
    have h1 := c6 (α u) (α1 hu)
    simp only [α3] at h1
    rw [C.run u (sub hu)] at h1
    have h2 := β1' (c3 (α1 hu))
    show ex m u = ex m' (S (β (θ (α u))))
    rw [h1, ← C'.run _ (b3 h2), b7 _ h2]

/-- **Two lifts between the same lines, over paths with the same tail, have the same tail.** -/
theorem common_tail {M M' : Curve} {a m m' : Passage} {T T' : ℝ → ℝ} (C : Clk M m T) (C' : Clk M' m' T') (hne : M.start ≠ M.finish) (hne' : M'.start ≠ M'.finish)
    (F : Triple a m (a.translate 1)) (F' : Triple a m' (a.translate 1)) (hi : InjOn Complex.exp (gap a (a.translate 1)))
    {σ σ' : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hσ' : σ' ∈ Ico (0 : ℝ) 1) (h : M'.part (T' σ') 1 = M.part (T σ) 1) : ∃ φ, Tail m.pos m'.pos σ σ' φ := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := time_change C C' hne hne' hσ hσ' h
  have sub : Icc σ 1 ⊆ I := Icc_subset_Icc_left hσ.1
  have sub' : Icc σ' 1 ⊆ I := Icc_subset_Icc_left hσ'.1
  have cs := fun u (hu : u ∈ Icc σ 1) => ex_cases (sub hu) (sub' (h3 hu)) (h5 u hu)
  have mid : ∀ u ∈ Icc σ 1 ∩ Ioo 0 1, φ u ∈ Ioo (0 : ℝ) 1 ∧ Complex.exp (m.pos (lt u)) = Complex.exp (m'.pos (lt (φ u))) := fun u hu => by
    rcases cs u hu.1 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e hu.2.1.ne'
    · exact absurd e hu.2.2.ne
    · exact e
  have hc : ContinuousOn (fun u => m.pos (lt u)) (Icc σ 1 ∩ Ioo 0 1) :=
    ((pl F.hb).cont.comp_continuousOn N29_5Fin.continuousOn_lt).mono inter_subset_right
  have hc' : ContinuousOn (fun u => m'.pos (lt (φ u))) (Icc σ 1 ∩ Ioo 0 1) :=
    ((pl F'.hb).cont.comp_continuousOn N29_5Fin.continuousOn_lt).comp (h2.mono inter_subset_left) fun u hu => (mid u hu).1
  obtain ⟨n, hn⟩ := N78_FlfFin.turns_const (ordConnected_Icc.inter ordConnected_Ioo).isPreconnected hc hc' fun u hu => (mid u hu).2
  -- one time at which both are inside the gap
  obtain ⟨p, q, hp, hpq, hq, hp', -⟩ := N77_5Second.inner_interval hσ.1 hσ.2 le_rfl
  obtain ⟨x, hx, hxg⟩ := N77_5Second.exists_param F hp hpq hq
  have hxm : x ∈ Icc σ 1 ∩ Ioo 0 1 := ⟨⟨(hp'.trans_le hx.1).le, (hx.2.trans_lt hq).le⟩, hp.trans_le hx.1, hx.2.trans_lt hq⟩
  have hopen : ∀ᶠ u in 𝓝 x, m.pos (lt u) ∈ gap a (a.translate 1) := by
    have hcx : ContinuousAt (fun u => m.pos (lt u)) x :=
      ((pl F.hb).cont.comp_continuousOn N29_5Fin.continuousOn_lt).continuousAt (Ioo_mem_nhds hxm.2.1 hxm.2.2)
    exact hcx.eventually ((N77_5Second.isOpen_gap F.ha F.hc).mem_nhds hxg)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min (show x < x + ε by linarith) hxm.2.2)
  have hy3 := hy2.trans_le (min_le_left _ _)
  have hy4 := hy2.trans_le (min_le_right _ _)
  have hym : y ∈ Icc σ 1 ∩ Ioo 0 1 := ⟨⟨hxm.1.1.trans hy1.le, hy4.le⟩, hxm.2.1.trans hy1, hy4⟩
  obtain ⟨w, hw, hwg⟩ := N77_5Second.exists_param F' (mid x hxm).1.1 (h1 hxm.1 hym.1 hy1) (mid y hym).1.2
  obtain ⟨u, hu, rfl⟩ := h4 ⟨(h3 hxm.1).1.trans hw.1, hw.2.trans (h3 hym.1).2⟩
  have u1 := (h1.le_iff_le hxm.1 hu).1 hw.1
  have u2 := (h1.le_iff_le hu hym.1).1 hw.2
  have hum : u ∈ Icc σ 1 ∩ Ioo 0 1 := ⟨hu, hxm.2.1.trans_le u1, u2.trans_lt hy4⟩
  have e0 : m.pos (lt u) = m'.pos (lt (φ u)) :=
    hi (hball (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 u1)]; linarith)) hwg (mid u hum).2
  have n0 : n = 0 := by
    have e1 := hn u hum
    simp only [e0, deck] at e1
    have e2 : (fullTurn * n * Complex.I : ℂ) = 0 := by linear_combination -e1
    have e3 : (n : ℂ) = 0 := by
      rcases mul_eq_zero.1 e2 with e3 | e3
      · rcases mul_eq_zero.1 e3 with e4 | e4
        · exact absurd (Complex.ofReal_eq_zero.1 e4) (by unfold fullTurn; positivity)
        · exact e4
      · exact absurd e3 Complex.I_ne_zero
    exact_mod_cast e3
  subst n0
  refine ⟨φ, ⟨⟨hσ.1, hσ.2.le⟩, ⟨hσ'.1, hσ'.2.le⟩, h1, h3, h4, fun u hu => ?_⟩⟩
  rcases cs u hu with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨hu', hv', -⟩
  · rw [e, lineArc_zero, lineArc_zero]
  · rw [e, lineArc_one, lineArc_one]
  · rw [lineArc_mid hu', lineArc_mid hv']
    have := hn u ⟨hu, hu'⟩
    rw [this]; congr 1; simp [deck]

end IGBlueprint.Lib.N78_Mwd
