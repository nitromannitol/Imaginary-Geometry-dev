import IGBlueprint.Lib.N78_MzrOne
import IGBlueprint.Lib.N78_MzaArr

/-!
# Node 78.1, `JoinBackStep`, 3: what an arrival gives

`arr_read`: the curve `X`, off the edge `E` up to the time `a`, arrives after `a` in the receiver. Then its first point on the edge is the boundary point of an angle of the receiver, and before it
the curve is seen near this angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mza (Seen)
open IGBlueprint.Lib.N78_Mxy (look edgeOf Arrives)

attribute [-instance] IGBlueprint.curveTopology

/-- **An arrival.** -/
theorem arr_read {o : OuterObservation} {l : Lens} {b : Bool} (hlk : ContinuousOn (look l) (closure half)) {X : Curve} (hXs : X.trace ⊆ closure half) (hX1 : X.run 1 = pole)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hoff : Disjoint (X.part 0 a).trace (edgeOf l o)) (h : Arrives o l b ((X.part a 1).through (edgeOf l o))) :
    ∃ t ∈ Ioc (0:ℝ) 1, X.run t ∈ edgeOf l o ∧ (∀ r ∈ Ico (0:ℝ) t, X.run r ∉ edgeOf l o) ∧ ∃ θ ∈ o.receivers b, look l (X.run t) = o.diskChart (pt (cis θ)) ∧
      ∀ n, ∃ᶠ r in 𝓝[<] t, Seen o θ n (look l (X.run r)) := by
  set E := edgeOf l o with hE
  have hEc : IsClosed E := N78_Mza.edge_closed hlk
  set T := X.firstTime E with hT
  have hTm : T ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have hit : X.run T ∈ E := N4_6ClosedHit.first_hits hEc (not_disjoint_iff.2 ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by
    rw [hX1]; exact ⟨N17_2Chart.pole_mem, Or.inl rfl⟩⟩)
  have bef : ∀ u ∈ Icc (0:ℝ) 1, u < T → X.run u ∉ E := fun u hu h => N78_MxpB.ThroughMap.not_before hu h
  have haT : a < T := lt_of_not_ge fun h => disjoint_left.1 hoff (by rw [N15_1.trace_part X le_rfl ha.1 ha.2]; exact ⟨_, ⟨hTm.1, h⟩, rfl⟩) hit
  rw [← E3.through_tail X E hEc a ha.1 haT.le] at h
  obtain ⟨ho, θ, hθ, har⟩ := h
  have hin : ∀ v ∈ Icc (0:ℝ) 1, a + (T - a) * v ∈ Icc a T := fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hin' : ∀ v ∈ Icc (0:ℝ) 1, a + (T - a) * v ∈ Icc (0:ℝ) 1 := fun v hv => ⟨ha.1.trans (hin v hv).1, (hin v hv).2.trans hTm.2⟩
  have hd : 0 < T - a := by linarith
  obtain ⟨φ, c⟩ := N62_7Fin.exists_clocked (F := fun v => X.run (a + (T - a) * v)) ((N1_2.continuousOn_run X).comp (by fun_prop) hin')
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have c1 : φ 1 = 1 := by
    obtain ⟨v, hv, e⟩ := c.surj h01
    exact le_antisymm (c.maps h01).2 (e.ge.trans (c.mono hv h01 hv.2))
  have hφ : ∀ v ∈ Ico (0:ℝ) 1, φ v < 1 := fun v hv => by
    have hv' := Ico_subset_Icc_self hv
    refine (c.maps hv').2.lt_of_ne fun e => bef _ (hin' v hv') (by nlinarith [hv.2]) ?_
    have h1 := c.run v hv'
    rw [e, ← c1, c.run 1 h01] at h1
    have h2 : X.run (a + (T - a) * 1) = X.run (a + (T - a) * v) := h1
    rw [← h2, mul_one, add_sub_cancel]; exact hit
  have hfr : ∀ n, ∃ᶠ r in 𝓝[<] T, Seen o θ n (look l (X.run r)) := fun n => by
    refine Filter.frequently_iff.2 fun {U} hU => ?_
    obtain ⟨b', hb, hbU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' haT).1 hU
    obtain ⟨m, hm⟩ := har n
    set b₁ := max a b' with hb₁
    have hb1 : b₁ < T := max_lt haT hb
    set v₀ := (b₁ - a) / (T - a) with hv₀
    have hv0 : v₀ ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (by linarith [le_max_left a b']) hd.le, (div_lt_one hd).2 (by linarith)⟩
    have h0 : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨t, t1, t2⟩ := exists_rat_btwn (max_lt (hφ v₀ hv0) (by linarith : 1 - 1 / ((m : ℝ) + 1) < 1))
    have t3 : (t:ℝ) ∈ Icc (0:ℝ) 1 := ⟨(c.maps (Ico_subset_Icc_self hv0)).1.trans ((le_max_left _ _).trans t1.le), t2.le⟩
    obtain ⟨v, hv, e⟩ := c.surj t3
    have v1 : v₀ < v := lt_of_not_ge fun h => absurd (c.mono hv (Ico_subset_Icc_self hv0) h) (not_le.2 (e ▸ (le_max_left _ _).trans_lt t1))
    have v2 : v < 1 := hv.2.lt_of_ne fun h => by rw [h, c1] at e; exact absurd e.symm t2.ne
    refine ⟨a + (T - a) * v, hbU ⟨?_, by nlinarith⟩, ?_⟩
    · have h1 : b₁ - a = (T - a) * v₀ := by rw [hv₀]; field_simp
      have h2 : (T - a) * v₀ < (T - a) * v := mul_lt_mul_of_pos_left v1 hd
      linarith [le_max_right a b']
    · have h1 := hm t ((le_max_right _ _).trans_lt t1) t2
      rw [← e] at h1
      have h2 := c.run v hv
      rw [show (X.part a T).run (φ v) = X.run (a + (T - a) * v) from h2] at h1
      exact h1
  refine ⟨T, ⟨ha.1.trans_lt haT, hTm.2⟩, hit, fun r hr => bef r ⟨hr.1, hr.2.le.trans hTm.2⟩ hr.2, θ, hθ, ?_, hfr⟩
  refine seen_eq ho fun n U hU => ?_
  have hc : ContinuousWithinAt (fun r => look l (X.run r)) (Icc 0 1) T := (hlk.comp (N1_2.continuousOn_run X) fun r hr => hXs ⟨r, hr, rfl⟩) T hTm
  have hle : 𝓝[<] T ≤ 𝓝[Icc 0 1] T := by
    refine le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT (ha.1.trans_lt haT)) fun r hr => ⟨hr.1.le, hr.2.le.trans hTm.2⟩
  obtain ⟨r, h1, h2⟩ := ((hfr n).and_eventually ((hc.tendsto.mono_left hle).eventually hU)).exists
  exact ⟨_, h2, h1⟩

end IGBlueprint.Lib.N78_Mzr
