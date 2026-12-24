import IGBlueprint.Lib.N78_BaxPar

/-!
# 78.1, `AuxReads`: the limit path of a ray which lands, with its clock
-/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_run)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- A curve with a clock on `A`, cut at a time of the clock. -/
theorem cut_param {A : Set ℝ} (hA : ∀ t ∈ A, Iic t ⊆ A) {f : ℝ → Sph} {c : Curve} {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ A) (hi : ψ '' A = Ioo 0 1)
    (hr : ∀ t ∈ A, c.run (ψ t) = f t) {T : ℝ} (hT : T ∈ A) {G : ℝ → Sph} (g0 : G 0 = c.start) (g1 : ∀ s ∈ Ioc (0:ℝ) 1, G s = f (T + Real.log s)) :
    Curve.ofFun G = c.part 0 (ψ T) := by
  have hb : ψ T ∈ Ioo (0:ℝ) 1 := hi ▸ mem_image_of_mem _ hT
  have hlog : ∀ s ∈ Ioc (0:ℝ) 1, T + Real.log s ∈ A ∧ T + Real.log s ≤ T := fun s hs => by
    have : T + Real.log s ≤ T := by linarith [Real.log_nonpos hs.1.le hs.2]
    exact ⟨hA T hT (mem_Iic.2 this), this⟩
  set χ : ℝ → ℝ := fun s => if s ≤ 0 then 0 else ψ (T + Real.log s) / ψ T with hχ
  have χ0 : χ 0 = 0 := ite_eq_left le_rfl
  have χ1 : ∀ s ∈ Ioc (0:ℝ) 1, χ s = ψ (T + Real.log s) / ψ T := fun s hs => ite_eq_right (not_le.2 hs.1)
  have χp : ∀ s ∈ Ioc (0:ℝ) 1, 0 < χ s ∧ χ s ≤ 1 := fun s hs => by
    have h1 : ψ (T + Real.log s) ∈ Ioo (0:ℝ) 1 := hi ▸ mem_image_of_mem _ (hlog s hs).1
    rw [χ1 s hs]
    exact ⟨div_pos h1.1 hb.1, (div_le_one hb.1).2 (hm.monotoneOn (hlog s hs).1 hT (hlog s hs).2)⟩
  have hc : Clk χ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht hst
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, χ0]
        rcases ht.1.eq_or_lt with h' | h'
        · rw [← h', χ0]
        · exact (χp t ⟨h', ht.2⟩).1.le
      · have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨h, hs.2⟩
        have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨h.trans_le hst, ht.2⟩
        rw [χ1 s hs', χ1 t ht']
        refine div_le_div_of_nonneg_right (hm.monotoneOn (hlog s hs').1 (hlog t ht').1 ?_) hb.1.le
        linarith [Real.log_le_log h hst]
    · intro s hs
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, χ0]; exact ⟨le_rfl, zero_le_one⟩
      · have := χp s ⟨h, hs.2⟩; exact ⟨this.1.le, this.2⟩
    · intro v hv
      rcases hv.1.eq_or_lt with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [χ0, h]⟩
      · have h1 : v * ψ T ∈ Ioo (0:ℝ) 1 := ⟨mul_pos h hb.1, lt_of_le_of_lt (mul_le_of_le_one_left hb.1.le hv.2) hb.2⟩
        rw [← hi] at h1
        obtain ⟨t, ht, e⟩ := h1
        have hle : t ≤ T := by
          rw [← hm.le_iff_le ht hT, e]; exact mul_le_of_le_one_left hb.1.le hv.2
        have hs : Real.exp (t - T) ∈ Ioc (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
        refine ⟨Real.exp (t - T), ⟨hs.1.le, hs.2⟩, ?_⟩
        rw [χ1 _ hs, Real.log_exp, add_sub_cancel, e, mul_div_assoc, div_self hb.1.ne', mul_one]
  show _ = Curve.ofFun fun r => c.run (0 + (ψ T - 0) * r)
  refine ofFun_reparam ?_ hc fun s hs => ?_
  · exact ((N59_2Fin.continuous_run c).comp (by fun_prop)).continuousOn
  · show c.run (0 + (ψ T - 0) * χ s) = G s
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, χ0, g0, mul_zero, add_zero]; rfl
    · have h1 : 0 + (ψ T - 0) * (ψ (T + Real.log s) / ψ T) = ψ (T + Real.log s) := by
        have := hb.1.ne'; field_simp; ring
      rw [χ1 s ⟨h, hs.2⟩, h1, hr _ (hlog s ⟨h, hs.2⟩).1, g1 s ⟨h, hs.2⟩]

/-- **The limit path.** -/
theorem limit_ofFun {γ : Ray} {z : ℂ} {q : Sph} (hz : z ∈ H) (hf : Fine (around hWin z) γ) (hq : q ∈ frontier half) (hl : Ray.lands hWin z γ q)
    {ρ σ : ℝ → ℝ} (g : Gauge (Alive (around hWin z) γ) ρ σ) :
    Ray.limitPath hWin z γ = Curve.ofFun (path σ (fun t => pt (posAt (around hWin z) γ t + z)) (pt z) q) := by
  set A := Alive (around hWin z) γ with hAdef
  set f : ℝ → Sph := fun t => pt (posAt (around hWin z) γ t + z) with hfdef
  have hA : ∀ t ∈ A, Iic t ⊆ A := fun t ht => N28_2Fin.low_alive ht
  have hne : A.Nonempty := ⟨Ray.endTime (around hWin z) γ 0, ⟨0, le_rfl⟩⟩
  have hfc : ContinuousOn f A := fun t ht =>
    (OnePoint.continuous_coe.continuousAt.comp ((hf.walks.continuousAt_pos ht).add continuousAt_const)).continuousWithinAt
  have h0 : Tendsto f atBot (𝓝 (pt z)) := by
    have := (N37_4Fin.pos_atBot hf).add_const z
    rw [zero_add] at this
    exact (OnePoint.continuous_coe.tendsto z).comp this
  have h1 : Tendsto f (late A) (𝓝 q) := N25_6Fin.tendsto_of_lands hl
  have hm : ∀ a b, b ∈ A → a < b → ∃ c ∈ Icc a b, f c ≠ f a := fun a b hb hab => by
    obtain ⟨c, hc, h⟩ := N37_4Fin.pos_moves hf hb hab
    exact ⟨c, hc, fun e => h (add_right_cancel (OnePoint.coe_injective e))⟩
  obtain ⟨ψ, p1, -, p3, p4⟩ := path_clock g hA hne hfc h0 h1 hm
  set c := Curve.ofFun (path σ f (pt z) q) with hcdef
  have hcs : c.start = pt z := by
    obtain ⟨φ, hφ⟩ := exists_clocked (path_cont g hA hne hfc h0 h1)
    rw [hcdef, hφ.start, path_zero]
  obtain ⟨hcl, -⟩ := N43_2Fin.closeStep z γ q hz hf hq hl
  have hlim : Tendsto (Ray.geometry hWin z γ) atTop (𝓝 (Ray.limitPath hWin z γ)) := (CurveMeas.directedLimit_iff _ _).1 hcl.1
  have hG : ∀ n, Ray.geometry hWin z γ n = c.part 0 (ψ (Ray.endTime (around hWin z) γ n)) := fun n => by
    obtain ⟨h, e⟩ := N43_2Fin.trk_fine hf n
    rw [e]
    show Curve.ofRaw h.raw = _
    rw [← N17_2Chart.ofFun_eq (F := N43_1Fin.ex h.raw) fun u => (N43_1Fin.ex_coe _ u).symm]
    refine cut_param hA p1 p3 p4 ⟨n, le_rfl⟩ (by rw [h.at_zero, hcs]) fun s hs => ?_
    have h2 : Real.exp (Real.log s) = s := Real.exp_log hs.1
    have h3 := h.at_ti (t := Ray.endTime (around hWin z) γ n + Real.log s) (by linarith [Real.log_nonpos hs.1.le hs.2])
    unfold N43_1Fin.Trk.ti at h3
    rw [add_sub_cancel_left, h2] at h3
    exact h3
  have hone : Tendsto (fun n => ψ (Ray.endTime (around hWin z) γ n)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun n => ?_⟩
    · have h2 : max x (1/2) < 1 := max_lt hx (by norm_num)
      have h3 : max x (1/2) ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), h2⟩
      rw [← p3] at h3
      obtain ⟨t, ht, e⟩ := h3
      obtain ⟨N, hN⟩ := hf.walks.level ht
      filter_upwards [eventually_ge_atTop N] with n hn
      have hTm : StrictMono (Ray.endTime (around hWin z) γ) := strictMono_nat_of_lt_succ hf.walks.strict
      refine lt_of_le_of_lt ((le_max_left _ _).trans e.ge) (p1 ht ⟨n, le_rfl⟩ (hN.trans_le (hTm.monotone hn)))
    · have : ψ (Ray.endTime (around hWin z) γ n) ∈ Ioo (0:ℝ) 1 := p3 ▸ mem_image_of_mem _ ⟨n, le_rfl⟩
      exact this.2.trans hx
  have h4 := N50_2Fin.TailE.part_lim c 0 hone
  rw [N1_1.part_zero_one] at h4
  exact tendsto_nhds_unique hlim (h4.congr fun n => (hG n).symm)

/-- **The clock of an auxiliary.** `π` is the chart. -/
theorem aux_clock {γ : Ray} {u : ℂ} {y : ℝ} {π : ℂ → ℂ} (huH : u ∈ H) (hf : Fine (around hWin u) γ) (hy : y ≠ 0)
    (hl : Ray.lands hWin u γ (realPt y)) (hi : InjOn π H) (hc : ContinuousOn (atInfinity π) (closure half \ {pt 0, pole})) :
    let A := Alive (around hWin u) γ
    let a := (Ray.limitPath hWin u γ).map (atInfinity π)
    a.start = pt (π u) ∧ a.finish = pt (π (y : ℂ)) ∧
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ A ∧ ContinuousOn ψ A ∧ ψ '' A = Ioo 0 1 ∧ ∀ t ∈ A, a.run (ψ t) = pt (π (posAt (around hWin u) γ t + u)) := by
  intro A a
  set P : SphereMap := atInfinity π with hP
  set f : ℝ → Sph := fun t => pt (posAt (around hWin u) γ t + u) with hfdef
  have hA : ∀ t ∈ A, Iic t ⊆ A := fun t ht => N28_2Fin.low_alive ht
  have hne : A.Nonempty := ⟨Ray.endTime (around hWin u) γ 0, ⟨0, le_rfl⟩⟩
  have hmem : ∀ t ∈ A, posAt (around hWin u) γ t + u ∈ H := fun t ht => N25_6Fin.mem_around_hWin.1 (hf.walks.pos_mem ht)
  have hH : ∀ z ∈ H, pt z ∈ closure half \ {pt 0, pole} := fun z hz => by
    refine ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩
    rintro (h | h)
    · have h' := OnePoint.coe_injective h
      rw [h'] at hz; exact lt_irrefl (0:ℝ) hz
    · exact OnePoint.coe_ne_infty _ h
  have hyS : realPt y ∈ closure half \ {pt 0, pole} := by
    refine ⟨N9_8.realPt_mem_closure_half y, ?_⟩
    rintro (h | h)
    · exact hy (by exact_mod_cast OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h
  have hq : realPt y ∈ frontier half := by
    refine ⟨N9_8.realPt_mem_closure_half y, fun h => ?_⟩
    obtain ⟨z, hz, e⟩ := interior_subset h
    have e' : z = (y : ℂ) := OnePoint.coe_injective e
    rw [e'] at hz
    exact lt_irrefl (0:ℝ) hz
  have hfc : ContinuousOn f A := fun t ht =>
    (OnePoint.continuous_coe.continuousAt.comp ((hf.walks.continuousAt_pos ht).add continuousAt_const)).continuousWithinAt
  have h0 : Tendsto f atBot (𝓝 (pt u)) := by
    have := (N37_4Fin.pos_atBot hf).add_const u
    rw [zero_add] at this
    exact (OnePoint.continuous_coe.tendsto u).comp this
  have h1 : Tendsto f (late A) (𝓝 (realPt y)) := N25_6Fin.tendsto_of_lands hl
  have hA0 : A ∈ (atBot : Filter ℝ) := by obtain ⟨t, ht⟩ := hne; exact mem_of_superset (Iic_mem_atBot t) (hA t ht)
  have hA1 : A ∈ late A := by obtain ⟨t, ht⟩ := hne; exact (N43_2Fin.mem_late ⟨t, ht⟩).2 ⟨t, ht, inter_subset_left⟩
  have k0 : Tendsto (fun t => P (f t)) atBot (𝓝 (P (pt u))) :=
    (hc _ (hH u huH)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h0, mem_of_superset hA0 fun t ht => hH _ (hmem t ht)⟩)
  have k1 : Tendsto (fun t => P (f t)) (late A) (𝓝 (P (realPt y))) :=
    (hc _ hyS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, mem_of_superset hA1 fun t ht => hH _ (hmem t ht)⟩)
  have kc : ContinuousOn (fun t => P (f t)) A := hc.comp hfc fun t ht => hH _ (hmem t ht)
  have km : ∀ a b, b ∈ A → a < b → ∃ c ∈ Icc a b, P (f c) ≠ P (f a) := fun a b hb hab => by
    obtain ⟨c, hcI, h⟩ := N37_4Fin.pos_moves hf hb hab
    exact ⟨c, hcI, fun e => h (add_right_cancel (hi (hmem c (hA b hb hcI.2)) (hmem a (hA b hb hab.le)) (OnePoint.coe_injective e)))⟩
  obtain ⟨ρ, σ, g⟩ := exists_gauge (N28_2Fin.isOpen_alive hf.walks) hA hne
  have e1 : ∀ s, P (path σ f (pt u) (realPt y) s) = path σ (fun t => P (f t)) (P (pt u)) (P (realPt y)) s := fun s => by
    unfold path; split_ifs <;> rfl
  have hpc := path_cont g hA hne kc k0 k1
  have ha : a = Curve.ofFun (path σ (fun t => P (f t)) (P (pt u)) (P (realPt y))) := by
    show (Ray.limitPath hWin u γ).map P = _
    rw [limit_ofFun huH hf hq hl g, N62_7Fin.map_ofFun (path_cont g hA hne hfc h0 h1) (by simp only [e1]; exact hpc)]
    simp only [e1]
  obtain ⟨φ, hφ⟩ := exists_clocked hpc
  rw [ha]
  refine ⟨by rw [hφ.start, path_zero]; rfl, by rw [hφ.finish, path_one]; rfl, ?_⟩
  exact path_clock g hA hne kc k0 k1 km

end IGBlueprint.Lib.N78_Bax
