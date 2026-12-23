import IGBlueprint.Lib.N53_1FinGenDefs
import IGBlueprint.Lib.N53_1FinFloFol
import IGBlueprint.Lib.N63_3FinCClk

/-!
# Node 53.1: a stage and a ray in one record cap, on a common clock

`cap_clk`: the ray in the cap, read in the stage, up to any time before the ray leaves the cap. `inc_ride`: the same for a cap of 36.1 and a simple stage, as a
strictly monotone clock of the stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin (base norm_le_cap pt_inj)

variable {R : RecordCap} {C : Passage} {c : Curve} {v₁ : ℝ}

/-- **The ray in the cap on the clock of the curve.** -/
theorem cap_clk (hr : R.chart.r = 2) (hc : ContinuousOn R.chart.f (closure (halfDisk 2))) (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hlt : R.incoming < R.finish) (hCc : ContinuousOn C.pos (Icc R.incoming R.finish)) (h0 : R.chart.f 0 = C.pos R.incoming)
    (hin : ∀ v ∈ Ico R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), ‖z‖ < 1 ∧ R.chart.f z = C.pos v)
    (hfin : ∃ z ∈ closure (halfDisk 2), ‖z‖ = 1 ∧ R.chart.f z = C.pos R.finish) (h : R.segment C = c.through (outerCircle 1)) :
    ∃ T₁ : ℝ → ℝ, MonotoneOn T₁ (Icc R.incoming R.finish) ∧ ∀ v ∈ Ico R.incoming R.finish, T₁ v ∈ Ico 0 1 ∧ c.run (T₁ v) = pt (R.chart.inv (C.pos v)) := by
  have hie := N36_1Fin.inv_eq R.chart hr hi
  have hicc := N36_1Fin.inv_cont R.chart hr hc hi
  have hin' : ∀ v ∈ Icc R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), R.chart.f z = C.pos v := fun v hv => by
    rcases hv.2.lt_or_eq with h1 | h1
    · obtain ⟨z, a, -, b⟩ := hin v ⟨hv.1, h1⟩; exact ⟨z, a, b⟩
    · obtain ⟨z, a, -, b⟩ := hfin; exact ⟨z, a, h1 ▸ b⟩
  set L := R.finish - R.incoming with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, R.incoming + u * L ∈ Icc R.incoming R.finish := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hpc : ContinuousOn (fun u : ℝ => R.chart.inv (C.pos (R.incoming + u * L))) (Icc 0 1) :=
    hicc.comp (hCc.comp (by fun_prop) hv) fun u hu => by
      obtain ⟨z, hz, he⟩ := hin' _ (hv u hu); exact ⟨z, hz, he⟩
  let p : RawCurve := ⟨fun u => pt (R.chart.inv (C.pos (R.incoming + u * L))),
    OnePoint.continuous_coe.comp (hpc.comp_continuous continuous_subtype_val fun u => u.2)⟩
  set t₀ := c.firstTime (outerCircle 1) with ht₀
  have ht₀m : t₀ ∈ Icc (0 : ℝ) 1 := by
    have hbd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ outerCircle 1}) :=
      ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
    exact ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]), csInf_le hbd (mem_insert _ _)⟩
  let q : RawCurve := ⟨fun u => c.run (0 + (t₀ - 0) * u), (N17_2Window.continuous_run c).comp (by fun_prop)⟩
  have e1 : R.segment C = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have e2 : c.through (outerCircle 1) = Curve.ofRaw q :=
    N17_2Chart.ofFun_eq (p := q) (F := fun u => c.run (0 + (t₀ - 0) * u)) fun u => rfl
  have hp0 : p 1 ≠ p 0 := fun he => by
    have h1 : R.chart.inv (C.pos (R.incoming + (1 : ℝ) * L)) = R.chart.inv (C.pos (R.incoming + (0 : ℝ) * L)) := pt_inj he
    obtain ⟨z, hz, hz1, hzf⟩ := hfin
    rw [zero_mul, add_zero, one_mul, show R.incoming + L = R.finish by rw [hL]; ring, ← hzf, ← h0, hie z hz,
      hie 0 N36_1Fin.zero_mem_cap] at h1
    rw [h1, norm_zero] at hz1
    exact zero_ne_one hz1
  obtain ⟨M, h3, h4⟩ := N62_8Fin.exists_match (e1.symm.trans (h.trans e2)) hp0
  have hu : ∀ v ∈ Icc R.incoming R.finish, (v - R.incoming) / L ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨div_nonneg (sub_nonneg.2 hv.1) hL0.le, (div_le_one hL0).2 (by linarith [hv.2])⟩
  have hval : ∀ v ∈ Icc R.incoming R.finish, c.run (t₀ * M (projIcc 0 1 zero_le_one ((v - R.incoming) / L))) = pt (R.chart.inv (C.pos v)) := fun v hv => by
    have h1 := h4 (projIcc 0 1 zero_le_one ((v - R.incoming) / L))
    have h2 : c.run (0 + (t₀ - 0) * M (projIcc 0 1 zero_le_one ((v - R.incoming) / L))) =
      pt (R.chart.inv (C.pos (R.incoming + (projIcc 0 1 zero_le_one ((v - R.incoming) / L) : ℝ) * L))) := h1
    rw [zero_add, sub_zero, projIcc_of_mem zero_le_one (hu v hv)] at h2
    rw [projIcc_of_mem zero_le_one (hu v hv), h2]
    dsimp only
    rw [div_mul_cancel₀ _ hL0.ne', add_sub_cancel]
  have hmon : MonotoneOn (fun v => t₀ * (M (projIcc 0 1 zero_le_one ((v - R.incoming) / L)) : ℝ)) (Icc R.incoming R.finish) := fun v hv v' hv' hvv =>
    mul_le_mul_of_nonneg_left (h3 (monotone_projIcc _ (by gcongr))) ht₀m.1
  refine ⟨_, hmon, fun v hv => ⟨⟨mul_nonneg ht₀m.1 (M _).2.1, ?_⟩, hval v (Ico_subset_Icc_self hv)⟩⟩
  -- at the time one the curve would be at two places
  have hvI := Ico_subset_Icc_self hv
  have hfI : R.finish ∈ Icc R.incoming R.finish := ⟨hlt.le, le_rfl⟩
  have hle : ∀ v, t₀ * (M (projIcc 0 1 zero_le_one ((v - R.incoming) / L)) : ℝ) ≤ 1 := fun v => by
    have h1 := (M (projIcc 0 1 zero_le_one ((v - R.incoming) / L))).2
    calc _ ≤ t₀ * 1 := mul_le_mul_of_nonneg_left h1.2 ht₀m.1
      _ ≤ 1 := by rw [mul_one]; exact ht₀m.2
  refine lt_of_le_of_ne (hle v) fun h1 => ?_
  have h2 := hmon hvI hfI hv.2.le
  dsimp only at h2
  rw [h1] at h2
  have h5 := le_antisymm (hle R.finish) h2
  have h6 := hval v hvI; have h7 := hval _ hfI
  rw [h1] at h6; rw [h5] at h7
  have h8 := pt_inj (h6.symm.trans h7)
  obtain ⟨z, a1, a2, a3⟩ := hin v hv
  obtain ⟨w, b1, b2, b3⟩ := hfin
  rw [← a3, ← b3, hie z a1, hie w b1] at h8
  rw [h8, b2] at a2; exact lt_irrefl _ a2

/-- **A cap of 36.1 and a simple stage.** -/
theorem inc_ride {V : Window} {A : Passage} {s' t' : ℝ} {e : Side} (hC : IsPath C) (hi : R.incident V A C s' t' e) (hseg : R.segment C = c.through (outerCircle 1))
    (hci : InjOn c.run (Ico 0 1)) (h0 : c.run 0 = pt 0) (hfi : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ≠ pole) (hCi : InjOn C.pos (Icc R.incoming v₁)) (hv₁ : v₁ ∈ Ioo R.incoming R.finish) :
    ∃ u₁ ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = R.incoming ∧ σ u₁ = v₁ ∧ ContinuousOn σ (Icc 0 u₁) ∧ StrictMonoOn σ (Icc 0 u₁) ∧
      ∀ u ∈ Icc 0 u₁, ∃ z ∈ base 2, c.run u = pt z ∧ R.chart.f z = C.pos (σ u) := by
  obtain ⟨i1, -, -, ⟨-, ⟨-, c1'⟩, -, -⟩, -, iI, ⟨x, y, ⟨-, f1, f2, -, -, -, f3, -⟩, -⟩, -, i7, i8⟩ := hi
  rw [i1] at f1 f2
  have hie := N36_1Fin.inv_eq R.chart i1 f2
  have hicc := N36_1Fin.inv_cont R.chart i1 f1 f2
  have hlt : R.incoming < R.finish := hv₁.1.trans hv₁.2
  have hcC : ContinuousOn C.pos (Icc R.incoming R.finish) := hC.cont.mono iI
  have hz1 : ∀ v ∈ Ico R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), 0 ≤ z.im ∧ ‖z‖ < 1 ∧ R.chart.f z = C.pos v := fun v hv => by
    obtain ⟨z, hz, he⟩ := i7 v hv
    have h2 := mem_ball_zero_iff.1 hz.2
    have h3 : 0 ≤ z.im := by have := hz.1; rwa [N27_4Fin.Kit.closure_H] at this
    exact ⟨z, norm_le_cap hz.1 h2.le, h3, h2, he⟩
  obtain ⟨T₁, m1, m2⟩ := cap_clk i1 f1 f2 hlt hcC f3 (fun v hv => by obtain ⟨z, a, -, b, d⟩ := hz1 v hv; exact ⟨z, a, b, d⟩)
    (by obtain ⟨z, hz, he⟩ := i8
        have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.2
        exact ⟨z, norm_le_cap hz.1 h2.le, h2, he⟩) hseg
  set W : ℝ → ℂ := fun v => R.chart.inv (C.pos v) with hW
  have hWm : ∀ v ∈ Ico R.incoming R.finish, W v ∈ base 2 ∧ R.chart.f (W v) = C.pos v := fun v hv => by
    obtain ⟨z, h1, h2, h3, h4⟩ := hz1 v hv
    have h5 : W v = z := by simp only [hW]; rw [← h4, hie z h1]
    rw [h5]; exact ⟨⟨h2, h3.trans one_lt_two⟩, h4⟩
  have sub1 : Icc R.incoming v₁ ⊆ Ico R.incoming R.finish := fun v hv => ⟨hv.1, hv.2.trans_lt hv₁.2⟩
  have sub2 : Icc R.incoming v₁ ⊆ Icc R.incoming R.finish := sub1.trans Ico_subset_Icc_self
  have m1I : v₁ ∈ Icc R.incoming v₁ := ⟨hv₁.1.le, le_rfl⟩
  have m0I : R.incoming ∈ Icc R.incoming v₁ := ⟨le_rfl, hv₁.1.le⟩
  have hWc : ContinuousOn W (Icc R.incoming v₁) := hicc.comp (hcC.mono sub2) fun v hv => ⟨W v, N62_8Fin.base_sub_closure (hWm v (sub1 hv)).1, (hWm v (sub1 hv)).2⟩
  have hWi : InjOn W (Icc R.incoming v₁) := fun v hv v' hv' hvv => hCi hv hv' (by rw [← (hWm v (sub1 hv)).2, ← (hWm v' (sub1 hv')).2, hvv])
  have hT := m2 v₁ (sub1 m1I)
  have hW0 : W R.incoming = 0 := by show R.chart.inv (C.pos R.incoming) = 0; rw [← f3, hie 0 N36_1Fin.zero_mem_cap]
  -- the clock is strictly monotone
  have hTs : StrictMonoOn T₁ (Icc R.incoming v₁) := fun v hv v' hv' hvv => by
    refine lt_of_le_of_ne (m1 (sub2 hv) (sub2 hv') hvv.le) fun e => hvv.ne (hWi hv hv' ?_)
    have h1 := (m2 v (sub1 hv)).2; have h2 := (m2 v' (sub1 hv')).2
    rw [e] at h1; exact pt_inj (h1.symm.trans h2)
  have hT0 : T₁ R.incoming = 0 := by
    have h1 := m2 _ (sub1 m0I)
    refine hci h1.1 ⟨le_rfl, one_pos⟩ (h1.2.trans ?_)
    rw [h0]; exact congrArg pt hW0
  have hT1 : 0 < T₁ v₁ := by have := hTs m0I m1I hv₁.1; rwa [hT0] at this
  have hI : Icc 0 (T₁ v₁) ⊆ Ico 0 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hT.1.2⟩
  have hcv : ∀ u ∈ Icc 0 (T₁ v₁), c.run u = pt (value (c.run u)) := fun u hu => by
    cases hh : c.run u using OnePoint.rec with
    | infty => exact absurd hh (hfi u (hI hu))
    | coe z => rfl
  obtain ⟨τ, τc, τm, τ0, τ1, τe⟩ := N28_2Fin.follow_of_subset (β := fun u => value (c.run u)) hv₁.1 hT1.le hWc
    (N63_3Fin.vl_cont (N60_4Fin.run_cont c).continuousOn hcv) hWi (fun u hu v hv huv => hci (hI hu) (hI hv) (by
      rw [hcv u hu, hcv v hv]; exact congrArg pt huv)) (by
      show W R.incoming = value (c.run 0)
      rw [h0, hW0]; rfl)
    fun v hv => ⟨T₁ v, ⟨(m2 v (sub1 hv)).1.1, m1 (sub2 hv) (sub2 m1I) hv.2⟩, by show value (c.run (T₁ v)) = W v; rw [(m2 v (sub1 hv)).2]; rfl⟩
  have h1 := τm m0I m1I hv₁.1
  obtain ⟨σ, σc, σm, hσ, hσ'⟩ := inv_clk hv₁.1.le τc τm
  rw [τ0] at h1 σc σm hσ
  refine ⟨τ v₁, ⟨h1, τ1.trans_lt hT.1.2⟩, σ, by have := hσ' _ m0I; rwa [τ0] at this, hσ' _ m1I, σc, σm, fun u hu => ?_⟩
  obtain ⟨h2, h3⟩ := hσ u hu
  refine ⟨W (σ u), (hWm _ (sub1 h2)).1, ?_, (hWm _ (sub1 h2)).2⟩
  have h4 := τe _ h2
  rw [h3] at h4
  rw [hcv u ⟨hu.1, hu.2.trans τ1⟩, h4]

end IGBlueprint.Lib.N53_1Fin
