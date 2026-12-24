import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N63_1Fin
import IGBlueprint.Lib.N4_5B

/-!
# 79.1, `TailNest`: the rest of a simple curve and its clock

`clock_of_tail`: when a rest of `G` is the image of a curve `C`, the times of `C` go up through the times of `G`.
`tail_of_clock`: the other way round. `begins`: two curves which run through the same points at the beginning.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dln

open IGBlueprint IGBlueprint.Lib Set Filter Topology

/-- A change of time from `[0,1]` onto `[a,b]`. -/
structure Up (θ : ℝ → ℝ) (a b : ℝ) : Prop where
  mono : MonotoneOn θ (Icc 0 1)
  maps : MapsTo θ (Icc 0 1) (Icc a b)
  surj : SurjOn θ (Icc 0 1) (Icc a b)

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem Up.zero {θ : ℝ → ℝ} {a b : ℝ} (h : Up θ a b) (hab : a ≤ b) : θ 0 = a := by
  obtain ⟨u, hu, e⟩ := h.surj (left_mem_Icc.2 hab)
  exact le_antisymm (e ▸ h.mono (left_mem_Icc.2 zero_le_one) hu hu.1) (h.maps (left_mem_Icc.2 zero_le_one)).1

theorem Up.one {θ : ℝ → ℝ} {a b : ℝ} (h : Up θ a b) (hab : a ≤ b) : θ 1 = b := by
  obtain ⟨u, hu, e⟩ := h.surj (right_mem_Icc.2 hab)
  exact le_antisymm (h.maps (right_mem_Icc.2 zero_le_one)).2 (e ▸ h.mono hu (right_mem_Icc.2 zero_le_one) hu.2)

theorem mul_unit {σ x : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) : σ * x ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem ⟨hσ.1.le, hσ.2⟩ hx

/-- The rest of `G` between the times `σ τ` and `σ` is the image of `C`: the times of `C` go up through `[σ τ,σ]`. -/
theorem clock_of_tail {G C : Curve} (hG : G.Simple) {σ τ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1)
    {f : Sph → Sph} (hf : ContinuousOn f C.trace) (e : (G.part 0 σ).part τ 1 = C.map f) :
    ∃ θ : ℝ → ℝ, Up θ (σ * τ) σ ∧ ∀ u ∈ Icc (0 : ℝ) 1, f (C.run u) = G.run (θ u) := by
  set B := G.part 0 σ with hB
  have Bs : B.Simple := N4_5B.simple_part hG le_rfl hσ.1 hσ.2
  have d : 0 < 1 - τ := by linarith [hτ.2]
  set α : ℝ → ℝ := fun x => τ + (1 - τ) * x with hα
  have αI : ∀ x ∈ Icc (0 : ℝ) 1, α x ∈ Icc τ 1 := fun x hx => by
    have h1 := mul_nonneg d.le hx.1
    have h2 := mul_le_mul_of_nonneg_left hx.2 d.le
    exact ⟨by simp only [hα]; linarith, by simp only [hα]; linarith⟩
  have αU : ∀ x ∈ Icc (0 : ℝ) 1, α x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨hτ.1.trans (αI x hx).1, (αI x hx).2⟩
  have g0c : ContinuousOn (fun x => B.run (α x)) (Icc (0 : ℝ) 1) :=
    ((run_cont B).comp (by fun_prop)).continuousOn
  have f0c : ContinuousOn (fun u => f (C.run u)) (Icc (0 : ℝ) 1) :=
    hf.comp (run_cont C).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨χ, hχ⟩ := N62_7Fin.exists_clocked g0c
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked f0c
  have e' : Curve.ofFun (fun x => B.run (α x)) = Curve.ofFun (fun u => f (C.run u)) := e
  -- the clock of the simple curve goes up strictly
  have χi : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, χ x ≤ χ y → x ≤ y := by
    intro x hx y hy h
    by_contra hlt
    rw [not_le] at hlt
    have h2 : χ x = χ y := le_antisymm h (hχ.mono hy hx hlt.le)
    have h3 : B.run (α x) = B.run (α y) := by rw [← hχ.run x hx, ← hχ.run y hy, h2]
    have h4 := Bs (αU x hx) (αU y hy) h3
    have : x = y := mul_left_cancel₀ d.ne' (add_left_cancel h4)
    exact hlt.ne' this
  have ex : ∀ u, ∃ x, u ∈ Icc (0 : ℝ) 1 → x ∈ Icc (0 : ℝ) 1 ∧ χ x = φ u := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx, h⟩ := hχ.surj (hφ.maps hu)
      exact ⟨x, fun _ => ⟨hx, h⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose x hx using ex
  have same : ∀ u ∈ Icc (0 : ℝ) 1, f (C.run u) = B.run (α (x u)) := by
    intro u hu
    obtain ⟨m, h⟩ := hx u hu
    rw [← hχ.run _ m, h, e']
    exact (hφ.run u hu).symm
  refine ⟨fun u => σ * α (x u), ⟨fun u hu v hv h => ?_, fun u hu => ?_, fun t ht => ?_⟩, fun u hu => ?_⟩
  · have h1 : x u ≤ x v := χi _ (hx u hu).1 _ (hx v hv).1 (by rw [(hx u hu).2, (hx v hv).2]; exact hφ.mono hu hv h)
    have := mul_le_mul_of_nonneg_left h1 d.le
    exact mul_le_mul_of_nonneg_left (by simp only [hα]; linarith) hσ.1.le
  · have m := αI _ (hx u hu).1
    exact ⟨mul_le_mul_of_nonneg_left m.1 hσ.1.le, by nlinarith [m.2, hσ.1]⟩
  · set y : ℝ := (t / σ - τ) / (1 - τ) with hy
    have h1 : τ ≤ t / σ := (le_div_iff₀ hσ.1).2 (by rw [mul_comm]; exact ht.1)
    have h2 : t / σ ≤ 1 := (div_le_one hσ.1).2 ht.2
    have yI : y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith)⟩
    obtain ⟨u, hu, h⟩ := hφ.surj (hχ.maps yI)
    have h3 : x u = y := le_antisymm (χi _ (hx u hu).1 _ yI (by rw [(hx u hu).2, h]))
      (χi _ yI _ (hx u hu).1 (by rw [(hx u hu).2, h]))
    refine ⟨u, hu, ?_⟩
    show σ * α (x u) = t
    rw [h3]
    show σ * (τ + (1 - τ) * ((t / σ - τ) / (1 - τ))) = t
    rw [mul_div_cancel₀ _ d.ne', add_sub_cancel, mul_div_cancel₀ _ hσ.1.ne']
  · rw [same u hu, hB, N1_1.part_run G ⟨hσ.1.le, hσ.2⟩ (αU _ (hx u hu).1)]

/-- The other way round: an injective path whose image goes up through the times `[T₀,σ]` of `G` gives a curve whose
image is a rest of `G`, stopped at `σ`. -/
theorem tail_of_clock {G : Curve} {σ T₀ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) (h0 : 0 ≤ T₀) (h1 : T₀ < σ)
    {F : ℝ → Sph} (Fc : ContinuousOn F (Icc 0 1)) {f : Sph → Sph} (hf : ContinuousOn f (F '' Icc 0 1)) {θ : ℝ → ℝ}
    (hθ : Up θ T₀ σ) (e : ∀ u ∈ Icc (0 : ℝ) 1, f (F u) = G.run (θ u)) :
    (G.part 0 σ).part (T₀ / σ) 1 = (Curve.ofFun F).map f := by
  have d : 0 < σ - T₀ := sub_pos.2 h1
  have fc : ContinuousOn (fun u => f (F u)) (Icc (0 : ℝ) 1) := hf.comp Fc fun u hu => ⟨u, hu, rfl⟩
  rw [N62_7Fin.map_ofFun Fc fc]
  have back : ∀ u, T₀ + (σ - T₀) * ((θ u - T₀) / (σ - T₀)) = θ u := fun u => by
    rw [mul_div_cancel₀ _ d.ne', add_sub_cancel]
  have clk : N62_7Fin.Clk fun u => (θ u - T₀) / (σ - T₀) := by
    refine ⟨fun u hu v hv h => ?_, fun u hu => ?_, fun y hy => ?_⟩
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (hθ.mono hu hv h) _) d.le
    · have m := hθ.maps hu
      exact ⟨div_nonneg (sub_nonneg.2 m.1) d.le, (div_le_one d).2 (sub_le_sub_right m.2 _)⟩
    · have a1 := mul_nonneg d.le hy.1
      have a2 := mul_le_mul_of_nonneg_left hy.2 d.le
      obtain ⟨u, hu, h⟩ := hθ.surj (show T₀ + (σ - T₀) * y ∈ Icc T₀ σ from ⟨by linarith, by linarith⟩)
      refine ⟨u, hu, ?_⟩
      show (θ u - T₀) / (σ - T₀) = y
      rw [h, add_sub_cancel_left, mul_div_cancel_left₀ _ d.ne']
  symm
  refine N62_7Fin.ofFun_reparam (g := fun x => (G.part 0 σ).run (T₀ / σ + (1 - T₀ / σ) * x)) ?_ clk fun u hu => ?_
  · exact ((run_cont _).comp (by fun_prop)).continuousOn
  · have m := clk.maps hu
    have m' := hθ.maps hu
    show (G.part 0 σ).run (T₀ / σ + (1 - T₀ / σ) * ((θ u - T₀) / (σ - T₀))) = f (F u)
    have e1 : T₀ / σ + (1 - T₀ / σ) * ((θ u - T₀) / (σ - T₀)) = θ u / σ := by
      have h2 := hσ.1.ne'
      have h3 := d.ne'
      field_simp
      ring
    have m2 : θ u / σ ∈ unitInterval :=
      ⟨div_nonneg (h0.trans m'.1) hσ.1.le, (div_le_one hσ.1).2 m'.2⟩
    rw [e1, N1_1.part_run G ⟨hσ.1.le, hσ.2⟩ m2, mul_div_cancel₀ _ hσ.1.ne', e u hu]

/-- A path which runs through the beginning of `C` gives a curve with that beginning. -/
theorem begins {C : Curve} {F : ℝ → Sph} (Fc : ContinuousOn F (Icc 0 1)) (Fi : InjOn F (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (e : ∀ x ∈ Icc (0 : ℝ) 1, F (a * x) = C.run (b * x)) :
    ∃ b' : ℝ, 0 < b' ∧ b' ≤ 1 ∧ (Curve.ofFun F).part 0 b' = C.part 0 b := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked Fc
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have aI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2⟩
  have pos : 0 < φ a := by
    refine (hφ.maps aI).1.lt_of_ne fun h => ha.1.ne' (Fi aI z ?_)
    rw [← hφ.run a aI, ← hφ.run 0 z, ← h, hφ.toClk.zero]
  refine ⟨φ a, pos, (hφ.maps aI).2, ?_⟩
  -- both are the curve of `x ↦ F (a x)`
  have L : (Curve.ofFun F).part 0 (φ a) = Curve.ofFun fun x => F (a * x) := by
    show Curve.ofFun (fun s => (Curve.ofFun F).run (0 + (φ a - 0) * s)) = _
    symm
    have clk : N62_7Fin.Clk fun x => φ (a * x) / φ a := by
      refine ⟨fun x hx y hy h => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · exact div_le_div_of_nonneg_right (hφ.mono (mul_unit ha hx) (mul_unit ha hy)
          (mul_le_mul_of_nonneg_left h ha.1.le)) pos.le
      · refine ⟨div_nonneg (hφ.maps (mul_unit ha hx)).1 pos.le, (div_le_one pos).2 ?_⟩
        exact hφ.mono (mul_unit ha hx) aI (by nlinarith [hx.2, ha.1])
      · have m : φ a * y ∈ Icc (0 : ℝ) 1 := mul_unit ⟨pos, (hφ.maps aI).2⟩ hy
        have m2 : φ a * y ∈ φ '' Icc 0 a := by
          have ic := intermediate_value_Icc ha.1.le (hφ.toClk.cont.mono (Icc_subset_Icc_right ha.2))
          refine ic ⟨?_, by nlinarith [hy.2]⟩
          rw [hφ.toClk.zero]; exact m.1
        obtain ⟨u, hu, h⟩ := m2
        refine ⟨u / a, ⟨div_nonneg hu.1 ha.1.le, (div_le_one ha.1).2 hu.2⟩, ?_⟩
        show φ (a * (u / a)) / φ a = y
        rw [mul_div_cancel₀ _ ha.1.ne', h, mul_div_cancel_left₀ _ pos.ne']
    refine N62_7Fin.ofFun_reparam (g := fun s => (Curve.ofFun F).run (0 + (φ a - 0) * s))
      ((run_cont _).comp (by fun_prop)).continuousOn clk fun x hx => ?_
    show (Curve.ofFun F).run (0 + (φ a - 0) * (φ (a * x) / φ a)) = F (a * x)
    rw [sub_zero, zero_add, mul_div_cancel₀ _ pos.ne', hφ.run _ (mul_unit ha hx)]
  rw [L]
  show _ = Curve.ofFun fun s => C.run (0 + (b - 0) * s)
  refine (N62_7Fin.ofFun_congr ?_ fun x hx => ?_).symm
  · exact Fc.comp (by fun_prop) fun x hx => mul_unit ha hx
  · rw [zero_add, sub_zero]; exact e x hx

end IGBlueprint.Lib.N79_1Dln
