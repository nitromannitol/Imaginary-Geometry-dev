import IGBlueprint.Lib.N78_SlnFinOut
import IGBlueprint.Lib.N78_SlnFinUnq
import IGBlueprint.Lib.N30_1RawClock

/-!
# Node 78.1, `SecondFromStub`: the codes of the charts exist

`Clo S a τ E`: `E` is the clock of the stub, `S.rep (E u) = ex a (τ u)`. `exists_clo`, `exists_once`: it exists, and there are times visited once in
each interval. `wall_clock`: the clock of a wall of a face on the stub. `exists_chart`: the code of the chart of a face.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq isOpen_Hp)
open IGBlueprint.Lib.N50_2Fin (Khf inK rlK rlK_cont ifK)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner Clk)

local notation "I" => unitInterval

structure Clo (S : Curve) (a : Passage) (τ : ℝ) (E : I ≃ₜ I) : Prop where
  pos : 0 < τ
  mono : StrictMono E
  run : ∀ u : I, S.rep (E u) = ex a (τ * u)

variable {A S : Curve} {a b : Passage} {τ : ℝ}

theorem exists_clo (h : Cfg A a b S τ) (hS : S = N11_1FinFin.upTo (ex a) τ) (h0 : 0 < τ) : ∃ E, Clo S a τ E := by
  have hsc : ∀ u : I, τ * u ∈ I := fun u => ⟨mul_nonneg h0.le u.2.1, (mul_le_of_le_one_right h0.le u.2.2).trans h.τI.2⟩
  let q : RawCurve := ⟨fun u => ex a (τ * u), (N77_2Fin.exp_arc_cont (pl h.tri.ha)).comp_continuous (by fun_prop) hsc⟩
  have e : S = Curve.ofRaw q := by rw [hS]; exact N17_2Chart.ofFun_eq fun u => rfl
  obtain ⟨E, h1, -, -, -, h5⟩ := N30_1RawClock.exists_raw_clock (p := q) fun x y hxy => by
    have h1 : τ * (x : ℝ) < τ * y := mul_lt_mul_of_pos_left hxy h0
    obtain ⟨z, hz, -, hu⟩ := h.single (hsc x).1 h1 (hsc y).2
    have hz1 : (x : ℝ) < z / τ := by rw [lt_div_iff₀ h0]; linarith [hz.1]
    have hz2 : z / τ < y := by rw [div_lt_iff₀ h0]; linarith [hz.2]
    refine ⟨⟨z / τ, x.2.1.trans hz1.le, hz2.le.trans y.2.2⟩, ⟨hz1.le, hz2.le⟩, fun hn => ?_⟩
    have hn : ex a (τ * (z / τ)) = ex a (τ * x) := hn
    rw [mul_div_cancel₀ _ h0.ne'] at hn
    exact hz.1.ne (hu _ (hsc x) hn.symm)
  refine ⟨E, h0, h1, fun u => ?_⟩
  rw [← N17_2Chart.run_coe, e]
  exact h5 u

theorem Clo.sc {E : I ≃ₜ I} (hE : Clo S a τ E) (h : Cfg A a b S τ) (u : I) : τ * u ∈ I :=
  ⟨mul_nonneg hE.pos.le u.2.1, (mul_le_of_le_one_right hE.pos.le u.2.2).trans h.τI.2⟩

theorem Clo.pick {E : I ≃ₜ I} (hE : Clo S a τ E) (h : Cfg A a b S τ) {x y : I} (hxy : x < y) :
    ∃ t : I, (x < t ∧ t < y) ∧ ∀ u : I, u ≠ t → S.rep u ≠ S.rep t := by
  have h0 := hE.pos
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  have hxy : (x : ℝ) < y := hE.mono.lt_iff_lt.1 hxy
  obtain ⟨z, hz, -, hu⟩ := h.single (hE.sc h x).1 (mul_lt_mul_of_pos_left hxy h0) (hE.sc h y).2
  have hz1 : (x : ℝ) < z / τ := by rw [lt_div_iff₀ h0]; linarith [hz.1]
  have hz2 : z / τ < y := by rw [div_lt_iff₀ h0]; linarith [hz.2]
  refine ⟨E ⟨z / τ, x.2.1.trans hz1.le, hz2.le.trans y.2.2⟩, ⟨hE.mono hz1, hE.mono hz2⟩, fun t ht e => ht ?_⟩
  obtain ⟨u, rfl⟩ := E.surjective t
  rw [hE.run, hE.run] at e
  have e : ex a (τ * u) = ex a (τ * (z / τ)) := e
  rw [mul_div_cancel₀ _ h0.ne'] at e
  have h1 := hu _ (hE.sc h u) e
  congr 1
  refine Subtype.ext ?_
  show (u : ℝ) = z / τ
  rw [eq_div_iff h0.ne', mul_comm, h1]

theorem exists_once (h : Cfg A a b S τ) {E : I ≃ₜ I} (hE : Clo S a τ E) : ∃ X, OnceOK S.rep X := by
  have key : ∀ i j : ℕ, ∃ x : I, (denseSeq I i < denseSeq I j → denseSeq I i < x ∧ x < denseSeq I j) ∧
      ∀ y : I, y ≠ x → S.rep y ≠ S.rep x := by
    intro i j
    by_cases hij : denseSeq I i < denseSeq I j
    · obtain ⟨t, h1, h2⟩ := hE.pick h hij
      exact ⟨t, fun _ => h1, h2⟩
    · obtain ⟨t, -, h2⟩ := hE.pick h (zero_lt_one : (0 : I) < 1)
      exact ⟨t, fun e => absurd e hij, h2⟩
  choose X hX hX' using key
  refine ⟨X, ⟨fun t e => h.npole ?_, hX, hX'⟩⟩
  rw [← e]; exact N17_2Chart.rep_mem_trace S t

/-- **The clock of a wall on the stub.** -/
theorem wall_clock {E : I ≃ₜ I} (hE : Clo S a τ E) {l : Lens} (hv : l.valid) {e : Passage} (he : e.line)
    (hex : ∀ x ∈ I, ex e x = ex a x) {s t : ℝ} (hs : Span l e s t) (ht : t ≤ τ) (σ : Side)
    (hw : (e.packedLine.between l.entry l.exit).openTrace = bank l.chart σ) :
    ∃ P : C(ℝ, I), StrictMono P ∧ (∀ x : ℝ, expPacked (l.chart (realPt (σ.sign * Real.exp x))) = S.rep (P x)) ∧
      ∀ x : ℝ, ∃ u : I, P x = E u ∧ τ * u ∈ Ioo s t := by
  have h0 := hE.pos
  have hσ : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]
  have hσ0 : σ.sign ≠ 0 := fun e => by rw [e] at hσ; simp at hσ
  let g : I → Sph := fun x => pt (lineArc e.pos x)
  have hg : IsClosedEmbedding g := by
    refine Continuous.isClosedEmbedding ?_ fun x y hxy => Subtype.ext (N77_5Second.arc_inj he x.2 y.2 hxy)
    exact (N77_2Fin.arc_cont (pl he)).comp_continuous continuous_subtype_val fun x => x.2
  have hmem : ∀ x : ℝ, realPt (σ.sign * Real.exp x) ∈ closure half := fun x => N9_8.realPt_mem_closure_half _
  have key : ∀ x : ℝ, ∃ y : I, (y : ℝ) ∈ Ioo s t ∧ g y = l.chart (realPt (σ.sign * Real.exp x)) := by
    intro x
    have h1 : l.chart (realPt (σ.sign * Real.exp x)) ∈ bank l.chart σ :=
      ⟨_, ⟨_, by show 0 < σ.sign * (σ.sign * Real.exp x); rw [← mul_assoc, hσ, one_mul]; exact Real.exp_pos x, rfl⟩, rfl⟩
    rw [← hw, (N77_5Second.between_span he hs).2] at h1
    obtain ⟨_, ⟨z, hz, rfl⟩, e1⟩ := h1
    exact ⟨⟨z, hs.s0.1.trans hz.1.le, hz.2.le.trans hs.t1.2⟩, hz, e1⟩
  choose θ hθ hgθ using key
  have hrc : Continuous fun x : ℝ => realPt x := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hcc : Continuous fun x : ℝ => l.chart (realPt x) := hv.2.2.1.comp_continuous hrc fun x => N9_8.realPt_mem_closure_half _
  have hθc : Continuous θ := by
    rw [hg.isInducing.continuous_iff]
    have : g ∘ θ = fun x => l.chart (realPt (σ.sign * Real.exp x)) := funext hgθ
    rw [this]
    exact hcc.comp (by fun_prop)
  have hθi : Function.Injective θ := by
    intro x y hxy
    have h1 : l.chart (realPt (σ.sign * Real.exp x)) = l.chart (realPt (σ.sign * Real.exp y)) := by rw [← hgθ, ← hgθ, hxy]
    have h2 := OnePoint.coe_injective (hv.2.2.2.1.injOn (hmem x) (hmem y) h1)
    exact Real.exp_injective (mul_left_cancel₀ hσ0 (Complex.ofReal_injective h2))
  have hθm : StrictMono θ := by
    refine (hθc.strictMono_of_inj hθi).resolve_right fun ha => ?_
    have h1 : Tendsto (fun x : ℝ => g (θ x)) atBot (𝓝 (g ⟨s, hs.s0⟩)) := by
      have e1 : g ⟨s, hs.s0⟩ = l.chart (realPt (σ.sign * 0)) := by
        rw [mul_zero]; show pt (lineArc e.pos s) = _
        rw [← hs.entry]; simp [Lens.entry, realPt]
      rw [e1]
      simp only [hgθ]
      exact (hcc.tendsto _).comp (Real.tendsto_exp_atBot.const_mul _)
    have h2 := hg.isInducing.tendsto_nhds_iff.2 h1
    have h3 : θ 0 ≤ ⟨s, hs.s0⟩ := ge_of_tendsto h2 ((eventually_le_atBot 0).mono fun x hx => ha.antitone hx)
    exact absurd (hθ 0).1 (not_lt.2 h3)
  have hu : ∀ x, (θ x : ℝ) / τ ∈ I := fun x =>
    ⟨div_nonneg (θ x).2.1 h0.le, (div_le_one h0).2 ((hθ x).2.le.trans ht)⟩
  have hc : ∀ x, τ * ((θ x : ℝ) / τ) = θ x := fun x => mul_div_cancel₀ _ h0.ne'
  refine ⟨⟨fun x => E ⟨(θ x : ℝ) / τ, hu x⟩, E.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩, fun x y hxy => ?_,
    fun x => ?_, fun x => ⟨⟨_, hu x⟩, rfl, ?_⟩⟩
  · refine hE.mono (show (θ x : ℝ) / τ < θ y / τ from div_lt_div_of_pos_right (hθm hxy) h0)
  · show _ = S.rep (E ⟨(θ x : ℝ) / τ, hu x⟩)
    rw [hE.run]
    show _ = ex a (τ * ((θ x : ℝ) / τ))
    rw [hc, ← hex _ (θ x).2, ← hgθ]
  · show τ * ((θ x : ℝ) / τ) ∈ Ioo s t
    rw [hc]; exact hθ x

end IGBlueprint.Lib.N78_SlnFin
