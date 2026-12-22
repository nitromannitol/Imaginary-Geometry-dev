import IGBlueprint.Lib.N59_1FinCut
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.N27_4FinNest
import IGBlueprint.Lib.N27_4FinLanding
import IGBlueprint.Lib.N42_1FinInit
import IGBlueprint.Lib.N47_2FinPieLft

/-!
# Node 59.1, Step 1: the charts of the walk

`flat_of_tame`: the argument of a chart is zero at the free points, when it is small far away. `View`: the chart of a state of a
program in the outward half-plane, with this argument, and the field in this chart. `view_step`: one step of the program.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate Tame FarTame zipMap zipArg zip_plate zip_tame zip_bd pt_zip active_pocket real_tendsto side_abs)
open IGBlueprint.Lib.N42_1Fin (Reg St)
open QuantumZipper (Hbar)

variable {f : ℂ → ℂ} {θ : ℂ → ℝ}

/-- **The argument at the free points.** -/
theorem flat_of_tame (hf : Plate f θ) {e : Side} (ht : FarTame e f θ) {c x : ℝ} (hc : c < e.sign * x)
    (hr : ∀ v : ℝ, c < e.sign * v → (f v).im = 0) : Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 0) := by
  set U : Set ℂ := {z | c < e.sign * z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hid := N28_2P2.plate_id
  have hO : Over f (fun z => z) U := by
    refine ⟨hUo, fun z hz => ?_, fun z _ hz => ⟨f z, hf.up hz, rfl⟩, fun v hv => ?_⟩
    · show c < e.sign * (starRingEnd ℂ z).re
      rw [Complex.conj_re]; exact hz
    · rintro ⟨z, hz, he⟩
      have h1 : 0 < z.im := hz
      have h2 : z = f v := he
      have h3 : c < e.sign * v := by simpa using (show c < e.sign * (v : ℂ).re from hv)
      rw [h2, hr v h3] at h1; exact lt_irrefl _ h1
  have key : ∀ v : ℝ, c < e.sign * v → ∃ n : ℤ, ∃ V ∈ 𝓝 v, ∀ y ∈ V, Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 (n * (2 * π))) := by
    intro v hv
    obtain ⟨n, -, ⟨V, hV, h1⟩, -⟩ := trans_turn hf hid hO (x := v) (show c < e.sign * (v : ℂ).re by simpa using hv)
    refine ⟨n, (fun y : ℝ => (y : ℂ)) ⁻¹' V, Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hV, fun y hy => ?_⟩
    simpa using h1 y hy
  set A : Set ℝ := {v | ∃ V, IsOpen V ∧ v ∈ V ∧ ∀ y ∈ V, Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 0)} with hA
  set B : Set ℝ := {v | ∃ n : ℤ, n ≠ 0 ∧ ∃ V, IsOpen V ∧ v ∈ V ∧ ∀ y ∈ V, Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 (n * (2 * π)))} with hB
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun v ⟨V, h1, h2, h3⟩ =>
    mem_of_superset (h1.mem_nhds h2) fun y hy => ⟨V, h1, hy, h3⟩
  have hBo : IsOpen B := isOpen_iff_mem_nhds.2 fun v ⟨n, hn, V, h1, h2, h3⟩ =>
    mem_of_superset (h1.mem_nhds h2) fun y hy => ⟨n, hn, V, h1, hy, h3⟩
  have hdis : Disjoint A B := by
    rw [disjoint_left]
    rintro v ⟨V, -, h2, h3⟩ ⟨n, hn, V', -, h2', h3'⟩
    have := neBot_real v
    have h4 := tendsto_nhds_unique (h3 v h2) (h3' v h2')
    have h5 : (n : ℝ) = 0 := by
      rcases mul_eq_zero.1 h4.symm with h | h
      · exact h
      · exact absurd h (by positivity)
    exact hn (by exact_mod_cast h5)
  set J : Set ℝ := {v | c < e.sign * v} with hJ
  have hJc : IsPreconnected J := by
    have h1 : J = (fun u : ℝ => e.sign * u) '' Ioi c := by
      ext v
      constructor
      · intro hv; exact ⟨e.sign * v, hv, of_ray⟩
      · rintro ⟨u, hu, rfl⟩; show c < e.sign * (e.sign * u); rw [of_ray]; exact hu
    rw [h1]
    exact isPreconnected_Ioi.image _ (by fun_prop)
  have hsub : J ⊆ A ∪ B := fun v hv => by
    obtain ⟨n, V, hV, h1⟩ := key v hv
    obtain ⟨V', h2, h3, h4⟩ := _root_.mem_nhds_iff.1 hV
    by_cases hn : n = 0
    · refine Or.inl ⟨V', h3, h4, fun y hy => ?_⟩
      simpa [hn] using h1 y (h2 hy)
    · exact Or.inr ⟨n, hn, V', h3, h4, fun y hy => h1 y (h2 hy)⟩
  have hne : (J ∩ A).Nonempty := by
    obtain ⟨R, hR⟩ := ht 1 one_pos
    set t := max R c + 1 with ht0
    have h1 : R < t := (le_max_left _ _).trans_lt (lt_add_one _)
    have h2 : c < e.sign * (e.sign * t) := by rw [of_ray]; exact (le_max_right _ _).trans_lt (lt_add_one _)
    refine ⟨e.sign * t, h2, (hsub h2).resolve_right ?_⟩
    rintro ⟨n, hn, V, -, h3, h4⟩
    have := neBot_real (e.sign * t)
    have h5 : |(n : ℝ) * (2 * π)| ≤ 1 := by
      refine le_of_tendsto (h4 _ h3).abs ?_
      filter_upwards [(hR t h1).2] with z hz using hz.le
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h5
    nlinarith [Real.pi_gt_three]
  obtain ⟨V, -, h1, h2⟩ := hJc.subset_left_of_subset_union hAo hBo hdis hsub hne (show c < e.sign * x from hc)
  exact h2 x h1

variable {k : ℝ} {X : Stage} {w : Word} {t : ℝ≥0} {Ψ : SphereMap} {c : Outward} {ω : HField}

theorem zip_far (h : Reg w X) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ X.life) (e : Side) :
    ∀ᶠ s : ℝ in atTop, ∃ y > 0, zipMap X t ((e.sign * s : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn h.cont.continuousOn
  filter_upwards [(real_tendsto (zip_plate h ht0 ht) e).eventually (eventually_gt_atTop C), eventually_gt_atTop 0] with s h1 h2
  rcases zip_bd h ht0 ht e (ray_of e h2) with ⟨r, hr, h3⟩ | ⟨y, hy, h3⟩
  · rw [← h3] at h1; exact absurd (hC r hr) (not_le.2 h1)
  · exact ⟨e.sign * y, hy, by rw [h3, of_ray]⟩

/-- A chart followed by the chart of a stage. -/
theorem zip_view (h : Reg w X) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ X.life) (hf : Plate f θ) (hft : ∀ e, FarTame e f θ) :
    Plate (f ∘ zipMap X t) (fun z => θ (zipMap X t z) + zipArg X t z) ∧
      ∀ e, FarTame e (f ∘ zipMap X t) fun z => θ (zipMap X t z) + zipArg X t z :=
  ⟨hf.comp (zip_plate h ht0 ht), fun e => (hft e).comp (zip_plate h ht0 ht) (zip_tame h ht0 ht e) (zip_far h ht0 ht e)⟩

theorem plate_add (y : ℝ) : Plate (fun z => z + (y : ℂ)) fun _ => 0 := by
  refine ⟨by fun_prop, by fun_prop, fun a _ b _ h => add_right_cancel h, fun z hz => ?_, ?_, N47_2Fin.Pie.lift_add _⟩
  · show 0 < (z + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  · refine tendsto_atTop_mono (f := fun z : ℂ => ‖z‖ - ‖(y : ℂ)‖) (fun z => ?_) ?_
    · have := norm_sub_norm_le z (-(y : ℂ))
      rwa [norm_neg, sub_neg_eq_add] at this
    · exact tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)

theorem tame_add (y : ℝ) (e : Side) : FarTame e (fun z => z + (y : ℂ)) fun _ => 0 := fun δ hδ =>
  ⟨0, fun t _ => ⟨Eventually.of_forall fun v => by simp, Eventually.of_forall fun z => by simpa using hδ⟩⟩

theorem add_view (hf : Plate f θ) (hft : ∀ e, FarTame e f θ) (y : ℝ) :
    Plate (f ∘ fun z => z + (y : ℂ)) (fun z => θ (z + (y : ℂ)) + 0) ∧
      ∀ e, FarTame e (f ∘ fun z => z + (y : ℂ)) fun z => θ (z + (y : ℂ)) + 0 := by
  refine ⟨hf.comp (plate_add y), fun e => (hft e).comp (plate_add y) (tame_add y e) ?_⟩
  filter_upwards [eventually_gt_atTop (-(e.sign * y))] with s hs
  refine ⟨s + e.sign * y, by linarith, ?_⟩
  rw [mul_add, of_ray]; push_cast; ring

/-- The chart of a state in the outward half-plane, where `Ψ` is the chart of the start. -/
structure View (k : ℝ) (Ψ : SphereMap) (c : Outward) (ω : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  eq : ∀ z ∈ Hbar, pt (f z) = Ψ (c.state.chart (pt z))
  plate : Plate f θ
  tame : ∀ e, FarTame e f θ
  fld : c.state.h = coordField hWin f θ (chi k) ω

/-- The program starts in the chart of the state before. -/
theorem view_start {b : Steps} {u : BoundaryPlan} {Ψ' : SphereMap} (h : View k Ψ' c ω f θ) :
    View k (Ψ' ∘ c.state.chart) (Outward.atStage k b u c.state.h 0) ω f θ := by
  refine ⟨fun z hz => ?_, h.plate, h.tame, ?_⟩
  · rw [h.eq z hz]
    show Ψ' (c.state.chart (pt z)) = Ψ' (c.state.chart (pt (z + ((0 : ℝ) : ℂ))))
    rw [Complex.ofReal_zero, add_zero]
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) c.state.h = _
    rw [N42_1Fin.pullAdd_zero, h.fld]

/-- The first start, at the point `y`. -/
theorem view_first {b : Steps} {u : BoundaryPlan} (y : ℝ) (g : HField) :
    View k (translate (y : ℂ)) (Outward.atStage k b u (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) g) 0) g
      (fun z => z + (y : ℂ)) fun _ => 0 := by
  refine ⟨fun z _ => ?_, plate_add y, tame_add y, ?_⟩
  · show pt (z + y) = pt (z + ((0 : ℝ) : ℂ) + y)
    rw [Complex.ofReal_zero, add_zero]
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) g) = _
    rw [N42_1Fin.pullAdd_zero]
    unfold coordField
    simp only [mul_zero]

variable {b : Steps} {u : BoundaryPlan}

/-- **One step of the program.** -/
theorem view_step (hg : N42_1Fin.Launch k u c) (hv : View k Ψ c ω f θ) :
    ∃ f' θ', View k Ψ (c.step k u) ω f' θ' := by
  by_cases he : c.ended u
  · rw [N42_1Fin.step_ended he]; exact ⟨f, θ, hv⟩
  obtain ⟨hd, i, hi, hidx⟩ := N42_1Fin.exists_turn he
  by_cases hr : c.state.runs k i.θ
  · rw [N42_1Fin.step_flow he hidx hr]
    have hs := (hg i hidx hr).ok
    rcases lt_or_eq_of_le (le_top : N42_1Fin.ftime c k i ≤ ⊤) with ht | ht
    · rw [N42_1Fin.flow_fin ht]
      have ht' : ((N42_1Fin.ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
        rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
      set s := (N42_1Fin.ftime c k i).toNNReal with hs0
      by_cases h0 : s = 0
      · have h2 : ∀ z ∈ H, (c.state.strand k i.θ).unzip 0 z = z := fun z hz =>
          InteractingSLE.fwdMapInv_zero_time (N27_4Fin.drv_cont hs.reg) (N27_4Fin.drv_zero hs.reg) hz
        refine ⟨f, θ, ⟨fun z hz => ?_, hv.plate, hv.tame, ?_⟩⟩
        · show pt (f z) = Ψ (c.state.chart ((c.state.strand k i.θ).zipChart s (pt z)))
          rw [hv.eq z hz, h0, N42_1Fin.zipChart_zero hs.reg (N27_4Fin.pt_bar hz)]; rfl
        · show Stage.active _ _ c.state.h _ = _
          rw [h0, ← hv.fld]
          refine (N4_6FieldRead.pullAdd_congr_on (V := hWin) (g := fun z => z + ((0 : ℝ) : ℂ)) (b := fun _ => 0) _ (fun z hz => ?_)
            fun z hz => ?_).trans (N42_1Fin.pullAdd_zero _)
          · show Stage.unzip _ 0 z = _
            rw [h2 z hz]; simp
          simp only [NNReal.coe_zero, InteractingSLE.Coupling.MartMeans2.logDerivFwd_zero, Complex.zero_im, mul_zero]
      have h0' : 0 < s := pos_iff_ne_zero.2 h0
      obtain ⟨p1, p2⟩ := zip_view hs.reg h0' ht' hv.plate hv.tame
      refine ⟨_, _, ⟨fun z hz => ?_, p1, p2, ?_⟩⟩
      · show pt (f (zipMap _ _ z)) = Ψ (c.state.chart ((c.state.strand k i.θ).zipChart s (pt z)))
        rw [hv.eq _ ((zip_plate hs.reg h0' ht').maps hz), pt_zip (hs.reg.geo h0' ht') hz]
      · show Stage.active _ _ c.state.h _ = _
        rw [hv.fld]; exact active_pocket hs.reg ht' hv.plate k ω
    · rw [N42_1Fin.flow_top ht]; exact ⟨f, θ, hv.eq, hv.plate, hv.tame, hv.fld⟩
  · rw [N42_1Fin.step_walk he hidx hr]
    rcases lt_or_eq_of_le (le_top : N42_1Fin.wtime c k i ≤ ⊤) with ht | ht
    · rw [N42_1Fin.walk_fin ht]
      obtain ⟨p1, p2⟩ := add_view hv.plate hv.tame (N42_1Fin.wend c k i)
      refine ⟨_, _, ⟨fun z hz => ?_, p1, p2, ?_⟩⟩
      · exact hv.eq _ ((plate_add _).maps hz)
      · show pullAdd hWin (fun z => z + (N42_1Fin.wend c k i : ℂ)) (fun _ => 0) c.state.h = _
        rw [hv.fld]
        have h1 : pullAdd hWin (fun z => z + (N42_1Fin.wend c k i : ℂ)) (fun _ => 0) (coordField hWin f θ (chi k) ω) =
          coordField hWin (fun z => z + (N42_1Fin.wend c k i : ℂ)) (fun _ => 0) (chi k) (coordField hWin f θ (chi k) ω) := by
          unfold coordField; simp only [mul_zero]
        rw [h1]
        exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (chi k) hv.plate.hol hv.plate.inj hv.plate.up hv.plate.lift.1
          (plate_add _).hol (plate_add _).inj (plate_add _).up continuousOn_const (fun _ _ => rfl) (fun _ _ => rfl) ω
    · rw [N42_1Fin.walk_top ht]; exact ⟨f, θ, hv.eq, hv.plate, hv.tame, hv.fld⟩

end IGBlueprint.Lib.N59_1Fin
