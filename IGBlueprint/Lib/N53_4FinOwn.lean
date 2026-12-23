import IGBlueprint.Lib.N53_4FinDefs
import IGBlueprint.Lib.N53_2FinChd
import IGBlueprint.Lib.N53_1FinInt
import IGBlueprint.Lib.N50_2FinCri

/-!
# Node 53.4: the chord of a cell after a fixed time

The chord is the path of a good stage, on a strictly increasing clock (`Clk`, `exists_clk`). After the capacity `T` it is the image of the restarted trace
under the chart of the past, which is continuous up to the boundary; boundary points do not go to the open rest (`inner`). So the chord has a
continuous own future (`own_of`) and starts at the driver (`tip_of`). `chordStep`: the step `ChordStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N36_2Fin (usr usr_mem)
open QuantumZipper (fwdHull)

local notation "I" => unitInterval

variable {c : Curve} {β : Stage} {Φ : ℝ≥0 → ℝ} {T : ℝ≥0}

/-- The path `c` is the trace of the stage `β` on the strictly increasing clock `Φ`. -/
structure Clk (c : Curve) (β : Stage) (Φ : ℝ≥0 → ℝ) : Prop where
  mono : StrictMono Φ
  zero : Φ 0 = 0
  lt : ∀ x, Φ x < 1
  surj : ∀ v ∈ Ico (0:ℝ) 1, ∃ x, Φ x = v
  run : ∀ x, c.run (Φ x) = pt (β.η x)
  fits : ∀ x, 0 < x → N50_2Fin.Fits (c.part 0 (Φ x)) β x

theorem exists_clk (hg : β ∈ GoodSt) (hb : β.path = c) : ∃ Φ, Clk c β Φ := by
  have hβ := N16_1Fin.nice_of_goodSt hg
  subst hb
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  have m : ∀ x : ℝ≥0, usr x ∈ I := fun x => (usr_mem x.coe_nonneg).1
  have r : ∀ x : ℝ≥0, β.path.run (φ (usr x)) = pt (β.η x) := fun x => (h.run _ (m x)).trans (N53_2Fin.from_usr x)
  have hs : StrictMono fun x : ℝ≥0 => φ (usr x) := fun x y hxy => by
    refine lt_of_le_of_ne (h.mono (m x) (m y) (N53_2Fin.usr_le hxy.le)) fun e => ?_
    refine N15_1.eta_grows hg.1.1 hβ.2.2.1 hβ.2.2.2 hxy (by rw [hg.2.1]; exact ENNReal.coe_lt_top) ?_
    rintro _ ⟨u, hu, rfl⟩
    have e1 : φ (usr u) = φ (usr x) := le_antisymm ((h.mono (m u) (m y) (N53_2Fin.usr_le hu.2)).trans e.symm.le)
      (h.mono (m x) (m u) (N53_2Fin.usr_le hu.1))
    refine Or.inl ⟨x, ⟨zero_le, le_rfl⟩, OnePoint.coe_injective ?_⟩
    exact (r x).symm.trans ((congrArg β.path.run e1.symm).trans (r u))
  have h0 : φ (usr ((0 : ℝ≥0) : ℝ)) = 0 := by
    rw [show usr ((0 : ℝ≥0) : ℝ) = 0 by simp [usr]]; exact N33_1FinHo.clock_zero h
  have h1 : ∀ x : ℝ≥0, φ (usr x) < 1 := fun x => (hs (lt_add_one x)).trans_le (h.maps (m (x + 1))).2
  refine ⟨_, hs, h0, h1, fun v hv => ?_, r, fun x hx => ?_⟩
  · obtain ⟨T, hT, -⟩ := N53_2Fin.time_of h ⟨hv.1, hv.2.le⟩ hv.2
    exact ⟨T, hT⟩
  · have ht : φ (usr x) ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← h0]; exact hs hx, h1 x⟩
    have hA := N53_2Fin.cut_part hg rfl ht
    refine ⟨hA, hg, hx, ?_⟩
    ext y
    by_cases hy : y ∈ H
    · rw [N50_2Fin.cut_sv hA hy, N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
      exact (N50_2Fin.stage_sv hβ h x hy).symm
    · exact iff_of_false (fun h1 => hy h1.1) fun h1 => hy ((QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1)

namespace Clk
variable (C : Clk c β Φ)
include C

theorem past (T : ℝ≥0) : Pst c (Φ T) = pt '' (β.η '' Icc 0 T) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, rfl⟩ := C.surj u ⟨hu.1, hu.2.trans_lt (C.lt T)⟩
    exact ⟨_, ⟨x, ⟨zero_le, C.mono.le_iff_le.1 hu.2⟩, rfl⟩, (C.run x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Φ x, ⟨by rw [← C.zero]; exact C.mono.monotone hx.1, C.mono.monotone hx.2⟩, C.run x⟩

/-- The clock can be read. -/
theorem read {α : Type*} {l : Filter α} {f : α → ℝ≥0} {x : ℝ≥0} (h : Tendsto (fun a => Φ (f a)) l (𝓝 (Φ x))) : Tendsto f l (𝓝 x) :=
  tendsto_order.2 ⟨fun _ ha => ((tendsto_order.1 h).1 _ (C.mono ha)).mono fun _ h => C.mono.lt_iff_lt.1 h,
    fun _ ha => ((tendsto_order.1 h).2 _ (C.mono ha)).mono fun _ h => C.mono.lt_iff_lt.1 h⟩

theorem grow (hg : β ∈ GoodSt) {v₀ v₁ : ℝ} (h0 : 0 ≤ v₀) (h1 : v₀ < v₁) (h2 : v₁ ≤ 1) : ∃ v ∈ Ioo v₀ v₁, c.run v ∈ half \ Pst c v₀ := by
  have hβ := N16_1Fin.nice_of_goodSt hg
  obtain ⟨T, rfl⟩ := C.surj v₀ ⟨h0, h1.trans_le h2⟩
  obtain ⟨S, hS⟩ := C.surj ((Φ T + v₁) / 2) ⟨by linarith, by linarith⟩
  have hTS : T < S := C.mono.lt_iff_lt.1 (by rw [hS]; linarith)
  obtain ⟨_, ⟨x, hx, rfl⟩, hn⟩ := not_subset.1
    (N15_1.eta_grows hg.1.1 hβ.2.2.1 hβ.2.2.2 hTS (by rw [hg.2.1]; exact ENNReal.coe_lt_top))
  have him : 0 ≤ (β.η x).im := hg.1.2.1 x (by rw [hg.2.1]; exact le_top)
  have hxT : T < x := lt_of_le_of_ne hx.1 fun e => hn (Or.inl ⟨T, ⟨zero_le, le_rfl⟩, by rw [e]⟩)
  refine ⟨Φ x, ⟨C.mono hxT, (C.mono.monotone hx.2).trans_lt (by rw [hS]; linarith)⟩, ?_, ?_⟩
  · rw [C.run]; exact ⟨_, lt_of_le_of_ne him fun e => hn (Or.inr e.symm), rfl⟩
  · rw [C.run, C.past]
    rintro ⟨y, hy, e⟩
    exact hn (Or.inl (OnePoint.coe_injective e ▸ hy))

end Clk

/-! ### The chart of the past -/

/-- The image of the open half under the chart. -/
theorem zip_open (hg : β ∈ GoodSt) (hT : 0 < T) {z : ℂ} (hz : z ∈ H) : β.zipChart T (pt z) ∈ half \ pt '' (β.η '' Icc 0 T) := by
  have hc := LiftedFuture.realDriver_cont hg.2.2.1.1
  have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc (LiftedFuture.realDriver_zero' hg.2.2.2) T.coe_nonneg hz
  rw [(LiftedFuture.zipChart_spec hg hT).2 z hz]
  refine ⟨⟨_, h1.1, rfl⟩, ?_⟩
  rintro ⟨y, hy, e⟩
  have e : y = β.unzip T z := OnePoint.coe_injective e
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := hg.1.1.2.2 T (by rw [hg.2.1]; exact ENNReal.coe_lt_top)
  have hcomp' : connectedComponentIn (H \ β.η '' Icc 0 T) z₀ = H \ fwdHull β.toDrive.realDriver T := hcomp
  have h2 : β.unzip T z ∈ H \ fwdHull β.toDrive.realDriver T := h1
  rw [← hcomp'] at h2
  exact (connectedComponentIn_subset _ _ h2).2 (e ▸ hy)

/-- **Only inner points go to the open rest.** -/
theorem inner (hg : β ∈ GoodSt) (hT : 0 < T) {y : ℂ} (hy : pt y ∈ closure half) (h : β.zipChart T (pt y) ∈ half \ pt '' (β.η '' Icc 0 T)) :
    y ∈ H := by
  have hc := LiftedFuture.realDriver_cont hg.2.2.1.1
  have h0 := LiftedFuture.realDriver_zero' hg.2.2.2
  obtain ⟨hZ, hz⟩ := LiftedFuture.zipChart_spec hg hT
  obtain ⟨⟨w, hw, e⟩, hn⟩ := h
  have hwn : w ∉ β.η '' Icc 0 T := fun h => hn ⟨w, h, e⟩
  have him : β.unzip T '' H = H \ fwdHull β.toDrive.realDriver T := QuantumZipper.RS.image_fwdMapInv_H hc h0 T.coe_nonneg
  have h1 : w ∈ closure (β.unzip T '' H) := by
    have h2 : β.zipChart T (pt y) ∈ closure (β.zipChart T '' half) := hZ.image_closure ⟨_, hy, rfl⟩
    have h3 : β.zipChart T '' half = pt '' (β.unzip T '' H) := by
      show β.zipChart T '' (pt '' H) = _
      rw [image_image, image_image]
      exact image_congr hz
    rw [← e, h3] at h2
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image]
    exact h2
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := hg.1.1.2.2 T (by rw [hg.2.1]; exact ENNReal.coe_lt_top)
  have hcomp' : connectedComponentIn (H \ β.η '' Icc 0 T) z₀ = H \ fwdHull β.toDrive.realDriver T := hcomp
  have hcl : IsClosed (β.η '' Icc 0 T) :=
    (isCompact_Icc.image (N2_5.continuous_eta_of_generated hg.1)).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.sdiff hcl) w ⟨hw, hwn⟩
  obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 h1 ε hε
  have h5 : w ∈ β.unzip T '' H := by
    rw [him, ← hcomp'] at hx ⊢
    rw [connectedComponentIn_eq hx]
    exact (convex_ball _ ε).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact hxd) hball (mem_ball_self hε)
  obtain ⟨z, hzH, h6⟩ := h5
  by_contra hyH
  refine LiftedFuture.zipChart_ne hg hT hy ?_ hzH ?_
  · rintro ⟨x, hx, e⟩
    exact hyH (OnePoint.coe_injective e ▸ hx)
  · rw [← e, hz z hzH, h6]

/-- The trace after the time `T`, in the chart of the past. -/
theorem after (hg : β ∈ GoodSt) (hT : 0 < T) : ∃ ε : ℝ≥0 → ℂ, Continuous ε ∧ ε 0 = 0 ∧ (∀ s, pt (ε s) ∈ closure half) ∧
    ∀ s, pt (β.η (T + s)) = β.zipChart T (pt (ε s)) := by
  obtain ⟨e, he, -, key⟩ := N8_2Fin.exists_rest hg hT
  exact ⟨e.η, N2_5.continuous_eta_of_generated he.1, he.1.1.1,
    fun s => N59_2Fin.pt_mem_closure (he.1.2.1 s (by rw [he.2.1]; exact le_top)), key⟩

/-- **The own future of the chord.** -/
theorem own_of (hg : β ∈ GoodSt) (hb : β.path = c) : Own c := by
  obtain ⟨Φ, C⟩ := exists_clk hg hb
  refine ⟨fun v₀ h₀ v hv N hN => ?_, fun v₀ v₁ h0 h1 h2 => C.grow hg h0 h1 h2⟩
  obtain ⟨T, rfl⟩ := C.surj v₀ ⟨h₀.1.le, h₀.2⟩
  have hT : 0 < T := C.mono.lt_iff_lt.1 (by rw [C.zero]; exact h₀.1)
  obtain ⟨ε, hε, -, hcl, key⟩ := after hg hT
  have hZ := (LiftedFuture.zipChart_spec hg hT).1
  -- the remaining time
  have hs : ∀ u ∈ Ico (Φ T) 1, ∃ s, Φ (T + s) = u := fun u hu => by
    obtain ⟨x, rfl⟩ := C.surj u ⟨h₀.1.le.trans hu.1, hu.2⟩
    exact ⟨x - T, by rw [add_tsub_cancel_of_le (C.mono.le_iff_le.1 hu.1)]⟩
  obtain ⟨s, rfl⟩ := hs v hv
  choose! θ hθ using hs
  rw [C.run, key] at hN
  have h1 : {y : ℂ | pt y ∈ closure half → β.zipChart T (pt y) ∈ N} ∈ 𝓝 (ε s) := by
    have h2 := mem_nhdsWithin_iff_eventually.1 (hZ _ (hcl s) hN)
    exact (OnePoint.continuous_coe (X := ℂ)).continuousAt.eventually h2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hconv : IsPreconnected (ball (ε s) r ∩ H) := ((convex_ball _ r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  refine ⟨β.zipChart T '' (pt '' (ball (ε s) r ∩ H)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hball hy.1 (subset_closure ⟨y, hy.2, rfl⟩)
  · refine (hconv.image _ (OnePoint.continuous_coe (X := ℂ)).continuousOn).image _ (hZ.mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact subset_closure ⟨y, hy.2, rfl⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [C.past]
    exact zip_open hg hT hy.2
  · have h3 : ∀ᶠ u in 𝓝[Ici (Φ T)] Φ (T + s), u ∈ Ico (Φ T) 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv.2)] with u a b using ⟨a, b⟩
    have h4 : Tendsto (fun u => T + θ u) (𝓝[Ici (Φ T)] Φ (T + s)) (𝓝 (T + s)) :=
      C.read ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (h3.mono fun u hu => (hθ u hu).symm))
    have h5 : Tendsto θ (𝓝[Ici (Φ T)] Φ (T + s)) (𝓝 s) := by
      have := h4.sub (tendsto_const_nhds (x := T))
      simpa using this
    filter_upwards [h3, h5.eventually (hε.continuousAt.eventually (ball_mem_nhds _ hr))] with u hu hu2 hu3
    rw [← hθ u hu, C.run, key, C.past] at hu3
    rw [← hθ u hu, C.run, key]
    exact ⟨_, ⟨_, ⟨hu2, inner hg hT (hcl _) hu3⟩, rfl⟩, rfl⟩

/-- **The chord starts anew at its driver.** -/
theorem tip_of {K : ℝ} {g : HField} (hg : N50_2Fin.criticalStage K g ∈ GoodSt) (hb : (N50_2Fin.criticalStage K g).path = c) : Tip K g c := by
  intro v₀ h₀
  obtain ⟨Φ, C⟩ := exists_clk hg hb
  obtain ⟨T, rfl⟩ := C.surj v₀ ⟨h₀.1.le, h₀.2⟩
  have hT : 0 < T := C.mono.lt_iff_lt.1 (by rw [C.zero]; exact h₀.1)
  have F := C.fits T hT
  rw [F.cap]
  obtain ⟨ε, hε, hε0, hcl, key⟩ := after hg hT
  generalize hβ : N50_2Fin.criticalStage K g = β at *
  have hd : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have h1 : ∀ n : ℕ, ∃ s, Φ (T + s) ∈ Ioo (Φ T) (min 1 (Φ T + 1 / ((n:ℝ) + 1))) ∧ c.run (Φ (T + s)) ∈ half \ Pst c (Φ T) := fun n => by
    obtain ⟨v, hv, hr⟩ := C.grow hg h₀.1.le (lt_min h₀.2 (by linarith [hd n]) : Φ T < min 1 (Φ T + 1 / ((n:ℝ) + 1))) (min_le_left _ _)
    obtain ⟨x, rfl⟩ := C.surj v ⟨h₀.1.le.trans hv.1.le, hv.2.trans_le (min_le_left _ _)⟩
    have e : T + (x - T) = x := add_tsub_cancel_of_le (C.mono.le_iff_le.1 hv.1.le)
    exact ⟨x - T, by rw [e]; exact hv, by rw [e]; exact hr⟩
  choose s hs hr using h1
  have hv : Tendsto (fun n => Φ (T + s n)) atTop (𝓝 (Φ T)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n : ℕ => Φ T + 1 / ((n:ℝ) + 1)) ?_ (fun n => (hs n).1.le)
      fun n => ((hs n).2.trans_le (min_le_right _ _)).le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := (C.read hv).sub (tendsto_const_nhds (x := T))
    simpa using this
  have hin : ∀ n, ε (s n) ∈ H := fun n => inner hg hT (hcl _) (by rw [← key, ← C.run, ← C.past]; exact hr n)
  refine ⟨fun n => Φ (T + s n), fun n => ε (s n) + (β.W T : ℂ), fun n => ⟨(hs n).1, (hs n).2.trans_le (min_le_left _ _)⟩, hv, fun n => ?_, ?_,
    fun n => ⟨?_, hr n⟩⟩
  · show 0 < (ε (s n) + (β.W T : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hin n
  · have := (hε.tendsto 0).comp hs0
    rw [hε0] at this
    simpa using this.add_const (β.W T : ℂ)
  · rw [C.run, key]
    exact F.chartC (hcl (s n))

/-- **Step 1.** -/
theorem chordStep : ChordStep := fun K p hK hp => by
  have h1 : ∀ᵐ g ∂N48_3Fin.JJ K, Own (graphPath K (criticalPair K) g) ∧ Tip K g (graphPath K (criticalPair K) g) := by
    filter_upwards [N50_2Fin.stg_ae hK.1] with g hg using ⟨own_of hg.good hg.path, tip_of hg.good hg.path⟩
  have hc : ∀ (g : PlaneField) (l : Lens), N48_4Fin.crd K p g l = graphPath K (criticalPair K) (l.signedGap p g) := fun g l => by
    unfold Lens.signedGap N48_4Fin.crd; rw [hp.2.1]
  filter_upwards [N53_1Fin.cells_ae hK hp h1] with h h2 n l g hl hs
  have h3 := h2 n l hl hs
  rw [← hc] at h3
  exact h3

end IGBlueprint.Lib.N53_4Fin
