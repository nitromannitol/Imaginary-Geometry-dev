import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N4_1AdaptHull

/-! # Node 4.1, the adapted image: one random time

For a family of image charts over an event `G` and a measurable random time `τ` up to the ends, the
clock, the image driver and the first two derivatives of the transition map at the driver, all read
at `τ`, are measurable for every σ-algebra that knows `G`, `τ` and the driver up to `τ`
(`measurable_at`). No uniqueness or selection theorem is needed: the image hull at `τ` is an
explicit random hull, the clock is half its capacity, and the transition map is its mapping-out
function read at the points of a dense sequence. -/

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Adapt

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts
open InteractingSLE (IsHPHull isHPHull_fwdHull isMapOut_fwdMap IsMapOut)
open QuantumZipper (fwdHull fwdMap)

/-! ### Deterministic facts -/

/-- The driver on the real line. -/
def rd (w : ℝ≥0 → ℝ) (s : ℝ) : ℝ := w s.toNNReal

theorem continuous_rd {w : ℝ≥0 → ℝ} (h : Continuous w) : Continuous (rd w) :=
  h.comp continuous_real_toNNReal

theorem eqOn_rd {w w' : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ∀ u ≤ t, w u = w' u) :
    EqOn (rd w) (rd w') (Icc 0 t) := fun u hu =>
  h _ (by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2)

theorem hull_congr {a b : Drive} (ha : Continuous a.W) (hb : Continuous b.W) {t : ℝ≥0}
    (h : ∀ u ≤ t, a.W u = b.W u) : a.hull t = b.hull t :=
  InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn (t' := (t : ℝ) + 1)
    (continuous_rd ha).continuousOn (continuous_rd hb).continuousOn t.2 (lt_add_one _) (eqOn_rd h)

theorem centered_congr {a b : Drive} {t : ℝ≥0} (h : ∀ u ≤ t, a.W u = b.W u) (z : ℂ) :
    a.centered t z = b.centered t z :=
  InteractingSLE.Ito.fwdMap_congr_of_eqOn (eqOn_rd h)

theorem isMapOut_flow {b : Stage} (hb : Continuous b.W) (h0 : b.W 0 = 0) (t : ℝ≥0) :
    IsMapOut (b.toDrive.hull t) (flow b t) := by
  have h : IsMapOut (fwdHull (rd b.W) t) (fun z => fwdMap (rd b.W) t z + ((rd b.W t : ℝ) : ℂ)) :=
    isMapOut_fwdMap (continuous_rd hb) (by rw [rd, Real.toNNReal_zero, h0]) t.2
  have e : (fun z => fwdMap (rd b.W) t z + ((rd b.W t : ℝ) : ℂ)) = flow b t := by
    funext z
    show _ = b.toDrive.centered t z + (b.W t : ℂ)
    rw [rd, Real.toNNReal_coe]
    rfl
  rw [e] at h
  exact h

variable {N : Nest} {A B : Launch} {l r K : ℝ}

theorem continuousOn_coord (hA : A.valid N) :
    ContinuousOn (localCoord A.embed) (points N.outer.inside) :=
  hA.2.2.2.2.2.2.1.continuousOn

theorem hull_image {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (hN : N.valid)
    (h : ImageChart N A B l r K a b S s f) {t : ℝ≥0} (ht : t ≤ S) :
    b.toDrive.hull (s t) = localCoord B.embed '' {z ∈ points N.middle.inside |
      localCoord A.embed z ∈ a.toDrive.hull t} := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := h.hull_sub' t ht hy
    exact ⟨z, ⟨hz, (h.hull t ht z (middle_subset_outer hN hz)).2 hy⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzh⟩, rfl⟩
    exact (h.hull t ht z (middle_subset_outer hN hz)).1 hzh

theorem driver_mem_seen {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (hK : 0 < K)
    (h : ImageChart N A B l r K a b S s f) {t : ℝ≥0} (ht : t ≤ S) : a.W t ∈ seen A l r a t := by
  have h1 := h.gap t ht
  have h2 : 0 < K⁻¹ := inv_pos.2 hK
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The transition map is holomorphic near the driver. -/
theorem holo_near {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (hK : 0 < K)
    (h : ImageChart N A B l r K a b S s f) {t : ℝ≥0} (ht : t ≤ S) :
    ∃ O : Set ℂ, IsOpen O ∧ (a.W t : ℂ) ∈ O ∧ DifferentiableOn ℂ (f t) O ∧
      ∀ y ∈ O, 0 < y.im → ∃ z ∈ points N.outer.inside,
        localCoord A.embed z ∉ a.toDrive.hull t ∧ flow a t (localCoord A.embed z) = y := by
  obtain ⟨O, δ, hO, -, hδ, h1, -⟩ := h.near t ht
  obtain ⟨h2, h3, -, -, h4⟩ := h1 t ht (by rw [sub_self, abs_zero]; exact hδ)
  exact ⟨O, hO, h2 _ (driver_mem_seen hK h ht), h3, h4⟩

theorem nonempty_outer (hN : N.valid) : (points N.outer.inside).Nonempty := by
  obtain ⟨-, -, -, -, -, ⟨z, hz, hU⟩, -⟩ := hN.2.2.1
  have hz' : z ∈ onSphere N.outer.inside := by
    rw [hU]; exact mem_connectedComponentIn hz
  obtain ⟨y, hy, -⟩ := hz'
  exact ⟨y, hy⟩

/-- Points of a dense sequence of the outer cap, off the hull, whose images are close to the
driver. -/
theorem exists_dense_near {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (hK : 0 < K)
    (hA : A.valid N) (h : ImageChart N A B l r K a b S s f) (ha : Continuous a.W) (ha0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : t ≤ S) {e : ℕ → points N.outer.inside} (he : DenseRange e) {ε : ℝ}
    (hε : 0 < ε) : ∃ k, localCoord A.embed (e k) ∉ a.toDrive.hull t ∧
      flow a t (localCoord A.embed (e k)) ≠ (a.W t : ℂ) ∧
      dist (flow a t (localCoord A.embed (e k))) (a.W t : ℂ) < ε := by
  obtain ⟨O, hO, hqO, -, hsurj⟩ := holo_near hK h ht
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hqO
  set η := min ρ ε / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηρ : η < ρ := by have := min_le_left ρ ε; linarith
  have hηε : η < ε := by have := min_le_right ρ ε; linarith
  set y : ℂ := (a.W t : ℂ) + (η : ℂ) * I with hy
  have hdy : dist y (a.W t : ℂ) = η := by
    rw [hy, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη0]
  have hyim : y.im = η := by simp [hy]
  obtain ⟨z, hz, hzh, hzy⟩ := hsurj y (hball (by rw [mem_ball, hdy]; exact hηρ))
    (by rw [hyim]; exact hη0)
  have hM := isMapOut_flow ha ha0 t
  have hHo : IsOpen (IGBlueprint.H \ a.toDrive.hull t) :=
    (isHPHull_fwdHull (continuous_rd ha) t.2).2.2.1
  have hUo : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  set D := points N.outer.inside ∩ localCoord A.embed ⁻¹' (IGBlueprint.H \ a.toDrive.hull t) with hD
  have hDo : IsOpen D := (continuousOn_coord hA).isOpen_inter_preimage hUo hHo
  have hfc : ContinuousOn (fun z => flow a t (localCoord A.embed z)) D :=
    hM.1.1.continuousOn.comp ((continuousOn_coord hA).mono inter_subset_left) fun z hz => hz.2
  set T := ball (a.W t : ℂ) ε \ {(a.W t : ℂ)} with hT
  have hTo : IsOpen T := isOpen_ball.sdiff isClosed_singleton
  have hEo : IsOpen (D ∩ (fun z => flow a t (localCoord A.embed z)) ⁻¹' T) :=
    hfc.isOpen_inter_preimage hDo hTo
  have hzE : z ∈ D ∩ (fun z => flow a t (localCoord A.embed z)) ⁻¹' T := by
    refine ⟨⟨hz, (embed_pt hA hz).2, hzh⟩, ?_⟩
    show flow a t (localCoord A.embed z) ∈ T
    rw [hzy]
    refine ⟨?_, ?_⟩
    · rw [mem_ball, hdy]; exact hηε
    · intro h'
      have : y.im = 0 := by rw [mem_singleton_iff.1 h', ofReal_im]
      rw [hyim] at this
      exact hη0.ne' this
  obtain ⟨k, hk⟩ := he.exists_mem_open (hEo.preimage continuous_subtype_val) ⟨⟨z, hz⟩, hzE⟩
  exact ⟨k, hk.1.2.2, hk.2.2, hk.2.1⟩

/-! ### Measurability -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {G : Set Ω} {W : ℝ≥0 → Ω → ℝ} {τ S : Ω → ℝ≥0}
  {a b : Ω → Stage} {s : Ω → ℝ≥0 → ℝ≥0} {f : Ω → ℝ≥0 → ℂ → ℂ}

/-- The hits of the image hull at the time `τ` are events. -/
theorem measurableSet_hit_image (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hG : MeasurableSet G) (hWc : ∀ ω, Continuous (W · ω)) (hWm : ∀ u, Measurable (W u))
    (hτ : Measurable τ) (hch : ∀ ω ∈ G, ImageChart N A B l r K (a ω) (b ω) (S ω) (s ω) (f ω))
    (ha : ∀ ω ∈ G, Continuous (a ω).W ∧ τ ω ≤ S ω ∧ ∀ u ≤ τ ω, W u ω = (a ω).W u)
    {L : Set ℂ} (hL : IsCompact L) :
    MeasurableSet {ω | ω ∈ G ∧ (L ∩ (b ω).toDrive.hull (s ω (τ ω))).Nonempty} := by
  obtain ⟨J, hJc, hJs, hJU, -⟩ := N.middle.inside.isOpen.exists_iUnion_isClosed
  have hJm : ∀ m, J m ⊆ points N.middle.inside := hJs
  have hsub := middle_subset_outer hN
  set C : ℕ → ℕ → Set ℂ := fun m n => (J m ∩ closedBall 0 n) ∩ localCoord B.embed ⁻¹' L with hC
  have hCk : ∀ m n, IsCompact (C m n) := fun m n => by
    have hc : IsCompact (J m ∩ closedBall (0 : ℂ) n) := (isCompact_closedBall _ _).inter_left (hJc m)
    refine hc.of_isClosed_subset ?_ inter_subset_left
    exact ((continuousOn_coord hB).mono (inter_subset_left.trans ((hJm m).trans hsub))).preimage_isClosed_of_isClosed
      hc.isClosed hL.isClosed
  have hCo : ∀ m n, C m n ⊆ points N.outer.inside := fun m n z hz => hsub (hJm m hz.1.1)
  have e : {ω | ω ∈ G ∧ (L ∩ (b ω).toDrive.hull (s ω (τ ω))).Nonempty} =
      G ∩ ⋃ m : ℕ, ⋃ n : ℕ, {ω | (localCoord A.embed '' C m n ∩
        fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω)).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    refine and_congr_right fun hω => ?_
    obtain ⟨hac, hτS, hWa⟩ := ha ω hω
    have hh : (a ω).toDrive.hull (τ ω) = fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω) :=
      InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn (t' := (τ ω : ℝ) + 1)
        (continuous_rd hac).continuousOn (continuous_rd (hWc ω)).continuousOn (τ ω).2
        (lt_add_one _) (eqOn_rd fun u hu => (hWa u hu).symm)
    rw [hull_image hN (hch ω hω) hτS, hh]
    constructor
    · rintro ⟨_, hyL, z, ⟨hzm, hzh⟩, rfl⟩
      have hzU : z ∈ ⋃ m, J m := by rw [hJU]; exact hzm
      obtain ⟨m, hm⟩ := mem_iUnion.1 hzU
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨m, n, _, ⟨z, ⟨⟨hm, mem_closedBall_zero_iff.2 hn⟩, hyL⟩, rfl⟩, hzh⟩
    · rintro ⟨m, n, _, ⟨z, hz, rfl⟩, hzh⟩
      exact ⟨_, hz.2, z, ⟨hJm m hz.1.1, hzh⟩, rfl⟩
  rw [e]
  refine hG.inter (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => ?_)
  refine measurableSet_hit_time hWc hWm hτ
    ((hCk m n).image_of_continuousOn ((continuousOn_coord hA).mono (hCo m n))) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (embed_pt hA (hCo m n hz)).2

/-- **What is known at the time `τ`**: the clock, the image driver, and the first two derivatives
of the transition map at the driver. -/
theorem measurable_at (hK : 0 < K) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hG : MeasurableSet G) (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω = 0)
    (hWm : ∀ u, Measurable (W u))
    (hτ : Measurable τ) (hch : ∀ ω ∈ G, ImageChart N A B l r K (a ω) (b ω) (S ω) (s ω) (f ω))
    (ha : ∀ ω ∈ G, Continuous (a ω).W ∧ τ ω ≤ S ω ∧ ∀ u ≤ τ ω, W u ω = (a ω).W u)
    (hb : ∀ ω ∈ G, Continuous (b ω).W ∧ (b ω).W 0 = 0) :
    Measurable (G.indicator fun ω => s ω (τ ω)) ∧
    Measurable (G.indicator fun ω => (b ω).W (s ω (τ ω))) ∧
    Measurable (G.indicator fun ω => (deriv (f ω (τ ω)) ((a ω).W (τ ω))).re) ∧
    Measurable (G.indicator fun ω => (iteratedDeriv 2 (f ω (τ ω)) ((a ω).W (τ ω))).re) := by
  set Kb : Ω → Set ℂ := fun ω => (b ω).toDrive.hull (s ω (τ ω)) with hKb
  have hhull : ∀ ω ∈ G, IsHPHull (Kb ω) := fun ω hω =>
    isHPHull_fwdHull (continuous_rd (hb ω hω).1) (s ω (τ ω)).2
  have hit : ∀ L : Set ℂ, IsCompact L → L ⊆ IGBlueprint.H →
      MeasurableSet {ω | ω ∈ G ∧ (L ∩ Kb ω).Nonempty} := fun L hL _ =>
    measurableSet_hit_image hN hA hB hG hWc hWm hτ hch ha hL
  have hsτ : Measurable (G.indicator fun ω => s ω (τ ω)) := by
    have h1 := ((measurable_hcapSet hG hhull hit).div_const 2).real_toNNReal
    convert h1 using 1
    funext ω
    by_cases hω : ω ∈ G
    · have h2 : InteractingSLE.ConformalImage.hcapSet (Kb ω) = 2 * (s ω (τ ω) : ℝ) :=
        InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull (continuous_rd (hb ω hω).1) (s ω (τ ω)).2
      rw [indicator_of_mem hω, indicator_of_mem hω, h2, mul_div_cancel_left₀ _ two_ne_zero,
        Real.toNNReal_coe]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_div, Real.toNNReal_zero]
  -- a dense sequence of the outer cap
  have hne : Nonempty (points N.outer.inside) := (nonempty_outer hN).to_subtype
  set e : ℕ → points N.outer.inside := TopologicalSpace.denseSeq _ with he
  have hed : DenseRange e := TopologicalSpace.denseRange_denseSeq _
  have heH : ∀ k, localCoord A.embed (e k) ∈ IGBlueprint.H := fun k => (embed_pt hA (e k).2).2
  set R : Ω → ℝ → ℝ := fun ω s => W s.toNNReal ω with hR
  set V : ℕ → Set Ω := fun k => G ∩ {ω | localCoord A.embed (e k) ∉ fwdHull (R ω) (τ ω)} with hV
  set q : Ω → ℂ := fun ω => (W (τ ω) ω : ℂ) with hq
  set y : ℕ → Ω → ℂ := fun k ω => fwdMap (R ω) (τ ω) (localCoord A.embed (e k)) + q ω with hy
  set g : ℕ → Ω → ℂ := fun k => {ω | ω ∈ G ∧ localCoord B.embed (e k) ∈ IGBlueprint.H \ Kb ω}.indicator
    fun ω => InteractingSLE.ConformalImage.mapOut (Kb ω) (localCoord B.embed (e k)) with hg
  have hqm : Measurable q := Complex.measurable_ofReal.comp (measurable_at_time hWc hWm hτ)
  have hhA : ∀ ω ∈ G, (a ω).toDrive.hull (τ ω) = fwdHull (R ω) (τ ω) := fun ω hω =>
    InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn (t' := (τ ω : ℝ) + 1)
      (continuous_rd (ha ω hω).1).continuousOn (continuous_rd (hWc ω)).continuousOn (τ ω).2
      (lt_add_one _) (eqOn_rd fun u hu => ((ha ω hω).2.2 u hu).symm)
  have hqa : ∀ ω ∈ G, q ω = ((a ω).W (τ ω) : ℂ) := fun ω hω => by
    simp only [hq, (ha ω hω).2.2 (τ ω) le_rfl]
  have hya : ∀ ω ∈ G, ∀ k, y k ω = flow (a ω) (τ ω) (localCoord A.embed (e k)) := fun ω hω k => by
    simp only [hy, flow, hqa ω hω]
    congr 1
    exact InteractingSLE.Ito.fwdMap_congr_of_eqOn (eqOn_rd fun u hu => (ha ω hω).2.2 u hu)
  have ha0 : ∀ ω ∈ G, (a ω).W 0 = 0 := fun ω hω => by
    rw [← (ha ω hω).2.2 0 bot_le, hW0]
  have hjets := measurable_jets hG (V := V) (y := y) (g := g) (q := q)
    (fun k => hG.inter (measurable_flow_time hWc hW0 hWm hτ _ (heH k)).2)
    (fun k => (measurable_flow_time hWc hW0 hWm hτ _ (heH k)).1.add hqm)
    (fun k => measurable_mapOut hG hhull hit _) hqm
    (fun ω hω n => by
      obtain ⟨k, h1, h2, h3⟩ := exists_dense_near hK hA (hch ω hω) (ha ω hω).1 (ha0 ω hω)
        (ha ω hω).2.1 hed (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
      refine ⟨k, ⟨hω, ?_⟩, ?_, ?_⟩
      · rw [mem_ofPred_eq, ← hhA ω hω]; exact h1
      · rw [hya ω hω, hqa ω hω]; exact h2
      · rw [hya ω hω, hqa ω hω]; exact h3)
    (F := fun ω => f ω (τ ω))
    (fun ω hω => by
      obtain ⟨O, h1, h2, h3, -⟩ := holo_near hK (hch ω hω) (ha ω hω).2.1
      exact ⟨O, h1, by rw [hqa ω hω]; exact h2, h3⟩)
    (fun ω hω k hk => by
      have hk' : localCoord A.embed (e k) ∉ (a ω).toDrive.hull (τ ω) := by
        rw [hhA ω hω]; exact hk.2
      have hkB : localCoord B.embed (e k) ∈ IGBlueprint.H \ Kb ω :=
        ⟨(embed_pt hB (e k).2).2, fun h => hk'
          (((hch ω hω).hull _ (ha ω hω).2.1 _ (e k).2).2 h)⟩
      rw [hya ω hω, (hch ω hω).chart _ (ha ω hω).2.1 _ (e k).2 hk']
      simp only [hg]
      rw [indicator_of_mem (show ω ∈ {ω | ω ∈ G ∧ localCoord B.embed (e k) ∈ IGBlueprint.H \ Kb ω}
        from ⟨hω, hkB⟩)]
      exact (InteractingSLE.ConformalImage.isMapOut_mapOut (hhull ω hω)).eqOn (hhull ω hω)
        (isMapOut_flow (hb ω hω).1 (hb ω hω).2 _) hkB)
  have hre : ∀ u v : Ω → ℂ, (∀ ω ∈ G, u ω = v ω) → Measurable (G.indicator u) →
      Measurable (G.indicator fun ω => (v ω).re) := fun u v huv hu => by
    convert Complex.measurable_re.comp hu using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [Function.comp_apply, indicator_of_mem hω, indicator_of_mem hω, huv ω hω]
    · rw [Function.comp_apply, indicator_of_notMem hω, indicator_of_notMem hω, zero_re]
  refine ⟨hsτ, ?_, ?_, ?_⟩
  · have h := hre _ (fun ω => ((b ω).W (s ω (τ ω)) : ℂ)) (fun ω hω => by
      rw [hqa ω hω]; exact (hch ω hω).driver _ (ha ω hω).2.1) hjets.1
    simpa only [ofReal_re] using h
  · exact hre _ _ (fun ω hω => by rw [hqa ω hω]) hjets.2.1
  · exact hre _ _ (fun ω hω => by rw [hqa ω hω]) hjets.2.2

end Meas

end IGBlueprint.Lib.N4_1Adapt
