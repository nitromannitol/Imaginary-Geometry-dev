import IGBlueprint.Lib.N11_4SsrEdg
import IGBlueprint.Lib.N11_4SsrLan
import IGBlueprint.Lib.N42_1FinCum

/-! # Node 11.4, `RimStep`, file 6: the change of charts at a point which is seen

`Duo`: two posed chords which agree in the band. `exists_grm`: at a point of the line which is seen the change of charts is a strictly increasing map `T` of an interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Ssr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rmt IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssn
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

variable {A : Scheme} {Φ : Strand A} {Z : Set Sph} {z z' : Pt} {c : Sph} {r : ℝ} {O : Set Sph}

/-- Two posed chords which agree in the band. -/
structure Duo (Φ : Strand A) (Z : Set Sph) (z z' : Pt) (c : Sph) (r : ℝ) (O : Set Sph) : Prop where
  a : Posed Φ Z z
  b : Posed Φ Z z'
  al : Alike Φ Z z z'
  pos : 0 < r
  sub : band (level c) r ⊆ Z
  mem : c ∈ z.d.region
  mem' : c ∈ z'.d.region
  see : O = seenOf z.d.region c r
  see' : O = seenOf z'.d.region c r

theorem wall_iff (D : Duo Φ Z z z' c r O) {q : Sph} (hq : q ∈ Z) : q ∈ wal Φ z.y ↔ q ∈ wal Φ z'.y :=
  ⟨fun h => (D.al.wall.subset ⟨h, hq⟩).1, fun h => (D.al.wall.superset ⟨h, hq⟩).1⟩

theorem Duo.symm (D : Duo Φ Z z z' c r O) : Duo Φ Z z' z c r O := by
  have e : ∀ c : Curve, (c.trace \ wal Φ z'.y) ∩ Z = (c.trace \ wal Φ z.y) ∩ Z := fun c => by
    ext q
    constructor
    · exact fun h => ⟨⟨h.1.1, fun k => h.1.2 ((wall_iff D h.2).1 k)⟩, h.2⟩
    · exact fun h => ⟨⟨h.1.1, fun k => h.1.2 ((wall_iff D h.2).2 k)⟩, h.2⟩
  refine ⟨D.b, D.a, ⟨D.al.mid.symm, D.al.wall.symm, ⟨?_, fun p hp q hq => ?_⟩⟩, D.pos, D.sub, D.mem', D.mem, D.see', D.see⟩
  · rw [e, e]; exact D.al.path.set.symm
  · rw [e, ← D.al.path.set] at hp hq
    exact (D.al.path.order p hp q hq).symm

/-- What the domain of a posed chord leaves out. -/
def cut (Φ : Strand A) (z : Pt) : Set Sph := (⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace

theorem cut_mem {q : Sph} : q ∈ cut Φ z ↔ (q ∈ wal Φ z.y ∨ q ∈ z.x.trace) ∨ q ∈ z.P.trace := by
  have h : (q ∈ ⋃ t, (flk Φ z.x z.y t).trace) ↔ q ∈ wal Φ z.y ∨ q ∈ z.x.trace := by
    have e1 : (flk Φ z.x z.y Φ.s).trace = wal Φ z.y := by simp [wal, flk]
    have e2 : flk Φ z.x z.y Φ.s.opp = z.x := ite_eq_right (by cases Φ.s <;> simp [Side.opp])
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      by_cases h : t = Φ.s
      · exact Or.inl (e1 ▸ h ▸ ht)
      · rw [show flk Φ z.x z.y t = z.x from ite_eq_right h] at ht; exact Or.inr ht
    · rintro (h | h)
      · exact ⟨Φ.s, e1.symm ▸ h⟩
      · exact ⟨Φ.s.opp, e2.symm ▸ h⟩
  rw [cut, mem_union, h]

theorem cut_iff (D : Duo Φ Z z z' c r O) {q : Sph} (hq : q ∈ Z) : q ∈ cut Φ z ↔ q ∈ cut Φ z' := by
  rw [cut_mem, cut_mem, wall_iff D hq, D.al.mid]
  have h1 : ∀ h : q ∉ wal Φ z'.y, (q ∈ z.P.trace ↔ q ∈ z'.P.trace) := fun h => by
    have h' : q ∉ wal Φ z.y := fun k => h ((wall_iff D hq).1 k)
    exact ⟨fun k => (D.al.path.set.subset ⟨⟨k, h'⟩, hq⟩).1.1, fun k => (D.al.path.set.superset ⟨⟨k, h'⟩, hq⟩).1.1⟩
  tauto

theorem region_off (h : Posed Φ Z z) {q : Sph} (hq : q ∈ z.d.region) : q ∉ cut Φ z := (comp_sub h.region hq).2

/-- The line goes into the cut. -/
theorem line_cut (h : Posed Φ Z z) (v : ℝ) : z.d.f (realPt v) ∈ cut Φ z := by
  have key : ∀ s : Side, v ∈ s.ray → z.d.f (realPt v) ∈ cut Φ z := fun s hs => by
    rcases h.banks s (mem_image_of_mem _ (mem_image_of_mem realPt hs)) with k | k
    · exact Or.inl (mem_iUnion.2 ⟨_, k⟩)
    · exact Or.inr k
  rcases lt_trichotomy v 0 with h0 | h0 | h0
  · exact key .left (by show 0 < -1 * v; linarith)
  · rw [h0, ← zero_real']
    exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, h.tip.symm⟩
  · exact key .right (by show 0 < 1 * v; linarith)

theorem inner_sub (D : Duo Φ Z z z' c r O) {q : Sph} (hq : q ∈ interior (band (level c) r)) : q ∈ Z ∧ q ≠ pt 0 ∧ q ≠ pole :=
  have h := mem_band.1 (interior_subset hq)
  ⟨D.sub (interior_subset hq), h.1, h.2.1⟩

theorem line_off (D : Duo Φ Z z z' c r O) {v : ℝ} (hv : z.d.f (realPt v) ∈ interior (band (level c) r)) : z.d.f (realPt v) ∉ z'.d.region :=
  fun h => region_off D.b h ((cut_iff D (inner_sub D hv).1).1 (line_cut D.a v))

/-- The common part of the two domains around `c`. -/
def com (z z' : Pt) (c : Sph) : Set Sph := connectedComponentIn (z.d.region ∩ z'.d.region) c

theorem com_symm : com z z' c = com z' z c := by rw [com, com, inter_comm]

theorem com_open (D : Duo Φ Z z z' c r O) : IsOpen (com z z' c) := (D.a.chart.1.2.1.1.inter D.b.chart.1.2.1.1).connectedComponentIn

theorem com_sub : com z z' c ⊆ z.d.region ∩ z'.d.region := connectedComponentIn_subset _ _

theorem seen_com (D : Duo Φ Z z z' c r O) (hc : c ∈ O) : O ⊆ com z z' c := by
  have h1 : O ⊆ z.d.region := D.see ▸ fun q hq => (seen_sub _ _ _ hq).1
  have h2 : O ⊆ z'.d.region := D.see' ▸ fun q hq => (seen_sub _ _ _ hq).1
  refine IsPreconnected.subset_connectedComponentIn ?_ hc fun q hq => ⟨h1 hq, h2 hq⟩
  rw [D.see]; exact isPreconnected_connectedComponentIn

/-- The change of charts near `v`: a strictly increasing map `T` of the interval `I`. -/
structure Grm (z z' : Pt) (c : Sph) (r : ℝ) (O : Set Sph) (v : ℝ) (I : Set ℝ) (T : ℝ → ℝ) : Prop where
  op : IsOpen I
  mem : v ∈ I
  cont : ContinuousOn T I
  mono : StrictMonoOn T I
  eq : ∀ t ∈ I, z'.d.f (realPt (T t)) = z.d.f (realPt t)
  inn : ∀ t ∈ I, z.d.f (realPt t) ∈ interior (band (level c) r)
  seen : ∀ᶠ q in 𝓝[half] realPt v, z.d.f q ∈ O
  lim : Tendsto (chg z.d.f z'.d.f) (𝓝[half] realPt v) (𝓝 (realPt (T v)))

/-- **At a point which is seen the change of charts is a germ.** -/
theorem exists_grm (D : Duo Φ Z z z' c r O) {v : ℝ} (hv : (𝓝[half ∩ z.d.f ⁻¹' O] realPt v).NeBot)
    (hi : z.d.f (realPt v) ∈ interior (band (level c) r)) : ∃ I T, Grm z z' c r O v I T := by
  have hf := D.a.chart
  have hcl : ContinuousWithinAt z.d.f (closure half) (realPt v) := hf.2 _ (real_closed v)
  have seen : ∀ᶠ q in 𝓝[half] realPt v, z.d.f q ∈ O := by
    have h1 : ∀ᶠ q in 𝓝[half] realPt v, z.d.f q ∈ interior (band (level c) r) :=
      (hcl.mono subset_closure).eventually (isOpen_interior.mem_nhds hi)
    obtain ⟨W, hW, hWn, hWc, hWh⟩ := N11_4.half_local h1
    obtain ⟨q, ⟨hqh, hqO⟩, hqW⟩ : ((half ∩ z.d.f ⁻¹' O) ∩ W).Nonempty := by
      refine nonempty_of_mem (f := 𝓝[half ∩ z.d.f ⁻¹' O] realPt v) (inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ inter_subset_left hWn))
    have h2 : z.d.f '' W ⊆ O := by
      have hq' : z.d.f q ∈ seenOf z.d.region c r := D.see ▸ hqO
      rw [D.see]
      rw [show seenOf z.d.region c r = connectedComponentIn (z.d.region ∩ band (level c) r) (z.d.f q) from connectedComponentIn_eq hq']
      refine (hWc.image _ (hf.2.mono (hWh.trans subset_closure))).subset_connectedComponentIn (mem_image_of_mem _ hqW) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨mem_image_of_mem _ (hWh hw), interior_subset (hW hw)⟩
    exact mem_of_superset hWn fun w hw => h2 (mem_image_of_mem _ hw)
  have hO' : O ⊆ z'.d.region := D.see' ▸ fun q hq => (seen_sub _ _ _ hq).1
  have near : ∀ᶠ t in 𝓝 v, z.d.f (realPt t) ∈ interior (band (level c) r) := (line_cont hf).continuousAt.eventually (isOpen_interior.mem_nhds hi)
  have hgoal : z'.d.f pole ≠ z.d.f (realPt v) := fun e => by
    have h1 := inner_sub D hi
    rw [← e, show z'.d.f pole = Φ.b.turn (pt 0) from D.b.goal] at h1
    rcases ends_or Φ.b with k | k <;> rw [k.1] at h1
    · exact h1.2.1 rfl
    · exact h1.2.2 rfl
  obtain ⟨ε, hε, T, h1, h2, h3, h4⟩ := exists_line D.b.chart D.b.sub hf D.a.sub (seen.mono fun q hq => hO' hq) (near.mono fun t ht => line_off D ht) hgoal
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1 near
  have hs : Ioo (v - min ε δ) (v + min ε δ) ⊆ Ioo (v - ε) (v + ε) := Ioo_subset_Ioo (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  refine ⟨Ioo (v - min ε δ) (v + min ε δ), T, isOpen_Ioo, ⟨by linarith [lt_min hε hδ], by linarith [lt_min hε hδ]⟩, h1.mono hs, fun x hx y hy hxy => ?_, fun t ht => h3 t (hs ht),
    fun t ht => h5 t (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩), seen, h4⟩
  refine lt_of_le_of_ne (h2 (hs hx) (hs hy) hxy.le) fun e => ?_
  obtain ⟨u, hu, hne⟩ := fibre_no_interval hf D.a.sub (z.d.f (realPt x)) (x₀ := (x + y) / 2) (half_pos (sub_pos.2 hxy))
  have hu' : u ∈ Ioo (v - min ε δ) (v + min ε δ) := ⟨by linarith [hu.1, hx.1], by linarith [hu.2, hy.2]⟩
  have e' : T u = T x := le_antisymm ((h2 (hs hu') (hs hy) (by linarith [hu.2])).trans e.ge) (h2 (hs hx) (hs hu') (by linarith [hu.1]))
  exact hne (by rw [← h3 u (hs hu'), e', h3 x (hs hx)])

section
variable {v : ℝ} {I : Set ℝ} {T : ℝ → ℝ}

/-- What holds near `t` for the images holds near the image. -/
theorem Grm.push (G : Grm z z' c r O v I T) {t : ℝ} (ht : t ∈ I) {Q : ℝ → Prop} (h : ∀ᶠ u in 𝓝 t, Q (T u)) : ∀ᶠ w in 𝓝 (T t), Q w := by
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 ((G.op.eventually_mem ht).and h)
  have hk : ∀ u ∈ Icc (t - ρ / 2) (t + ρ / 2), u ∈ I ∧ Q (T u) := fun u hu =>
    k (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hsub : Icc (t - ρ / 2) (t + ρ / 2) ⊆ I := fun u hu => (hk u hu).1
  have i1 : t - ρ / 2 ∈ Icc (t - ρ / 2) (t + ρ / 2) := ⟨le_rfl, by linarith⟩
  have i2 : t + ρ / 2 ∈ Icc (t - ρ / 2) (t + ρ / 2) := ⟨by linarith, le_rfl⟩
  filter_upwards [Ioo_mem_nhds (G.mono (hsub i1) ht (by linarith)) (G.mono ht (hsub i2) (by linarith))] with w hw
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (by linarith : t - ρ / 2 ≤ t + ρ / 2) (G.cont.mono hsub) ⟨hw.1.le, hw.2.le⟩
  exact (hk u hu).2

theorem Grm.near (G : Grm z z' c r O v I T) {t : ℝ} (ht : t ∈ I) {Q : ℝ → Prop} (h : ∀ᶠ w in 𝓝 (T t), Q w) : ∀ᶠ u in 𝓝 t, Q (T u) :=
  ((G.cont t ht).continuousAt (G.op.mem_nhds ht)).eventually h

/-- The limit is the value of the germ. -/
theorem Grm.val (G : Grm z z' c r O v I T) {v' : ℝ} (hv : (𝓝[half ∩ z.d.f ⁻¹' O] realPt v).NeBot)
    (h : Tendsto (InverseOn z'.d.f half ∘ z.d.f) (𝓝[half ∩ z.d.f ⁻¹' O] realPt v) (𝓝 (realPt v'))) : v' = T v :=
  ofReal_injective (OnePoint.coe_injective (tendsto_nhds_unique h (G.lim.mono_left (nhdsWithin_mono _ inter_subset_left))))

theorem Grm.acc (D : Duo Φ Z z z' c r O) (hc : c ∈ O) (G : Grm z z' c r O v I T) : Acc z.d.f z'.d.f z'.d.region (com z z' c) v (T v) :=
  ⟨G.seen.mono fun _ h => seen_com D hc h, G.lim, by filter_upwards [G.op.mem_nhds G.mem] with t ht using line_off D (G.inn t ht)⟩

/-- The image is seen in the other chord. -/
theorem Grm.back_seen (D : Duo Φ Z z z' c r O) (G : Grm z z' c r O v I T) : (𝓝[half ∩ z'.d.f ⁻¹' O] realPt (T v)).NeBot ∧
    z'.d.f (realPt (T v)) ∈ interior (band (level c) r) ∧ Tendsto (chg z.d.f z'.d.f) (𝓝[half] realPt v) (𝓝[half ∩ z'.d.f ⁻¹' O] realPt (T v)) := by
  have hO' : O ⊆ z'.d.region := D.see' ▸ fun q hq => (seen_sub _ _ _ hq).1
  have h : Tendsto (chg z.d.f z'.d.f) (𝓝[half] realPt v) (𝓝[half ∩ z'.d.f ⁻¹' O] realPt (T v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨G.lim, G.seen.mono fun q hq => ?_⟩
    have := chg_mem D.b.chart (hO' hq)
    exact ⟨this.1, by rw [mem_preimage, this.2]; exact hq⟩
  have : (𝓝[half] realPt v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed v)
  exact ⟨h.neBot, by rw [G.eq v G.mem]; exact G.inn v G.mem, h⟩

/-- **Two points with the same image are equal.** -/
theorem grm_inj (D : Duo Φ Z z z' c r O) {w : ℝ} {J : Set ℝ} {S : ℝ → ℝ} (G : Grm z z' c r O v I T) (H : Grm z z' c r O w J S) (h : T v = S w) : v = w := by
  obtain ⟨n1, i1, l1⟩ := G.back_seen D
  obtain ⟨-, -, l2⟩ := H.back_seen D
  obtain ⟨K, R, B⟩ := exists_grm D.symm n1 i1
  have hO' : O ⊆ z'.d.region := D.see' ▸ fun q hq => (seen_sub _ _ _ hq).1
  have key : ∀ {x : ℝ} {y : ℝ}, (∀ᶠ q in 𝓝[half] realPt x, z.d.f q ∈ O) → Tendsto (chg z.d.f z'.d.f) (𝓝[half] realPt x) (𝓝[half ∩ z'.d.f ⁻¹' O] realPt y) → y = T v →
      realPt x = realPt (R (T v)) := fun {x y} hs hl e => by
    have : (𝓝[half] realPt x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed x)
    rw [e] at hl
    refine tendsto_nhds_unique ((tendsto_id (α := Sph)).mono_left nhdsWithin_le_nhds) ((B.lim.comp (hl.mono_right (nhdsWithin_mono _ inter_subset_left))).congr' ?_)
    filter_upwards [hs, self_mem_nhdsWithin] with q h1 h2
    have h3 := chg_mem D.b.chart (hO' h1)
    have h4 := chg_mem D.a.chart (f := z'.d.f) (z := chg z.d.f z'.d.f q) (by rw [h3.2]; exact mem_image_of_mem _ h2)
    exact D.a.chart.1.2.2.1.injOn h4.1 h2 (h4.2.trans h3.2)
  exact ofReal_injective (OnePoint.coe_injective ((key G.seen l1 rfl).trans (key H.seen l2 h.symm).symm))

end

end IGBlueprint.Lib.N11_4Ssr
