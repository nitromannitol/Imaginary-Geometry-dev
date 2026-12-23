import IGBlueprint.Lib.N46_1ArmSimple
import IGBlueprint.Lib.N46_1Band
import IGBlueprint.S23

/-! 46.1, the two arms make a Jordan curve. Each arm is simple; before their first contacts with the walls they are
the images of the two chart arms, which meet only at their common start; after it they run on two disjoint walls. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The union of the two packed arms. -/
def armsTrace (p : Seed) (h : PlaneField) (u : ℂ) : Set Sph :=
  (regularArms p h u).1.packedArc.trace ∪ (regularArms p h u).2.packedArc.trace

/-- The chart arm `L` is the arm `a` up to the time `T`, at which `a` first meets the walls, on the wall `w`. -/
def ChartSide (F : SphereMap) (p : Seed) (d : Walls) (a : OffRay) (w : Passage) (L : Curve) (T : ℝ) : Prop :=
  0 < T ∧ F '' L.trace = packed '' (a.u '' Icc 0 T) ∧ F L.finish = packed (a.u T) ∧
    (∀ t ∈ Ico 0 T, a.u t ∈ sectorInterior p d) ∧ a.u T ∈ w.pos '' w.I

/-- From its first contact with the walls on, if that is on the wall `w`, the arm `a` runs forward along `w`. -/
def WallFrom (p : Seed) (d : Walls) (a : OffRay) (w : Passage) : Prop :=
  ∀ T : ℝ, 0 < T → (∀ t ∈ Ico 0 T, a.u t ∈ sectorInterior p d) → a.u T ∈ w.pos '' w.I →
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T, σ t ∈ w.I ∧ a.u t = w.pos (σ t)

private theorem mem_compl_of_comp {s : Set ℂ} {z w : ℂ} (h : z ∈ connectedComponentIn s w) : z ∈ s :=
  connectedComponentIn_subset _ _ h

private theorem above_sub (a : Passage) : a.above ⊆ (range a.pos)ᶜ := fun _ hz => by
  obtain ⟨y, hy⟩ := (show ∀ᶠ y : ℝ in atTop, _ from hz).exists
  exact mem_compl_of_comp hy

private theorem below_sub (a : Passage) : a.below ⊆ (range a.pos)ᶜ := fun _ hz => by
  obtain ⟨y, hy⟩ := (show ∀ᶠ y : ℝ in atBot, _ from hz).exists
  exact mem_compl_of_comp hy

private theorem lens_facts (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) :
    (occupiedStrip p d).valid ∧ points (occupiedStrip p d).dom = sectorInterior p d := by
  obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled := Classical.epsilon_spec hex
  refine ⟨hsp.1.1.1, ?_⟩
  obtain ⟨a, ha, he⟩ : IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) := hsp.1.1.2.1
  rw [he]
  exact hconn.isPreconnected.connectedComponentIn ha

private theorem packed_ne_one (z : ℂ) : packed z ≠ pt 1 := by
  intro h
  have h1 := OnePoint.coe_eq_coe.1 h
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
    Complex.one_re] at h2
  have h3 : squeeze z.re < 1 := by
    unfold squeeze
    rw [div_lt_one Real.pi_pos]
    have := Real.arctan_lt_pi_div_two z.re
    linarith
  exact h3.ne h2

/-- The packed arc of a continuous arm which goes to infinity, as a path on the unit interval. -/
theorem arm_param (a : OffRay) (hc : Continuous a.u) (hi : a.toInfinity) :
    ∃ f : ℝ → Sph, ContinuousOn f (Icc 0 1) ∧ f 1 = pt 1 ∧ (∀ t < 1, f t = packed (a.u (t / (1 - t)))) ∧
      a.packedArc.trace = f '' Icc 0 1 := by
  set f : ℝ → Sph := fun t => if t < 1 then packed (a.u (t / (1 - t))) else pt 1 with hf
  have hfc : ContinuousOn f unitInterval := by
    intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · refine ContinuousAt.continuousWithinAt ?_
      have h0 : (1 : ℝ) - t ≠ 0 := by
        have : (0 : ℝ) < 1 - t := by linarith
        exact this.ne'
      have h1 : ContinuousAt (fun s : ℝ => packed (a.u (s / (1 - s)))) t :=
        IGBlueprint.Lib.N34_3.continuous_packed.continuousAt.comp
          (hc.continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h0))
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (if_pos hs).symm
    · have h1 : f 1 = pt 1 := if_neg (lt_irrefl _)
      have hlim : Tendsto (fun s : ℝ => packed (a.u (s / (1 - s)))) (𝓝[<] 1) (𝓝 (pt ((1 : ℝ) : ℂ))) := by
        have hq : Tendsto (fun s : ℝ => s / (1 - s)) (𝓝[<] 1) atTop := by
          have hn : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have := ((continuous_const.sub continuous_id).tendsto (1 : ℝ)
                (f := fun s : ℝ => 1 - s))
              simpa using this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
              exact sub_pos.2 hs
          have hinv := tendsto_inv_nhdsGT_zero.comp hn
          exact (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos hinv
        exact IGBlueprint.Lib.N34_3.tendsto_packed (w := fun s => a.u (s / (1 - s)))
          (by norm_num) IGBlueprint.Lib.N34_3.tendsto_squeeze_atTop (hi.comp hq)
      have h2 : ContinuousWithinAt f (Iio 1) 1 := by
        show Tendsto f (𝓝[<] 1) (𝓝 (f 1))
        rw [h1]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
        exact (if_pos hs).symm
      have h3 : ContinuousWithinAt f (Iic 1) 1 := by
        rw [← Iio_insert]
        exact h2.insert
      exact h3.mono fun s hs => hs.2
  exact ⟨f, hfc, if_neg (lt_irrefl _), fun t ht => if_pos ht,
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hfc⟩

/-- Two simple paths with the same ends, which meet nowhere else, make a Jordan curve. -/
theorem loop_of_two (f g : ℝ → Sph) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfi : InjOn f (Icc 0 1)) (hgi : InjOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hfg : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, f s = g t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    IsLoop (f '' Icc 0 1 ∪ g '' Icc 0 1) := by
  set c : ℂ → ℝ := fun z => (1 - z.re) / 2 with hcd
  have hcc : Continuous c := (continuous_const.sub Complex.continuous_re).div_const 2
  set e : ℂ → Sph := fun z => if 0 ≤ z.im then f (c z) else g (c z) with hed
  have hsq : ∀ z ∈ Metric.sphere (0:ℂ) 1, z.re * z.re + z.im * z.im = 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    simpa using this
  have hcm : ∀ z ∈ Metric.sphere (0:ℂ) 1, c z ∈ Icc (0:ℝ) 1 := by
    intro z hz
    have h := hsq z hz
    have h2 : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re - 1)]
    have h3 : -1 ≤ z.re := by nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re + 1)]
    exact ⟨by simp only [hcd]; linarith, by simp only [hcd]; linarith⟩
  have heq : ∀ z ∈ Metric.sphere (0:ℂ) 1, z.im = 0 → f (c z) = g (c z) := by
    intro z hz hi
    have h := hsq z hz
    rw [hi, mul_zero, add_zero] at h
    rcases mul_self_eq_one_iff.1 h with h | h
    · rw [show c z = 0 by simp only [hcd, h]; norm_num]; exact h0
    · rw [show c z = 1 by simp only [hcd, h]; norm_num]; exact h1
  refine ⟨e, ?_, ?_, ?_⟩
  · have hu : ContinuousOn e (Metric.sphere 0 1 ∩ {z | 0 ≤ z.im}) := by
      refine (hf.comp hcc.continuousOn fun z hz => hcm z hz.1).congr fun z hz => ?_
      exact if_pos hz.2
    have hl : ContinuousOn e (Metric.sphere 0 1 ∩ {z | z.im ≤ 0}) := by
      refine (hg.comp hcc.continuousOn fun z hz => hcm z hz.1).congr fun z hz => ?_
      show e z = g (c z)
      by_cases h : 0 ≤ z.im
      · rw [show e z = f (c z) from if_pos h]
        exact heq z hz.1 (le_antisymm hz.2 h)
      · exact if_neg h
    refine (hu.union_of_isClosed hl (Metric.isClosed_sphere.inter (isClosed_le continuous_const Complex.continuous_im))
      (Metric.isClosed_sphere.inter (isClosed_le Complex.continuous_im continuous_const))).mono fun z hz => ?_
    rcases le_total 0 z.im with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  · intro z hz w hw he
    have key : ∀ a ∈ Metric.sphere (0:ℂ) 1, ∀ b ∈ Metric.sphere (0:ℂ) 1, c a = c b →
        (0 ≤ a.im ↔ 0 ≤ b.im) → a = b := by
      intro a ha b hb hab hs
      have hre : a.re = b.re := by simp only [hcd] at hab; linarith
      have h1 := hsq a ha
      have h2 := hsq b hb
      rw [hre] at h1
      have h3 : a.im * a.im = b.im * b.im := by linarith
      refine Complex.ext hre ?_
      rcases mul_self_eq_mul_self_iff.1 h3 with h | h
      · exact h
      · by_cases ha0 : 0 ≤ a.im
        · have := hs.1 ha0; linarith
        · have : ¬ 0 ≤ b.im := fun h' => ha0 (hs.2 h')
          exfalso; apply ha0; linarith
    have mixed : ∀ a ∈ Metric.sphere (0:ℂ) 1, ∀ b ∈ Metric.sphere (0:ℂ) 1, ¬ 0 ≤ b.im →
        f (c a) ≠ g (c b) := by
      intro a ha b hb hbi he
      have h := hsq b hb
      have hpos : 0 < b.im * b.im := mul_self_pos.2 (by intro h; exact hbi h.ge)
      rcases hfg _ (hcm a ha) _ (hcm b hb) he with ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [show b.re = 1 by simp only [hcd] at h'; linarith] at h; linarith
      · rw [show b.re = -1 by simp only [hcd] at h'; linarith] at h; linarith
    simp only [hed] at he
    by_cases h1 : 0 ≤ z.im <;> by_cases h2 : 0 ≤ w.im
    · rw [if_pos h1, if_pos h2] at he
      exact key z hz w hw (hfi (hcm z hz) (hcm w hw) he) (iff_of_true h1 h2)
    · rw [if_pos h1, if_neg h2] at he
      exact absurd he (mixed z hz w hw h2)
    · rw [if_neg h1, if_pos h2] at he
      exact absurd he.symm (mixed w hw z hz h1)
    · rw [if_neg h1, if_neg h2] at he
      exact key z hz w hw (hgi (hcm z hz) (hcm w hw) he) (iff_of_false h1 h2)
  · have hpre : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : ℝ, y * y = 1 - (1 - 2*t) * (1 - 2*t) →
        (⟨1 - 2*t, y⟩ : ℂ) ∈ Metric.sphere 0 1 ∧ c ⟨1 - 2*t, y⟩ = t := by
      intro t _ y hy
      refine ⟨?_, by simp only [hcd]; ring⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      change (1 - 2*t) * (1 - 2*t) + y * y = 1
      rw [hy]; ring
    have hsr : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 1 - (1 - 2*t) * (1 - 2*t) := by
      intro t ht; nlinarith [ht.1, ht.2]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨z, hz, rfl⟩
      by_cases h : 0 ≤ z.im
      · exact Or.inl ⟨c z, hcm z hz, (if_pos h).symm⟩
      · exact Or.inr ⟨c z, hcm z hz, (if_neg h).symm⟩
    · rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · obtain ⟨h1, h2⟩ := hpre t ht _ (Real.mul_self_sqrt (hsr t ht))
        refine ⟨_, h1, ?_⟩
        rw [show e _ = f (c ⟨1 - 2*t, √(1 - (1 - 2*t) * (1 - 2*t))⟩) from if_pos (Real.sqrt_nonneg _), h2]
      · obtain ⟨h1, h2⟩ := hpre t ht (-√(1 - (1 - 2*t) * (1 - 2*t)))
          (by rw [neg_mul_neg]; exact Real.mul_self_sqrt (hsr t ht))
        refine ⟨_, h1, ?_⟩
        by_cases h : (0:ℝ) ≤ -√(1 - (1 - 2*t) * (1 - 2*t))
        · have h0' : (⟨1 - 2*t, -√(1 - (1 - 2*t) * (1 - 2*t))⟩ : ℂ).im = 0 := by
            exact le_antisymm (neg_nonpos.2 (Real.sqrt_nonneg _)) h
          rw [show e _ = f (c ⟨1 - 2*t, -√(1 - (1 - 2*t) * (1 - 2*t))⟩) from if_pos h, heq _ h1 h0', h2]
        · rw [show e _ = g (c ⟨1 - 2*t, -√(1 - (1 - 2*t) * (1 - 2*t))⟩) from if_neg h, h2]

/-- The two arms meet only at their start: deterministic form. -/
private theorem arms_meet (p : Seed) (d : Walls) (a b : OffRay) (v w : Passage) (F : SphereMap) (L R : Curve)
    (T S : ℝ) (z : Sph) (u : ℂ) (hF : InjOn F (closure half)) (hL : L.trace ⊆ closure half)
    (hR : R.trace ⊆ closure half) (hLR : L.trace ∩ R.trace = {z}) (hz : F z = packed u)
    (ha : ChartSide F p d a v L T) (hb : ChartSide F p d b w R S) (hva : WallFrom p d a v)
    (hwb : WallFrom p d b w) (hvw : range v.pos ∩ range w.pos = ∅)
    (hv : Disjoint (sectorInterior p d) (range v.pos)) (hw : Disjoint (sectorInterior p d) (range w.pos))
    (ha0 : a.u 0 = u) (hai : InjOn a.u (Ici 0)) (hbi : InjOn b.u (Ici 0)) (hb0 : b.u 0 = u)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : a.u s = b.u t) : s = 0 ∧ t = 0 := by
  have honv : ∀ r ≥ T, a.u r ∈ range v.pos := fun r hr => by
    obtain ⟨σ, -, -, h⟩ := hva T ha.1 ha.2.2.2.1 ha.2.2.2.2
    exact ⟨σ r, (h r hr).2.symm⟩
  have honw : ∀ r ≥ S, b.u r ∈ range w.pos := fun r hr => by
    obtain ⟨σ, -, -, h⟩ := hwb S hb.1 hb.2.2.2.1 hb.2.2.2.2
    exact ⟨σ r, (h r hr).2.symm⟩
  have chart : s ≤ T → t ≤ S → s = 0 ∧ t = 0 := by
    intro hsT htS
    have h1 : packed (a.u s) ∈ F '' L.trace := by
      rw [ha.2.1]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hs, hsT⟩)
    have h2 : packed (a.u s) ∈ F '' R.trace := by
      rw [hb.2.1, he]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨ht, htS⟩)
    have h3 : packed (a.u s) ∈ F '' (L.trace ∩ R.trace) := by
      rw [hF.image_inter hL hR]; exact ⟨h1, h2⟩
    rw [hLR, image_singleton, mem_singleton_iff, hz] at h3
    have h4 := IGBlueprint.Lib.N34_3.packed_injective h3
    exact ⟨hai hs (self_mem_Ici) (h4.trans ha0.symm), hbi ht (self_mem_Ici) ((he.symm.trans h4).trans hb0.symm)⟩
  rcases lt_or_ge s T with hsT | hsT <;> rcases lt_or_ge t S with htS | htS
  · exact chart hsT.le htS.le
  · rcases htS.lt_or_eq with htS' | htS'
    · exact absurd (honw t htS) (Set.disjoint_left.1 hw (he ▸ ha.2.2.2.1 s ⟨hs, hsT⟩))
    · exact chart hsT.le htS'.ge
  · rcases hsT.lt_or_eq with hsT' | hsT'
    · exact absurd (honv s hsT) (Set.disjoint_left.1 hv (he.symm ▸ hb.2.2.2.1 t ⟨ht, htS⟩))
    · exact chart hsT'.ge htS.le
  · have h : a.u s ∈ range v.pos ∩ range w.pos := ⟨honv s hsT, he ▸ honw t htS⟩
    rw [hvw] at h
    exact h.elim

/-- Each arm is simple and the two arms meet only at their common start (also for 46.1 `loop_zero`). -/
theorem arms_apart (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (harm : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      InjOn (regularArms p x.rep u).1.u (Ici 0) ∧ InjOn (regularArms p x.rep u).2.u (Ici 0) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → (regularArms p x.rep u).1.u s = (regularArms p x.rep u).2.u t → s = 0 ∧ t = 0 := by
  filter_upwards [harm, hshape, hchart, hwall, ae_arms_simple K p hK hp u] with x ha hs hc hw hsim hin
  obtain ⟨hi1, hi2, h01, h02⟩ := ha hin
  obtain ⟨⟨hc1, -, hs1⟩, ⟨hc2, -, hs2⟩⟩ := hsim
  have hj1 := hs1 hi1
  have hj2 := hs2 hi2
  refine ⟨hj1, hj2, ?_⟩
  obtain ⟨hval, hdom⟩ := lens_facts K p hK _ hs
  obtain ⟨-, hFi, hroom, -⟩ := push_disk (occupiedStrip p (sectorWalls p x.rep)) hval
  have hu : packed u ∈ ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) '' half := by
    rw [hroom]
    refine mem_image_of_mem packed ?_
    change u ∈ points (occupiedStrip p (sectorWalls p x.rep)).dom
    rw [hdom]; exact hin
  obtain ⟨y, ⟨z, hz, rfl⟩, hzu⟩ := hu
  obtain ⟨L, R, A, T1, T2, -, -, -, -, hLR, -, hA, hfr, -, hcs1, hcs2⟩ := (hc hin).2 z hz hzu
  have hcl : frontier A ⊆ closure half := frontier_subset_closure.trans (closure_mono hA)
  have hL : L.trace ⊆ closure half := fun y hy => hcl (hfr ▸ Or.inl (Or.inr hy))
  have hR : R.trace ⊆ closure half := fun y hy => hcl (hfr ▸ Or.inr hy)
  have hZ : range (wallLines p (sectorWalls p x.rep)).1.pos ∩ range (wallLines p (sectorWalls p x.rep)).2.pos = ∅ := by
    obtain ⟨-, -, -, -, -, h8, -⟩ := hs
    exact (h8 hK).1
  have hd1 : Disjoint (sectorInterior p (sectorWalls p x.rep))
      (range (wallLines p (sectorWalls p x.rep)).1.pos) :=
    Set.disjoint_left.2 fun y hy => above_sub _ hy.1
  have hd2 : Disjoint (sectorInterior p (sectorWalls p x.rep))
      (range (wallLines p (sectorWalls p x.rep)).2.pos) :=
    Set.disjoint_left.2 fun y hy => below_sub _ hy.2
  exact
    arms_meet p _ _ _ _ _ _ L R T1 T2 (pt z) u hFi hL hR hLR hzu hcs1 hcs2 (hw hin).1 (hw hin).2 hZ hd1 hd2
      h01 hj1 hj2 h02

/-- B8. The two arms make a Jordan curve: each is simple, they meet only at `u` and at the far end. -/
theorem arms_loop (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (harm : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → IsLoop (armsTrace p x.rep u) := by
  filter_upwards [harm, arms_apart K p hK hp u harm hshape hchart hwall, ae_arms_simple K p hK hp u] with x ha hap hsim hin
  obtain ⟨hi1, hi2, h01, h02⟩ := ha hin
  obtain ⟨⟨hc1, -, -⟩, ⟨hc2, -, -⟩⟩ := hsim
  obtain ⟨hj1, hj2, meet⟩ := hap hin
  obtain ⟨f, hfc, hf1, hfv, hft⟩ := arm_param _ hc1 hi1
  obtain ⟨g, hgc, hg1, hgv, hgt⟩ := arm_param _ hc2 hi2
  have htime : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ t / (1 - t) := fun t ht =>
    div_nonneg ht.1 (by linarith [ht.2])
  have hback : ∀ s < (1:ℝ), ∀ t < (1:ℝ), s / (1 - s) = t / (1 - t) → s = t := by
    intro s hs t ht h
    rw [div_eq_div_iff (by linarith) (by linarith)] at h
    linarith
  have hinj : ∀ (e : ℝ → Sph) (a : OffRay), InjOn a.u (Ici 0) → e 1 = pt 1 →
      (∀ t < 1, e t = packed (a.u (t / (1 - t)))) → InjOn e (Icc 0 1) := by
    intro e a hai he1 hev s hs t ht h
    rcases hs.2.lt_or_eq with hs' | hs' <;> rcases ht.2.lt_or_eq with ht' | ht'
    · rw [hev s hs', hev t ht'] at h
      exact hback s hs' t ht' (hai (htime s ⟨hs.1, hs'⟩) (htime t ⟨ht.1, ht'⟩)
        (IGBlueprint.Lib.N34_3.packed_injective h))
    · rw [hev s hs', ht', he1] at h
      exact absurd h (packed_ne_one _)
    · rw [hev t ht', hs', he1] at h
      exact absurd h.symm (packed_ne_one _)
    · rw [hs', ht']
  have hfg : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, f s = g t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s hs t ht h
    rcases hs.2.lt_or_eq with hs' | hs' <;> rcases ht.2.lt_or_eq with ht' | ht'
    · rw [hfv s hs', hgv t ht'] at h
      obtain ⟨h1, h2⟩ := meet _ _ (htime s ⟨hs.1, hs'⟩) (htime t ⟨ht.1, ht'⟩)
        (IGBlueprint.Lib.N34_3.packed_injective h)
      refine Or.inl ⟨hback s hs' 0 one_pos ?_, hback t ht' 0 one_pos ?_⟩
      · simpa using h1
      · simpa using h2
    · rw [hfv s hs', ht', hg1] at h
      exact absurd h (packed_ne_one _)
    · rw [hgv t ht', hs', hf1] at h
      exact absurd h.symm (packed_ne_one _)
    · exact Or.inr ⟨hs', ht'⟩
  unfold armsTrace
  rw [hft, hgt]
  refine loop_of_two f g hfc hgc (hinj f _ hj1 hf1 hfv) (hinj g _ hj2 hg1 hgv) ?_ (hf1.trans hg1.symm) hfg
  rw [hfv 0 one_pos, hgv 0 one_pos, sub_zero, div_one, h01, h02]

/-- Piece 13 of the readout root. The two regular arms are continuous. -/
theorem arms_cont (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (_h29 : type_of% @IGBlueprint.n29_12) (_h23 : type_of% @IGBlueprint.n23_1) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      Continuous (regularArms p x.rep u).1.u ∧ Continuous (regularArms p x.rep u).2.u :=
  (ae_arms_simple K p hK hp u).mono fun _ h _ => ⟨h.1.1, h.2.1⟩

end IGBlueprint.Lib.N46_1
