import IGBlueprint.Lib.N29_7WallsSingle
import IGBlueprint.Lib.N29_7WallsChart
import IGBlueprint.Lib.N29_7Branches
import IGBlueprint.Lib.N29_7Components
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N28_1_NextExterior

/-!
# The two walls of a lens as curves in time

The chart of an incident lens carries each boundary half line onto the open sub-arc of one
line between the two ends of the lens.  This gives a continuous increasing time on each half
line, continuity of the chart coordinate up to the walls, and places the room in the exterior
of an early enough prefix of the ray.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 N29_1

/-- A positive multiple of a point of a half line is on it. -/
theorem mul_mem_ray {e : Side} {y s : ℝ} (hy : y ∈ e.ray) (hs : 0 < s) : s * y ∈ e.ray := by
  have h : 0 < e.sign * y := hy
  show 0 < e.sign * (s * y)
  have : e.sign * (s * y) = s * (e.sign * y) := by ring
  rw [this]
  exact mul_pos hs h

theorem ray_ne {e : Side} {x : ℝ} (hx : x ∈ e.ray) : x ≠ 0 := by
  intro h
  have : 0 < e.sign * x := hx
  simp [h] at this

theorem ofReal_mem_chartDom {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ∈ chartDom :=
  mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 hx⟩

theorem convex_ray (e : Side) : Convex ℝ e.ray := by
  cases e
  · have : Side.left.ray = Iio 0 := by
      ext x
      show 0 < (-1 : ℝ) * x ↔ x < 0
      constructor <;> intro h <;> linarith
    rw [this]
    exact convex_Iio 0
  · have : Side.right.ray = Ioi 0 := by
      ext x
      show 0 < (1 : ℝ) * x ↔ 0 < x
      rw [one_mul]
    rw [this]
    exact convex_Ioi 0

/-- **The time of a wall.**  The chart runs along its line from the entry to the exit. -/
theorem wall_time {l : Lens} (hb : BijOn l.chart (closure half) (closure l.room))
    (hct : ContinuousOn l.chart (closure half)) {g : Passage} (hg : ProperLine g.pos) {e : Side}
    (hprec : g.packedLine.precedes l.entry l.exit)
    (hbank : (g.packedLine.between l.entry l.exit).openTrace = bank l.chart e) :
    ∃ τ : ℝ → ℝ, (∀ x ∈ e.ray, l.chart (pt (x : ℂ)) = packed (g.pos (τ x))) ∧
      ContinuousOn τ e.ray ∧
      (∀ x ∈ e.ray, ∀ y ∈ e.ray, e.sign * x < e.sign * y → τ x < τ y) := by
  have htr := trace_line g hg
  have h1 := hprec.1
  have h2 := hprec.2.1
  rw [htr] at h1 h2
  obtain ⟨_, ⟨w₁, hw₁, rfl⟩, e1⟩ := h1
  obtain ⟨_, ⟨w₂, hw₂, rfl⟩, e2⟩ := h2
  have hle : w₁ ≤ w₂ := by
    rw [← e1, ← e2] at hprec
    exact (precedes_line g hg hw₁ hw₂).1 hprec
  have hne : w₁ ≠ w₂ := fun h => by
    have he : l.entry = l.exit := by rw [← e1, ← e2, h]
    exact OnePoint.coe_ne_infty _ (hb.injOn zero_mem_closureHalf pole_mem_closureHalf he)
  have hlt : w₁ < w₂ := lt_of_le_of_ne hle hne
  have hB := (between_line g hg hw₁ hw₂ hlt).2
  rw [e1, e2, hbank] at hB
  have hx : ∀ x ∈ e.ray, ∃ w ∈ Ioo w₁ w₂, l.chart (pt (x : ℂ)) = pt (phi g.pos w) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart e := ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hB] at this
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := this
    exact ⟨w, hw, h.symm⟩
  choose! W hW hWeq using hx
  have hW01 : ∀ x ∈ e.ray, W x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hw₁.1.trans_lt (hW x hx).1, (hW x hx).2.trans_le hw₂.2⟩
  have hF := line_facts hg
  -- continuity of the line parameter
  have hmapsD : MapsTo (fun x : ℝ => pt (x : ℂ)) e.ray (closure half) := fun x hx =>
    mem_closureHalf (ofReal_mem_chartDom (ray_ne hx))
  have hchart : ContinuousOn (fun x : ℝ => l.chart (pt (x : ℂ))) e.ray :=
    hct.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn hmapsD
  have hWc : ContinuousOn W e.ray := by
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hcont : Continuous fun u : Icc (0 : ℝ) 1 => packedPath g.pos u.1 :=
      hF.1.restrict
    have hinj : Function.Injective fun u : Icc (0 : ℝ) 1 => packedPath g.pos u.1 :=
      fun a b h => Subtype.ext (hF.2 a.2 b.2 h)
    have hemb := (hcont.isClosedEmbedding hinj).isEmbedding
    rw [continuousOn_iff_continuous_restrict]
    let V : e.ray → Icc (0 : ℝ) 1 := fun x => ⟨W x.1, Ioo_subset_Icc_self (hW01 x.1 x.2)⟩
    have hV : Continuous V := by
      refine hemb.continuous_iff.2 ?_
      have : ((fun u : Icc (0 : ℝ) 1 => packedPath g.pos u.1) ∘ V) =
          e.ray.restrict (fun x : ℝ => l.chart (pt (x : ℂ))) := by
        funext x
        exact (hWeq x.1 x.2).symm
      rw [this]
      exact hchart.restrict
    exact continuous_subtype_val.comp hV
  have hWinj : InjOn W e.ray := by
    intro x hx y hy h
    have : l.chart (pt (x : ℂ)) = l.chart (pt (y : ℂ)) := by rw [hWeq x hx, hWeq y hy, h]
    exact Complex.ofReal_injective (OnePoint.coe_injective (hb.injOn (hmapsD hx) (hmapsD hy) this))
  -- the line parameter increases away from the origin
  have hmono : ∀ x ∈ e.ray, ∀ y ∈ e.ray, e.sign * x < e.sign * y → W x < W y := by
    intro x hx y hy hxy
    have hxp : 0 < e.sign * x := hx
    have hyp : 0 < e.sign * y := hy
    have hsg : e.sign ≠ 0 := by
      intro h
      rw [h, zero_mul] at hxp
      exact lt_irrefl _ hxp
    have hy0 : y ≠ 0 := ray_ne hy
    set lam : ℝ := x / y with hlam
    have hlamx : lam * y = x := div_mul_cancel₀ x hy0
    have hlam' : lam = (e.sign * x) / (e.sign * y) := (mul_div_mul_left x y hsg).symm
    have hlam0 : 0 < lam := hlam' ▸ div_pos hxp hyp
    have hlam1 : lam < 1 := by
      rw [hlam', div_lt_one hyp]
      exact hxy
    by_contra hcon
    have hxy' : x ≠ y := fun h => by
      rw [h] at hxy
      exact lt_irrefl _ hxy
    have hlt' : W y < W x :=
      lt_of_le_of_ne (not_lt.1 hcon) fun h => hxy' (hWinj hx hy h.symm)
    -- near the origin the parameter is near that of the entry
    have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, W (s * y) < W y ∧ s < lam := by
      have hC : IsClosed (packedPath g.pos '' Icc (W y) 1) :=
        (isCompact_Icc.image_of_continuousOn (hF.1.mono (Icc_subset_Icc
          (hW01 y hy).1.le le_rfl))).isClosed
      have hent : l.entry ∉ packedPath g.pos '' Icc (W y) 1 := by
        rintro ⟨u, hu, h⟩
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(hW01 y hy).1.le.trans hu.1, hu.2⟩
        have : u = w₁ := hF.2 hu' hw₁ (h.trans e1.symm)
        exact absurd ((hW y hy).1.trans_le hu.1) (by rw [this]; exact lt_irrefl _)
      have htend : Tendsto (fun s : ℝ => l.chart (pt ((s * y : ℝ) : ℂ))) (𝓝[>] 0)
          (𝓝 l.entry) := by
        refine Tendsto.comp (g := l.chart) (hct (pt 0) zero_mem_closureHalf)
          (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have hc : Continuous fun s : ℝ => (pt ((s * y : ℝ) : ℂ) : Sph) :=
            OnePoint.continuous_coe.comp
              (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
          have h0 := hc.tendsto 0
          simp only [zero_mul, Complex.ofReal_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact hmapsD (mul_mem_ray hy hs)
      filter_upwards [htend.eventually (hC.isOpen_compl.mem_nhds hent), self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hlam0)] with s hs hs0 hsl
      refine ⟨not_le.1 fun h => hs ?_, hsl⟩
      have hm := mul_mem_ray hy (show (0 : ℝ) < s from hs0)
      exact ⟨W (s * y), ⟨h, (hW01 _ hm).2.le⟩, (hWeq _ hm).symm⟩
    obtain ⟨s, ⟨hsW, hsl⟩, hs0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hs0' : (0 : ℝ) < s := hs0
    have hcont : ContinuousOn (fun r : ℝ => W (r * y)) (Icc s lam) :=
      hWc.comp (continuous_id.mul continuous_const).continuousOn
        fun r hr => mul_mem_ray hy (hs0'.trans_le hr.1)
    have hmem : W y ∈ Icc (W (s * y)) (W (lam * y)) := ⟨hsW.le, by rw [hlamx]; exact hlt'.le⟩
    obtain ⟨r, hr, h⟩ := intermediate_value_Icc hsl.le hcont hmem
    have hry : r * y = y := hWinj (mul_mem_ray hy (hs0'.trans_le hr.1)) hy h
    have hr1 : r = 1 := mul_right_cancel₀ hy0 (hry.trans (one_mul y).symm)
    linarith [hr.2]
  refine ⟨fun x => logit (W x), fun x hx => ?_, ?_, fun x hx y hy hxy => ?_⟩
  · rw [← packed_logistic (g := g), logistic_logit (hW01 x hx)]
    exact hWeq x hx
  · have h1 : ∀ x ∈ e.ray, (1 : ℝ) - W x ≠ 0 := fun x hx =>
      (sub_pos.2 (hW01 x hx).2).ne'
    exact (hWc.div (continuousOn_const.sub hWc) h1).log fun x hx =>
      div_ne_zero (hW01 x hx).1.ne' (h1 x hx)
  · have h := hmono x hx y hy hxy
    rw [← logistic_logit (hW01 x hx), ← logistic_logit (hW01 y hy),
      strictMono_logistic.lt_iff_lt] at h
    exact h

/-- **The chart data of an incident lens** follow from its walls alone. -/
theorem chartData_of_walls {a c : Passage} {l : Lens} (hv : l.valid) (ha : ProperLine a.pos)
    (hc : ProperLine c.pos) (hw : l.walls a.packedLine c.packedLine) : ChartData l := by
  obtain ⟨_, hmaps, hct, hb, _⟩ := hv
  obtain ⟨τr, hr, -, -⟩ := wall_time (e := .right) hb hct ha hw.1 hw.2.2.1
  obtain ⟨τl, hlft, -, -⟩ := wall_time (e := .left) hb hct hc hw.2.1 hw.2.2.2
  have key : ∀ w ∈ chartDom, ∃ z : ℂ, l.chart (pt w) = packed z := by
    intro w hw'
    obtain ⟨him, h0⟩ := mem_chartDom.1 hw'
    rcases him.lt_or_eq with h | h
    · obtain ⟨z, _, hz⟩ := hmaps ⟨w, h, rfl⟩
      exact ⟨z, hz.symm⟩
    have hwre : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h])
    have hre : w.re ≠ 0 := fun h' => h0 (by rw [hwre, h', Complex.ofReal_zero])
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · have hm : w.re ∈ Side.left.ray := by
        show 0 < (-1 : ℝ) * w.re
        linarith
      exact ⟨c.pos (τl w.re), by rw [← hlft _ hm, ← hwre]⟩
    · have hm : w.re ∈ Side.right.ray := by
        show 0 < (1 : ℝ) * w.re
        linarith
      exact ⟨a.pos (τr w.re), by rw [← hr _ hm, ← hwre]⟩
  have hpk : ∀ w ∈ chartDom, l.chart (pt w) = packed (l.liftMap w) := by
    intro w hw'
    obtain ⟨z, hz⟩ := key w hw'
    have e2 : l.liftMap w = z := by
      show unpack (l.chart (pt w)) = _
      rw [hz, unpack_packed]
    rw [hz, e2]
  have hval : ∀ w ∈ chartDom, value (l.chart (pt w)) = dia (l.liftMap w) := by
    intro w hw'
    rw [hpk w hw', Lib.N29_5.packed_eq]
    rfl
  have hG : ContinuousOn (fun w => value (l.chart (pt w))) chartDom := by
    intro w hw'
    have h1 : ContinuousWithinAt (fun u => l.chart (pt u)) chartDom w :=
      (hct (pt w) (mem_closureHalf hw')).comp OnePoint.continuous_coe.continuousWithinAt
        (fun u hu => mem_closureHalf hu)
    have h2 : ContinuousAt value (l.chart (pt w)) := by
      rw [hpk w hw', Lib.N29_5.packed_eq]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => l.chart (pt u)) h2 h1
  have hf : ContinuousOn l.liftMap chartDom := by
    have h : ContinuousOn (fun w => diaInv (value (l.chart (pt w)))) chartDom :=
      continuousOn_diaInv.comp hG fun w hw' => by
        rw [hval w hw']
        exact dia_mem _
    refine h.congr fun w hw' => ?_
    show l.liftMap w = diaInv (value (l.chart (pt w)))
    rw [hval w hw', diaInv_dia]
  refine ⟨hb, hct, hpk, hf, fun w hw' w' hw'' h => ?_⟩
  have h1 : l.chart (pt w) = l.chart (pt w') := by rw [hpk w hw', hpk w' hw'', h]
  exact OnePoint.coe_injective (hb.injOn (mem_closureHalf hw') (mem_closureHalf hw'') h1)

/-! ## The room is outside an early prefix -/

theorem absolute_trace (e : PlaneRay) (t : ℝ) : (e.absolute t).trace t = e.trace t := by
  show insert (0 : ℂ) ((e.η ∘ min t) '' Iic t) = insert 0 (e.η '' Iic t)
  refine congrArg _ (image_congr fun u hu => ?_)
  show e.η (min t u) = e.η u
  rw [min_eq_right (mem_Iic.1 hu)]

theorem absolute_exterior (e : PlaneRay) (t : ℝ) : (e.absolute t).exterior t = e.exterior t := by
  unfold PlaneRay.exterior PlaneRay.domain
  rw [absolute_trace]

theorem absolute_reciprocal {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    reciprocalDisk ((e.absolute t).trace t) t ((e.absolute t).inv t) := by
  have h : (e.absolute t).inv t = e.inv t := by
    unfold PlaneRay.inv
    rw [absolute_trace]
  rw [h, absolute_trace]
  exact (N24_5Ray.atTip_of_generated hg t).1

/-- A connected set off the prefix at time `t` with a later single tip in its closure is in the
exterior at time `t`. -/
theorem subset_exterior_of_tip {e : PlaneRay} (hg : e.generated) {t : ℝ}
    (hk : IsCompact (e.trace t)) {s T : ℝ} (hts : t < s) (hsT : s ≤ T)
    (hs : Single e T s) (hne : e.η s ≠ 0) {D : Set ℂ} (hD : IsPreconnected D)
    (hdis : ∀ z ∈ D, z ∉ e.trace t) (hcl : e.η s ∈ closure D) : D ⊆ e.exterior t := by
  have hs0 : e.η s ∉ e.trace t := by
    rintro (h | ⟨u, hu, h⟩)
    · exact hne h
    have hut : u ≤ t := hu
    have : u = s := hs u (hut.trans (hts.le.trans hsT)) h
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hk.isClosed.isOpen_compl _ hs0
  have htip := IGBlueprint.Lib.N28_1NextExterior.tip_in_old_closure hg hts.le
  have hBo : IsOpen (pt '' ball (e.η s) r) := OnePoint.isOpenMap_coe _ isOpen_ball
  obtain ⟨p, hpB, hpD⟩ := mem_closure_iff.1 htip _ hBo ⟨_, mem_ball_self hr, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hpB
  obtain ⟨z, hzD, hzr⟩ := Metric.mem_closure_iff.1 hcl r hr
  have hz : z ∈ ball (e.η s) r := by
    rw [mem_ball, dist_comm]
    exact hzr
  have hC : IsPreconnected (pt '' (ball (e.η s) r ∪ D)) :=
    (IsPreconnected.union z hz hzD (convex_ball _ _).isPreconnected hD).image _
      OnePoint.continuous_coe.continuousOn
  have hsub : pt '' (ball (e.η s) r ∪ D) ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    have h' : w' = w := OnePoint.coe_injective h
    subst h'
    rcases hw with hw | hw
    exacts [hball hw hw', hdis _ hw hw']
  intro w hw
  have hpD' : pt q ∈ connectedComponentIn (pt '' e.trace t)ᶜ pole := hpD
  have h1 := hC.subset_connectedComponentIn (x := pt q) ⟨q, Or.inl hq, rfl⟩ hsub
  rw [← connectedComponentIn_eq hpD'] at h1
  exact h1 ⟨w, Or.inr hw, rfl⟩

end IGBlueprint.Lib.N29_7
