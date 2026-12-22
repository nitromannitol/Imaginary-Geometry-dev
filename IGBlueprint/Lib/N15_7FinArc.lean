import IGBlueprint.Lib.N15_5FinRigid

/-!
# Node 15.7: arcs of simple curves read in another clock

* `arc_between`: if `γ` runs injectively along the trace of the simple curve `d`, from the start of `d`,
  then the part of `d` between `γ s` and `γ t` is `γ '' [s,t]`.
* `ray_mono`, `ray_onto`: the clock `rayFun .right` of the closed positive shore.
* `base_ray`: the base of a right pocket in this clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_7Fin

open IGBlueprint
open IGBlueprint.Lib.N14_1 (rayFun rayFun_lt continuousOn_rayFun)
open IGBlueprint.Lib.N3_2 (heightOf)
open IGBlueprint.Lib.N5_3Fin (Good shore height_abs height_inj)

local notation "I" => unitInterval

/-- **The part of a simple curve between two points, in any injective clock from its start.** -/
theorem arc_between {d : Curve} (hd : d.Simple) {γ : ℝ → Sph} (hc : ContinuousOn γ I)
    (hi : InjOn γ I) (h0 : γ 0 = d.run 0) (hr : γ '' I = d.trace) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) (hst : s < t) :
    d.precedes (γ s) (γ t) ∧ (d.between (γ s) (γ t)).trace = γ '' Icc s t ∧
      (d.between (γ s) (γ t)).openTrace = γ '' Ioo s t := by
  have hl : Function.Injective d.rep := N7_1C.injective_rep hd
  have hmem : ∀ x : I, γ x ∈ range d.rep := fun x => by
    rw [← N7_1C.trace_eq_range, ← hr]
    exact ⟨x, x.2, rfl⟩
  choose f hf using hmem
  have hγ : Continuous fun x : I => γ x := hc.comp_continuous continuous_subtype_val fun x => x.2
  have hfc : Continuous f := by
    rw [(d.rep.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff,
      show d.rep ∘ f = fun x : I => γ x from funext hf]
    exact hγ
  have hfi : Function.Injective f := fun u v e =>
    Subtype.ext (hi u.2 v.2 (by rw [← hf, ← hf, e]))
  have hf0 : f 0 = 0 := hl (by
    rw [hf]
    exact h0.trans (N17_2Chart.run_coe d 0))
  have hm : StrictMono f := hfc.strictMono_of_inj_boundedOrder (by
    show f ⊥ ≤ f ⊤
    rw [show (⊥ : I) = 0 from rfl, hf0]
    exact bot_le) hfi
  have hrun : ∀ x : I, d.run (f x) = γ x := fun x => (N17_2Chart.run_coe d (f x)).trans (hf x)
  have hfs : Function.Surjective f := fun u => by
    have h : d.run u ∈ γ '' I := by rw [hr]; exact ⟨u, u.2, rfl⟩
    obtain ⟨x, hx, he⟩ := h
    exact ⟨⟨x, hx⟩, Subtype.ext (hd (f ⟨x, hx⟩).2 u.2 ((hrun ⟨x, hx⟩).trans he))⟩
  have hft : ∀ x : I, d.firstTime {γ x} = f x := fun x => by
    rw [← hrun]
    exact N15_1.firstTime_run hd (f x).2
  let s' : I := ⟨s, hs⟩
  let t' : I := ⟨t, ht⟩
  have hlt : (f s' : ℝ) < f t' := hm (show s' < t' from hst)
  have es : d.firstTime {γ s} = f s' := hft s'
  have et : d.firstTime {γ t} = f t' := hft t'
  refine ⟨⟨hr ▸ ⟨s, hs, rfl⟩, hr ▸ ⟨t, ht, rfl⟩, by rw [es, et]; exact hlt.le⟩, ?_, ?_⟩
  · rw [Curve.between, es, et, N15_1.trace_part d (f s').2.1 hlt.le (f t').2.2]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx⟩ := hfs ⟨u, (f s').2.1.trans hu.1, hu.2.trans (f t').2.2⟩
      have hx' : (f x : ℝ) = u := congrArg Subtype.val hx
      refine ⟨x, ⟨hm.le_iff_le.1 (show (f s' : ℝ) ≤ f x by rw [hx']; exact hu.1),
        hm.le_iff_le.1 (show (f x : ℝ) ≤ f t' by rw [hx']; exact hu.2)⟩, ?_⟩
      rw [← hrun, hx']
    · rintro ⟨x, hx, rfl⟩
      let x' : I := ⟨x, hs.1.trans hx.1, hx.2.trans ht.2⟩
      exact ⟨f x', ⟨hm.monotone (show s' ≤ x' from hx.1), hm.monotone (show x' ≤ t' from hx.2)⟩,
        hrun x'⟩
  · rw [Curve.between, es, et, N15_1.openTrace_part' hd (f s').2.1 hlt (f t').2.2]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx⟩ := hfs ⟨u, (f s').2.1.trans hu.1.le, hu.2.le.trans (f t').2.2⟩
      have hx' : (f x : ℝ) = u := congrArg Subtype.val hx
      refine ⟨x, ⟨hm.lt_iff_lt.1 (show (f s' : ℝ) < f x by rw [hx']; exact hu.1),
        hm.lt_iff_lt.1 (show (f x : ℝ) < f t' by rw [hx']; exact hu.2)⟩, ?_⟩
      rw [← hrun, hx']
    · rintro ⟨x, hx, rfl⟩
      let x' : I := ⟨x, hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩
      exact ⟨f x', ⟨hm (show s' < x' from hx.1), hm (show x' < t' from hx.2)⟩, hrun x'⟩

/-! ### The clock of the positive shore -/

/-- The clock of the closed positive shore. -/
abbrev ray : ℝ → Sph := rayFun .right

theorem ray_lt {t : ℝ} (ht : t < 1) : ray t = realPt (t / (1 - t)) := by
  rw [ray, rayFun_lt _ ht]
  simp [Side.sign]

theorem ray_one : ray 1 = pole := by simp [ray, rayFun]

theorem ray_zero : ray 0 = pt 0 := by
  rw [ray_lt zero_lt_one]
  simp [realPt]

theorem ray_mono : StrictMonoOn (heightOf ∘ ray) I := by
  intro s hs t ht hst
  have hs1 : s < 1 := hst.trans_le ht.2
  show heightOf (ray s) < heightOf (ray t)
  rw [ray_lt hs1]
  rcases ht.2.lt_or_eq with h | h
  · rw [ray_lt h]
    have h1 : 0 < 1 - s := by linarith
    have h2 : 0 < 1 - t := by linarith
    refine height_abs ?_
    rw [abs_of_nonneg (div_nonneg hs.1 h1.le), abs_of_nonneg (div_nonneg ht.1 h2.le),
      div_lt_div_iff₀ h1 h2]
    nlinarith
  · rw [h, ray_one, N3_2.height_infty]
    exact N3_2.real_height_lt _

theorem ray_inj : InjOn ray I := fun _ hs _ ht h => ray_mono.injOn hs ht (congrArg heightOf h)

theorem ray_pos {x : ℝ} (hx : 0 < x) : ∃ t ∈ Ioo (0 : ℝ) 1, ray t = realPt x := by
  have h : 0 < 1 + x := by linarith
  have h1 : x / (1 + x) < 1 := (div_lt_one h).2 (by linarith)
  refine ⟨x / (1 + x), ⟨div_pos hx h, h1⟩, ?_⟩
  rw [ray_lt h1]
  congr 1
  field_simp
  ring

theorem ray_onto {z : Sph} (hz : z ∈ shore .right) : ∃ t ∈ I, ray t = z := by
  rcases N5_3Fin.shore_cases hz with rfl | ⟨x, hx, rfl⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, ray_one⟩
  · have hx0 : 0 ≤ x := by simpa [Side.sign] using hx
    rcases hx0.lt_or_eq with h | h
    · obtain ⟨t, ht, e⟩ := ray_pos h
      exact ⟨t, Ioo_subset_Icc_self ht, e⟩
    · subst h
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ray_zero.trans ?_⟩
      simp [realPt]

theorem ray_physical {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ray t ∈ Side.right.physicalRay := by
  rw [ray_lt ht.2]
  refine ⟨_, ?_, rfl⟩
  show 0 < (1 : ℝ) * (t / (1 - t))
  rw [one_mul]
  exact div_pos ht.1 (by linarith [ht.2])

theorem physical_ray {z : Sph} (hz : z ∈ Side.right.physicalRay) : ∃ t ∈ Ioo (0 : ℝ) 1, ray t = z := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ray_pos (by simpa [Side.ray, Side.sign] using hx)

theorem ray_shore {t : ℝ} (ht : t ∈ I) : ray t ∈ shore .right := by
  rcases ht.1.lt_or_eq with h0 | h0
  · rcases ht.2.lt_or_eq with h1 | h1
    · exact subset_closure (ray_physical ⟨h0, h1⟩)
    · rw [h1, ray_one]
      exact N14_1.pole_mem_closure_ray _
  · rw [← h0, ray_zero, ← show realPt 0 = pt 0 by simp [realPt]]
    exact N14_1.zero_mem_closure_ray _

theorem ray_half {t : ℝ} (ht : t ∈ I) : ray t ∈ closure half := N5_3Fin.shore_subset (ray_shore ht)

/-- **The base of a right pocket in the clock of the shore.** -/
theorem base_ray {y : Curve} {q : Pocket} (hy : Good y) (hq : q.ofChord y) (hqs : q.side = .right) :
    ∃ a ∈ I, ∃ b ∈ I, a < b ∧ ray a = y.run q.first ∧ ray b = y.run q.last ∧
      q.base = ray '' Ioo a b := by
  obtain ⟨hf, hl⟩ := N5_3Fin.left_contacts hq hqs
  obtain ⟨a, ha, ea⟩ := ray_onto hf.2
  obtain ⟨b, hb, eb⟩ := ray_onto hl.2
  have hB := N5_3Fin.height_base hy hq hqs
  have hab : heightOf (ray a) < heightOf (ray b) := by
    rw [ea, eb]
    exact N5_3Fin.contact_order hy hf hl hq.2.1
  refine ⟨a, ha, b, hb, (ray_mono.lt_iff_lt ha hb).1 hab, ea, eb, ?_⟩
  rw [← ea, ← eb] at hB
  ext z
  constructor
  · intro hz
    have hzr : z ∈ Side.right.physicalRay := hqs ▸ hq.2.2.2.2.2.1 hz
    obtain ⟨t, ht, rfl⟩ := physical_ray hzr
    have hh : heightOf (ray t) ∈ Ioo (heightOf (ray a)) (heightOf (ray b)) := by
      rw [← hB]; exact mem_image_of_mem _ hz
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨t, ⟨(ray_mono.lt_iff_lt ha ht').1 hh.1, (ray_mono.lt_iff_lt ht' hb).1 hh.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ I := ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
    have hh : heightOf (ray t) ∈ heightOf '' q.base := by
      rw [hB]
      exact ⟨ray_mono ha ht' ht.1, ray_mono ht' hb ht.2⟩
    obtain ⟨w, hw, he⟩ := hh
    exact height_inj (N5_3Fin.left_base hq hqs hw) (ray_shore ht') he ▸ hw

end IGBlueprint.Lib.N15_7Fin
