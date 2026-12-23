import IGBlueprint.Lib.N15_8FinComp

/-!
# Node 15.8: the parts of the paths on one clock

`Fact.data`: the relations of the two readings as equalities of parts of paths. `corr'`, `cutAt`,
`cutBack`: a path and its image under a chart, forwards and backwards, cut at one point.
`visit_early`: the visit of the path in the pocket of `y` precedes the end of the pocket.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

theorem corr' {X : Curve} (hX : X.Simple) {γ : ℝ → Sph} {a b u v w : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hu : 0 ≤ u) (hv : v ≤ 1)
    (h : X.run '' Icc u v = γ '' Icc a b) (h0 : X.run u = γ a) (h1 : X.run v = γ b)
    (hw : w ∈ Ioo a b) : ∃ z ∈ Ioo u v, X.run z = γ w ∧ X.run '' Icc u z = γ '' Icc a w ∧
      X.run '' Icc z v = γ '' Icc w b := by
  have hab := hw.1.trans hw.2
  obtain ⟨z, hz, h2, h3, h4⟩ := corr hX hγ hi hu hv h h0 h1 ⟨hw.1.le, hw.2.le⟩
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 fun e => ?_, lt_of_le_of_ne hz.2 fun e => ?_⟩, h2, h3, h4⟩
  · rw [← e, h0] at h2
    exact hw.1.ne (hi ⟨le_rfl, hab.le⟩ ⟨hw.1.le, hw.2.le⟩ h2)
  · rw [e, h1] at h2
    exact hw.2.ne' (hi ⟨hab.le, le_rfl⟩ ⟨hw.1.le, hw.2.le⟩ h2)

/-- A chart on a simple path. -/
structure On (F : SphereMap) (c : Curve) : Prop where
  simple : c.Simple
  sub : c.trace ⊆ closure half
  cont : ContinuousOn F (closure half)
  inj : InjOn F (closure half)

variable {F : SphereMap} {c X : Curve}

theorem On.gamma (h : On F c) : ContinuousOn (fun r => F (c.run r)) I ∧ InjOn (fun r => F (c.run r)) I :=
  ⟨h.cont.comp (run_cont c) fun t ht => h.sub ⟨t, ht, rfl⟩, fun a ha b hb e =>
    h.simple ha hb (h.inj (h.sub ⟨a, ha, rfl⟩) (h.sub ⟨b, hb, rfl⟩) e)⟩

theorem image_run (F : SphereMap) (c : Curve) (a b : ℝ) :
    (fun r => F (c.run r)) '' Icc a b = F '' (c.run '' Icc a b) := by rw [image_image]

theorem image_neg (F : SphereMap) (c : Curve) (a b : ℝ) :
    (fun r => F (c.run (-r))) '' Icc (-b) (-a) = F '' (c.run '' Icc a b) := by
  rw [← Set.image_neg_Icc, image_image, image_image]
  simp only [neg_neg]

/-- A part of an image, cut at one point. -/
theorem On.cutAt (h : On F c) (hX : X.Simple) {a b u v w : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : 0 ≤ u)
    (hv : v ≤ 1) (hE : X.run '' Icc u v = F '' (c.run '' Icc a b)) (h0 : X.run u = F (c.run a))
    (h1 : X.run v = F (c.run b)) (hw : w ∈ Ioo a b) : ∃ z ∈ Ioo u v, X.run z = F (c.run w) ∧
      X.run '' Icc u z = F '' (c.run '' Icc a w) ∧ X.run '' Icc z v = F '' (c.run '' Icc w b) := by
  have hs : Icc a b ⊆ I := Icc_subset_Icc ha hb
  have := corr' hX (h.gamma.1.mono hs) (h.gamma.2.mono hs) hu hv
    (by rw [image_run]; exact hE) h0 h1 hw
  simpa only [image_run] using this

/-- A part of a reversed image, cut at one point. -/
theorem On.cutBack (h : On F c) (hX : X.Simple) {a b u v w : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : 0 ≤ u)
    (hv : v ≤ 1) (hE : X.run '' Icc u v = F '' (c.run '' Icc a b)) (h0 : X.run u = F (c.run b))
    (h1 : X.run v = F (c.run a)) (hw : w ∈ Ioo a b) : ∃ z ∈ Ioo u v, X.run z = F (c.run w) ∧
      X.run '' Icc u z = F '' (c.run '' Icc w b) ∧ X.run '' Icc z v = F '' (c.run '' Icc a w) := by
  have hs : MapsTo (fun r : ℝ => -r) (Icc (-b) (-a)) I := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨z, hz, h2, h3, h4⟩ := corr' hX (γ := fun r => F (c.run (-r)))
    (h.gamma.1.comp continuous_neg.continuousOn hs)
    (fun r hr r' hr' e => neg_injective (h.gamma.2 (hs hr) (hs hr') e)) hu hv
    (by rw [image_neg]; exact hE) (by simpa using h0) (by simpa using h1)
    (w := -w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
  rw [image_neg] at h3 h4
  rw [neg_neg] at h2
  exact ⟨z, hz, h2, h3, h4⟩

/-- A time of an image is a time of the path. -/
theorem On.back (h : On F c) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ w ∈ Ioo (0 : ℝ) 1,
    (c.map F).run s = F (c.run w) ∧ (c.map F).run '' Icc 0 s = F '' (c.run '' Icc 0 w) ∧
      (c.map F).run '' Icc s 1 = F '' (c.run '' Icc w 1) := by
  have hS := N6_4Fin.simple_map_on h.simple h.sub h.cont h.inj
  have hT : (c.map F).run '' Icc 0 1 = F '' (c.run '' Icc 0 1) :=
    N6_4Fin.trace_map_on isClosed_closure.isCompact h.sub h.cont
  have h0 : (c.map F).run 0 = F (c.run 0) := N6_4Fin.start_map_on h.sub h.cont
  have h1 : (c.map F).run 1 = F (c.run 1) := N6_4Fin.finish_map_on h.sub h.cont
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ : (c.map F).run s ∈ F '' (c.run '' Icc 0 1) :=
    hT ▸ ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have hw' : w ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hw.1 fun e => ?_, lt_of_le_of_ne hw.2 fun e => ?_⟩
    · rw [← e, ← h0] at he
      exact hs.1.ne (hS ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ he)
    · rw [e, ← h1] at he
      exact hs.2.ne' (hS ⟨zero_le_one, le_rfl⟩ ⟨hs.1.le, hs.2.le⟩ he)
  obtain ⟨z, hz, h2, h3, h4⟩ := h.cutAt hS le_rfl le_rfl le_rfl le_rfl hT h0 h1 hw'
  have e : z = s := hS ⟨hz.1.le, hz.2.le⟩ ⟨hs.1.le, hs.2.le⟩ (h2.trans he)
  subst e
  exact ⟨w, hw', h2, h3, h4⟩

theorem simple_of_map (hc : c.trace ⊆ closure half) (hF : ContinuousOn F (closure half))
    (hi : InjOn F (closure half)) (h : (c.map F).Simple) : c.Simple := by
  obtain ⟨φ, h1, h2, h3⟩ := map_clock hc hF
  intro u hu v hv he
  -- both times are times of the canonical clock of the image
  have hL : 0 < N1_1.Lc c := N1_1.Lc_pos_of_ne fun e => by
    have h4 : (c.map F).start = (c.map F).finish := by
      rw [N6_4Fin.start_map_on hc hF, N6_4Fin.finish_map_on hc hF, e]
    exact zero_ne_one (h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h4)
  by_contra hne
  wlog hlt : u < v generalizing u v
  · exact this hv hu he.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have h4 : φ ⟨u, hu⟩ = φ ⟨v, hv⟩ := Subtype.ext (h (φ ⟨u, hu⟩).2 (φ ⟨v, hv⟩).2 (by
    rw [h3, h3]; exact congrArg F he))
  obtain ⟨r, hr, hr', hrne⟩ := N1_1.rep_ne_on_interval c hL (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) hlt
  have h5 : φ r = φ ⟨u, hu⟩ := le_antisymm (h4 ▸ h1 hr') (h1 hr)
  apply hrne
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
  exact hi (hc ⟨r, r.2, rfl⟩) (hc ⟨u, hu, rfl⟩) (by rw [← h3, ← h3, h5])

/-! ### The data of the two readings -/

variable {x y v : Curve} {a : Arms}

/-- The relations of the two readings on the clocks of the paths. -/
structure Data (x : Curve) (a : Arms) (y v : Curve) (υ σ τ : ℝ) : Prop where
  cut : Cut v υ
  join : Joined x (y.map up) σ τ
  head : x.run '' Icc 0 σ = (up ∘ inn y) '' (v.run '' Icc 0 υ)
  start : x.run 0 = (up ∘ inn y) (v.run 0)
  meet : x.run σ = (up ∘ inn y) (v.run υ)
  first : out x '' a.1.trace = (y.map up).run '' Icc 0 τ
  land : out x a.1.finish = x.run σ
  second : out x '' a.2.trace = (up ∘ inn y) '' (v.run '' Icc υ 1)
  simple : a.2.Simple
  start2 : a.2.start = a.1.finish
  finish2 : a.2.finish = pt 0

theorem Fact.data (h : Fact x a y v) : ∃ υ σ τ, Data x a y v υ σ τ := by
  have hO := exists_out h.gx h.x1
  have hI := h.inn
  have hr := lands_of h.land
  obtain ⟨σ, τ, j1, e1⟩ := h.first
  obtain ⟨υ, σ', τ', hc, j2, e2⟩ := h.second
  obtain ⟨rfl, rfl⟩ := j1.unique j2 h.gx.1 (simple_up h.gy.1 h.gy.2.2.2)
  have hυ : v.firstTime wall = υ := hc.time
  have hυ1 := hc.mem
  have hsub := part_sub h.gv.2.2.2 le_rfl hυ1.1.le hυ1.2.le
  have hsub' := part_sub h.gv.2.2.2 hυ1.1.le hυ1.2.le le_rfl
  have e3 : a.2.map (out x) = (v.part υ 1).map (up ∘ N15_8Fin.inn y) := by
    have := h.rel.hl
    rw [outread_eq h.sub] at this
    have e4 : rest v = v.part υ 1 := by unfold rest; rw [hυ]
    rwa [e4, pread_eq hI hsub'] at this
  have hK := isClosed_closure (s := half) |>.isCompact
  have hS : (a.2.map (out x)).Simple := by
    rw [e3]
    exact N6_4Fin.simple_map_on (N4_5B.simple_part h.gv.1 hυ1.1.le hυ1.2 le_rfl) hsub' hI.pcont hI.pinj
  have m1 : out x a.1.finish = x.run σ := by
    rw [← N6_4Fin.finish_map_on hr.sub hO.cont, e1, N31_6.finish_part, j1.meet]
  have m2 : x.run σ = (up ∘ N15_8Fin.inn y) (v.run υ) := by
    have := congrArg Curve.finish e2
    rw [N6_4Fin.finish_map_on hsub hI.pcont, N31_6.finish_part, N31_6.finish_part] at this
    exact this.symm
  refine ⟨υ, σ, τ, hc, j1, ?_, ?_, m2, ?_, m1, ?_, simple_of_map h.sub hO.cont hO.inj hS, ?_, ?_⟩
  · rw [← N15_1.trace_part x le_rfl j1.s.1.le j1.s.2.le, ← e2,
      N6_4Fin.trace_map_on hK hsub hI.pcont, N15_1.trace_part v le_rfl hυ1.1.le hυ1.2.le]
  · have := congrArg Curve.start e2
    rw [N6_4Fin.start_map_on hsub hI.pcont, N31_6.start_part, N31_6.start_part] at this
    exact this.symm
  · rw [← N6_4Fin.trace_map_on hK hr.sub hO.cont, e1,
      N15_1.trace_part (y.map up) le_rfl j1.t.1.le j1.t.2.le]
  · rw [← N6_4Fin.trace_map_on hK h.sub hO.cont, e3, N6_4Fin.trace_map_on hK hsub' hI.pcont,
      N15_1.trace_part v hυ1.1.le hυ1.2.le le_rfl]
  · have := congrArg Curve.start e3
    rw [N6_4Fin.start_map_on h.sub hO.cont, N6_4Fin.start_map_on hsub' hI.pcont, N31_6.start_part,
      ← m2, ← m1] at this
    exact hO.inj (h.sub (start_mem _)) (hr.sub (finish_mem _)) this
  · have := congrArg Curve.finish e3
    rw [N6_4Fin.finish_map_on h.sub hO.cont, N6_4Fin.finish_map_on hsub' hI.pcont, N31_6.finish_part,
      show v.run 1 = pole from h.gv.2.2.1] at this
    refine hO.inj (h.sub (finish_mem _)) (N9_8.realPt_mem_closure_half 0) (this.trans ?_)
    show up (N15_8Fin.inn y pole) = out x (pt 0)
    rw [hI.end h.y1, up_zero, hO.zero]

/-! ### The order along the bank -/

variable {p : Pocket}

theorem Inn.real_pole (h : Inn y p) (hav : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace) :
    (inn y '' (insert pole (realPt '' Iic (-1)))) ⊆ y.trace ∧
      ∀ t, IsPreconnected (inn y '' (insert pole (realPt '' Iic t))) := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · rw [h.end hav]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, h.good.2.1⟩
    · rcases (show t ≤ -1 from ht).lt_or_eq with h1 | h1
      · obtain ⟨s, -, hs⟩ := h.on h1
        rw [hs]; exact N9_8.run_mem_trace y s
      · rw [h1, h.eq]
        show p.chart (turn (realPt (-1))) ∈ _
        rw [turn_mark, N5_3Fin.chart_pole h.spec.1]
        exact N9_8.run_mem_trace y _
  · intro t
    refine IsPreconnected.image ?_ _ (h.cont.mono ?_)
    · have h1 : IsPreconnected (realPt '' Iic t) :=
        isPreconnected_Iic.image _ contReal.continuousOn
      refine h1.subset_closure (subset_insert _ _) ?_
      rintro z (rfl | hz)
      · rw [mem_closure_iff_nhds]
        intro V hV
        have h2 : Tendsto (fun r : ℝ => realPt (-r)) atTop (𝓝 pole) := by
          show Tendsto (fun r : ℝ => pt ((-r : ℝ) : ℂ)) atTop (𝓝 pole)
          apply N1_1.tendsto_pole_of_norm
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg]
          exact tendsto_abs_atTop_atTop
        obtain ⟨r, hr, hr'⟩ := ((h2.eventually hV).and (eventually_ge_atTop (-t))).exists
        exact ⟨_, hr, -r, by show -r ≤ t; linarith, rfl⟩
      · exact subset_closure hz
    · rintro z (rfl | ⟨r, -, rfl⟩)
      · exact N17_2Chart.pole_mem
      · exact N9_8.realPt_mem_closure_half r

/-- **The pocket ends by the first visit to the far side.** -/
theorem Inn.last_le (h : Inn y p) {υ : ℝ} (hc : Cut y υ) : p.last ≤ υ := by
  have hp := h.spec.1
  by_contra hn
  have hn' : υ < p.last := not_le.1 hn
  -- the visit is a contact inside the times of the pocket, or before them
  have hυI : υ ∈ I := ⟨hc.mem.1.le, hc.mem.2.le⟩
  obtain ⟨z, hz, hze⟩ := hc.hit
  have hz' : z < -1 := hz
  have hcon : υ ∈ N5_3Fin.contacts .left y := ⟨hυI, by
    show y.run υ ∈ N5_3Fin.shore .left
    rw [← hze]
    exact subset_closure ⟨z, by show 0 < (-1 : ℝ) * z; linarith, rfl⟩⟩
  obtain ⟨hf, hl⟩ := N5_3Fin.left_contacts hp h.side
  have hgap := Set.disjoint_left.1 (N5_3Fin.gap_left h.good hp h.side)
  have hfυ : υ ≤ p.first := by
    by_contra hn2
    exact hgap ⟨not_le.1 hn2, hn'⟩ hcon
  -- the height of the mark lies between the heights of the ends of the pocket
  have hh := N5_3Fin.height_base h.good hp h.side
  have hm : heightOf (realPt (-1)) ∈ Ioo (heightOf (y.run p.first)) (heightOf (y.run p.last)) := by
    rw [← hh]; exact ⟨_, h.spec.2.1, rfl⟩
  have h1 : heightOf (y.run υ) ≤ heightOf (y.run p.first) :=
    (N5_3Fin.contact_order h.good).monotoneOn hcon hf hfυ
  have h2 : heightOf (realPt (-1)) < heightOf (realPt z) := N5_3Fin.height_abs (by
    rw [abs_neg, abs_one, abs_of_neg (by linarith)]; linarith)
  rw [← hze] at h1
  linarith [hm.1]

/-- **The visit lies on the path before its first visit to the far side.** -/
theorem Inn.early (h : Inn y p) {υ : ℝ}
    (hc : Cut y υ) {t : ℝ} (ht : t < -1) : ∃ s ∈ Ioo 0 υ, inn y (realPt t) = y.run s := by
  obtain ⟨s, hs, he⟩ := h.on ht
  exact ⟨s, ⟨h.spec.1.1.trans_lt hs.1, hs.2.trans_le (h.last_le hc)⟩, he⟩

/-- **After its visit the path in the pocket meets the bank only before the visit.** -/
theorem Inn.later (h : Inn y p) (hav : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace) {υ w υ' : ℝ}
    (hv : Good v) (hc' : Cut v υ') (hw : w ∈ Icc (0 : ℝ) 1) (hwe : y.run w = inn y (v.run υ')) {s : ℝ}
    (hs : s ∈ Ioc w υ) (hs1 : υ ≤ 1) : y.run s ∉ inn y '' v.trace := by
  rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hw.1.trans hs.1.le, hs.2.trans hs1⟩
  have hvu : v.run u ∈ closure half := hv.2.2.2 ⟨u, hu, rfl⟩
  have hcl : v.run u ∈ insert pole (realPt '' Iic (-1 : ℝ)) := by
    rcases closure_cases hvu with h1 | h1 | ⟨x, h1⟩
    · exact Or.inl h1
    · exact absurd (he ▸ ⟨s, hsI, rfl⟩) (h.off (Or.inl h1))
    · refine Or.inr ⟨x, ?_, h1.symm⟩
      by_contra hn
      exact h.off (Or.inr ⟨x, show -1 < x from not_le.1 hn, h1.symm⟩) (he ▸ ⟨s, hsI, rfl⟩)
  obtain ⟨t₀, ht₀, hte⟩ := hc'.hit
  have ht₀' : t₀ < -1 := ht₀
  have hw0 : 0 ≤ w := hw.1
  -- the contact is at or beyond the visit
  obtain ⟨T, hT, hTe⟩ : ∃ T : ℝ, T ≤ t₀ ∧ realPt T = v.run u := by
    rcases hcl with h1 | ⟨t, ht, h1⟩
    · exfalso
      rw [h1, h.end hav] at he
      have := h.good.1 ⟨le_rfl, zero_le_one⟩ hsI (show y.run 0 = y.run s from h.good.2.1.trans he)
      linarith [hs.1]
    · refine ⟨t, ?_, h1⟩
      have hshore : ∀ {r z : ℝ}, r ∈ I → z ≤ -1 → realPt z = v.run r →
          r ∈ N5_3Fin.contacts .left v := by
        intro r z hr hz he
        refine ⟨hr, ?_⟩
        show v.run r ∈ N5_3Fin.shore .left
        rw [← he]
        exact subset_closure ⟨z, by show 0 < (-1 : ℝ) * z; linarith, rfl⟩
      have ht' : t ≤ -1 := ht
      have huυ : υ' ≤ u := by
        by_contra hn
        exact off_wall (hc'.before ⟨u, ⟨hu.1, not_le.1 hn⟩, rfl⟩)
          (mem_wall.2 (Or.inr ⟨t, ht', h1⟩))
      have h2 := (N5_3Fin.contact_order (σ := .left) hv).monotoneOn
        (hshore ⟨hc'.mem.1.le, hc'.mem.2.le⟩ ht₀'.le hte) (hshore hu ht' h1) huυ
      by_contra hn
      have h3 : heightOf (realPt t) < heightOf (realPt t₀) := N5_3Fin.height_abs (by
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
      rw [h1, hte] at h3
      exact absurd h2 (not_le.2 h3)
  obtain ⟨hr1, hr2⟩ := h.real_pole hav
  have hsub : inn y '' insert pole (realPt '' Iic T) ⊆ y.run '' Icc 0 1 :=
    (image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 (hT.trans ht₀'.le))))).trans hr1
  have hseg := N6_4Fin.arc_sub h.good.1 (hr2 T) hsub ⟨le_rfl, zero_le_one⟩ hsI
    ⟨pole, Or.inl rfl, (h.end hav).trans h.good.2.1.symm⟩ ⟨_, Or.inr ⟨T, mem_Iic.2 le_rfl, rfl⟩, by rw [hTe]; exact he⟩
  obtain ⟨z, hz, hze⟩ := hseg ⟨w, ⟨hw.1, hs.1.le⟩, rfl⟩
  have hzc : z ∈ closure half := by
    rcases hz with rfl | ⟨r, -, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact N9_8.realPt_mem_closure_half r
  have e1 := h.inj hzc (hv.2.2.2 ⟨υ', ⟨hc'.mem.1.le, hc'.mem.2.le⟩, rfl⟩) (hze.trans hwe)
  rw [← hte] at e1
  -- the contact is the visit itself
  have hTt : T = t₀ := by
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · exact absurd e1.symm (OnePoint.coe_ne_infty _)
    · have := N9_8.realPt_injective e1
      exact le_antisymm hT (this ▸ hr)
  have e2 : y.run s = y.run w := by rw [← he, ← hTe, hTt, hte, hwe]
  exact hs.1.ne' (h.good.1 hsI hw e2)

end IGBlueprint.Lib.N15_8Fin
