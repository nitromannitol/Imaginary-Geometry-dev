import IGBlueprint.Lib.PrintedP18DiskRead
import IGBlueprint.Lib.PrintedP18Whole

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line: no second flow line, any background

A ray `Y` from the tip which shares a flow line of a small travel disk with the line near the tip
(`SharesReading`) and runs along flow lines of travel disks at every time (`touch`) is the line, up
to the first contact of either.

* `touch_same_whole`: the flow line of the small disk links the two rays near the tip in the sense
  of `Linked`: it stays in the disk, and flow lines of travel disks of one angle stay together
  (`ae_disk_lines`). So the two rays have a common start (`common_start_of_linked`), and they go on
  together from it (`path_same_from`).
* `interiorDoubleOnly_of_touch`: `InteriorDoubleOnly`, if the line itself is such a ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N30_4Fin
open IGBlueprint.Lib.N28_4Fin (sd)

/-- Rational data of a travel disk of `U` and of a start in it. -/
def GoodDisk (U : Window) (D : TravelDisk) (w : ℂ) : Prop :=
  (0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer U) ∧
    ratPoint w ∧ w ∈ points D.inside

/-- Almost surely the flow lines of all rational travel disks stay in their disks, and two of one
angle stay together once they have a common piece. -/
theorem ae_disk_lines {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} (hk : flowing k)
    {b : Background} (hfit : b.fits (sd k)) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) (θ : ℝ) :
    ∀ᵐ x ∂P, ∀ (D : TravelDisk) (w : ℂ), GoodDisk b.U D w →
      StaysIn w D.inside (diskLine D k θ w (h x)) ∧
      ∀ (D' : TravelDisk) (w' : ℂ), GoodDisk b.U D' w' →
        Stretches w w' (diskLine D k θ w (h x)) (diskLine D' k θ w' (h x)) := by
  set rc : ℚ × ℚ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I with hrc
  set DD : (ℚ × ℚ) × ℚ × (ℚ × ℚ) → TravelDisk := fun q => ⟨rc q.1, (q.2.1 : ℝ)⟩ with hDD
  set ww : (ℚ × ℚ) × ℚ × (ℚ × ℚ) → ℂ := fun q => rc q.2.2 with hww
  have code : ∀ (D : TravelDisk) (w : ℂ), GoodDisk b.U D w → ∃ q, DD q = D ∧ ww q = w := by
    rintro ⟨z, ρ⟩ w ⟨⟨-, ⟨zx, zy, hz⟩, ⟨q, hq⟩, -⟩, ⟨wx, wy, hw⟩, -⟩
    refine ⟨((zx, zy), q, (wx, wy)), ?_, hw.symm⟩
    have hq' : ρ = (q:ℝ) := hq
    have hz' : z = rc (zx, zy) := hz
    simp only [hDD]; rw [hq', hz']
  have h1 : ∀ᵐ x ∂P, ∀ q, GoodDisk b.U (DD q) (ww q) →
      StaysIn (ww q) (DD q).inside (diskLine (DD q) k θ (ww q) (h x)) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : GoodDisk b.U (DD q) (ww q)
    · filter_upwards [ae_disk_inside hk hfit hh θ (DD q) hq.1 hq.2.2] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h => (hq h).elim
  have h2 : ∀ᵐ x ∂P, ∀ q q', GoodDisk b.U (DD q) (ww q) → GoodDisk b.U (DD q') (ww q') →
      Stretches (ww q) (ww q') (diskLine (DD q) k θ (ww q) (h x))
        (diskLine (DD q') k θ (ww q') (h x)) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases hq : GoodDisk b.U (DD q) (ww q) ∧ GoodDisk b.U (DD q') (ww q')
    · filter_upwards [disk_lines_stretches hk hfit hh θ (DD q) (DD q') hq.1.1 hq.2.1 hq.1.2.2
        hq.2.2.2] with x hx _ _
      exact hx
    · exact Eventually.of_forall fun x h h' => (hq ⟨h, h'⟩).elim
  filter_upwards [h1, h2] with x h1 h2 D w hD
  obtain ⟨q, qD, qw⟩ := code D w hD
  subst qD qw
  refine ⟨h1 q hD, fun D' w' hD' => ?_⟩
  obtain ⟨q', qD', qw'⟩ := code D' w' hD'
  subst qD' qw'
  exact h2 q q' hD hD'

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

omit [MeasurableSpace Ω] in
/-- The flow line of a travel disk read from the field of the run is the one read from `h`. -/
theorem graph_read {r : SurveyRun d m Ω} {x : Ω} {k : ℝ} (hp : d.p = sd k) (θ : ℝ)
    {D : TravelDisk} (w : ℂ) (h1 : 0 < D.r) (h4 : insideCompactly D.outer d.b.U) :
    D.graph d.p.q w (reduceField (Seed.flow d.p.q 0 0).r
      (moveField (around D.collar w) w (θ * d.p.σ) (r.field x))) = diskLine D k θ w (r.h x) := by
  have hcU : ∀ u ∈ points (around D.collar w), u + w ∈ points d.b.U := fun u hu => by
    have h5 : u + w ∈ Metric.ball D.z (2 * D.r) := interior_subset (N28_2Fin.around_maps u hu)
    refine h4.2 (subset_closure ?_)
    exact mem_interior_iff_mem_nhds.2 (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith) h5))
  have h5 : moveField (around D.collar w) w (θ * d.p.σ) (r.field x) =
      shift (moveField (around D.collar w) w (θ * d.p.σ) (r.h x))
        (((-r.origin x : ℤ) : ℝ) * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N28_2Fin.moveField_apply hcU, N25_2Pin.shift_apply, N28_2Fin.moveField_apply hcU,
      field_shift, N25_2Pin.shift_apply, N28_2Fin.mass_bk, ← show d.p.r = (sd k).r from
      congrArg Seed.r hp]
    ring
  unfold diskLine
  rw [h5, hp]
  exact congrArg (fun q => D.graph k w q) (reduce_shift (sd k).r _ _)

/-- `followsPast` for a ray in place of the line: it runs along the flow line of a travel disk. -/
theorem past_read {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s t v k : ℝ} {Y : Ray}
    (hp : d.p = sd k) (hY : Rg d.p (around d.b.U (d.z i)) Y)
    (lt : Ray.live (around d.b.U (d.z i)) Y t)
    (hfield : (withRay r i Y).field x = r.field x) (h : followsPast (withRay r i Y) x i s v) :
    ∃ (D : TravelDisk) (w : ℂ), GoodDisk d.b.U D w ∧
      ReadAt (Ray.atClock (around d.b.U (d.z i)) Y t).η (d.z i)
        (diskLine D k (d.θ i) w (r.h x)) w t v := by
  obtain ⟨D, w, a, b, c, c', h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13, hJ⟩ := h
  have lb := (h10 b ⟨(h8.trans h9).le, le_rfl⟩).1
  rw [withRay_line] at lb
  rw [withRay_line] at hJ
  simp only [] at hJ
  rw [hfield, graph_read hp (d.θ i) w h1 h4] at hJ
  exact ⟨D, w, ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, read_ray hY h8 h9 lb lt h11 h12 h13 hJ⟩

omit [MeasurableSpace Ω] in
/-- **Two rays which share readings near the tip are linked.** -/
theorem linked_of_reading {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s t t₁ k : ℝ} {Y : Ray}
    (hp : d.p = sd k) (hX : Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hY : Rg d.p (around d.b.U (d.z i)) Y) (st : s < t) (st₁ : s < t₁)
    (lY : Ray.live (around d.b.U (d.z i)) Y t)
    (lX : Ray.live (around d.b.U (d.z i)) (r.γ x i) t₁)
    (hx : ∀ (D : TravelDisk) (w : ℂ), GoodDisk d.b.U D w →
      StaysIn w D.inside (diskLine D k (d.θ i) w (r.h x)) ∧
      ∀ (D' : TravelDisk) (w' : ℂ), GoodDisk d.b.U D' w' →
        Stretches w w' (diskLine D k (d.θ i) w (r.h x)) (diskLine D' k (d.θ i) w' (r.h x)))
    (heights : SharesReading r x i s Y)
    (readY : ∀ v, s < v → v < t → ∃ (D : TravelDisk) (w : ℂ), GoodDisk d.b.U D w ∧
      ReadAt (Ray.atClock (around d.b.U (d.z i)) Y t).η (d.z i)
        (diskLine D k (d.θ i) w (r.h x)) w t v)
    (readX : ∀ v, s < v → v < t₁ → ∃ (D : TravelDisk) (w : ℂ), GoodDisk d.b.U D w ∧
      ReadAt (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t₁).η (d.z i)
        (diskLine D k (d.θ i) w (r.h x)) w t₁ v) :
    Linked (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t₁).η
      (Ray.atClock (around d.b.U (d.z i)) Y t).η s t t₁ := by
  intro ε hε
  obtain ⟨D, w, a, b, a', b', c₁, c₂, c₁', c₂', h1, h2, h3, h4, hball, h5, h6, sa, ab, hb, sa',
    ab', hb', k1, k2, g1, g2, g3, g4, g5, g6, J, J'⟩ :=
    heights (min ε (min (t - s) (t₁ - s))) (lt_min hε (lt_min (by linarith) (by linarith)))
  have d1 := min_le_left ε (min (t - s) (t₁ - s))
  have d2 := (min_le_right ε (min (t - s) (t₁ - s))).trans (min_le_left _ _)
  have d3 := (min_le_right ε (min (t - s) (t₁ - s))).trans (min_le_right _ _)
  have bt : b ≤ t := by linarith
  have bt' : b' ≤ t₁ := by linarith
  rw [graph_read hp (d.θ i) w h1 h4] at J J'
  have hG : GoodDisk d.b.U D w := ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
  obtain ⟨stay, hS⟩ := hx D w hG
  obtain ⟨e, -, T, -, A, -, hA, -, eA, -, sA, -, -⟩ := hS D w hG
  have lb := (k1 b ⟨ab.le, le_rfl⟩).1
  have lb' := (k2 b' ⟨ab'.le, le_rfl⟩).1
  obtain ⟨cY, mY⟩ := ray_chart hY lb a
  obtain ⟨cX, mX⟩ := ray_chart hX lb' a'
  obtain ⟨φ, u₀, u₁, uT, hφ⟩ := chart_of sA hA eA ab cY mY g1 g2 g3 J
  obtain ⟨χ, v₀, v₁, vT, hχ⟩ := chart_of sA hA eA ab' cX mX g4 g5 g6 J'
  have hφ' := clk2_sub (f₀ := (Ray.atClock (around d.b.U (d.z i)) Y t).η) hφ fun y hy =>
    clock_eq hY hy.2 (hy.2.trans bt) lb lY
  have hχ' := clk2_sub (f₀ := (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t₁).η) hχ fun y hy =>
    clock_eq hX hy.2 (hy.2.trans bt') lb' lX
  have hu := clk2_lt hφ ab
  have hv := clk2_lt hχ ab'
  have cα : Continuous fun y => A.pos y - d.z i := hA.cont.sub continuous_const
  have MT : max u₁ v₁ < T := max_lt uT vT
  have self : ∀ u, u < max u₁ v₁ → ReadAt (fun y => A.pos y - d.z i) (d.z i)
      (diskLine D k (d.θ i) w (r.h x)) w (max u₁ v₁) u := fun u hu =>
    read_self hA eA sA (d.z i) _ (hu.trans MT)
  refine ⟨fun y => A.pos y - d.z i, a, b, a', b', u₀, u₁, v₀, v₁, min u₀ v₀, max u₁ v₁, cα,
    fun p q h1 h2 h3 hc => (arcsTo_of_tame hA T).moves MT.le p q h1 h2 h3 fun y hy =>
      sub_left_injective (hc y hy),
    sa, ab, by linarith, sa', ab', by linarith, min_le_left _ _, hu, le_max_left _ _,
    min_le_right _ _, hv, le_max_right _ _,
    (hφ'.piece (ray_chart hY lY s).1 cα ab).symm, (hχ'.piece (ray_chart hX lX s).1 cα ab').symm,
    fun u hu' => ?_, fun u v _ h2 h3 h4 => ?_, fun u v _ h2 h3 h4 => ?_⟩
  · have hin : e.η u + w ∈ points D.inside := stay.all sA (hu'.2.trans_lt MT)
    have hi : points D.inside = Metric.ball D.z D.r := Metric.isOpen_ball.interior_eq
    have ho : points D.outer = Metric.ball D.z (3 * D.r) := Metric.isOpen_ball.interior_eq
    have hout : e.η u + w ∈ points D.outer := by
      rw [ho]; rw [hi] at hin
      exact Metric.ball_subset_ball (by linarith) hin
    have h7 : dist (e.η u + w) (r.position x i s) < ε :=
      (Metric.mem_ball.1 (hball hout).2).trans_le d1
    have h8 : r.position x i s
        = (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t₁).η s + d.z i :=
      congrArg (· + d.z i) (clock_eq hX le_rfl st₁.le (lX.imp fun _ => st₁.le.trans) lX)
    have h9 : A.pos u = e.η u + w := by rw [eA]; rfl
    show dist (A.pos u - d.z i) _ < ε
    rw [h9]
    rw [h8] at h7
    rwa [← dist_add_right _ _ (d.z i), sub_add_cancel]
  · obtain ⟨D', w', hG', hr⟩ := readY v h3 h4
    exact helperFollow_of_read (self u h2) hr (hS D' w' hG')
  · obtain ⟨D', w', hG', hr⟩ := readX v h3 h4
    exact helperFollow_of_read (self u h2) hr (hS D' w' hG')

/-- **No second flow line from the tip**: a ray which shares readings with the line near the tip and
runs along flow lines of travel disks at every time is the line, up to the end of either. -/
theorem touch_same_whole {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s t t₁ k : ℝ} {Y : Ray}
    (hp : d.p = sd k)
    (hx : ∀ (D : TravelDisk) (w : ℂ), GoodDisk d.b.U D w →
      StaysIn w D.inside (diskLine D k (d.θ i) w (r.h x)) ∧
      ∀ (D' : TravelDisk) (w' : ℂ), GoodDisk d.b.U D' w' →
        Stretches w w' (diskLine D k (d.θ i) w (r.h x)) (diskLine D' k (d.θ i) w' (r.h x)))
    (hY : FlowFromTouch r x i s t Y) (hX : FlowFromTouch r x i s t₁ (r.γ x i)) :
    SameUpTo (fun u => (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) u).portion s u)
      (fun u => (Ray.atClock (around d.b.U (d.z i)) Y u).portion s u) s t₁ t := by
  have st := hY.lt
  have st₁ := hX.lt
  have lY : Ray.live (around d.b.U (d.z i)) Y t := (hY.free t ⟨st.le, le_rfl⟩).1
  have lX : Ray.live (around d.b.U (d.z i)) (r.γ x i) t₁ := (hX.free t₁ ⟨st₁.le, le_rfl⟩).1
  have readY := fun v (h1 : s < v) (h2 : v < t) =>
    past_read hp hY.regular lY hY.field (hY.touch v h1 h2)
  have readX := fun v (h1 : s < v) (h2 : v < t₁) =>
    past_read hp hX.regular lX hX.field (hX.touch v h1 h2)
  obtain ⟨cX, mX⟩ := ray_chart hX.regular lX s
  obtain ⟨cY, mY⟩ := ray_chart hY.regular lY s
  have follow : ∀ u v, s < u → u < t₁ → s < v → v < t →
      HelperFollow (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t₁).η
        (Ray.atClock (around d.b.U (d.z i)) Y t).η t t₁ u v := fun u v h1 h2 h3 h4 => by
    obtain ⟨D, w, hG, hr⟩ := readX u h1 h2
    obtain ⟨D', w', hG', hr'⟩ := readY v h3 h4
    exact helperFollow_of_read hr hr' ((hx D w hG).2 D' w' hG')
  have e0 : (Ray.atClock (around d.b.U (d.z i)) Y t).η s
      = (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) t₁).η s := by
    rw [past_eq hY.regular st.le lY, past_eq hX.regular st₁.le lX, hY.past s le_rfl]
  have link := linked_of_reading hp hX.regular hY.regular st st₁ lY lX hx hY.heights readY readX
  obtain ⟨g, hg, g', hg', e⟩ :=
    common_start_of_linked cX cY st st₁ mX mY e0 link follow (lt_min st st₁)
  obtain ⟨u, hu, v, hv, e', h⟩ := path_same_from cX cY st st₁ mX mY
    ⟨g', ⟨hg'.1, hg'.2.le.trans (min_le_right _ _)⟩, g, ⟨hg.1, hg.2.le.trans (min_le_left _ _)⟩,
      e.symm⟩ follow
  have pX := clock_piece hX.regular hu.1.le hu.2 lX
  have pY := clock_piece hY.regular hv.1.le hv.2 lY
  rcases h with rfl | rfl
  · exact Or.inr ⟨v, hv, pY.trans (e'.symm.trans pX.symm)⟩
  · exact Or.inl ⟨u, hu, pX.trans (e'.trans pY.symm)⟩

/-- **`InteriorDoubleOnly`**, if the line itself is such a flow line from its tip. -/
theorem interiorDoubleOnly_of_touch
    (line : ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
      (r : SurveyRun d m Ω), r.legal P → d.ordinary →
      ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → ∀ t, s < t →
        (∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
          r.position x i v ∉ pastOff r x i s) → FlowFromTouch r x i s t (r.γ x i)) :
    InteriorDoubleOnly := by
  intro n m Ω _ d P r hl ho
  obtain ⟨k, hp⟩ : ∃ k, d.p = sd k := ⟨_, ho⟩
  have hs := hl.1
  have hk : flowing k := by
    have h1 := hs.1
    have h2 := hs.2.1
    rw [hp] at h1 h2
    exact ⟨h1.1, h2⟩
  have hf := hs.2.2.2
  have hdisk := ae_all_iff.2 fun i : Fin n =>
    ae_disk_lines hk (hp ▸ hf.1 : d.b.fits (sd k)) hf.2.2.1 (d.θ i)
  filter_upwards [hdisk, line n m Ω d P r hl ho] with x hx h1 i s hs
  dsimp only
  have same : ∀ (Y : Ray) (t t₁ : ℝ), FlowFromTouch r x i s t Y → s < t₁ →
      (∀ v ∈ Icc s t₁, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
        r.position x i v ∉ pastOff r x i s) →
      SameUpTo (fun u => (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) u).portion s u)
        (fun u => (Ray.atClock (around d.b.U (d.z i)) Y u).portion s u) s t₁ t :=
    fun Y t t₁ hY st₁ free => touch_same_whole hp (hx i) hY (h1 i s hs t₁ st₁ free)
  refine ⟨h1 i s hs, same, ?_⟩
  rintro Y τ τ' w w' ⟨hsτ, hB, limB, endB⟩ ⟨hsτ', hC, limC, endC⟩ hall
  obtain ⟨t₀, ht₀⟩ := exists_between hsτ'
  have hY := (hall t₀ ht₀).regular
  obtain ⟨t₂, ht₂⟩ := exists_between hsτ
  have hX := (h1 i s hs t₂ ht₂.1 fun v hv => hB v ⟨hv.1, hv.2.trans_lt ht₂.2⟩).regular
  have hin : ∀ {Z : Ray}, Rg d.p (around d.b.U (d.z i)) Z → ∀ v,
      Ray.live (around d.b.U (d.z i)) Z v → Ray.atPoint d.b.U (d.z i) Z v ∈ points d.b.U :=
    fun hZ v hv => mem_around.1 ((N28_2Fin.walks_of_rg hZ).inside_at hv le_rfl)
  have hout : ∀ {v : ℂ}, (v ∈ pastOff r x i s ∨ v ∉ points d.b.U) →
      v ∉ points d.b.U \ pastOff r x i s :=
    fun h h' => h.elim h'.2 fun h => h h'.1
  exact curves_to_contact (B := Ray.atPoint d.b.U (d.z i) (r.γ x i))
    (C := Ray.atPoint d.b.U (d.z i) Y) (G := points d.b.U \ pastOff r x i s) hsτ hsτ'
    (fun u hu => atPoint_continuousOn hX (hB u ⟨hu.1.le, hu.2⟩).1)
    (fun u hu => atPoint_continuousOn hY (hC u ⟨hu.1.le, hu.2⟩).1)
    (fun v hv => ⟨hin hX v (hB v hv).1, (hB v hv).2⟩)
    (fun v hv => ⟨hin hY v (hC v hv).1, (hC v hv).2⟩) limB limC (hout endB) (hout endC)
    (fun a _ b _ h => portion_ends hX hY h) fun a ha b hb =>
      same Y b a (hall b hb) ha.1 fun v hv => hB v ⟨hv.1, hv.2.trans_lt ha.2⟩

end IGBlueprint.PrintedIV.P18
