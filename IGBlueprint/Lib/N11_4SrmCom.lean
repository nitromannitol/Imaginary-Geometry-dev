import IGBlueprint.Lib.N11_4SrbRoot
import IGBlueprint.Lib.N11_4WlkFlk
import IGBlueprint.Lib.N11_4SqmDefs

/-! # Node 11.4, the middle of a walk: the piece of a bank between its last `v` and a level

For both ends. `F` is a path from the end `e`, `zm e d ∘ F` the same path in the coordinates of the shields.
`slab_of`, `late_run`: from the times of `F` to those of the curve. `first_hit`: the first visit of a level.
`Pc`: the times of a path which uses a label; `pc_of`: they exist. `pc_key`: the piece read from the key. `pc_rec`: it is the same piece of the record. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Srm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_cont dir_inj dir_ends mem_I meets' zcont zinj zoom_outward level_closed)
open IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff level_near)

local notation "I" => unitInterval

variable {A : ArcLabel} {e : End} {c : Curve} {g : PairOfCuts} {F H : ℝ → Sph} {K : Set Curve} {N C : Set Sph}
  {σ σ' τ η θ d t L n κ ℓ : ℝ} {m : Bool}

/-! ### The clock -/

theorem seg_one (H : ℝ → Sph) : seg H 0 1 = Curve.ofFun H := by
  unfold seg; congr 1; funext x; congr 1; ring

/-- **A slab from the times of the path.** What holds up to `τ` holds on the curve up to the end of the piece. -/
theorem slab_of (cH : ContinuousOn H I) (iH : InjOn H I) (h0 : 0 < θ) (h1 : θ < τ) (h2 : τ < 1) (hN : ∀ u ∈ Icc 0 θ, H u ∈ N)
    (hC : ∀ u ∈ Icc τ 1, H u ∈ C) : ∃ a b, N11_4Sqm.Slab N C (seg H 0 1) (seg H θ τ) a b ∧
      ∀ Z : Set Sph, (∀ u ∈ Ico 0 τ, H u ∈ Z) → ∀ r ∈ Ico 0 b, (seg H 0 1).run r ∈ Z := by
  rw [seg_one]
  obtain ⟨φ, f1, f2, f3, f4, f5, f6, f7⟩ := N11_1FinFin.clock_exists cH
  have θI : θ ∈ I := ⟨h0.le, (h1.trans h2).le⟩
  have τI : τ ∈ I := ⟨(h0.trans h1).le, h2.le⟩
  have sm : ∀ a ∈ I, ∀ b ∈ I, a < b → φ a < φ b := fun a ha b hb hab =>
    lt_of_le_of_ne (f1 ha hb hab.le) fun h => hab.ne (iH ha hb (by rw [← f7 a ha, ← f7 b hb, h]))
  have a1 := sm 0 I0 θ θI h0
  have a2 := sm θ θI τ τI h1
  have a3 := sm τ τI 1 I1 h2
  rw [f4] at a1; rw [f5] at a3
  refine ⟨φ θ, φ τ, ⟨a1, a2, a3, (part_seg f1 f2 f3 f7 θI τI).symm, fun r hr => ?_, fun r hr => ?_⟩, fun Z hZ r hr => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := f6 r ⟨hr.1, hr.2.trans (f3 θI).2⟩
    rw [f7 s hs]
    exact hN s ⟨hs.1, not_lt.1 fun h => (sm θ θI s hs h).not_ge hr.2⟩
  · obtain ⟨s, hs, rfl⟩ := f6 r ⟨(f3 τI).1.trans hr.1, hr.2⟩
    rw [f7 s hs]
    exact hC s ⟨not_lt.1 fun h => (sm s hs τ τI h).not_ge hr.1, hs.2⟩
  · obtain ⟨s, hs, rfl⟩ := f6 r ⟨hr.1, hr.2.le.trans (f3 τI).2⟩
    rw [f7 s hs]
    exact hZ s ⟨hs.1, not_le.1 fun h => (f1 τI hs h).not_gt hr.2⟩

theorem late_run {Z Z' : Set Sph} (cH : ContinuousOn H I) (h : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → H u ∉ Z → H v ∉ Z') :
    ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (seg H 0 1).run u ∉ Z → (seg H 0 1).run v ∉ Z' := by
  rw [seg_one]
  obtain ⟨φ, f1, -, f3, -, -, f6, f7⟩ := N11_1FinFin.clock_exists cH
  intro u hu v hv huv
  obtain ⟨a, ha, rfl⟩ := f6 u hu
  rcases huv.eq_or_lt with h1 | h1
  · rw [← h1, f7 a ha]; exact h a ha a ha le_rfl
  · obtain ⟨b, hb, rfl⟩ := f6 v hv
    rw [f7 a ha, f7 b hb]
    exact h a ha b hb (not_lt.1 fun h2 => (f1 hb ha h2.le).not_gt h1)

/-! ### Levels -/

/-- **The first visit of a level.** -/
theorem first_hit (cH : ContinuousOn H I) (h0 : H 0 = tip e) (hη : η ∈ I) (hn : H η ∉ e.near ℓ) :
    ∃ x ∈ Icc 0 η, H x ∈ extendedLevel e ℓ ∧ ∀ u ∈ Ico 0 x, H u ∈ e.near ℓ := by
  obtain ⟨x, hx, a1, a2, -⟩ := seg_through cH I0 I1 (level_closed e ℓ)
  simp only [sub_zero, one_mul, zero_add] at a1 a2
  obtain ⟨w, hw, hwl⟩ := meets' cH h0 hη hn
  have hwI : w ∈ I := mem_I I0 hη hw
  have xw : x ≤ w := not_lt.1 fun k => a1 w hwI k hwl
  refine ⟨x, ⟨hx.1, xw.trans hw.2⟩, ?_, fun u hu => ?_⟩
  · rcases hx.2.lt_or_eq with k | k
    · exact a2 k
    · rw [show x = w from le_antisymm xw (by rw [k]; exact hwI.2)]; exact hwl
  · by_contra k
    have uI : u ∈ I := ⟨hu.1, hu.2.le.trans hx.2⟩
    obtain ⟨v, hv, hvl⟩ := meets' cH h0 uI k
    exact a1 v (mem_I I0 uI hv) (hv.2.trans_lt hu.2) hvl

/-- The piece of a path up to its first visit of a level. -/
theorem through_level (cH : ContinuousOn H I) (hθ : θ ∈ I) (hη : η ∈ I) (h1 : τ ∈ Icc θ η) (hl : H τ ∈ extendedLevel e ℓ)
    (hn : ∀ u ∈ Ico 0 τ, H u ∈ e.near ℓ) : (seg H θ η).through (extendedLevel e ℓ) = seg H θ τ :=
  hit_up cH hθ hη h1 (level_closed e ℓ) (fun u hu _ k => not_level (hn u ⟨hu.1, k⟩)) hl

theorem zm_tip (e : End) (h : ℝ) : zm e h (tip e) = tip e := by
  cases e
  · exact N12_2Fin.dl_zero _
  · exact N12_2Fin.dl_pole _

theorem zm_back (e : End) (h : ℝ) (q : Sph) : dilation (Real.exp (e.sign * h)) (zm e h q) = q := zm_inj e h (zm_dil e h _)

theorem pth_dir (e : End) (h : ℝ) (c : Curve) : pth e h c.run = fun u => zm e h (dir true e c.run u) := by cases e <;> rfl

/-! ### A path which uses a label -/

/-- **The times of a path `F` which uses a label at the height `d + t`.** `σ` is its last `v`; `τ` its first visit of the level `-κ` in the coordinates over `d`;
up to `η` it is an arc of the family `K`. -/
structure Pc (A : ArcLabel) (e : End) (L : ℝ) (K : Set Curve) (F : ℝ → Sph) (d t κ : ℝ) (σ τ η : ℝ) : Prop where
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  σ0 : 0 < σ
  στ : σ < τ
  τη : τ ≤ η
  η1 : η ≤ 1
  τ1 : τ < 1
  toV : A.B.toV (seg (fun u => zm e (d + t) (F u)) 0 1) = seg (fun u => zm e (d + t) (F u)) 0 σ
  las : Las e (A.gate e (d + t)) F σ
  level : zm e d (F τ) ∈ extendedLevel e (-κ)
  near : ∀ u ∈ Ico 0 τ, zm e d (F u) ∈ e.near (-κ)
  key : (zoomEnd e (-t) (A.B.fromV (zoomEnd e t ((zoomEnd e d (seg F 0 1)).through (extendedLevel e (-(20 * L))))))).through (extendedLevel e (-κ)) =
    seg (fun u => zm e d (F u)) σ τ
  arc : seg (fun u => zm e (d + t) (F u)) σ η ∈ K
  late : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → zm e (d + t) (F u) ∉ e.near (-(8 * L)) → zm e (d + t) (F v) ∉ e.near (-(6 * L))

theorem shift_near : zm e (d + t) (F θ) ∈ e.near ℓ ↔ zm e d (F θ) ∈ e.near (t + ℓ) := by
  rw [← zm_add]; exact zoom_mem_near e t ℓ _

/-- **The times exist.** -/
theorem pc_of (v : A.valid e L n m) (hL : 0 < L) (hs : c.Simple) (hh : halfChord c) (hu : A.fits e (d + t) false c)
    {n' : ℝ} (hT : Through A.broad e L n') (hK : ∀ y ∈ K, Staged e L y)
    (hc : startIn K e (20 * L) (15 * L) (centralPart A e (zoomEnd e (d + t) c)))
    (ht : -L ≤ t) (ht' : t ≤ 0) (hκ : 2 * L ≤ κ) (hκ' : κ < 20 * L) (hd : 20 * L ≤ d) :
    ∃ σ τ η, Pc A e L K (dir true e c.run) d t κ σ τ η := by
  have cr := N11_3Fin.run_cont c
  set F := dir true e c.run with hF
  have cF : ContinuousOn F I := dir_cont cr
  have iF : InjOn F I := dir_inj hs
  have cd := zcont e d cF
  have ct := zcont e (d + t) cF
  obtain ⟨F0, F1⟩ := dir_ends (i := true) (e := e) cr (seg_run c) hh
  have H0 : zm e d (F 0) = tip e := by rw [show F 0 = tip e from F0, zm_tip]
  have H1 : ∀ r, zm e d (F 1) ∉ e.near r := fun r k => F1 _ ((zoom_mem_near e d r _).1 k)
  have ho : ∀ q, zm e d q ∈ e.near (-(2 * L)) → zm e d q ∈ e.near (-κ) := fun q hq => N10_9Fin.near_mono (by linarith) hq
  obtain ⟨σ, T, h1, h2, h3, h4, h5, h6, h7⟩ := use_times v hL hs hh hu
  have σI := mem_I I0 h2 h1
  have h7' : ∀ u ∈ Icc 0 T, zm e d (F u) ∈ e.near (-(2 * L)) := fun u hu =>
    N10_9Fin.near_mono (by linarith) (shift_near.1 (h7 u hu))
  have lσ : Las e (A.gate e (d + t)) F σ := use_las (by linarith) h1 h2 h3 h6 h7
  -- the first visit of the level
  obtain ⟨τ, hτ, τl, τn⟩ := first_hit (ℓ := -κ) cd H0 I1 (H1 _)
  have τI : τ ∈ I := hτ
  have Tτ : T < τ := not_le.1 fun k => not_level (ho _ (h7' τ ⟨τI.1, k⟩)) τl
  have στ : σ < τ := h1.2.trans_lt Tτ
  have τ1 : τ < 1 := lt_of_le_of_ne τI.2 fun k => H1 (-κ - 1) (by rw [← k]; exact level_near (by linarith) τl)
  obtain ⟨b1, b2, -, b4⟩ := box_times v.1 ct h1 h2 h3 h4 h5 h6
  -- the arc of the family
  have ez : e.outward (zoomEnd e (d + t) c) = seg (fun u => zm e (d + t) (F u)) 0 1 := N11_4Sdj.out_zoom cF (out_run e c)
  have hc' := hc
  unfold centralPart at hc'
  rw [ez, b4] at hc'
  obtain ⟨r, hr, k1, k2, -⟩ := (N11_4Arr.seg_startIn ct σI I1 K e _ _).1 hc'
  have ηI : σ + (1 - σ) * r ∈ I := mid_mem σI I1 hr
  have τη : τ ≤ σ + (1 - σ) * r := not_lt.1 fun k => k2 (shift_near.2 (N10_9Fin.near_mono (by linarith) (τn _ ⟨ηI.1, k⟩)))
  -- the key
  obtain ⟨x, hx, xl, xn⟩ := first_hit (ℓ := -(20 * L)) cd H0 I1 (H1 _)
  have τx : τ ≤ x := not_lt.1 fun k => not_level (N10_9Fin.near_mono (by linarith) (τn x ⟨hx.1, k⟩)) xl
  have fk := from_key (F := F) (T := T) (σ := σ) (d := d) (t := t) (ℓ := -(20 * L)) (η := 1) v.1 cF F0 h1 h2 h3 h4 h5 h6
    (fun u hu => N10_9Fin.near_mono (by linarith) (h7' u hu)) ⟨σI.2, le_rfl⟩ (H1 _)
  obtain ⟨s, T', P⟩ := N11_4Wlk.flankPath_of hL v.1 hT hK hh hs hu hc
  have la := P.late
  rw [pth_dir] at la
  refine ⟨σ, τ, _, cF, iF, fun u hu => ?_, ?_, στ, τη, ηI.2, τ1, b2, lσ, τl, τn, ?_, k1, la⟩
  · refine hh.2.2 ?_
    rw [← N12_2Fin.out_trace e, out_run e c]
    exact (seg_mem cF I0 I1 zero_le_one).2 ⟨u, hu, rfl⟩
  · exact start_pos (N11_4.half_zoom hh _ _) ct ez v.1 σI.1 h3
  · rw [fk, zoom_seg e d cF σI I1, through_level cd σI I1 ⟨στ.le.trans τx, hx.2⟩ xl xn]
    exact through_level cd σI hx ⟨στ.le, τx⟩ τl τn

/-- **The piece of the record**: the record of a path, drawn away from the end, has the same piece. -/
theorem pc_rec (P : Pc A e L K (dir true e c.run) d t κ σ τ η) (hs : c.Simple) (hd : κ ≤ d) (hg : ∀ e, IsClosed (g e)) (he : g e = A.gate e (d + t))
    (h' : Las (oth e) (g (oth e)) (dir true (oth e) c.run) σ') :
    seg (fun u => zm e d (dir true e c.run u)) σ τ =
        (zoomEnd e d (e.outward (N14_1.centralRecordRead g c))).through (extendedLevel e (-κ)) ∧
      dilation (Real.exp (e.sign * d)) '' (seg (fun u => zm e d (dir true e c.run u)) σ τ).trace ⊆ (N14_1.centralRecordRead g c).trace := by
  have cd := zcont e d P.cont
  have l : Las e (g e) (dir true e c.run) σ := he ▸ P.las
  have ηI : 1 - σ' ∈ I := flip_mem h'.mem
  have τI : τ ∈ I := ⟨P.σ0.le.trans P.στ.le, P.τ1.le⟩
  have τη : τ ≤ 1 - σ' := not_lt.1 fun k => by
    have k1 := (zoom_mem_near e d _ _).1 (P.near _ ⟨ηI.1, k⟩)
    rw [dir_flip] at k1
    exact not_both (N10_9Fin.near_mono (by linarith) k1) (h'.near σ' ⟨h'.mem.1, le_rfl⟩)
  have r := rec_out hs hg l h'
  constructor
  · rw [r, zoom_seg e d P.cont l.mem ηI, through_level cd l.mem ηI ⟨P.στ.le, τη⟩ P.level P.near]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (seg_mem cd l.mem τI P.στ.le).1 hq
    rw [zm_back, ← N12_2Fin.out_trace e, r]
    exact (seg_mem P.cont l.mem ηI (P.στ.le.trans τη)).2 ⟨u, ⟨hu.1, hu.2.trans τη⟩, rfl⟩

end IGBlueprint.Lib.N11_4Srm
