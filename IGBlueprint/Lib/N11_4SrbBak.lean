import IGBlueprint.Lib.N11_4SqgA
import IGBlueprint.Lib.N11_4SdcDep
import IGBlueprint.Lib.N11_4SdpSet
import IGBlueprint.Lib.N11_4SdcMat
import IGBlueprint.Lib.N14_1FinTrcMea

/-! # Node 11.4, the middle of a walk, `KeyStepA`: the arc after the last `v` is the beginning of the record

`Las e Z F σ`: `σ` is the last time in the cut `Z` of a path from the end `e`, and up to then the path stays on its side of the level `0`.
`rec_out`: between two such cuts lies the record. `use_times`: the times of a path which uses a label. `back_key`: the part of the key after its last
visit of `v` is what the key would be for the record in place of the path. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Srb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_A dir_B dir_cont dir_inj out_chord dir_ends mem_I between_seg read_cut seg_flip meets' zcont zoom_outward)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff)

local notation "I" => unitInterval

variable {A : ArcLabel} {e : End} {c : Curve} {g : PairOfCuts} {F : ℝ → Sph} {σ σ' τ T h d t L n : ℝ} {m : Bool}

/-! ### Zooms -/

theorem zm_add (e : End) (d t : ℝ) (q : Sph) : zm e t (zm e d q) = zm e (d + t) q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((Real.exp (-(e.sign * t)) : ℂ) * ((Real.exp (-(e.sign * d)) : ℂ) * z)) = pt ((Real.exp (-(e.sign * (d + t))) : ℂ) * z)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 4; ring_nf

theorem zoom_zero (e : End) (c : Curve) : zoomEnd e 0 c = c := by
  have h : zoomEnd e 0 c = seg (fun u => zm e 0 (c.run u)) 0 1 := N11_4Rdj.Times.zoom_run e 0 c
  have e1 : (fun u => zm e 0 (c.run u)) = c.run := by
    funext u
    show dilation (Real.exp (-(e.sign * 0))) (c.run u) = c.run u
    rw [mul_zero, neg_zero, Real.exp_zero]
    induction c.run u using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]
  rw [h, e1]; exact (seg_run c).symm

theorem moved_eq (e : End) (t : ℝ) (c : Curve) : movedTo e t c = zoomEnd e (-t) c := by
  show c.map (dilation (Real.exp (e.sign * t))) = c.map (dilation (Real.exp (-(e.sign * -t))))
  rw [mul_neg, neg_neg]

theorem not_level {ℓ : ℝ} {q : Sph} (h : q ∈ e.near ℓ) : q ∉ extendedLevel e ℓ := fun hl => by
  obtain ⟨b1, b2, b3⟩ := level_iff.1 hl
  rcases near_iff.1 h with h1 | ⟨-, -, h1⟩
  · cases e
    · exact b1 h1
    · exact b2 h1
  · exact absurd b3 h1.ne'

theorem not_both {q : Sph} (h : q ∈ e.near 0) (h' : q ∈ (oth e).near 0) : False := by
  have := N11_4Sdc.near_apart e 0
  rw [neg_zero] at this
  exact disjoint_left.1 this h h'

/-! ### The record between two cuts -/

/-- `σ` is the last time in `Z` of the path `F` from the end `e`; up to then the path is on the side of `e`. -/
structure Las (e : End) (Z : Set Sph) (F : ℝ → Sph) (σ : ℝ) : Prop where
  mem : σ ∈ I
  hit : F σ ∈ Z
  off : ∀ u ∈ I, σ < u → F u ∉ Z
  near : ∀ u ∈ Icc 0 σ, F u ∈ e.near 0

theorem dir_flip (e : End) (F : ℝ → Sph) (u : ℝ) : dir true e F (1 - u) = dir true (oth e) F u := congrFun (N11_4Sdj.dir_oth true e F) u

theorem las_le (h : Las e (g e) (dir true e c.run) σ) (h' : Las (oth e) (g (oth e)) (dir true (oth e) c.run) σ') : σ ≤ 1 - σ' := by
  by_contra hn
  have h1 := h.near (1 - σ') ⟨(flip_mem h'.mem).1, (not_le.1 hn).le⟩
  rw [dir_flip] at h1
  exact not_both h1 (h'.near σ' ⟨h'.mem.1, le_rfl⟩)

theorem out_run (e : End) (c : Curve) : e.outward c = seg (dir true e c.run) 0 1 := out_chord (i := true) (N11_3Fin.run_cont c) (seg_run c)

theorem rec_seg (hs : c.Simple) (hg : ∀ e, IsClosed (g e)) (h : Las .bottom (g .bottom) (dir true .bottom c.run) σ)
    (h' : Las .top (g .top) (dir true .top c.run) σ') : N14_1.centralRecordRead g c = seg c.run σ (1 - σ') := by
  have cr := N11_3Fin.run_cont c
  have e1 := read_cut hs (dir_cont (i := true) (e := .bottom) cr) (out_run _ c) h.mem (hg _) h.hit h.off
  have e2 := read_cut hs (dir_cont (i := true) (e := .top) cr) (out_run _ c) h'.mem (hg _) h'.hit h'.off
  unfold N14_1.centralRecordRead
  rw [e1, e2, (seg_ends (dir_cont cr) I0 h.mem).2, (seg_ends (dir_cont cr) I0 h'.mem).2]
  have b := between_seg cr hs h.mem (flip_mem h'.mem)
  rwa [← seg_run c] at b

/-- **The record**, drawn away from the end `e`, is the part between the two cuts. -/
theorem rec_out (hs : c.Simple) (hg : ∀ e, IsClosed (g e)) (h : Las e (g e) (dir true e c.run) σ)
    (h' : Las (oth e) (g (oth e)) (dir true (oth e) c.run) σ') :
    e.outward (N14_1.centralRecordRead g c) = seg (dir true e c.run) σ (1 - σ') := by
  have cr := N11_3Fin.run_cont c
  cases e
  · exact rec_seg hs hg h h'
  · show (N14_1.centralRecordRead g c).rev = _
    rw [rec_seg hs hg h' h, seg_rev cr h'.mem (flip_mem h.mem)]
    show _ = seg (fun u => c.run (1 - u)) σ (1 - σ')
    rw [seg_flip, sub_sub_cancel]

/-! ### A path which uses a label -/

/-- **The times**: the last `v`, the first `w`; up to then the path stays within `L` of the center of the box. -/
theorem use_times (v : A.valid e L n m) (hL : 0 < L) (hs : c.Simple) (hh : halfChord c) (hu : A.fits e h false c) :
    ∃ σ T, σ ∈ Icc 0 T ∧ T ∈ I ∧ zm e h (dir true e c.run σ) ∈ A.B.v ∧ zm e h (dir true e c.run T) ∈ A.B.w ∧
      (∀ u ∈ I, u < T → zm e h (dir true e c.run u) ∉ A.B.w) ∧ (∀ u ∈ I, σ < u → zm e h (dir true e c.run u) ∉ A.B.v) ∧
      ∀ u ∈ Icc 0 T, zm e h (dir true e c.run u) ∈ e.near (-L) := by
  have cF : ContinuousOn (dir true e c.run) I := dir_cont (N11_3Fin.run_cont c)
  have cz := zcont e h cF
  have hz : halfChord (zoomEnd e h c) := N6_5.halfChord_map_dilation hh (Real.exp_pos _)
  have hzs : (zoomEnd e h c).Simple := N11_4ProtectedStroke.simple_zoom e _ hs
  have ez : e.outward (zoomEnd e h c) = seg (fun u => zm e h (dir true e c.run u)) 0 1 := N11_4Sdj.out_zoom cF (out_run e c)
  have mg := (v.2.2.2.2.2.1 _ hz hzs hu).1
  obtain ⟨u1, -, -⟩ := hu
  rw [ez] at u1 mg
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times v.1 cz u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  refine ⟨s, T, a1, a2, a3, a4, a5, a6, fun u hu => ?_⟩
  rcases le_total u s with h1 | h1
  · rw [a7] at mg
    exact mg ((seg_mem cz I0 hsI hsI.1).2 ⟨u, ⟨hu.1, h1⟩, rfl⟩)
  · have h2 := u1.2.1.2.2.2.1
    have h3 := (box_times v.1 cz a1 a2 a3 a4 a5 a6).1
    rw [h3] at h2
    have h4 := h2 ((seg_mem cz hsI a2 a1.2).2 ⟨u, ⟨h1, hu.2⟩, rfl⟩)
    exact N11_4.band_near e (by linarith) (v.2.1 (image_mono (fun _ h => h.1.1) h4))

/-- The last `v` is the last time in the cut of the record. -/
theorem use_las (hd : L ≤ h) (h1 : σ ∈ Icc 0 T) (h2 : T ∈ I) (h3 : zm e h (F σ) ∈ A.B.v) (h4 : ∀ u ∈ I, σ < u → zm e h (F u) ∉ A.B.v)
    (h5 : ∀ u ∈ Icc 0 T, zm e h (F u) ∈ e.near (-L)) : Las e (A.gate e h) F σ :=
  ⟨mem_I I0 h2 h1, mem_gate.2 h3, fun u hu hs k => h4 u hu hs (mem_gate.1 k), fun u hu =>
    N10_9Fin.near_mono (by linarith) ((zoom_mem_near e h (-L) _).1 (h5 u ⟨hu.1, hu.2.trans h1.2⟩))⟩

/-- **What the key sees after the last `v`.** The key is read at the height `d`, the label at the height `d + t`. -/
theorem from_key {ℓ η : ℝ} {B : EndBox} (hB : B.valid) (hF : ContinuousOn F I) (h0 : F 0 = tip e) (h1 : σ ∈ Icc 0 T) (h2 : T ∈ I)
    (h3 : zm e (d + t) (F σ) ∈ B.v) (h4 : zm e (d + t) (F T) ∈ B.w) (h5 : ∀ u ∈ I, u < T → zm e (d + t) (F u) ∉ B.w)
    (h6 : ∀ u ∈ I, σ < u → zm e (d + t) (F u) ∉ B.v) (h7 : ∀ u ∈ Icc 0 T, zm e d (F u) ∈ e.near ℓ)
    (hη : η ∈ Icc σ 1) (h8 : zm e d (F η) ∉ e.near ℓ) :
    zoomEnd e (-t) (B.fromV (zoomEnd e t ((zoomEnd e d (seg F 0 1)).through (extendedLevel e ℓ)))) =
      (zoomEnd e d (seg F σ η)).through (extendedLevel e ℓ) := by
  have hσ : σ ∈ I := mem_I I0 h2 h1
  have hηI : η ∈ I := ⟨hσ.1.trans hη.1, hη.2⟩
  have cz := zcont e d hF
  have cl := N11_4Sdj.level_closed e ℓ
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through cz I0 I1 cl
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  -- the first visit of the level lies between the first `w` and the other cut
  have z0 : zm e d (F 0) = tip e := by
    have h := h7 0 ⟨le_rfl, h2.1⟩
    rw [h0]
    cases e
    · exact N12_2Fin.dl_zero _
    · exact N12_2Fin.dl_pole _
  obtain ⟨w, hw, hwl⟩ := meets' cz z0 hηI h8
  have hwI : w ∈ I := mem_I I0 hηI hw
  have xw : x ≤ w := not_lt.1 fun k => a1 w hwI k hwl
  have hxl : zm e d (F x) ∈ extendedLevel e ℓ := by
    rcases hx.2.lt_or_eq with k | k
    · exact a2 k
    · rw [show x = w from le_antisymm xw (by rw [k]; exact hwI.2)]; exact hwl
  have Tx : T < x := not_le.1 fun k => not_level (h7 x ⟨hx.1, k⟩) hxl
  have x0 : 0 < x := h2.1.trans_lt Tx
  have hσx : σ ∈ Icc 0 x := ⟨h1.1, h1.2.trans Tx.le⟩
  -- the record
  have r1 : (zoomEnd e d (seg F σ η)).through (extendedLevel e ℓ) = seg (fun u => zm e d (F u)) σ x := by
    rw [zoom_seg e d hF hσ hηI]
    exact hit_up cz hσ hηI ⟨hσx.2, xw.trans hw.2⟩ cl (fun u hu _ k => a1 u hu k) hxl
  -- the key
  have r2 : zoomEnd e t ((zoomEnd e d (seg F 0 1)).through (extendedLevel e ℓ)) = seg (fun u => zm e (d + t) (F u)) 0 x := by
    rw [zoom_seg e d hF I0 I1, a3, zoom_seg e t cz I0 hx]
    congr 1; funext u; exact zm_add e d t _
  have ct := zcont e (d + t) hF
  have r3 : B.fromV (seg (fun u => zm e (d + t) (F u)) 0 x) = seg (fun u => zm e (d + t) (F u)) σ x := by
    have q0 : seg (fun u => zm e (d + t) (F (0 + (x - 0) * u))) 0 1 = seg (fun u => zm e (d + t) (F u)) 0 x := by
      have := seg_seg (fun u => zm e (d + t) (F u)) 0 x 0 1
      simpa only [mul_zero, mul_one, add_zero, zero_add, sub_zero] using this
    have mm : ∀ u ∈ I, 0 + (x - 0) * u ∈ I := fun u hu => mid_mem I0 hx hu
    have cg : ContinuousOn (fun u => zm e (d + t) (F (0 + (x - 0) * u))) I := ct.comp (by fun_prop) mm
    have ev : ∀ y : ℝ, 0 + (x - 0) * (y / x) = y := fun y => by field_simp; ring
    have b := (box_times hB (s := σ / x) (T := T / x) cg ⟨div_nonneg h1.1 x0.le, div_le_div_of_nonneg_right h1.2 x0.le⟩
      ⟨div_nonneg h2.1 x0.le, (div_le_one x0).2 Tx.le⟩ (by rw [ev]; exact h3) (by rw [ev]; exact h4)
      (fun u hu k => h5 _ (mm u hu) (by rw [lt_div_iff₀ x0] at k; linarith)) (fun u hu k => h6 _ (mm u hu) (by rw [div_lt_iff₀ x0] at k; linarith))).2.2.2
    rw [q0] at b
    rw [b]
    have := seg_seg (fun u => zm e (d + t) (F u)) 0 x (σ / x) 1
    rw [ev, show 0 + (x - 0) * 1 = x by ring] at this
    exact this
  rw [r1, r2, r3, zoom_seg e (-t) ct hσ hx]
  congr 1; funext u
  rw [zm_add]; congr 1; ring

/-- **The part of the key after the last `v` is the key of the record.** -/
theorem back_key (v : A.valid e L n m) (hL : 0 < L) (hs : c.Simple) (hh : halfChord c) (hu : A.fits e (d + t) false c) (ht : -L ≤ t) (hd : 20 * L ≤ d)
    (hg : ∀ e, IsClosed (g e)) (he : g e = A.gate e (d + t)) (h' : Las (oth e) (g (oth e)) (dir true (oth e) c.run) σ') :
    zoomEnd e (-t) (A.B.fromV (zoomEnd e t ((e.outward (zoomEnd e d c)).through (extendedLevel e (-(20 * L)))))) =
      (e.outward (zoomEnd e d (N14_1.centralRecordRead g c))).through (extendedLevel e (-(20 * L))) := by
  have cF : ContinuousOn (dir true e c.run) I := dir_cont (N11_3Fin.run_cont c)
  obtain ⟨σ, T, h1, h2, h3, h4, h5, h6, h7⟩ := use_times v hL hs hh hu
  have hl : Las e (g e) (dir true e c.run) σ := he ▸ use_las (by linarith) h1 h2 h3 h6 h7
  rw [zoom_outward, zoom_outward, rec_out hs hg hl h', out_run e c]
  refine from_key v.1 cF (dir_ends (i := true) (N11_3Fin.run_cont c) (seg_run c) hh).1 h1 h2 h3 h4 h5 h6 (fun u hu => ?_)
    ⟨las_le hl h', (flip_mem h'.mem).2⟩ fun k => ?_
  · refine (zoom_mem_near e d _ _).2 (N10_9Fin.near_mono ?_ ((zoom_mem_near e (d + t) _ _).1 (h7 u hu)))
    linarith
  · have k1 := (zoom_mem_near e d _ _).1 k
    rw [dir_flip] at k1
    exact not_both (N10_9Fin.near_mono (by linarith) k1) (h'.near σ' ⟨h'.mem.1, le_rfl⟩)

end IGBlueprint.Lib.N11_4Srb
