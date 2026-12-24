import IGBlueprint.Lib.N11_4SrmTwn
import IGBlueprint.Lib.N11_4SrmWal

/-! # Node 11.4, the middle of a walk: `ReadYStep`, the piece of the flank at the second end

`flk_wall`, `wall_piece`: where the first walk does not use the label the flank runs on the wall, and its piece is `rayArc`. `rec_ray`: at an end without a wall value the record of the
first walk begins at the level `0` of the shields and holds this piece. `readYStep`: **`N11_4Srl.ReadYStep`** (the corrected text);
`readYStep_old`: the text of `N11_4SqmDefs`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sdj (oth oth_oth Before dir dir_cont dir_inj dir_ends mem_I meets' zcont zinj zoom_outward level_closed)
open IGBlueprint.Lib.N12_2Fin (tip level_near ray_unique)
open Strand (Based)

local notation "I" => unitInterval

variable {S : Scheme} {Φ : Strand S} {x y : Curve} {N C : Set Sph} {K₁ K₂ : Set Curve}

theorem wl_side {e : End} {s : Side} {c : Curve} {ρ ℓ : ℝ} (hρ : ℓ < ρ) (hs : c.Simple) (hh : halfChord c) (hr : c.trace ∩ e.near ℓ ⊆ closure s.physicalRay) :
    ∃ θ τ, Wl e s ρ ℓ (e.outward c) θ τ := by
  refine wl_of hρ (N12_2Fin.out_simple hs) (N12_2Fin.out_start hh) (fun d => ?_) (by rw [N12_2Fin.out_trace]; exact hr)
  have h1 : (e.outward c).finish = tip (oth e) := N12_2Fin.out_finish hh
  rw [h1]
  have h3 := N11_4Ssa.tip_far (oth e) d
  rwa [oth_oth] at h3

/-- **Where the first walk does not use the label, the flank lies on the wall near the end.** -/
theorem flk_wall (nt : ¬N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : Before Φ y) :
    (flk Φ x y Φ.s).Simple ∧ halfChord (flk Φ x y Φ.s) ∧ (flk Φ x y Φ.s).trace ∩ Φ.b.near (Φ.h Φ.b - 40 * Φ.L) ⊆ closure Φ.s.physicalRay := by
  unfold flk; rw [ite_eq_left rfl]
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [ite_eq_left hi]
    exact ⟨N7_3Fin.alongRay_simple _, N11_4Sdy.ray_half _, by rw [N11_4Sdy.ray_tr]; exact inter_subset_left⟩
  · rw [hi, ite_eq_right Bool.false_ne_true]
    have h0 : Φ.b.wallValue (Φ.p.wall Φ.s) ≤ 0 := not_lt.1 fun h => nt ⟨hi, h⟩
    have h1 := ((hy hi).2.2.1 Φ.b h0).1
    rw [N12_2Fin.out_trace] at h1
    exact ⟨(hy hi).1, (hy hi).2.1, h1⟩

theorem hat_trace {c : Curve} {p : Sph} (hp : p ∈ (hat Φ c).trace) : ∃ q ∈ c.trace, zm Φ.b (Φ.h Φ.b) q = p := by
  have h : p ∈ zm Φ.b (Φ.h Φ.b) '' (Φ.b.outward c).trace := (N62_6Fin.trace_map' (zm_cont _ _).continuousOn) ▸ hp
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, N12_2Fin.out_trace Φ.b c ▸ hq, e⟩

theorem top_gt {J : Junction} (h : 0 < J.L) (bx : Prop) : -(6 * J.L) < rayTop J bx := by
  unfold rayTop; split_ifs <;> linarith

/-- **The piece of the flank is the piece of the wall.** -/
theorem wall_piece (E : N11_4Srl.At Φ N C K₁ K₂) (nt : ¬N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : Before Φ y) (bx : Prop) :
    ∃ θ τ, Wl Φ.b Φ.s (rayTop Φ.J₁ bx) (-(6 * Φ.L)) (hat Φ (flk Φ x y Φ.s)) θ τ ∧ N11_4Sqm.rayArc Φ.J₁ Φ.s bx = seg (hat Φ (flk Φ x y Φ.s)).run θ τ := by
  obtain ⟨h1, h2, h3⟩ := flk_wall (x := x) nt hy
  have L0 := E.geo.pos
  have tg := top_gt E.based.ok.pos bx
  rw [E.based.len] at tg
  have eh : hat Φ (flk Φ x y Φ.s) = Φ.b.outward (zoomEnd Φ.b (Φ.h Φ.b) (flk Φ x y Φ.s)) := (zoom_outward _ _ _).symm
  have z1 := N11_4.simple_zoom h2 h1 Φ.b (Φ.h Φ.b)
  have z2 := N11_4.half_zoom h2 Φ.b (Φ.h Φ.b)
  obtain ⟨θ, τ, W⟩ := wl_side (s := Φ.s) tg z1 z2 (by
    rintro p ⟨hp, hn⟩
    rw [← N12_2Fin.out_trace Φ.b, ← eh] at hp
    obtain ⟨q, hq, rfl⟩ := hat_trace hp
    exact dil_ray _ (Real.exp_pos _) (h3 ⟨hq, N10_9Fin.near_mono (by linarith) ((zoom_mem_near _ _ _ _).1 hn)⟩))
  obtain ⟨θ', τ', W'⟩ := wl_side (s := Φ.s) (e := Φ.b) tg (N7_3Fin.alongRay_simple Φ.s) (N11_4Sdy.ray_half Φ.s)
    (by rw [N11_4Sdy.ray_tr]; exact inter_subset_left)
  refine ⟨θ, τ, eh ▸ W, ?_⟩
  unfold N11_4Sqm.rayArc
  rw [E.based.at_, E.based.len, wl_cut W', eh]
  exact wl_eq W W' (N12_2Fin.out_simple z1) (N12_2Fin.out_simple (N7_3Fin.alongRay_simple _))
    ((N12_2Fin.out_start (N11_4Sdy.ray_half _)).trans (N12_2Fin.out_start z2).symm) (by rw [N12_2Fin.out_trace, N11_4Sdy.ray_tr])

/-- **At an end without a wall value the record holds the piece.** -/
theorem rec_ray (E : N11_4Srl.At Φ N C K₁ K₂) (hi : Φ.i = false) (h0 : ¬0 < Φ.b.wallValue Φ.u) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) {p : Sph}
    (hp : p ∈ y.trace) (h1 : p ∉ Φ.b.near (Φ.h Φ.b)) (h2 : p ∈ Φ.b.near 0) : p ∈ (Φ.seen y).1.trace := by
  have cF : ContinuousOn (dir true Φ.b y.run) I := dir_cont (N11_3Fin.run_cont y)
  have L0 := E.geo.pos
  have h80 := E.geo.deep Φ.b
  obtain ⟨σ, l, hw⟩ := walk_las E hy Φ.b
  obtain ⟨σ', l', -⟩ := walk_las E hy (oth Φ.b)
  obtain ⟨lv, on⟩ := hw h0
  have r := rec_out (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) hy.1 (fun e => E.geo.first.V_closed e) l l'
  rw [← N12_2Fin.out_trace Φ.b, out_run] at hp
  obtain ⟨w, hw, rfl⟩ := (seg_mem cF I0 I1 zero_le_one).1 hp
  rw [seen_eq hi, ← N12_2Fin.out_trace Φ.b, r]
  refine (seg_mem cF l.mem (flip_mem l'.mem) (las_le l l')).2 ⟨w, ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩, rfl⟩
  · obtain ⟨v, hv, hl⟩ := meets' cF (dir_ends (i := true) (N11_3Fin.run_cont y) (seg_run y) hy.2.1).1 hw h1
    have vσ : v < σ := hv.2.trans_lt k
    have e1 := ray_unique (on v ⟨hv.1, vσ.le⟩) (on σ ⟨l.mem.1, le_rfl⟩) hl lv
    exact vσ.ne (dir_inj (i := true) (e := Φ.b) hy.1 (mem_I I0 hw hv) l.mem e1)
  · have k1 := l'.near (1 - w) ⟨by linarith [hw.2], by linarith⟩
    rw [← dir_flip, sub_sub_cancel] at k1
    exact not_both h2 k1

theorem readY_wall (E : N11_4Srl.At Φ N C K₁ K₂) (nt : ¬N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : Before Φ y) : ReadY Φ N C K₂ y (flk Φ x y Φ.s) (pcY Φ x y) := by
  have L0 := E.geo.pos
  have ep : pcY Φ x y = N11_4Sqm.rayArc Φ.J₁ Φ.s (N11_4Sde.Boxed Φ.i Φ.b Φ.u) := ite_eq_right nt
  obtain ⟨θ, τ, W, e1⟩ := wall_piece (x := x) E nt hy (N11_4Sde.Boxed Φ.i Φ.b Φ.u)
  obtain ⟨-, h2, -⟩ := flk_wall (x := x) nt hy
  set a := hat Φ (flk Φ x y Φ.s) with ha
  have ca := N11_3Fin.run_cont a
  have half : ∀ u ∈ I, a.run u ∈ closure half := fun u hu => by
    obtain ⟨q, hq, e⟩ := hat_trace (Φ := Φ) (c := flk Φ x y Φ.s) (p := a.run u) ⟨u, hu, rfl⟩
    rw [← e]
    exact N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (h2.2.2 hq)
  have hC := E.nest.low
  have hR := E.nest.ray nt
  rw [E.based.at_] at hC hR
  rw [E.based.len] at hC
  rw [ep]
  refine ⟨⟨θ, τ, ⟨W.θ0, W.lt, W.τ1, e1, fun u hu => ?_, fun u hu => ?_⟩, fun u hu => ?_⟩, fun u hu v hv huv k => ?_, ?_, ?_⟩
  · refine hR _ (W.ray u ⟨hu.1, hu.2.trans W.lt.le⟩) ?_
    rcases hu.2.lt_or_eq with h | h
    · exact Or.inl (W.near₁ u ⟨hu.1, h⟩)
    · rw [h]; exact Or.inr W.at₁
  · exact hC _ (half u ⟨W.memτ.1.trans hu.1, hu.2⟩) (W.far₂ u hu)
  · exact N10_9Fin.near_mono (by split_ifs <;> linarith) (W.near₂ u hu)
  · exact W.far₂ v ⟨(not_lt.1 fun h => k (N10_9Fin.near_mono (by linarith) (W.near₂ u ⟨hu.1, h⟩))).trans huv, hv.2⟩
  · exact ⟨_, E.nest.mem₂.2 nt, N10_6.prefix_refl _⟩
  · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    rw [e1] at hp
    obtain ⟨u, hu, rfl⟩ := (seg_mem ca W.memθ W.memτ W.lt.le).1 hp
    have onr : up Φ Φ.b (a.run u) ∈ closure Φ.s.physicalRay := dil_ray _ (Real.exp_pos _) (W.ray u ⟨W.θ0.le.trans hu.1, hu.2⟩)
    have hn : a.run u ∈ Φ.b.near (-(40 * Φ.L)) := by
      rcases hu.2.lt_or_eq with h | h
      · exact N10_9Fin.near_mono (by linarith) (W.near₂ u ⟨W.θ0.le.trans hu.1, h⟩)
      · rw [h]; exact level_near (by linarith) W.at₂
    obtain ⟨q, hq, eq⟩ := hat_trace (Φ := Φ) (c := flk Φ x y Φ.s) (p := a.run u) ⟨u, mem_I W.memθ W.memτ hu, rfl⟩
    have eu : up Φ Φ.b (a.run u) = q := by rw [← eq]; exact zm_back _ _ _
    have hw : q ∈ Φ.b.near (Φ.h Φ.b - 40 * Φ.L) := by
      rw [← eq] at hn; exact (zoom_mem_near _ _ _ _).1 hn
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · refine Or.inl ?_
      rw [ite_eq_left hi]
      unfold wal flk
      rw [ite_eq_left rfl, ite_eq_left hi, N11_4Sdy.ray_tr]; exact onr
    by_cases hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u
    · exact Or.inr ⟨onr, Or.inr ⟨hb, eu ▸ hw⟩⟩
    · refine Or.inl ?_
      rw [hi, ite_eq_right Bool.false_ne_true, eu]
      have hq' : q ∈ y.trace := by unfold flk at hq; rw [ite_eq_left rfl, hi] at hq; exact hq
      refine rec_ray E hi (fun h => nt ⟨hi, h⟩) (hy hi) hq' (fun k => ?_) (N10_9Fin.near_mono (by linarith [E.geo.deep Φ.b]) hw)
      have f := W.far₁ u ⟨hu.1, hu.2.trans W.τ1.le⟩
      rw [show rayTop Φ.J₁ (N11_4Sde.Boxed Φ.i Φ.b Φ.u) = 0 from ite_eq_right hb, ← eq] at f
      exact f ((zoom_mem_near _ _ _ _).2 (by rw [add_zero]; exact k))

theorem rdY_meas {J : Junction} (h : J.OK) (s : Side) (tw bx : Prop) (hw : tw → J.e.wallValue (J.p.wall s) ≠ 0) : Measurable (rdY J s tw bx) := by
  by_cases ht : tw
  · have e : rdY J s tw bx = fun n => ((J.A.edge J.h s).B.fromV n).through (extendedLevel J.e (-(8 * J.L))) := funext fun n => ite_eq_left ht
    rw [e]
    exact (N37_3.measurable_through (level_closed _ _)).comp (N14_1FinTrc.measurable_fromV (h.valid.2.1 J.h s (hw ht)).1)
  · have e : rdY J s tw bx = fun _ => N11_4Sqm.rayArc J s bx := funext fun n => ite_eq_right ht
    rw [e]; exact measurable_const

/-- **B3. The flank.** -/
theorem readYStep : N11_4Srl.ReadYStep := by
  refine ⟨fun J s tw bx h hw => rdY_meas h s tw bx hw, fun Φ N C K₁ K₂ E => ⟨fun x y hy => ?_, fun x x' y y' hy hy' he => ?_⟩⟩
  · by_cases ht : N11_4Sde.Twin Φ.i Φ.b Φ.u
    · exact readY_twin E ht (hy ht.1)
    · exact readY_wall E ht hy
  · by_cases ht : N11_4Sde.Twin Φ.i Φ.b Φ.u
    · rw [(rdY_rec (x := x) E ht (hy ht.1)).1, (rdY_rec (x := x') E ht (hy' ht.1)).1, he]
    · exact (ite_eq_right ht).trans (ite_eq_right ht).symm

theorem readYStep_old : N11_4Sqm.ReadYStep := ⟨readYStep.1, fun Φ N C K₁ K₂ E => readYStep.2 Φ N C K₁ K₂ (at_new E)⟩

end IGBlueprint.Lib.N11_4Srm
