import IGBlueprint.Lib.N11_4SdpRds
import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N11_4WlkFlk

/-!
# Node 11.4, `CompareStep`: the two flanks of a walk

The chord of a walk beside a middle which follows its longer tube, in the junction `twin J s`. `bars_bad`: the points of its flanks are bad.
`side_walk`: its flanks have shores: two half planes at the wall, the sets of the longer tube at the middle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Sdp.Rr

open IGBlueprint.R11w.Rrd IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Rot (Bad dl dl_moved)
open IGBlueprint.Lib.N11_4Rfl (bar_eq lag lag_mem shift_near other_not_near near_bey FlankPath dil_shift back_shift)
open IGBlueprint.Lib.N11_4Wlk (twin twinChord wF twin_shift twin_value twin_shield twin_wall patch_zero moved_mem wF_shift)
open IGBlueprint.Lib.N11_4Rdp (Shore.rescale turn_ray2)
open IGBlueprint.Lib.N11_3Fin (I0 I1 seg)

local notation "I" => unitInterval

variable {J : Junction} {s : Side} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S : Set Sph}

/-- The middle label with its longer tube. -/
def longA (J : Junction) : ArcLabel := { J.A.mid J.i with broad := (J.A.mid J.i).longer }

theorem flank_opp (ok : x.OK J (.walk s) r N₀ B₀) : J.flankOK (some J.midPiece) s.opp x.D (x.height J (.walk s)) (x.c s.opp) := by
  have h0 := ok.flanks s.opp
  rwa [show J.flank (.walk s) s.opp = some J.midPiece by cases s <;> simp [Junction.flank, Side.opp]] at h0

/-- **The path of the middle**, in the coordinates of the middle, with the clause on its longer tube. -/
theorem long_path (hJ : J.OK) (ok : x.OK J (.walk s) r N₀ B₀) (hl : LongSide J s x) :
    ∃ σ T, FlankPath (longA J) J.e J.L (J.midK J.i) (fun u => shiftH J (wF J s x u)) σ T ∧ 0 < σ ∧ σ < 1 ∧
      (longA J).broad.follows (seg (fun u => shiftH J (wF J s x u)) σ 0) := by
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := flank_opp ok
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + J.midPiece.off) (x.c s.opp)
  have u1' : halfChord (x.c s.opp) := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : (x.c s.opp).Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.midBox J.i
  rw [wF_shift]
  exact tube_path (A := longA J) hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.midThrough J.i).2
    (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) u1' u2' hl h2

theorem lag_dl (J : Junction) (q : Sph) : dl J.e (J.a * J.L) (shiftH J q) = dl J.e (((max J.a J.b : ℕ) : ℝ) * J.L) q := by
  show dilation _ (shiftH J q) = dilation _ q
  rw [dil_shift]
  congr 3
  unfold lag; ring

/-- **The points of the middle are bad.** -/
theorem mid_bad (hs : R11w.Rom.Site J (.walk s)) (ok : x.OK J (.walk s) r N₀ B₀) (hl : LongSide J s x) {u : ℝ} (hu : u ∈ I) :
    Bad (twin J s) .redraw (wF J s x u) := by
  have hL := hs.ok.pos
  have ha : J.e.wallValue (J.p.wall s) ≠ 0 := hs.allows
  obtain ⟨l0, l1⟩ := lag_mem hs.ok
  obtain ⟨σ, T, hF, s0, s1, hfol⟩ := long_path hs.ok ok hl
  have hsI : σ ∈ I := ⟨s0.le, s1.le⟩
  have g := hs.guard.side J.i J.h J.j J.a J.b hs.ok.fits s ha
  rcases le_total u T with hT | hT
  swap
  · refine Or.inr (Or.inl fun k => hF.far u ⟨hT, hu.2⟩ ((shift_near J _ _).2 (N11_4Rot.near_sub J.e ?_ k)))
    show -(15 * J.L) - lag J ≤ -(14 * J.L)
    linarith
  refine Or.inr (Or.inr fun k hk hpk => ?_)
  have hk : k + 1 < (J.A.edge J.h s).broad.n := hk
  have hpk : wF J s x u ∈ (J.A.edge J.h s).broad.patch k := hpk
  exfalso
  rcases le_total u σ with h1 | h1
  · have h2 : dl J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (wF J s x u) ∈ (movedTo J.e (J.a * J.L) (seg (fun u => shiftH J (wF J s x u)) σ 0)).trace := by
      rw [← lag_dl]
      refine dl_moved ?_
      rw [N11_3Fin.seg_trace hF.cont hsI I0, uIcc_of_ge s0.le]
      exact ⟨u, ⟨hu.1, h1⟩, rfl⟩
    refine disjoint_left.1 (g.off _ hfol ?_ k hk) h2 (subset_closure ⟨_, hpk, rfl⟩)
    rw [N11_3Fin.seg_trace hF.cont hsI I0, uIcc_of_ge s0.le]
    rintro _ ⟨w, hw, rfl⟩
    exact hF.half w ⟨hw.1, hw.2.trans s1.le⟩
  · obtain ⟨y, hy⟩ : ∃ y, y ∈ J.edgeK J.h s := by
      obtain ⟨c, hc⟩ := hs.edge s ha
      obtain ⟨t₀, -, h1, -⟩ := hs.ok.central.edgeArc J.h s ha c hc
      exact ⟨_, h1⟩
    have off := (hs.ok.central.mixed J.i J.h J.j J.a J.b hs.ok.fits s ha _ hF.arc y hy).2.1 k (Nat.zero_le _) hk
    refine disjoint_left.1 off ?_ (moved_mem J _ (q := wF J s x u) ?_)
    · rw [patch_zero]; exact subset_closure hpk
    · rw [N11_3Fin.seg_trace hF.cont hsI hF.t_mem, uIcc_of_le hF.s_mem.2]
      exact ⟨u, ⟨h1, hT⟩, rfl⟩

theorem opp_of_ne {t : Side} (h : t ≠ s) : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]

/-- The bar of the middle. -/
theorem bar_mid (J : Junction) (s : Side) (x : DepChord) : ∃ τ ∈ I, bar (twin J s) ((twinChord J x).key (twin J s)) s.opp = wF J s x '' Icc 0 τ ∧
    (τ < 1 → wF J s x τ ∉ J.e.near (-(20 * J.L))) := by
  obtain ⟨τ, hτ, hb, hl⟩ := bar_eq (twin J s) (twinChord J x) s.opp
  rw [image_congr fun q _ => twin_shift J s q, image_id'] at hb
  exact ⟨τ, hτ, hb, hl⟩

/-- **The flanks are bad.** -/
theorem bars_bad (hs : R11w.Rom.Site J (.walk s)) (ok : x.OK J (.walk s) r N₀ B₀) (hl : LongSide J s x)
    (F : N11_4Wlk.FlankFacts (twin J s) P (twinChord J x)) (t : Side) {p : Sph} (hp : p ∈ bar (twin J s) ((twinChord J x).key (twin J s)) t) :
    Bad (twin J s) .redraw p := by
  have hL := hs.ok.pos
  by_cases h : t = s
  · subst h
    rcases (F.wall t (twin_wall J t)).2 hp with h1 | h1
    · exact Or.inl fun h2 => N11_4Rch.ray_off t h1 h2
    · refine Or.inr (Or.inl fun h2 => h1 (N11_4Rot.near_sub J.e ?_ h2))
      show -(19 * J.L) ≤ -(14 * J.L)
      linarith
  · obtain ⟨τ, hτ, hb, -⟩ := bar_mid J s x
    rw [opp_of_ne h, hb] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact mid_bad hs ok hl ⟨hu.1, hu.2.trans hτ.2⟩

/-! ### The closed sets of the shores -/

open Classical in
def HiW (J : Junction) (s t : Side) : Set Sph :=
  if t = s then wHi J.e J.L 12 else tHi J.e J.L 12 16 (J.a * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) (J.A.mid J.i).longer

open Classical in
def LoW (J : Junction) (s t : Side) : Set Sph :=
  if t = s then wLo J.e J.L 12 else tLo J.e J.L 12 (J.a * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) (J.A.mid J.i).longer

theorem HiW_closed (t : Side) : IsClosed (HiW J s t) := by
  unfold HiW; split_ifs
  exacts [wHi_closed _ _ _, tHi_closed _ _ _ _ _ _]

theorem LoW_closed (t : Side) : IsClosed (LoW J s t) := by
  unfold LoW; split_ifs
  exacts [wLo_closed _ _ _, tLo_closed _ _ _ _ _]

theorem HiW_near (hL : 0 < J.L) (t : Side) : HiW J s t ⊆ J.e.near (12 * J.L) := by
  unfold HiW; split_ifs
  · exact fun q hq => near_of_not_bey (by nlinarith) hq
  · exact fun q hq => near_of_not_bey (by nlinarith) hq.1

theorem HiW_LoW (hL : 0 < J.L) (t : Side) : Disjoint (HiW J s t) (LoW J s t.opp) := by
  unfold HiW LoW
  by_cases h1 : t = s
  · rw [ite_eq_left h1, ite_eq_right (by subst h1; cases t <;> simp [Side.opp])]; exact wall_tube hL
  · rw [ite_eq_right h1, ite_eq_left (by cases t <;> cases s <;> simp_all [Side.opp])]; exact tube_wall hL

/-- **The side of the wall.** -/
theorem side_wall (hL : 0 < J.L) (D : FreeDomain (twin J s) r₀ K₁ U₀ S) (F : N11_4Wlk.FlankFacts (twin J s) P (twinChord J x)) :
    ∃ G c₁ c₂, Side2 (twin J s) 12 K₁ (twinChord J x) s (HiW J s s) (LoW J s s) G c₁ c₂ := by
  have h := twin_wall J s
  have hpole : J.e.turn pole ∈ K₁ := D.far fun h => other_not_near _ _ h
  obtain ⟨t', h1, h2⟩ := turn_ray2 J.e s
  obtain ⟨c₁, c₂, hs⟩ := wall_shore (e := J.e) (t := t') (n := 12) (P := ∅) hL fun p (hp : p ∈ (∅ : Set Sph)) => hp.elim
  have hown : ∀ u ∈ I, wal J.e t' u ∈ closure s.physicalRay := fun u hu => by
    rcases hu.2.lt_or_eq with k | k
    · unfold wal; rw [ry_lt k]
      exact h2 _ (div_nonneg hu.1 (by linarith))
    · have k1 : IsClosed ((wal J.e t') ⁻¹' (closure s.physicalRay) ∩ I) := by
        rw [inter_comm]; exact wal_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
      have k2 : Ico (0:ℝ) 1 ⊆ (wal J.e t') ⁻¹' (closure s.physicalRay) ∩ I := fun v hv => ⟨by
        show wal J.e t' v ∈ closure s.physicalRay
        unfold wal; rw [ry_lt hv.2]
        exact h2 _ (div_nonneg hv.1 (by linarith [hv.2])), hv.1, hv.2.le⟩
      have k3 := closure_minimal k2 k1
      rw [closure_Ico zero_ne_one] at k3
      exact (k3 hu).1
  have hsh : shoreOf (twin J s) ((twinChord J x).key (twin J s)) s = closure s.physicalRay := ite_eq_left h
  have hcov : closure s.physicalRay ⊆ wal J.e t' '' I ∪ K₁ := fun q hq => by
    by_cases k : q = J.e.turn pole
    · exact Or.inr (k ▸ hpole)
    · exact Or.inl (wal_mem h1 hq k)
  refine ⟨wal J.e t', c₁, c₂, ⟨wal_cont, wal_inj, fun u _ => wal_half u, wal_zero, wal_one ▸ hpole,
    fun u _ => N11_4Rch.mem_rcut.2 (Or.inl (Or.inl (wal_off u))), fun u hu => hsh ▸ hown u hu,
    hsh ▸ hcov, fun q hq => ?_, ?_⟩⟩
  · rcases (F.wall s h).2 hq with k | k
    · exact hcov k
    · refine Or.inr (D.far fun k' => k (N11_4Rot.near_sub J.e ?_ k'))
      show -(19 * J.L) ≤ -(12 * J.L)
      linarith
  · unfold HiW LoW
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact hs

/-- **The side of the middle.** -/
theorem side_mid (hS : R11w.Rom.Site J (.walk s)) (D : FreeDomain (twin J s) r₀ K₁ U₀ S) (ok : x.OK J (.walk s) r N₀ B₀) (hl : LongSide J s x) :
    ∃ G c₁ c₂, Side2 (twin J s) 12 K₁ (twinChord J x) s.opp (HiW J s s.opp) (LoW J s s.opp) G c₁ c₂ := by
  have hJ := hS.ok
  have hL := hJ.pos
  have ha : J.e.wallValue (J.p.wall s) ≠ 0 := hS.allows
  obtain ⟨o1, o2⟩ := offs hJ
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨σ, T, hF, s0, s1, hfol⟩ := long_path hJ ok hl
  obtain ⟨c₁, c₂, hs⟩ := tube_shore (A := longA J) (s := ((max J.a J.b : ℕ) : ℝ) * J.L) (t := J.a * J.L) (n := 12) (m := 16) (P := ∅) hL
    (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩) (by nlinarith) hF s0 s1 (hJ.models.midThrough J.i).2
    (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) hfol (hS.guard.side J.i J.h J.j J.a J.b hJ.fits s ha).rise
    fun p (hp : p ∈ (∅ : Set Sph)) => hp.elim
  have hz : ∀ q, N11_4Rdn.zm J.e (((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L) (shiftH J q) = q := fun q => by
    refine Eq.trans ?_ (back_shift J q)
    show dilation _ _ = dilation _ _
    congr 2; ring
  simp only [hz] at hs
  obtain ⟨τ, hτ, hbar, hτ1⟩ := bar_mid J s x
  have hfin : wF J s x 1 = J.e.turn pole := by
    have h1 := hz (wF J s x 1)
    have h2 : shiftH J (wF J s x 1) = J.e.turn pole := hF.fin
    rw [h2] at h1
    rw [← h1]; exact (zm_end _ _).2
  have hstart : wF J s x 0 = J.e.turn (pt 0) := by
    have h1 := hz (wF J s x 0)
    have h2 : shiftH J (wF J s x 0) = J.e.turn (pt 0) := hF.start
    rw [h2] at h1
    rw [← h1]; exact (zm_end _ _).1
  have hcont : ContinuousOn (wF J s x) I := N11_4Rfl.fp_cont _ _ _
  have hhalf : ∀ u ∈ I, wF J s x u ∈ closure half := fun u hu => by
    have h2 : (shiftH J) ⁻¹' closure half = closure half := by
      rw [(shiftH J).preimage_closure]
      congr 1
      ext q; exact N11_4Rfl.shift_half J q
    exact h2 ▸ (show wF J s x u ∈ (shiftH J) ⁻¹' closure half from hF.half u hu)
  have hct : c₁ < τ := by
    rcases hτ.2.lt_or_eq with k | k
    · by_contra k'
      have := hs.near τ ⟨hτ.1, not_lt.1 k'⟩
      exact hτ1 k (N11_4Rot.near_sub J.e (by linarith) this)
    · rw [k]; exact hs.lt
  have hτ0 : 0 < τ := (hs.pos.trans_le hs.le).trans hct
  have hm : ∀ u ∈ I, τ * u ∈ I := fun u hu => ⟨mul_nonneg hτ0.le hu.1, by nlinarith [hu.1, hu.2, hτ.2]⟩
  have himg : (fun v => wF J s x (τ * v)) '' I = bar (twin J s) ((twinChord J x).key (twin J s)) s.opp := by
    rw [hbar]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨τ * v, ⟨mul_nonneg hτ0.le hv.1, by nlinarith [hv.2]⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v / τ, ⟨div_nonneg hv.1 hτ0.le, (div_le_one hτ0).2 hv.2⟩, ?_⟩
      show wF J s x (τ * (v / τ)) = _
      rw [mul_div_cancel₀ _ hτ0.ne']
  have hsh : shoreOf (twin J s) ((twinChord J x).key (twin J s)) s.opp = bar (twin J s) ((twinChord J x).key (twin J s)) s.opp :=
    ite_eq_right (twin_shield J s)
  have hfar : wF J s x (τ * 1) ∉ J.e.near (-(20 * J.L)) := by
    rw [mul_one]
    rcases hτ.2.lt_or_eq with k | k
    · exact hτ1 k
    · rw [k, hfin]; exact other_not_near _ _
  refine ⟨fun v => wF J s x (τ * v), c₁ / τ, c₂ / τ, ⟨hcont.comp (by fun_prop) hm,
    fun u hu v hv k => mul_left_cancel₀ hτ0.ne' (hF.inj (hm u hu) (hm v hv) (congrArg (shiftH J) k)),
    fun u hu => hhalf _ (hm u hu), ?_, D.far fun k => hfar (N11_4Rot.near_sub J.e ?_ k),
    fun u hu => N11_4Rch.mem_rcut.2 (Or.inr ⟨s.opp, himg ▸ mem_image_of_mem _ hu⟩), fun u hu => hsh ▸ himg ▸ mem_image_of_mem _ hu,
    by rw [hsh, himg]; exact subset_union_left, by rw [himg]; exact subset_union_left, ?_⟩⟩
  · show wF J s x (τ * 0) = _
    rw [mul_zero]; exact hstart
  · show -(20 * J.L) ≤ -(12 * J.L)
    linarith
  · have hne : s.opp ≠ s := by cases s <;> simp [Side.opp]
    unfold HiW LoW
    rw [ite_eq_right hne, ite_eq_right hne]
    exact Shore.rescale hs hct hτ.2

/-- **Both sides.** -/
theorem side_walk (hS : R11w.Rom.Site J (.walk s)) (D : FreeDomain (twin J s) r₀ K₁ U₀ S) (ok : x.OK J (.walk s) r N₀ B₀) (hl : LongSide J s x)
    (F : N11_4Wlk.FlankFacts (twin J s) P (twinChord J x)) (t : Side) :
    ∃ G c₁ c₂, Side2 (twin J s) 12 K₁ (twinChord J x) t (HiW J s t) (LoW J s t) G c₁ c₂ := by
  by_cases h : t = s
  · subst h; exact side_wall hS.ok.pos D F
  · rw [opp_of_ne h]; exact side_mid hS D ok hl

end IGBlueprint.Lib.N11_4Sdp.Rr
