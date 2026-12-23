import IGBlueprint.Lib.N11_4AwaRoot
import IGBlueprint.Lib.N11_4ArwCov
import IGBlueprint.Lib.N11_4AwtDefs

/-!
# Node 11.4, the arrival: B1 and B2 with the clause `EarlyA` of `N11_4AwtDefs`

`V` holds the patches of the tubes of the flanks from the second on, and the levels near the end. A flank is in `V` up to the time at
which it enters the first patch of its tube for good (`cut_time`). The first patch lies in the box of the flank's own label, which is off the hull, and so
is the central part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Awa

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Awt
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_fit fit_of_ok twin_value wF flk_wF wM wP wZ mcore mtube)

local notation "I" => unitInterval

variable {J : Junction} {s : Side} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-! ### The time -/

/-- A path which follows a tube backwards and starts off the first patch: after some time it stays in the first patch, before it is in
the later ones. -/
theorem cut_time {T : Tube} {F : ℝ → Sph} {σ : ℝ} (hF : ContinuousOn F I) (h0 : 0 < σ) (h1 : σ ≤ 1) (hfol : T.follows (seg F σ 0))
    (hst : F 0 ∉ T.patch 0) : ∃ s ∈ Icc 0 σ, (∀ u ∈ Icc s σ, F u ∈ T.patch 0) ∧
      ∀ u ∈ Icc 0 s, ∃ k, 1 ≤ k ∧ k < T.n ∧ F u ∈ T.patch k := by
  have hsI : σ ∈ I := ⟨h0.le, h1⟩
  obtain ⟨φ, m1, -, m3, m4, m5, m6, m7⟩ := N11_1FinFin.clock_exists (seg_cont hF hsI I0)
  obtain ⟨a, ⟨a0, a1, am⟩, hc⟩ := hfol
  have mono : ∀ i j, i ≤ j → j ≤ T.n → a i ≤ a j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (am j (by omega))
  have low : ∀ i, i ≤ T.n → 0 ≤ a i := fun i h => a0 ▸ mono 0 i (Nat.zero_le _) h
  have upp : ∀ i, i ≤ T.n → a i ≤ 1 := fun i h => a1 ▸ mono i T.n h le_rfl
  have piece : ∀ i, i < T.n → ∀ v ∈ Icc (a i) (a (i + 1)), (seg F σ 0).run v ∈ T.patch i := fun i hi v hv => hc i hi (by
    rw [N15_1.trace_part _ (low i hi.le) (am i hi) (upp (i + 1) hi)]
    exact mem_image_of_mem _ hv)
  have at1 : (seg F σ 0).run 1 = F 0 := by
    have h := m7 1 I1
    rw [m5] at h
    exact h.trans (congrArg F (by ring))
  have hn0 : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h | h
    · rw [h, a0] at a1; exact absurd a1 zero_ne_one
    · exact h
  have hn : 2 ≤ T.n := by
    by_contra h
    have e : T.n = 1 := by omega
    refine hst (at1 ▸ piece 0 hn0 1 ⟨upp 0 (Nat.zero_le _), ?_⟩)
    rw [zero_add, ← e, a1]
  have find : ∀ m, 1 ≤ m → m + 1 ≤ T.n → ∀ v ∈ Icc (a 1) (a (m + 1)), ∃ k, 1 ≤ k ∧ k < T.n ∧ v ∈ Icc (a k) (a (k + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun h v hv => ⟨1, le_rfl, h, hv⟩
    | succ m hm ih =>
      intro h v hv
      rcases le_total v (a (m + 1)) with k | k
      · exact ih (by omega) v ⟨hv.1, k⟩
      · exact ⟨m + 1, by omega, h, k, hv.2⟩
  obtain ⟨w, hw, hwθ⟩ := m6 (a 1) ⟨low 1 (by omega), upp 1 (by omega)⟩
  have time : ∀ u ∈ Icc 0 σ, (σ - u) / σ ∈ I ∧ (seg F σ 0).run (φ ((σ - u) / σ)) = F u := fun u hu => by
    have h2 : (σ - u) / σ ∈ I := ⟨div_nonneg (by linarith [hu.2]) h0.le, (div_le_one h0).2 (by linarith [hu.1])⟩
    exact ⟨h2, (m7 _ h2).trans (congrArg F (by field_simp; ring))⟩
  refine ⟨σ * (1 - w), ⟨mul_nonneg h0.le (by linarith [hw.2]), by nlinarith [hw.1]⟩, fun u hu => ?_, fun u hu => ?_⟩
  · have hu' : u ∈ Icc 0 σ := ⟨(mul_nonneg h0.le (by linarith [hw.2])).trans hu.1, hu.2⟩
    obtain ⟨t1, t2⟩ := time u hu'
    rw [← t2]
    refine piece 0 hn0 _ ⟨a0 ▸ (m3 t1).1, ?_⟩
    rw [zero_add, ← hwθ]
    exact m1 t1 hw ((div_le_iff₀ h0).2 (by linarith [hu.1]))
  · have hu' : u ∈ Icc 0 σ := ⟨hu.1, hu.2.trans (by nlinarith [hw.1])⟩
    obtain ⟨t1, t2⟩ := time u hu'
    obtain ⟨k, k1, k2, k3⟩ := find (T.n - 1) (by omega) (by omega) (φ ((σ - u) / σ)) ⟨by
      rw [← hwθ]; exact m1 hw t1 ((le_div_iff₀ h0).2 (by linarith [hu.2])), by
      rw [show T.n - 1 + 1 = T.n by omega, a1]; exact (m3 t1).2⟩
    exact ⟨k, k1, k2, t2 ▸ piece k k2 _ k3⟩

/-- The clause of one flank, from its path in the coordinates of the box. -/
theorem early_of (hJ : Fit J) {M Z V : Set Sph} {G : ℝ → Sph} {σ τ : ℝ} {t : Side} (B : BoxPath J M Z G σ)
    (hf : flk J (dep x) t = G '' I) (hZ : Disjoint Z (hullA J)) (hτ : τ ∈ Icc 0 σ) (hV : ∀ u ∈ Icc 0 τ, G u ∈ V)
    (h0 : ∀ u ∈ Icc τ σ, G u ∉ hullA J) : ∃ (g : ℝ → Sph) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = flk J (dep x) t ∧ g 0 = J.e.turn (pt 0) ∧
      (∀ u ∈ Icc 0 s, g u ∈ V ∧ g u ∈ J.e.near (-(5 * J.L))) ∧ ∀ u ∈ Icc s 1, g u ∉ hullA J := by
  refine ⟨G, τ, hτ.1, hτ.2.trans B.mem.2, B.cont, B.inj, hf.symm, B.start,
    fun u hu => ⟨hV u hu, B.near u ⟨hu.1, hu.2.trans hτ.2⟩⟩, fun u hu h => ?_⟩
  rcases le_total u σ with k | k
  · exact h0 u ⟨hu.1, k⟩ h
  · refine disjoint_left.1 hZ (B.core u ⟨k, hu.2⟩ ?_) h
    exact near_mono (by linarith [hJ.pos]) (hull_near hJ h)

/-- The first patch of a label lies in its box. -/
theorem first_patch {A : ArcLabel} {e : End} {N : ℕ} {H : ℝ} {F : BoxData} (h : LabelBox A e N H F) (hi : Inner F) :
    A.broad.patch 0 ⊆ A.B.area := fun q hq => by
  have h1 := hi.start
  rw [h.outer, h.box] at h1
  exact image_mono (fun z hz => hz.1) (h1 (subset_closure hq))

/-- The patches from the second on, without the last, and a neighbourhood of the end. -/
def late (T : Tube) (e : End) (d : ℝ) : Set Sph := (⋃ k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < T.n}, closure (T.patch k)) ∪ closure (e.near d)

theorem late_closed (T : Tube) (e : End) (d : ℝ) : IsClosed (late T e d) :=
  (((finite_lt_nat T.n).subset fun k (hk : 1 ≤ k ∧ k + 1 < T.n) => (by omega : k < T.n)).isClosed_biUnion
    fun _ _ => isClosed_closure).union isClosed_closure

theorem mem_late {T : Tube} {e : End} {L n : ℝ} (hT : Through T e L n) {q : Sph} (hq : q ∈ closure half) {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k < T.n) (h : q ∈ T.patch k) : q ∈ late T e ((n - 1) * L) := by
  by_cases h3 : k + 1 < T.n
  · exact Or.inl (mem_biUnion (show k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < T.n} from ⟨h1, h3⟩) (subset_closure h))
  · have e : k = T.n - 1 := by omega
    exact Or.inr (subset_closure (hT.ends.2.2.1 ⟨e ▸ h, hq⟩))

theorem late_off {T : Tube} {e : End} {L d : ℝ} {y : Curve} (h1 : OffTube e 0 T 1 y) (h2 : Staged e L y) (hd : 5 * L ≤ d) :
    Disjoint (late T e d) y.trace := by
  refine disjoint_union_left.2 ⟨disjoint_iUnion₂_left.2 fun k hk => ?_, (h2.1.symm).mono_left (closure_mono (near_mono hd))⟩
  have h := h1 k hk.1 hk.2
  rwa [N11_4Wlk.patch_zero] at h

/-- The end is not in the half plane, so not in a box. -/
theorem end_off (e : End) : e.turn (pt 0) ∉ half := by
  rintro ⟨w, hw, h⟩
  cases e
  · obtain rfl := OnePoint.coe_injective (h : pt w = pt 0)
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  · rw [show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero] at h
    exact OnePoint.coe_ne_infty _ h

/-! ### The shape `redraw` -/

/-- The box of a shield is off the hull. -/
theorem shield_hull (hJ : J.OK) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) {q : Sph} (hq : q ∈ (J.A.edge J.h t).B.area) :
    shiftH J q ∉ hullA J := fun h => by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have hval := hJ.valid.2.1 J.h t ht
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).1
  have e : dilation (Real.exp (J.e.sign * (J.a * J.L))) (shiftH J q) ∈ boxAt J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (J.A.edge J.h t).B := by
    rw [dil_shift, show (J.a : ℝ) * J.L + lag J = ((max J.a J.b : ℕ) : ℝ) * J.L by unfold lag; ring]
    exact mem_image_of_mem _ hq
  rcases hull_split (fit_of_ok hJ) h with ⟨k, hk, h⟩ | h | h
  · refine disjoint_left.1 ap.left (closure_mono ?_ (image_closure_subset_closure_image
      (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ h))) e
    exact subset_biUnion_of_mem (u := fun k => dilation _ '' (J.A.mid J.i).broad.patch k)
      (show k ∈ Iio _ from (Nat.lt_succ_self k).trans hk)
  · have h1 : q ∈ J.e.near (4 * J.L) := closure_near_sub (by linarith) (closure_shift h)
    exact near_bey (near_mono (show J.L ≤ 4 * J.L by linarith) h1) (band_bey (by linarith) (hval.2.1 hq))
  · exact disjoint_left.1 ap.boxes (mem_image_of_mem _ h) e

/-- `V` at the shape `redraw`, over the shields which some chord uses. -/
def vR (J : Junction) : Set Sph :=
  ⋃ t ∈ used J, shiftH J '' late (J.A.edge J.h t).broad J.e ((12 - 1) * J.L)

theorem vR_closed (J : Junction) : IsClosed (vR J) := by
  have : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
    (by intro a b; cases a <;> cases b <;> simp)
  exact (toFinite (used J)).isClosed_biUnion fun t _ => (shiftH J).isClosedMap _ (late_closed _ _ _)

theorem vR_cores (hJ : J.OK) : Disjoint (vR J) (cores J) := by
  have hL := hJ.pos
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨t, ⟨ht, y₀, hy₀⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hp
  obtain ⟨t', ht', q', ⟨y, hy, hq'⟩, e⟩ := mem_iUnion₂.1 hp'
  obtain rfl := (shiftH J).injective e
  have hc := (hJ.central.edgeCompact J.h t' ht').2 y hy
  refine disjoint_left.1 (late_off ?_ hc.2.2.2.1 (by linarith)) hq hq'
  by_cases h : t' = t
  · exact h ▸ hc.2.2.1
  · exact fun k _ hk => (hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t' t h ht' ht y hy y₀ hy₀).2.1 k (Nat.zero_le _) hk

theorem redraw_early (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) (ok : x.OK J .redraw r N₀ B₀) : EarlyA J (vR J) x := by
  intro t ht
  obtain ⟨-, σ, T, P, h0, h1, hfol⟩ := redraw_own hJ ok ht
  have hbox := first_patch (hJ.models.edgeBox J.h t ht) (hJ.models.edgeInner J.h t ht)
  have hhalf : (J.A.edge J.h t).B.area ⊆ half := (hJ.valid.2.1 J.h t ht).1.2.2
  obtain ⟨s, hs, c1, c2⟩ := cut_time P.cont h0 h1.le hfol fun h => end_off J.e (hhalf (hbox (P.start ▸ h)))
  refine early_of (fit_of_ok hJ) (redraw_box hJ ht P) (by rw [flk_eq, image_image]) (cores_hull hJ hU) hs (fun u hu => ?_)
    fun u hu => shield_hull hJ ht (hbox (c1 u hu))
  obtain ⟨k, k1, k2, k3⟩ := c2 u hu
  exact mem_biUnion (show t ∈ used J from ⟨ht, _, P.arc⟩) (mem_image_of_mem _
    (mem_late (hJ.models.edgeThrough J.h t ht) (P.half u ⟨hu.1, hu.2.trans (hs.2.trans h1.le)⟩) k1 k2 k3))

theorem vR_contact (hJ : J.OK) : Disjoint (contact J) (vR J) := disjoint_left.2 fun p hp _ => by
  obtain ⟨⟨⟨c, hc, hp⟩, -⟩, hn⟩ := hp
  exact hn (((hJ.central.midCompact J.i).2 c hc).2.1 hp)

/-- **B1 with the clause `EarlyA`.** -/
theorem seatR_early (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) : ∃ P Z V : Set Sph, SeatA J P Z ∧ IsClosed V ∧ Disjoint V Z ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .redraw r N₀ B₀ → FlanksA J P Z x ∧ EarlyA J V x := by
  obtain ⟨P, Z, -, hV, S, h⟩ := seatR hJ hU (vR_closed J) (vR_cores hJ) (vR_contact hJ)
  exact ⟨P, Z, vR J, S, vR_closed J, hV, fun r N₀ B₀ x ok => ⟨h r N₀ B₀ x ok, redraw_early hJ hU ok⟩⟩

/-! ### The shape `walk s` -/

/-- The box of the middle is off the hull of a walk. -/
theorem middle_hull (hJ : J.OK) (hs : J.allows (.walk s)) {q : Sph} (hq : shiftH J q ∈ (J.A.mid J.i).B.area) :
    q ∉ hullA (twin J s) := fun h => by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have hval := hJ.valid.1 J.i
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits s hs).1
  have e : dilation (Real.exp (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L))) q ∈ boxAt J.e (J.a * J.L) (J.A.mid J.i).B := by
    refine ⟨_, hq, ?_⟩
    show dilation (Real.exp (J.e.sign * (J.a * J.L))) (shiftH J q) = _
    rw [dil_shift, show (J.a : ℝ) * J.L + lag J = ((max J.a J.b : ℕ) : ℝ) * J.L by unfold lag; ring]
  rcases hull_split (twin_fit hJ hs) h with ⟨k, hk, h⟩ | h | h
  · have hk' : k + 1 < (J.A.edge J.h s).broad.n := hk
    refine disjoint_left.1 ap.right e (closure_mono ?_ (image_closure_subset_closure_image
      (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ h)))
    exact subset_biUnion_of_mem (u := fun k => dilation _ '' (J.A.edge J.h s).broad.patch k)
      (show k ∈ Iio _ from (Nat.lt_succ_self k).trans hk')
  · have h1 : q ∈ J.e.near (5 * J.L) := closure_near_sub (show 5 * J.L < 6 * J.L by linarith) h
    have h2 : shiftH J q ∈ J.e.near J.L := (shift_near J _ _).2 (near_mono (by linarith) h1)
    exact near_bey h2 (band_bey (by linarith) (hval.2.1 hq))
  · exact disjoint_left.1 ap.boxes e (mem_image_of_mem _ h)

/-- `V` at the shape `walk s`. -/
def vW (J : Junction) : Set Sph := wM J ∩ shiftH J ⁻¹' late (J.A.mid J.i).broad J.e ((8 - 1) * J.L)

theorem vW_closed (hJ : J.OK) : IsClosed (vW J) :=
  (N11_4Wlk.closed_wM hJ).inter ((late_closed _ _ _).preimage (shiftH J).continuous)

theorem vW_wZ (hJ : J.OK) : Disjoint (vW J) (wZ J) := by
  have hL := hJ.pos
  refine disjoint_left.2 fun q h h' => ?_
  obtain ⟨⟨y, hy, hq⟩, -⟩ := h'
  have hc := (hJ.central.midCompact J.i).2 y hy
  exact disjoint_left.1 (late_off hc.2.2.1 hc.2.2.2.2.1 (by linarith)) h.2 hq

theorem walk_early (hJ : J.OK) (hs : J.allows (.walk s)) (hy : (J.edgeK J.h s).Nonempty) (ok : x.OK J (.walk s) r N₀ B₀) :
    EarlyA (twin J s) (vW J) (twinArr J x) := by
  intro t ht
  rw [twin_value ht]
  have hL := hJ.pos
  obtain ⟨-, σ, T, P, h0, h1, hfol⟩ := walk_own hJ ok
  have B := walk_box (s := s) hJ P
  have hbox := first_patch (hJ.models.midBox J.i) (hJ.models.midInner J.i)
  have hhalf : (J.A.mid J.i).B.area ⊆ half := (hJ.valid.1 J.i).1.2.2
  obtain ⟨τ, hτ, c1, c2⟩ := cut_time P.cont h0 h1.le hfol fun h => end_off J.e (hhalf (hbox (P.start ▸ h)))
  refine early_of (twin_fit hJ hs) B (flk_wF J s (dep x)) (walk_hull hJ hs hy) hτ (fun u hu => ?_)
    fun u hu => middle_hull hJ hs (hbox (c1 u hu))
  have huI : u ∈ I := ⟨hu.1, hu.2.trans (hτ.2.trans h1.le)⟩
  obtain ⟨k, k1, k2, k3⟩ := c2 u hu
  refine ⟨B.hold u huI ?_, mem_late (hJ.models.midThrough J.i).1 (P.half u huI) k1 k2 k3⟩
  exact near_mono (show -(14 * J.L) ≤ -(5 * J.L) by linarith) (B.near u ⟨hu.1, hu.2.trans hτ.2⟩)

theorem vW_contact (hJ : J.OK) (hs : J.allows (.walk s)) : Disjoint (contact (twin J s)) (vW J) := disjoint_left.2 fun p hp h => by
  obtain ⟨⟨⟨c, hc, hp⟩, -⟩, -⟩ := hp
  exact disjoint_left.1 (wM_edge hJ hs c hc) h.1 hp

theorem edgeK_some (hJ : J.OK) (hs : J.allows (.walk s)) (hU : ∃ c, Uses (J.box (.walk s)).X J.e c) : (J.edgeK J.h s).Nonempty := by
  obtain ⟨c, hc⟩ := hU
  obtain ⟨u, -, hu, -⟩ := hJ.central.edgeArc J.h s hs c hc
  exact ⟨_, hu⟩

/-- **B2 with the clause `EarlyA`.** -/
theorem seatW_early (hJ : J.OK) (hs : J.allows (.walk s)) (hU : ∃ c, Uses (J.box (.walk s)).X J.e c) : ∃ P Z V : Set Sph,
    SeatA (twin J s) P Z ∧ IsClosed V ∧ Disjoint V Z ∧ ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J (.walk s) r N₀ B₀ →
      FlanksA (twin J s) P Z ⟨J.deep x.D, x.d, x.c, x.P⟩ ∧ EarlyA (twin J s) V ⟨J.deep x.D, x.d, x.c, x.P⟩ := by
  obtain ⟨P, Z, -, hV, S, h⟩ := seatW hJ hs hU (vW_closed hJ) (vW_wZ hJ) (vW_contact hJ hs)
  exact ⟨P, Z, vW J, S, vW_closed hJ, hV, fun r N₀ B₀ x ok => ⟨h r N₀ B₀ x ok, walk_early hJ hs (edgeK_some hJ hs hU) ok⟩⟩

end Lib.N11_4Awa
end IGBlueprint
