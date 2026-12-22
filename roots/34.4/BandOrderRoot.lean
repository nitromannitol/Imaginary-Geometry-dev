/-
Root file, not part of the library: it derives `bandOrder` from the pieces below; the open ones carry `sorry`.

Open: `room_convex` (not refereed; see RoomConvexRoot.lean).
Open: `block_lift` (not refereed; see BlockRoot.lean).
`open_times_dense` is proved: `N34_4BandDense`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled with the modules of `main` (commit e8d2a1a5).
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N15_3G1Cut

/-!
# 34.4 `bandOrder`: sub-root

Three open pieces, each a consequence of the target itself:

* `open_times_dense` : the times of the outward half contour spent in the open side are dense;
* `room_convex`      : (card 04) between two visits of a room the contour does not enter another room;
* `block_lift`       : (card 05) the closed block of a room has a lift through the exponential into
  the closed packed room which starts at the entry and ends at the exit.

Everything else is derived here: the three clauses on the marked times and the block trace, and the
existence and uniqueness of the block in disk coordinates.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

def BandRooms (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  let V := points (c.openSide z e)
  let b := incidentPair k d e
  BijOn (fun u => Complex.exp u + z) (b.1.gapRegion b.2) V ∧
    (∀ U, IsComp V U →
      ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ points (l.window z) = U) ∧
    ∀ l : Lens, l.atWalls k d e →
      IsCompact (closure (points l.dom)) ∧
      ChordChart (l.chartAt z) (onSphere (l.window z))
        (translate z (expPacked l.entry)) (translate z (expPacked l.exit)) ∧
      IsComp V (points (l.window z))

def BandOrder (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  ∀ l : Lens, l.atWalls k d e → l.orderedBlock z (c.outward z e)

/-! ## The three open pieces -/

/-- The outward half contour has a dense set of times in the open side. -/
theorem open_times_dense (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e : Side, unitInterval ⊆ closure {s : ℝ | s ∈ unitInterval ∧
      ((ordinaryContour k (h x)).outward z e).run s
        ∈ onSphere ((ordinaryContour k (h x)).openSide z e)} := by
  sorry

/-- Card 04: a room is visited without an excursion into another room. -/
theorem room_convex (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ t ∈ Icc s u,
        ((ordinaryContour k (h x)).outward z e).run t
          ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
        ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z) := by
  sorry

/-- Card 05: the block of a room lifts to the closed packed room, from the entry to the exit. -/
theorem block_lift (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∃ q p : RawCurve, (∀ u, q u ∈ closure l.room) ∧
        (∀ u, p u = translate z (expPacked (q u))) ∧ q 0 = l.entry ∧ q 1 = l.exit ∧
        Curve.ofRaw p = l.block z ((ordinaryContour k (h x)).outward z e) := by
  sorry

/-! ## Deterministic part -/

theorem expPacked_packed (w : ℂ) : expPacked (packed w) = pt (Complex.exp w) := by
  have h1 := N29_5.abs_squeeze_lt w.re
  have hre : ∀ a : ℝ, |a| = 1 → packed w ≠ pt (a : ℂ) := by
    intro a ha h
    rw [N29_5.packed_eq] at h
    have h2 := congrArg Complex.re (OnePoint.coe_injective h)
    simp only [N29_5.dia, Complex.ofReal_re] at h2
    rw [h2, ha] at h1
    exact lt_irrefl _ h1
  have hm : packed w ≠ pt (-1) := by simpa using hre (-1) (by simp)
  have hq : packed w ≠ pt 1 := by simpa using hre 1 (by simp)
  unfold expPacked
  rw [if_neg hm, if_neg hq, N29_5.unpack_packed]

theorem translate_expPacked_packed (z w : ℂ) :
    translate z (expPacked (packed w)) = pt (Complex.exp w + z) := by
  rw [expPacked_packed]
  rfl

theorem continuous_packed' : Continuous packed := by
  have h : packed = fun w => pt (N29_5.dia w) := funext N29_5.packed_eq
  rw [h]
  exact OnePoint.continuous_coe.comp N29_5.continuous_dia

/-- A left inverse of a continuous map on a compact set is continuous on the image. -/
theorem continuousOn_leftInv {α β : Type} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] {f : α → β} {g : β → α} {K : Set α} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hgf : ∀ x ∈ K, g (f x) = x) : ContinuousOn g (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (K ∩ C),
    ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hgf x hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, _⟩
    refine ⟨?_, ⟨x, hx.1, rfl⟩⟩
    rw [mem_preimage, hgf x hx.1]
    exact hx.2

/-- Matching of exponential projections lifts, for lifts with a common start. -/
theorem matchCost_lift {K : Set ℂ} (hK : IsCompact K) (z : ℂ) (q₁ q₂ p₁ p₂ : RawCurve)
    (w₁ w₂ : unitInterval → ℂ) (hc₁ : Continuous w₁) (hc₂ : Continuous w₂)
    (hm₁ : ∀ u, w₁ u ∈ K) (hm₂ : ∀ u, w₂ u ∈ K)
    (hq₁ : ∀ u, q₁ u = packed (w₁ u)) (hq₂ : ∀ u, q₂ u = packed (w₂ u))
    (hp₁ : ∀ u, p₁ u = pt (Complex.exp (w₁ u) + z))
    (hp₂ : ∀ u, p₂ u = pt (Complex.exp (w₂ u) + z))
    (h0 : w₁ 0 = w₂ 0) (h : matchCost p₁ p₂ = 0) : matchCost q₁ q₂ = 0 := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  refine le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  -- uniform continuity of the packing on `K`
  obtain ⟨η, hη, hpack⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous continuous_packed'.continuousOn) (ε / 2) (half_pos hε)
  -- the planar points and the inverse of `pt` on them
  set M : Set ℂ := (fun w => Complex.exp w + z) '' K with hM
  have hMc : IsCompact M := hK.image (by fun_prop)
  have hptc : ContinuousOn (fun x : Sph => x.elim 0 id) (pt '' M) :=
    continuousOn_leftInv (f := pt) hMc OnePoint.continuous_coe.continuousOn (fun _ _ => rfl)
  -- a lower bound for the exponential on `K`
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  set c : ℝ := Real.exp (-B) with hc
  have hcpos : 0 < c := Real.exp_pos _
  have hclow : ∀ w ∈ K, c ≤ ‖Complex.exp w‖ := by
    intro w hw
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h1 := Complex.abs_re_le_norm w
    have h2 := neg_le_abs w.re
    linarith [hB w hw]
  set ρ : ℝ := min (η / 4) (1 / 8) with hρ
  have hρpos : 0 < ρ := lt_min (by linarith) (by norm_num)
  obtain ⟨δ, hδ, hinv⟩ := Metric.uniformContinuousOn_iff.1
    ((hMc.image OnePoint.continuous_coe).uniformContinuousOn_of_continuous hptc)
    (ρ * c) (mul_pos hρpos hcpos)
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (show matchCost p₁ p₂ < δ by rw [h]; exact hδ)
  set d : unitInterval → ℂ := fun u => w₁ u - w₂ (e u) with hd
  have hdc : Continuous d := hc₁.sub (hc₂.comp e.continuous)
  have hexp : ∀ u, ‖Complex.exp (d u) - 1‖ < ρ := by
    intro u
    have h1 : dist (p₁ u) (p₂ (e u)) < δ :=
      (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc p₁ p₂ e u).trans_lt he)
    have h2 := hinv (p₁ u) (by rw [hp₁]; exact mem_image_of_mem _ (mem_image_of_mem _ (hm₁ u)))
      (p₂ (e u)) (by rw [hp₂]; exact mem_image_of_mem _ (mem_image_of_mem _ (hm₂ _))) h1
    rw [hp₁, hp₂] at h2
    change dist (Complex.exp (w₁ u) + z) (Complex.exp (w₂ (e u)) + z) < ρ * c at h2
    rw [dist_add_right, dist_eq_norm] at h2
    have h3 : Complex.exp (w₁ u) - Complex.exp (w₂ (e u))
        = (Complex.exp (d u) - 1) * Complex.exp (w₂ (e u)) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      simp [hd]
    rw [h3, norm_mul] at h2
    have h4 := hclow _ (hm₂ (e u))
    by_contra hcon
    push_neg at hcon
    exact absurd h2 (not_lt.2 (mul_le_mul hcon h4 hcpos.le (norm_nonneg _)))
  have hsmall : ∀ u, ‖d u‖ ≤ 1 / 2 → ‖d u‖ ≤ 2 * ρ := by
    intro u hu
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := d u) (hu.trans (by norm_num))
    have h2 : ‖d u‖ ≤ ‖Complex.exp (d u) - 1‖ + ‖Complex.exp (d u) - 1 - d u‖ := by
      have h3 := norm_sub_le (Complex.exp (d u) - 1) (Complex.exp (d u) - 1 - d u)
      rwa [sub_sub_cancel] at h3
    have h4 : ‖d u‖ ^ 2 ≤ ‖d u‖ * (1 / 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    linarith [hexp u]
  have hρ8 : ρ ≤ 1 / 8 := min_le_right _ _
  have hρη : ρ ≤ η / 4 := min_le_left _ _
  have hd0 : d 0 = 0 := by
    have he0 : e 0 = 0 := by
      have := e.map_bot
      exact this
    simp [hd, he0, h0]
  have hall : ∀ u, ‖d u‖ < 1 / 2 := by
    set S : Set unitInterval := {u | ‖d u‖ < 1 / 2} with hS
    have hSo : IsOpen S := isOpen_lt hdc.norm continuous_const
    have hSc : IsClosed S := by
      have : S = {u | ‖d u‖ ≤ 1 / 4} := by
        ext u
        constructor
        · intro hu
          have := hsmall u (le_of_lt hu)
          exact this.trans (by linarith)
        · intro (hu : ‖d u‖ ≤ 1 / 4)
          exact lt_of_le_of_lt hu (by norm_num)
      rw [this]
      exact isClosed_le hdc.norm continuous_const
    have hSne : S.Nonempty := ⟨0, by
      show ‖d 0‖ < 1 / 2
      rw [hd0, norm_zero]; norm_num⟩
    have hSu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ hSne
    intro u
    exact (hSu.symm ▸ mem_univ u : u ∈ S)
  refine (CurveBorel.matchCost_le_mc q₁ q₂ e).trans (CurveBorel.mc_le _ _ e fun u => ?_)
  have h1 : dist (w₁ u) (w₂ (e u)) < η := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hsmall u (hall u).le) (by linarith)
  have h2 := hpack _ (hm₁ u) _ (hm₂ (e u)) h1
  rw [hq₁, hq₂]
  calc sdist (packed (w₁ u)) (packed (w₂ (e u)))
      ≤ Real.pi / 2 * dist (packed (w₁ u)) (packed (w₂ (e u))) := CurveBorel.sdist_le_dist _ _
    _ ≤ Real.pi / 2 * (ε / 2) := mul_le_mul_of_nonneg_left h2.le (by positivity)
    _ ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hε.le]

/-- A point of the closed lifted room over an interior point is that interior point. -/
theorem lift_unique_interior {D G : Set ℂ} {z : ℂ} (hD : IsOpen D) (hDG : D ⊆ G)
    (hinj : InjOn (fun u => Complex.exp u + z) G) {w w' : ℂ} (hw : w ∈ D) (hw' : w' ∈ closure D)
    (he : Complex.exp w' = Complex.exp w) : w' = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  set τ : ℂ := n * (2 * π * Complex.I) with hτ
  have ho : IsOpen {y : ℂ | y - τ ∈ D} := hD.preimage (continuous_id.sub continuous_const)
  have hmem : w' ∈ {y : ℂ | y - τ ∈ D} := by
    show w' - τ ∈ D
    rw [hn, add_sub_cancel_right]; exact hw
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hw' _ ho hmem
  have hexp : Complex.exp y = Complex.exp (y - τ) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by rw [← hτ]; ring⟩
  have h1 : y = y - τ := hinj (hDG hy2) (hDG hy1) (by
    show Complex.exp y + z = Complex.exp (y - τ) + z
    rw [hexp])
  have h2 : τ = 0 := by linear_combination h1
  rw [hn, h2, add_zero]

/-- The assembly for one room. -/
theorem ordered_of_pieces {z : ℂ} {l : Lens} {a : Curve} {V G : Set ℂ}
    (hvalid : l.valid) (hDG : points l.dom ⊆ G)
    (hinj : InjOn (fun u => Complex.exp u + z) G)
    (hcpt : IsCompact (closure (points l.dom)))
    (hch : ChordChart (l.chartAt z) (onSphere (l.window z))
        (translate z (expPacked l.entry)) (translate z (expPacked l.exit)))
    (hcomp : IsComp V (points (l.window z)))
    (htrace : pt '' V ⊆ a.trace)
    (hdense : unitInterval ⊆ closure {s : ℝ | s ∈ unitInterval ∧ a.run s ∈ pt '' V})
    (hconv : ∀ s ∈ l.hits z a, ∀ u ∈ l.hits z a, ∀ t ∈ Icc s u,
        a.run t ∈ pt '' V → a.run t ∈ onSphere (l.window z))
    (hlift : ∃ q p : RawCurve, (∀ u, q u ∈ closure l.room) ∧
        (∀ u, p u = translate z (expPacked (q u))) ∧ q 0 = l.entry ∧ q 1 = l.exit ∧
        Curve.ofRaw p = l.block z a) :
    l.orderedBlock z a := by
  set W : Set ℂ := points (l.window z) with hW
  obtain ⟨v, hvV, hWv⟩ := hcomp
  have hWV : W ⊆ V := by rw [hWv]; exact connectedComponentIn_subset _ _
  have hWne : W.Nonempty := ⟨v, by rw [hWv]; exact mem_connectedComponentIn hvV⟩
  have hWtr : onSphere (l.window z) ⊆ a.trace := (image_mono hWV).trans htrace
  have hmem : ∀ s, s ∈ l.hits z a ↔ s ∈ unitInterval ∧ a.run s ∈ onSphere (l.window z) :=
    fun _ => Iff.rfl
  have hreach : ∀ y ∈ onSphere (l.window z), ∃ s ∈ l.hits z a, a.run s = y := by
    intro y hy
    obtain ⟨s, hs, hsy⟩ := hWtr hy
    exact ⟨s, (hmem s).2 ⟨hs, by rw [hsy]; exact hy⟩, hsy⟩
  have hne : (l.hits z a).Nonempty := by
    obtain ⟨w, hw⟩ := hWne
    obtain ⟨s, hs, _⟩ := hreach (pt w) (mem_image_of_mem _ hw)
    exact ⟨s, hs⟩
  have hbb : BddBelow (l.hits z a) := ⟨0, fun s hs => ((hmem s).1 hs).1.1⟩
  have hba : BddAbove (l.hits z a) := ⟨1, fun s hs => ((hmem s).1 hs).1.2⟩
  set m := sInf (l.hits z a) with hm
  set M := sSup (l.hits z a) with hM
  have hsub : l.hits z a ⊆ Icc m M := fun s hs => ⟨csInf_le hbb hs, le_csSup hba hs⟩
  have hm0 : 0 ≤ m := le_csInf hne fun s hs => ((hmem s).1 hs).1.1
  have hM1 : M ≤ 1 := csSup_le hne fun s hs => ((hmem s).1 hs).1.2
  have hmM : m ≤ M := by
    obtain ⟨s, hs⟩ := hne
    exact (hsub hs).1.trans (hsub hs).2
  have hcl : closure (l.hits z a) = Icc m M := by
    refine Subset.antisymm (closure_minimal hsub isClosed_Icc) ?_
    rcases eq_or_lt_of_le hmM with heq | hlt
    · intro t ht
      obtain ⟨s, hs⟩ := hne
      have h1 := hsub hs
      rw [← heq] at h1 ht
      have h2 : s = t := by
        rw [le_antisymm h1.2 h1.1, le_antisymm ht.2 ht.1]
      exact subset_closure (h2 ▸ hs)
    · rw [← closure_Ioo hlt.ne]
      refine closure_minimal ?_ isClosed_closure
      intro t ht
      rw [mem_closure_iff]
      intro o ho hto
      have htI : t ∈ unitInterval := ⟨hm0.trans ht.1.le, ht.2.le.trans hM1⟩
      obtain ⟨d, ⟨hdo, hdm⟩, hdI, hdV⟩ :=
        mem_closure_iff.1 (hdense htI) (o ∩ Ioo m M) (ho.inter isOpen_Ioo) ⟨hto, ht⟩
      obtain ⟨s, hs, hsd⟩ := exists_lt_of_csInf_lt hne hdm.1
      obtain ⟨u, hu, hdu⟩ := exists_lt_of_lt_csSup hne hdm.2
      exact ⟨d, hdo, (hmem d).2 ⟨hdI, hconv s hs u hu d ⟨hsd.le, hdu.le⟩ hdV⟩⟩
  have hbt : (l.block z a).trace = a.run '' Icc m M := N15_1.trace_part a hm0 hmM hM1
  have htr : (l.block z a).trace = closure (onSphere (l.window z)) := by
    rw [hbt]
    refine Subset.antisymm ?_ (closure_minimal ?_
      (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed)
    · rw [← hcl]
      refine (image_closure_subset_closure_image (N17_2Window.continuous_run a)).trans ?_
      exact closure_mono (image_subset_iff.2 fun s hs => ((hmem s).1 hs).2)
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := hreach y hy
      exact mem_image_of_mem _ (hsub hs)
  refine ⟨hne, hcl, htr, ?_⟩
  -- coordinates
  obtain ⟨q, p, hq, hpq, hq0, hq1, hpb⟩ := hlift
  have hchartc : ContinuousOn l.chart (closure half) := hvalid.2.2.1
  have hbij : BijOn l.chart (closure half) (closure l.room) := hvalid.2.2.2.1
  have hHc : IsCompact (closure half) := isClosed_closure.isCompact
  have hRc : IsCompact (closure l.room) := isClosed_closure.isCompact
  have hFc : ContinuousOn (l.chartAt z) (closure half) := hch.1.2
  set g : Sph → Sph := Function.invFunOn l.chart (closure half) with hg
  have hgl : ∀ x ∈ closure half, g (l.chart x) = x := fun x hx =>
    hbij.injOn.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g (closure l.room) := by
    rw [← hbij.image_eq]
    exact continuousOn_leftInv hHc hchartc hgl
  have hgm : ∀ y ∈ closure l.room, g y ∈ closure half ∧ l.chart (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (hbij.surjOn hy), Function.invFunOn_eq (hbij.surjOn hy)⟩
  set r₀ : RawCurve := N17_2Chart.comp g q hgc hq with hr₀
  have hr₀m : ∀ u, r₀ u ∈ closure half := fun u => (hgm _ (hq u)).1
  have hr₀c : ∀ u, l.chart (r₀ u) = q u := fun u => (hgm _ (hq u)).2
  -- the closed packed room
  have hroom : closure l.room = packed '' closure (points l.dom) := by
    have hi : IsClosed (packed '' closure (points l.dom)) :=
      (hcpt.image continuous_packed').isClosed
    exact Subset.antisymm (closure_minimal (image_mono subset_closure) hi)
      (image_closure_subset_closure_image continuous_packed')
  have hunp : ContinuousOn unpack (closure l.room) := by
    rw [hroom]
    exact continuousOn_leftInv hcpt continuous_packed'.continuousOn
      (fun x _ => N29_5.unpack_packed x)
  have hlog : ∀ y ∈ closure l.room, unpack y ∈ closure (points l.dom) ∧ packed (unpack y) = y := by
    intro y hy
    rw [hroom] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [N29_5.unpack_packed]
    exact ⟨hw, rfl⟩
  -- the range of the lift is the whole closed room
  have hDo : IsOpen (points l.dom) := l.dom.isOpen
  have hWeq : ∀ w ∈ points l.dom, Complex.exp w + z ∈ W := by
    intro w hw
    have ho : IsOpen ((fun x => x + z) '' l.physical) :=
      (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ hDo)
    show Complex.exp w + z ∈ interior ((fun x => x + z) '' l.physical)
    rw [ho.interior_eq]
    exact ⟨Complex.exp w, mem_image_of_mem _ hw, rfl⟩
  have hrange : range q = closure l.room := by
    refine Subset.antisymm (range_subset_iff.2 hq) (closure_minimal ?_
      (isCompact_range q.continuous).isClosed)
    rintro _ ⟨w, hw, rfl⟩
    have hy : pt (Complex.exp w + z) ∈ (l.block z a).trace := by
      rw [htr]; exact subset_closure (mem_image_of_mem _ (hWeq w hw))
    rw [← hpb, N15_3G1Cut.trace_ofRaw] at hy
    obtain ⟨u, hu⟩ := hy
    obtain ⟨hw', hqu⟩ := hlog _ (hq u)
    rw [hpq, ← hqu, translate_expPacked_packed] at hu
    have he : Complex.exp (unpack (q u)) = Complex.exp w :=
      add_right_cancel (OnePoint.coe_injective hu)
    have := lift_unique_interior hDo hDG hinj hw hw' he
    exact ⟨u, by rw [← hqu, this]⟩
  have hentry : l.entry = l.chart (pt 0) := rfl
  have hexit : l.exit = l.chart pole := rfl
  -- projection of a lift in disk coordinates
  have hmap : ∀ b : Curve, b.trace ⊆ closure half → ∀ (hm : ∀ u, b.rep u ∈ closure half),
      b.map (l.chartAt z) = Curve.ofRaw (N17_2Chart.comp (l.chartAt z) b.rep hFc hm) :=
    fun b hb _ => N17_2Chart.map_eq hHc hb hFc
  have hpF : ∀ u, p u = l.chartAt z (r₀ u) := by
    intro u
    rw [hpq]
    show translate z (expPacked (q u)) = translate z (expPacked (l.chart (r₀ u)))
    rw [hr₀c]
  refine ⟨Curve.ofRaw r₀, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [N4_3Rep.start_ofRaw]
    show g (q 0) = pt 0
    rw [hq0, hentry]
    exact hgl _ N17_2Chart.pt_zero_mem
  · rw [N4_3Rep.finish_ofRaw]
    show g (q 1) = pole
    rw [hq1, hexit]
    exact hgl _ N17_2Chart.pole_mem
  · rw [N15_3G1Cut.trace_ofRaw]
    refine Subset.antisymm (range_subset_iff.2 hr₀m) fun x hx => ?_
    have h1 : l.chart x ∈ range q := by rw [hrange]; exact hbij.mapsTo hx
    obtain ⟨u, hu⟩ := h1
    refine ⟨u, ?_⟩
    show g (q u) = x
    rw [hu]; exact hgl x hx
  · have hb : (Curve.ofRaw r₀).trace ⊆ closure half := by
      rw [N15_3G1Cut.trace_ofRaw]; exact range_subset_iff.2 hr₀m
    have hm : ∀ u, (Curve.ofRaw r₀).rep u ∈ closure half := fun u =>
      hb (N17_2Chart.rep_mem_trace _ u)
    rw [hmap _ hb hm, ← hpb]
    have h0 : matchCost (Curve.ofRaw r₀).rep r₀ = 0 :=
      matchCost_eq_zero_of_ofRaw_eq (CurveMeas.ofRaw_rep _)
    have h1 := N17_2Chart.matchCost_comp_eq_zero hHc hFc hm hr₀m h0
    have h2 : N17_2Chart.comp (l.chartAt z) r₀ hFc hr₀m = p :=
      ContinuousMap.ext fun u => (hpF u).symm
    rw [h2] at h1
    exact Quot.sound h1
  · rintro b ⟨hb0, _, hbtr, hbm⟩
    have hbs : b.trace ⊆ closure half := hbtr.subset
    have hm : ∀ u, b.rep u ∈ closure half := fun u => hbs (N17_2Chart.rep_mem_trace b u)
    have hq'm : ∀ u, l.chart (b.rep u) ∈ closure l.room := fun u => hbij.mapsTo (hm u)
    set q' : RawCurve := N17_2Chart.comp l.chart b.rep hchartc hm with hq'
    set p' : RawCurve := N17_2Chart.comp (l.chartAt z) b.rep hFc hm with hp'
    have h1 : matchCost p' p = 0 :=
      matchCost_eq_zero_of_ofRaw_eq ((hmap b hbs hm).symm.trans (hbm.trans hpb.symm))
    have hw : ∀ (c : RawCurve), (∀ u, c u ∈ closure l.room) →
        Continuous fun u => unpack (c u) := fun c hc => hunp.comp_continuous c.continuous hc
    have hr0 : b.rep 0 = pt 0 := by
      rw [← hb0]
      conv_rhs => rw [← CurveMeas.ofRaw_rep b, N4_3Rep.start_ofRaw]
    have h00 : q' 0 = q 0 := by
      show l.chart (b.rep 0) = q 0
      rw [hr0, hq0, hentry]
    have hpl : ∀ (c : RawCurve), (∀ u, c u ∈ closure l.room) → ∀ u,
        translate z (expPacked (c u)) = pt (Complex.exp (unpack (c u)) + z) := by
      intro c hc u
      conv_lhs => rw [← (hlog _ (hc u)).2]
      exact translate_expPacked_packed _ _
    have h2 : matchCost q' q = 0 :=
      matchCost_lift hcpt z q' q p' p (fun u => unpack (q' u)) (fun u => unpack (q u))
        (hw q' hq'm) (hw q hq) (fun u => (hlog _ (hq'm u)).1) (fun u => (hlog _ (hq u)).1)
        (fun u => (hlog _ (hq'm u)).2.symm) (fun u => (hlog _ (hq u)).2.symm)
        (fun u => by
          show translate z (expPacked (q' u)) = _
          exact hpl q' hq'm u)
        (fun u => by rw [hpq]; exact hpl q hq u)
        (by rw [h00]) h1
    have h3 := N17_2Chart.matchCost_comp_eq_zero hRc hgc hq'm hq h2
    have h4 : N17_2Chart.comp g q' hgc hq'm = b.rep :=
      ContinuousMap.ext fun u => hgl _ (hm u)
    rw [h4] at h3
    exact (CurveMeas.ofRaw_rep b).symm.trans (Quot.sound h3)

/-! ## The target -/

theorem bandOrder (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e, BandOrder k z (wallData L R x) (ordinaryContour k (h x)) e := by
  filter_upwards [hg, open_times_dense k P z h L R hk hu hp hl hr,
    room_convex k P z h L R hk hu hp hl hr hg, block_lift k P z h L R hk hu hp hl hr hg]
    with x hR hD hC hB
  intro e l hwall
  obtain ⟨hinj, -, hrooms⟩ := hR e
  obtain ⟨hcpt, hch, hcomp⟩ := hrooms l hwall
  refine ordered_of_pieces (V := points ((ordinaryContour k (h x)).openSide z e))
    hwall.1.1 ?_ hinj.injOn hcpt hch hcomp ?_ (hD e) (hC e l hwall) (hB e l hwall)
  · obtain ⟨y, hy, hD'⟩ := hwall.1.2.1
    rw [hD']
    exact connectedComponentIn_subset _ _
  · have h1 : pt '' points ((ordinaryContour k (h x)).openSide z e)
        ⊆ ((ordinaryContour k (h x)).side z e).trace :=
      image_subset_iff.2 interior_subset
    refine h1.trans (Eq.subset ?_)
    unfold Contour.outward Side.select
    split_ifs
    · exact (N14_1.trace_rev_eq _).symm
    · rfl

end IGBlueprint.Lib.N34_4

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  while !st.isEmpty do
    let d := st.back!
    st := st.pop
    if let some ci := env.find? d then
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then
        used := used ++ v.getUsedConstants
      if used.contains ``sorryAx then out := out.push d
      for u in used do
        if !seen.contains u then
          seen := seen.insert u
          st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open: {out.toList}"

#leftovers IGBlueprint.Lib.N34_4.bandOrder
