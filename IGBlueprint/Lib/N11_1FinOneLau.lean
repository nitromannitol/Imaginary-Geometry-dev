import IGBlueprint.Lib.N11_1FinOneGeo
import IGBlueprint.Lib.N11_1FinNor
import IGBlueprint.Lib.N14_1LocalField

/-! # Node 11.1, `PhaseOne`: the two frozen launches

`lau s k t`: the launch `t` of a twin with its normal word. On every valid nest whose outer base consists of
genuine boundary points it is valid (`lau_valid`), the two launches match (`lau_matches`), and the local
field is a reading of the field in the common coordinate (`local_eq`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinOne

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinWord
open IGBlueprint.Lib.N7_1N (fw)
open IGBlueprint.Lib.N4_6LaunchGeometry (closedValue)

variable {k : ℝ} {s : Twin} {t : Bool} {N : Nest}

/-! ### Heights are continuous from the right -/

theorem heights_rc (k : ℝ) (w : Word) (x : ℝ) : ∀ᶠ y in 𝓝[>] x, w.heights k y = w.heights k x := by
  have h1 : ∀ l : List (ℝ × ℝ), ∀ᶠ y in 𝓝[>] x, ∀ m ∈ l, (m.1 ≤ y ↔ m.1 ≤ x) := by
    intro l
    have h := (Filter.eventually_all_finite (l := 𝓝[>] x) (Finset.finite_toSet l.toFinset)
      (p := fun m y => (m.1 ≤ y ↔ m.1 ≤ x))).2 fun m _ => by
        rcases le_or_gt m.1 x with h | h
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hy)⟩
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
          exact ⟨fun h2 => absurd hy (not_lt.2 h2), fun h2 => absurd h (not_lt.2 h2)⟩
    filter_upwards [h] with y hy m hm using hy m (by simpa using hm)
  have hs : ∀ᶠ y in 𝓝[>] x, (y < 0 ↔ x < 0) := by
    rcases lt_or_ge x 0 with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      exact ⟨fun _ => h, fun _ => hy⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun h2 => absurd h2 (not_lt.2 (h.trans (le_of_lt hy))), fun h2 => absurd h2 (not_lt.2 h)⟩
  filter_upwards [h1 w.left, h1 w.right, hs] with y h2 h3 h4
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have e1 : (w.left.map fun m => if y < m.1 then m.2 else 0) =
      w.left.map fun m => if x < m.1 then m.2 else 0 := by
    refine List.map_congr_left fun m hm => ?_
    simp only [← not_le, h2 m hm]
  have e2 : (w.right.map fun m => if m.1 ≤ y then m.2 else 0) =
      w.right.map fun m => if m.1 ≤ x then m.2 else 0 := by
    refine List.map_congr_left fun m hm => ?_
    simp only [h3 m hm]
  rw [e1, e2]
  simp only [h4]

/-! ### The boundary values -/

theorem b_continuousAt (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) : ContinuousAt (s.b t) x := by
  have h1 : ContinuousWithinAt (fun y : ℝ => (s.E t (y : ℂ)).re) s.G x := by
    refine continuous_re.continuousAt.comp_continuousWithinAt ?_
    exact ((contE h) (x : ℂ) (Or.inr ⟨x, hx, rfl⟩)).comp continuous_ofReal.continuousWithinAt
      fun y hy => Or.inr ⟨y, hy, rfl⟩
  have h2 := h1.continuousAt (h.op.mem_nhds hx)
  refine h2.congr (Eventually.of_forall fun y => ?_)
  show (s.E t (y : ℂ)).re = _
  rw [E_real, ofReal_re]

theorem b_right (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) :
    Tendsto (s.b t) (𝓝[>] x) (𝓝[>] (s.b t x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(b_continuousAt h hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.op.mem_nhds hx)] with y h1 h2
  exact h.mono t hx h2 h1

theorem b_left (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) :
    Tendsto (s.b t) (𝓝[<] x) (𝓝[<] (s.b t x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(b_continuousAt h hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.op.mem_nhds hx)] with y h1 h2
  exact h.mono t h2 hx h1

theorem heights_at (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) :
    (s.w false).heights k (s.b false x) = (s.w true).heights k (s.b true x) := by
  have h1 : ∀ᶠ y in 𝓝[>] x, (s.w false).heights k (s.b false y) = (s.w true).heights k (s.b true y) :=
    (h.heights x hx).filter_mono (nhdsWithin_mono x fun y (hy : x < y) => ne_of_gt hy)
  obtain ⟨y, e1, e2, e3⟩ := (h1.and (((b_right (t := false) h hx).eventually (heights_rc k _ _)).and
    ((b_right (t := true) h hx).eventually (heights_rc k _ _)))).exists
  rw [← e2, ← e3, e1]

/-! ### The launches -/

/-- The launch `t` of a twin, with its normal word. -/
def lau (s : Twin) (k : ℝ) (t : Bool) : Launch :=
  ⟨fw k (s.w t), atInfinity (closedValue (s.f t)), s.a t⟩

theorem embed_pt (h : s.Ok k) {z : ℂ} (hz : z ∈ s.dom) : (lau s k t).embed (pt z) = pt (s.E t z) :=
  congrArg pt (closed_eq h hz)

theorem coord_eq (h : s.Ok k) : EqOn (localCoord (lau s k t).embed) (s.f t) QuantumZipper.H :=
  fun _ hz => (closed_eq h (Or.inl hz)).trans (E_up hz)

theorem wall_eq (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) : (lau s k t).wall x = s.b t x := by
  show (value ((lau s k t).embed (pt (x : ℂ)))).re = _
  rw [embed_pt h (Or.inr ⟨x, hx, rfl⟩), E_real]
  exact ofReal_re _

theorem exists_Ioo (h : s.Ok k) (hc : s.G.OrdConnected) {l r : ℝ} (hl : l ∈ s.G) (hr : r ∈ s.G) :
    ∃ l' r', l' < l ∧ r < r' ∧ Ioo l' r' ⊆ s.G := by
  obtain ⟨l', h1, h2⟩ := ((eventually_mem_nhds_iff.2 (h.op.mem_nhds hl)).filter_mono
    (nhdsWithin_le_nhds (s := Iio l)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨r', h3, h4⟩ := ((eventually_mem_nhds_iff.2 (h.op.mem_nhds hr)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi r)) |>.and self_mem_nhdsWithin).exists
  exact ⟨l', r', h2, h4, Ioo_subset_Icc_self.trans (hc.out (mem_of_mem_nhds h1) (mem_of_mem_nhds h3))⟩

theorem lau_valid (hk : 0 < k) (h : s.Ok k) (hc : s.G.OrdConnected) (hN : N.valid)
    (hG : N.outer.flat ⊆ s.G) : (lau s k t).valid N := by
  have hO := hN.2.2.1
  have hlr : N.outer.l ≤ N.outer.r := hO.1.le.trans hO.2.1.le
  obtain ⟨l, r, hl, hr, hsub⟩ := exists_Ioo h hc (hG (left_mem_Icc.2 hlr)) (hG (right_mem_Icc.2 hlr))
  refine (N4_6LaunchGeometry.reflected_launch_valid hN (h.diff t) (h.inj t) (h.maps t) (h.lift t)
    (l := l) (r := r) (fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩) (fun x hx => hext h (hsub hx))
    ?_ (ready_norm hk (h.ready t))).1
  have h0 := h.ext t 0 h.zero
  rw [h.base t, ofReal_zero] at h0
  exact h0

/-- The points of the closed outer cap are in the common domain. -/
theorem mem_cap (hN : N.valid) (hG : N.outer.flat ⊆ s.G) {p : Sph}
    (hp : p ∈ closure (onSphere N.outer.inside)) : ∃ z ∈ s.dom, p = pt z := by
  have hC := hN.2.2.1
  have hne : p ≠ pole := fun he => hC.2.2.2.2.2.2.2 (he ▸ hp)
  have hpt := N4_5.pt_value' hne
  have hhalf : p ∈ closure half := closure_mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, N4_1.inside_le_hWin hC hz, rfl⟩) hp
  have h0 : 0 ≤ (value p).im := N1_1.mem_closure_half (by rw [hpt]; exact hhalf)
  refine ⟨value p, mem_dom_of h0 fun e => hG ?_, hpt.symm⟩
  refine N4_6LaunchGeometry.cap_real_mem_flat hC ?_
  have e2 : value p = (((value p).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [e])
  show pt (((value p).re : ℝ) : ℂ) ∈ _
  rw [← e2, hpt]
  exact hp

theorem lau_matches (hk : 0 < k) (h : s.Ok k) (hN : N.valid) (hG : N.outer.flat ⊆ s.G) :
    (lau s k false).matchesOn N k (lau s k true) := by
  intro x hx
  have hxG : x ∈ s.G := hG ⟨hx.1.le, hx.2.le⟩
  have harg : ∀ t, Tendsto (lau s k t).arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0) := fun t =>
    (h.arg t x hxG).mono_left (nhdsWithin_mono _ (N4_1.inside_le_hWin hN.2.2.1))
  rw [wall_eq h hxG, wall_eq h hxG]
  refine ⟨?_, ⟨0, harg false, harg true⟩, fun _ => ?_⟩
  · show s.b false x ∈ (fw k (s.w false)).marks ↔ s.b true x ∈ (fw k (s.w true)).marks
    by_cases hx0 : x = 0
    · rw [hx0, h.base, h.base]
      exact iff_of_true (zero_mem_marks _) (zero_mem_marks _)
    have hb : ∀ t, s.b t x ≠ 0 := fun t e =>
      hx0 ((h.mono t).injOn hxG h.zero (e.trans (h.base t).symm))
    -- the heights of the second word at the first boundary value
    rw [marks_norm hk (h.ready false).1 (hb false), marks_norm hk (h.ready true).1 (hb true)]
    have key : ∀ {l : Filter ℝ} {l₁ l₂ : Filter ℝ} [NeBot l] [NeBot l₁] [NeBot l₂] {c₁ c₂ : ℝ},
        (∀ᶠ y in l, (s.w false).heights k (s.b false y) = (s.w true).heights k (s.b true y)) →
        Tendsto (s.b false) l l₁ → Tendsto (s.b true) l l₂ →
        (∀ᶠ y in l₁, (s.w false).heights k y = c₁) → (∀ᶠ y in l₂, (s.w true).heights k y = c₂) →
        limUnder l₁ ((s.w false).heights k) = limUnder l₂ ((s.w true).heights k) := by
      intro l l₁ l₂ _ _ _ c₁ c₂ h1 h2 h3 h4 h5
      have e4 : limUnder l₁ ((s.w false).heights k) = c₁ :=
        (tendsto_const_nhds.congr' (h4.mono fun y hy => hy.symm)).limUnder_eq
      have e5 : limUnder l₂ ((s.w true).heights k) = c₂ :=
        (tendsto_const_nhds.congr' (h5.mono fun y hy => hy.symm)).limUnder_eq
      obtain ⟨y, a1, a2, a3⟩ := (h1.and ((h2.eventually h4).and (h3.eventually h5))).exists
      rw [e4, e5, ← a2, ← a3, a1]
    have hR : InteractingSLE.PiecewiseConstantBoundaryData.rightLim ((s.w false).heights k) (s.b false x) =
        InteractingSLE.PiecewiseConstantBoundaryData.rightLim ((s.w true).heights k) (s.b true x) := by
      obtain ⟨c₁, h1⟩ := heights_right k (s.w false) (s.b false x)
      obtain ⟨c₂, h2⟩ := heights_right k (s.w true) (s.b true x)
      exact key (l := 𝓝[>] x) ((h.heights x hxG).filter_mono (nhdsWithin_mono x fun y (hy : x < y) => ne_of_gt hy))
        (b_right h hxG) (b_right h hxG) h1 h2
    have hL : InteractingSLE.PiecewiseConstantBoundaryData.leftLim ((s.w false).heights k) (s.b false x) =
        InteractingSLE.PiecewiseConstantBoundaryData.leftLim ((s.w true).heights k) (s.b true x) := by
      obtain ⟨c₁, h1⟩ := heights_left k (s.w false) (s.b false x)
      obtain ⟨c₂, h2⟩ := heights_left k (s.w true) (s.b true x)
      exact key (l := 𝓝[<] x) ((h.heights x hxG).filter_mono (nhdsWithin_mono x fun y (hy : y < x) => ne_of_lt hy))
        (b_left h hxG) (b_left h hxG) h1 h2
    rw [hR, hL]
  · show (fw k (s.w false)).heights k _ = (fw k (s.w true)).heights k _
    rw [heights_norm hk (h.ready false).1, heights_norm hk (h.ready true).1]
    exact heights_at h hxG

/-! ### The local field -/

theorem lift_cont (h : s.Ok k) : ContinuousOn (s.a t) QuantumZipper.H := (h.lift t).1

theorem local_eq (h : s.Ok k) (hN : N.valid) (g : HField) : (lau s k t).localField N k g =
    coordField N.middle.inside id (fun _ => 0) (chi k) (s.read k t g) := by
  have hs : points N.middle.inside ⊆ QuantumZipper.H := N4_1.inside_le_hWin hN.2.1
  refine (N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) (h.diff t) (h.inj t) (h.maps t) (lift_cont h)
    differentiableOn_id (injOn_id _) hs continuousOn_const (fun z hz => ?_) (fun z hz => ?_) g).symm
  · exact (coord_eq h (hs hz)).symm
  · exact add_zero _

end IGBlueprint.Lib.N11_1FinOne
