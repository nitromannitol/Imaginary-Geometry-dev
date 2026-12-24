import IGBlueprint.Lib.N11_4SqgA
import IGBlueprint.Lib.N11_4SraPair
import IGBlueprint.Lib.N11_4TfaCpt
import IGBlueprint.Lib.N14_1FinTrcInn

/-! # Node 11.4, `HullStepA`: arcs in a box

`aft B K`: what the arcs of `K` visit after the line `re = 9/4` of the box `B`; a closed set. `piece_in`: a piece of an arc which leaves the box straight on, from a point of
`inner` on and off `outer`, lies in `inner` and this set. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sra
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg

local notation "I" => unitInterval

/-- What the arcs of `K` visit after the line `re = 9/4`. -/
def aft (B : EndBox) (K : Set Curve) : Set Sph := {q | ∃ c ∈ K, ∃ a ∈ I, ∃ b ∈ I, a ≤ b ∧ c.run a ∈ B.line (9 / 4) ∧ c.run b = q}

theorem aft_closed {B : EndBox} (hB : B.valid) {K : Set Curve} (hK : compactCurves K) : IsClosed (aft B K) := by
  have e : aft B K = (fun z : Sph × Sph × Sph => z.2.2) '' (N11_4Tfa.trip K ∩ {z | z.1 ∈ B.line (9 / 4)}) := by
    ext q
    constructor
    · rintro ⟨c, hc, a, ha, b, hb, hab, h1, rfl⟩
      exact ⟨(c.run a, c.run a, c.run b), ⟨⟨c, hc, a, a, b, ha, hb, le_rfl, hab, rfl, rfl, rfl⟩, h1⟩, rfl⟩
    · rintro ⟨z, ⟨⟨c, hc, a, b, d, ha, hd, hab, hbd, e1, -, e3⟩, h1⟩, rfl⟩
      exact ⟨c, hc, a, ha, d, hd, hab.trans hbd, by rw [e1]; exact h1, e3⟩
  rw [e]
  exact (((N11_4Tfa.closed_triples hK).inter ((N11_3Fin.line_closed hB _).preimage continuous_fst)).isCompact.image
    (continuous_snd.comp continuous_snd)).isClosed

theorem box_closed {B : EndBox} (hB : B.valid) {A : Set ℂ} (hA : IsClosed A) : IsClosed (B.F '' {z ∈ EndBox.frame | z ∈ A}) :=
  ((N11_3Fin.frame_compact.inter_right hA).image_of_continuousOn (hB.1.mono fun _ hz => hz.1)).isClosed

/-- A connected set in a box which has points on both sides of a line meets the line. -/
theorem meets_line {B : EndBox} (hB : B.valid) {T : Set Sph} (hT : IsPreconnected T) (hs : T ⊆ B.area) {x : ℝ} {z w : ℂ} (hz : z ∈ EndBox.frame) (hw : w ∈ EndBox.frame)
    (h1 : B.F z ∈ T) (h2 : B.F w ∈ T) (hx : z.re ≤ x) (hx' : x ≤ w.re) : ∃ q ∈ T, q ∈ B.line x := by
  have k := isPreconnected_closed_iff.1 hT _ _ (box_closed hB (A := {z | z.re ≤ x}) (isClosed_le Complex.continuous_re continuous_const))
    (box_closed hB (A := {z | x ≤ z.re}) (isClosed_le continuous_const Complex.continuous_re)) (fun q hq => by
      obtain ⟨u, hu, rfl⟩ := hs hq
      rcases le_total u.re x with h | h
      · exact Or.inl ⟨u, ⟨hu, h⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, h⟩, rfl⟩) ⟨_, h1, z, ⟨hz, hx⟩, rfl⟩ ⟨_, h2, w, ⟨hw, hx'⟩, rfl⟩
  obtain ⟨q, hq, ⟨u, ⟨hu, h3⟩, rfl⟩, v, ⟨hv, h4⟩, e⟩ := k
  have e' := hB.2.1 hv hu e
  subst e'
  exact ⟨_, hq, v, ⟨hv, le_antisymm h3 h4⟩, rfl⟩

/-- The open part of `outer`. -/
theorem in_outer {F : BoxData} (hB : F.box.valid) {z : ℂ} (h1 : -4 < z.re) (h2 : z.re < 3 / 2) (h3 : |z.im| < 1) : F.box.F z ∈ outer F := by
  have hO : IsOpen {z : ℂ | (-4 < z.re ∧ z.re < 3 / 2) ∧ -2 < z.im ∧ z.im < 2} :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have h4 := abs_lt.1 h3
  refine mem_interior.2 ⟨_, ?_, N11_4FrD.box_isOpen hB hO fun w hw => ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩,
    ⟨z, ⟨⟨h1, h2⟩, by linarith, by linarith⟩, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨⟨⟨hw.1.1.le, by linarith [hw.1.2]⟩, abs_le.2 ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩, hw.1.2.le, abs_le.2 ⟨hw.2.1.le, hw.2.2.le⟩⟩, rfl⟩

theorem run_conn (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsPreconnected (c.run '' Icc a b) :=
  isPreconnected_Icc.image _ ((N11_3Fin.run_cont c).mono (Icc_subset_Icc ha hb))

/-- **A piece after the box.** -/
theorem piece_in {F : BoxData} (hB : F.box.valid) {c : Curve} (hs : Straight F.box c) (hv : c.start ∈ F.box.v) {r₀ t : ℝ} (h0 : r₀ ∈ I) (ht : t ∈ Icc r₀ 1)
    (hin : c.run r₀ ∈ inner F) (hoff : ∀ r ∈ Icc r₀ t, c.run r ∉ outer F) {K : Set Curve} (hK : c ∈ K) : ∀ r ∈ Icc r₀ t, c.run r ∈ inner F ∪ aft F.box K := by
  intro r hr
  have hrI : r ∈ I := ⟨h0.1.trans hr.1, hr.2.trans ht.2⟩
  by_cases h : ∃ a ∈ Icc 0 r, c.run a ∈ F.box.line (9 / 4)
  · obtain ⟨a, ha, h⟩ := h
    exact Or.inr ⟨c, hK, a, ⟨ha.1, ha.2.trans hrI.2⟩, r, hrI, ha.2, h, rfl⟩
  · obtain ⟨u, hu, ⟨w, ⟨hw, hw4⟩, ew⟩, hstr⟩ := hs.1
    obtain ⟨z₀, ⟨hz₀, hz0⟩, e0⟩ := hv
    have e0 : F.box.F z₀ = c.run 0 := e0
    have hz0 : z₀.re = 0 := hz0
    have hbox : ∀ b, b ≤ u → c.run '' Icc 0 b ⊆ F.box.area := by
      rintro b hb _ ⟨v, hv, rfl⟩
      exact image_mono (fun _ h => h.1) (hstr v ⟨hv.1, hv.2.trans hb⟩)
    have hru : r < u := by
      by_contra k
      obtain ⟨_, ⟨a, ha, rfl⟩, h1⟩ := meets_line hB (run_conn c le_rfl hu.2) (hbox u le_rfl) (x := 9 / 4) hz₀ hw
        (e0 ▸ mem_image_of_mem _ ⟨le_rfl, hu.1⟩) (ew ▸ mem_image_of_mem _ ⟨hu.1, le_rfl⟩) (by rw [hz0]; norm_num) (by rw [hw4]; norm_num)
      exact h ⟨a, ⟨ha.1, ha.2.trans (not_lt.1 k)⟩, h1⟩
    obtain ⟨z, ⟨hz, hz1⟩, ez⟩ := hstr r ⟨hrI.1, hru.le⟩
    have h1 : z.re < 9 / 4 := by
      by_contra k
      obtain ⟨_, ⟨a, ha, rfl⟩, h1⟩ := meets_line hB (run_conn c le_rfl hrI.2) (hbox r hru.le) (x := 9 / 4) hz₀ hz
        (e0 ▸ mem_image_of_mem _ ⟨le_rfl, hrI.1⟩) (ez ▸ mem_image_of_mem _ ⟨hrI.1, le_rfl⟩) (by rw [hz0]; norm_num) (not_lt.1 k)
      exact h ⟨a, ha, h1⟩
    by_cases h2 : 3 / 2 ≤ z.re
    · exact Or.inl ⟨z, ⟨hz, h2, by linarith, by have : |z.im| < 1 := hz1; linarith⟩, ez⟩
    · exfalso
      obtain ⟨z', ⟨hz', h3, -⟩, ez'⟩ := hin
      have h4 := hz.1.1
      obtain ⟨_, ⟨a, ha, rfl⟩, q, ⟨hq, hqx⟩, eq⟩ := meets_line hB (run_conn c h0.1 hrI.2) ((image_mono (Icc_subset_Icc_left h0.1)).trans (hbox r hru.le))
        (x := (z.re + 3 / 2) / 2) hz hz' (ez ▸ mem_image_of_mem _ ⟨hr.1, le_rfl⟩) (ez' ▸ mem_image_of_mem _ ⟨le_rfl, hr.1⟩) (by linarith) (by linarith)
      obtain ⟨q', ⟨hq', h5⟩, eq'⟩ := hstr a ⟨h0.1.trans ha.1, ha.2.trans hru.le⟩
      have := hB.2.1 hq' hq (eq'.trans eq.symm)
      subst this
      refine hoff a ⟨ha.1, ha.2.trans hr.2⟩ (eq ▸ in_outer hB ?_ ?_ h5) <;> rw [hqx] <;> linarith

/-- After the line `re = 4` everything lies in this set, and there the arc is in `inner`. -/
theorem straight_far {F : BoxData} (hB : F.box.valid) {c : Curve} (hs : Straight F.box c) (hv : c.start ∈ F.box.v) {K : Set Curve} (hK : c ∈ K) :
    ∃ u ∈ I, c.run u ∈ inner F ∧ ∀ b ∈ Icc u 1, c.run b ∈ aft F.box K := by
  obtain ⟨u, hu, ⟨w, ⟨hw, hw4⟩, ew⟩, hstr⟩ := hs.1
  obtain ⟨z₀, ⟨hz₀, hz0⟩, e0⟩ := hv
  have e0 : F.box.F z₀ = c.run 0 := e0
  have hz0 : z₀.re = 0 := hz0
  obtain ⟨z, ⟨hz, hz1⟩, ez⟩ := hstr u ⟨hu.1, le_rfl⟩
  have := hB.2.1 hz hw (ez.trans ew.symm)
  subst this
  refine ⟨u, hu, ⟨z, ⟨hz, by rw [hw4]; norm_num, hw4.le, by have : |z.im| < 1 := hz1; linarith⟩, ez⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, h1⟩ := meets_line hB (run_conn c le_rfl hu.2) (by
      rintro _ ⟨v, hv, rfl⟩
      exact image_mono (fun _ h => h.1) (hstr v hv)) (x := 9 / 4) hz₀ hw
    (e0 ▸ mem_image_of_mem _ ⟨le_rfl, hu.1⟩) (ew ▸ mem_image_of_mem _ ⟨hu.1, le_rfl⟩) (by rw [hz0]; norm_num) (by rw [hw4]; norm_num)
  exact ⟨c, hK, a, ⟨ha.1, ha.2.trans hu.2⟩, b, ⟨hu.1.trans hb.1, hb.2⟩, ha.2.trans hb.1, h1, rfl⟩

theorem inner_closed {F : BoxData} (hB : F.box.valid) : IsClosed (inner F) :=
  box_closed hB (A := {z | 3 / 2 ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ 3 / 2}) ((isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)))

theorem inner_conn {F : BoxData} (hB : F.box.valid) : IsPreconnected (inner F) := by
  have e : {z ∈ EndBox.frame | 3 / 2 ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ 3 / 2} =
      ({z : ℂ | 3 / 2 ≤ z.re} ∩ {z | z.re ≤ 4}) ∩ ({z | -(3 / 2) ≤ z.im} ∩ {z | z.im ≤ 3 / 2}) := by
    ext z
    constructor
    · exact fun h => ⟨⟨h.2.1, h.2.2.1⟩, abs_le.1 h.2.2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h1 : 3 / 2 ≤ z.re := h1
      have h2 : z.re ≤ 4 := h2
      have h3 : -(3 / 2) ≤ z.im := h3
      have h4 : z.im ≤ 3 / 2 := h4
      exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩, h1, h2, abs_le.2 ⟨h3, h4⟩⟩
  have hc : Convex ℝ {z ∈ EndBox.frame | 3 / 2 ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ 3 / 2} := by
    rw [e]
    exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  exact hc.isPreconnected.image _ (hB.1.mono fun _ h => h.1)

theorem inner_area (F : BoxData) : inner F ⊆ F.box.area := image_mono fun _ h => h.1

/-! ### What a walk covers before its box -/

/-- The exterior part of the box. -/
def ext0 (F : BoxData) : Set Sph := F.box.F '' {z ∈ EndBox.frame | z.re ≤ 1 / 2 ∧ |z.im| ≤ 2}

/-- The open part of the box which the walk does not see before. -/
def opn (F : BoxData) : Set Sph := F.box.F '' {z : ℂ | (1 / 2 < z.re ∧ z.re < 5) ∧ -2 < z.im ∧ z.im < 2}

/-- What the front of a walk can cover up to its last patch. -/
def frt (F : BoxData) : Set Sph := ext0 F ∪ ((opn F)ᶜ ∩ ⋃ k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < F.outer.n}, closure (F.outer.patch k))

theorem ext0_closed {F : BoxData} (hB : F.box.valid) : IsClosed (ext0 F) :=
  box_closed hB (A := {z | z.re ≤ 1 / 2 ∧ |z.im| ≤ 2}) ((isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))

theorem opn_open {F : BoxData} (hB : F.box.valid) : IsOpen (opn F) :=
  N11_4FrD.box_isOpen hB (((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
    fun _ hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩

theorem frt_closed {F : BoxData} (hB : F.box.valid) : IsClosed (frt F) :=
  (ext0_closed hB).union ((opn_open hB).isClosed_compl.inter (((finite_Iio F.outer.n).subset
    fun k (hk : 1 ≤ k ∧ k + 1 < _) => (Nat.lt_succ_self k).trans hk.2).isClosed_biUnion fun _ _ => isClosed_closure))

theorem inner_opn (F : BoxData) : inner F ⊆ opn F := by
  rintro _ ⟨z, ⟨-, h1, h2, h3⟩, rfl⟩
  have := abs_le.1 h3
  exact ⟨z, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

theorem frt_inner {F : BoxData} (hB : F.box.valid) : Disjoint (frt F) (inner F) := by
  rw [disjoint_left]
  rintro q (⟨z, ⟨hz, h1, -⟩, rfl⟩ | h) hq
  · obtain ⟨w, ⟨hw, h2, -⟩, e⟩ := hq
    rw [hB.2.1 hw hz e] at h2
    linarith
  · exact h.1 (inner_opn F hq)

/-- **The front of a walk**, up to its last patch, and the levels which it keeps. -/
theorem front_in {F : BoxData} (hB : F.box.valid) (hI : Inner F) {e : End} {L : ℝ} (hT : Through F.outer e L 12) {c : Curve} (hc : c.trace ⊆ closure half)
    (hf : F.front c) : (∀ q ∈ (F.box.toV c).trace, q ∈ e.near (-(4 * L)) ∧ (q ∈ e.near (11 * L) ∨ q ∈ frt F)) ∧ ∃ q ∈ (F.box.toV c).trace, q ∈ e.near (11 * L) := by
  obtain ⟨-, -, -, h4, h5⟩ := hf
  have hsub : (F.box.toV c).trace ⊆ closure half := (N14_1FinTrcInn.toV_sub hB c).trans hc
  have hrev : (F.box.toV c).rev.trace = (F.box.toV c).trace := N14_1.trace_rev_eq _
  have hn : (12 - 1) * L = 11 * L := by ring
  constructor
  · intro q hq
    obtain ⟨k, hk, h⟩ := N11_4Rfl.follows_mem h4 (hrev ▸ hq)
    refine ⟨hT.banks k hk ⟨h, hsub hq⟩, ?_⟩
    have h6 := disjoint_left.1 h5.2 hq
    by_cases h1 : k + 1 < F.outer.n
    · right
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · obtain ⟨z, ⟨hz, hz2⟩, rfl⟩ := hI.start (subset_closure h)
        refine Or.inl ⟨z, ⟨hz, ?_, hz2⟩, rfl⟩
        by_contra h7
        exact h6 ⟨z, ⟨hz, (not_le.1 h7).le, hz2⟩, rfl⟩
      · refine Or.inr ⟨?_, mem_biUnion (show k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < F.outer.n} from ⟨h0, h1⟩) (subset_closure h)⟩
        rintro ⟨z, hz, rfl⟩
        exact h6 ⟨z, ⟨⟨⟨by linarith [hz.1.1], hz.1.2.le⟩, abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩, hz.1.1.le, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩, rfl⟩
    · left
      have h2 : k = F.outer.n - 1 := by omega
      rw [← hn]
      exact hT.ends.2.2.1 ⟨h2 ▸ h, hsub hq⟩
  · obtain ⟨t, ht, -, h1⟩ := hT.ends.2.2.2 _ h4
    refine ⟨(F.box.toV c).rev.run 1, by rw [← hrev]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
    rw [← hn]
    exact h1 (mem_image_of_mem _ ⟨ht.2, le_rfl⟩)

end IGBlueprint.Lib.N11_4Sra
