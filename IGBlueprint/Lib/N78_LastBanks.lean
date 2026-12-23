import IGBlueprint.Lib.N78_LastChamber
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Walk

/-!
# Node 78.2: two chambers of the far edge are one

`chambers_agree`: the statement of `Lib/N78_LastChamber` for two boundary arcs given by paths on
`[0, 1]` and two marked chambers.  `trace_leg` reads the trace of a boundary arc which starts
with a segment of the left edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N77_4 (Cross extPath extPath_left extPath_mid extPath_right mem_range_extPath)

/-- A path from the point `iH` of the left edge to the right edge, at height `h`, which meets the
right edge at its end only. -/
structure Path (m H h : ℝ) (u : ℝ → ℂ) : Prop extends Cross m H u where
  far : ∀ t ∈ Icc (0 : ℝ) 1, (u t).re = m → t = 1
  top : (u 1).im = h

theorem Path.bank {m H h : ℝ} {u : ℝ → ℂ} (hm : 0 < m) (P : Path m H h u) :
    Bank m h (extPath u) := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨P.toCross.properLine hm, fun z hz => ?_, ?_⟩
  · rw [mem_range_extPath]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
      · rw [P.zero] at hz
        simp at hz
        linarith
      · have := P.far t ht (le_antisymm (P.re t ht).2 hz)
        rw [this, P.top]
      · simp [P.top]
    · intro e
      refine Or.inr (Or.inr ⟨z.re - m, by linarith, ?_⟩)
      apply Complex.ext <;> simp [P.one, P.top, e]
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_im.comp_continuousOn P.cont)).isBounded.exists_norm_le
    refine ⟨M + 1, fun t => ?_⟩
    have e : (extPath u t).im = (u (max 0 (min 1 t))).im := by simp [extPath]
    have mem : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have b : |(u (max 0 (min 1 t))).im| ≤ M := hM _ ⟨_, mem, rfl⟩
    rw [e]
    exact ⟨(le_abs_self _).trans_lt (b.trans_lt (lt_add_one M)),
      by linarith [neg_abs_le (u (max 0 (min 1 t))).im]⟩

theorem range_strip {m H h : ℝ} {u : ℝ → ℂ} (P : Path m H h u) {z : ℂ} (hz : z.re ∈ Ioo 0 m) :
    z ∈ range (extPath u) ↔ z ∈ u '' Icc 0 1 := by
  rw [mem_range_extPath]
  constructor
  · rintro (⟨s, hs, rfl⟩ | a | ⟨s, hs, rfl⟩)
    · rw [P.zero] at hz
      simp at hz
      linarith [hz.1]
    · exact a
    · simp [P.one] at hz
      linarith [hz.2]
  · exact fun a => Or.inr (Or.inl a)

/-- A marked chamber has a disk model which reaches the two ends of its chart. -/
theorem disk_model {f : SphereMap} {U : Set Sph} {x y : Sph} (hf : StripChart f U x y) :
    (∃ k : ℂ → Sph, ContinuousOn k (closedBall 0 1) ∧ InjOn k (closedBall 0 1) ∧
      k '' ball 0 1 = U) ∧ x ∈ closure U := by
  obtain ⟨⟨⟨hu, fc⟩, hx, -⟩, fi⟩ := hf
  have bij : BijOn f half U := hu.2.2.1
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have mc : ∀ z : ℂ, pt z ∈ closure disc ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [N47_2Fin.mem_cdisc, mem_closedBall_zero_iff]
  have maps : ∀ z ∈ closedBall (0 : ℂ) 1, diskToHalf Complex.I (pt z) ∈ closure half := by
    intro z hz
    rw [← N47_2Fin.image_dth hI]
    exact mem_image_of_mem _ ((mc z).2 hz)
  refine ⟨⟨fun z => f (diskToHalf Complex.I (pt z)), ?_, ?_, ?_⟩, ?_⟩
  · exact fc.comp ((N59_2Fin.continuous_diskToHalf _ hI).comp OnePoint.continuous_coe).continuousOn
      maps
  · intro a ha b hb e
    have := N47_2Fin.injOn_dth hI ((mc a).2 ha) ((mc b).2 hb) (fi (maps a ha) (maps b hb) e)
    exact OnePoint.coe_injective this
  · have img : (fun z => diskToHalf Complex.I (pt z)) '' ball (0 : ℂ) 1 = half := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have z1 : z ≠ 1 := by
          rintro rfl
          simp at hz
        refine ⟨N33_1Fin.dh Complex.I z, ?_, (N33_1Fin.diskToHalf_pt z1).symm⟩
        show (0 : ℝ) < (N33_1Fin.dh Complex.I z).im
        have nz : Complex.normSq z < 1 := by
          rw [mem_ball_zero_iff] at hz
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z]
        rw [N33_1Fin.dh_im, Complex.I_im, one_mul]
        exact div_pos (sub_pos.2 nz) (Complex.normSq_pos.2 (sub_ne_zero.2 z1.symm))
      · rintro _ ⟨y, hy, rfl⟩
        have y0 : 0 < y.im := hy
        have ne : y - star Complex.I ≠ 0 := fun h => by
          have := congrArg Complex.im h
          simp at this
          linarith
        set z := N33_1Fin.hd Complex.I y with hz
        have e : N33_1Fin.dh Complex.I z = y := N33_1Fin.dh_hd hI ne
        have z1 : z ≠ 1 := by
          intro h
          rw [h] at e
          unfold N33_1Fin.dh at e
          rw [sub_self, div_zero] at e
          rw [← e] at y0
          simp at y0
        have im := N33_1Fin.dh_im (u := Complex.I) (z := z)
        rw [e, Complex.I_im, one_mul] at im
        rw [im] at y0
        have pos : 0 < 1 - Complex.normSq z := by
          by_contra hn
          exact absurd y0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn)
            (Complex.normSq_nonneg _)))
        refine ⟨z, ?_, ?_⟩
        · rw [mem_ball_zero_iff]
          rw [Complex.normSq_eq_norm_sq] at pos
          nlinarith [norm_nonneg z]
        · show diskToHalf Complex.I (pt z) = pt y
          rw [N33_1Fin.diskToHalf_pt z1, e]
    rw [← bij.image_eq, ← img, image_image]
  · have h0 : pt 0 ∈ closure half := by
      have := maps (-N33_1Fin.hd Complex.I 0 * 0 + N33_1Fin.hd Complex.I 0)
        (by simp [N33_1Fin.hd])
      rw [neg_mul, mul_zero, neg_zero, zero_add, N33_1Fin.diskToHalf_pt (by
        simp [N33_1Fin.hd]
        intro h
        have := congrArg Complex.re h
        norm_num at this),
        N33_1Fin.dh_hd hI (by simp)] at this
      exact this
    rw [← hx, ← bij.image_eq]
    exact (show ContinuousOn f (closure half) from fc).image_closure (mem_image_of_mem _ h0)

/-- The two chambers of the far edge agree, together with their entrances. -/
theorem chambers_agree {m F h0 h1 H0 H1 : ℝ} (hm : 0 < m) (h01 : h0 < h1)
    {x b c a0 a1 : ℝ → ℂ} (hx : Cross m F x) (hb : Path m F h0 b) (hc : Path m F h1 c)
    (ha0 : Path m H0 h0 a0) (ha1 : Path m H1 h1 a1)
    (hbx : range (extPath b) ⊆ closure (downSet (extPath x)))
    (hxc : range (extPath c) ⊆ closure (upSet (extPath x)))
    (S : Set Sph)
    (hS : S = pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)))
    {D D' : Set Sph} {e e' l l' : Sph} {f f' : SphereMap}
    (comp : ∃ z ∈ S, D = connectedComponentIn S z) (comp' : ∃ z ∈ S, D' = connectedComponentIn S z)
    (gap : D ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1)))
    (gap' : D' ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1)))
    (ch : StripChart f D e l) (ch' : StripChart f' D' e' l')
    (meets : (closure D ∩ pt '' {z : ℂ | z.re = m}).Nonempty)
    (meets' : (closure D' ∩ pt '' {z : ℂ | z.re = m}).Nonempty)
    (ent : e ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1))
    (ent' : e' ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1)) : D = D' ∧ e = e' := by
  have B := hb.bank hm
  have C := hc.bank hm
  have X := hx.properLine hm
  have L0 := ha0.bank hm
  have L1 := ha1.bank hm
  have le : IGBlueprint.Lib.N29_5Fin.Below (extPath b) (extPath c) := by
    refine ⟨?_, ?_⟩
    · exact (N29_11Fin.down_sub_of_down B.line X hbx).trans
        (N29_11Fin.down_sub_of_up X C.line hxc)
    · exact (N29_11Fin.up_sub X C.line (N29_11Fin.down_sub_of_up X C.line hxc)).trans
        (N29_11Fin.up_sub_of_down B.line X hbx)
  have key : ∀ (D : Set Sph) (e l : Sph) (f : SphereMap), (∃ z ∈ S, D = connectedComponentIn S z) →
      D ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1)) → StripChart f D e l →
      (closure D ∩ pt '' {z : ℂ | z.re = m}).Nonempty →
      Pocket m h0 h1 (extPath b) (extPath c) D ∧ e ∈ closure D := by
    intro D e l f comp gap ch meets
    obtain ⟨p, -, hD⟩ := comp
    have sub : D ⊆ S := hD ▸ connectedComponentIn_subset _ _
    obtain ⟨model, hent⟩ := disk_model ch
    refine ⟨⟨?_, ?_, ?_, model, ?_, ?_⟩, hent⟩
    · intro v hv
      exact (hS ▸ sub hv : v ∈ pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ _).1
    · intro W hW hsub ⟨v, ⟨w, hw, ew⟩, hv⟩
      have i : IsPreconnected (pt '' W) := hW.image _ OnePoint.continuous_coe.continuousOn
      have s : pt '' W ⊆ S := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨zs, zn⟩ := hsub hz
        rw [hS]
        refine ⟨⟨z, zs, rfl⟩, ?_⟩
        rintro (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩)
        · exact zn (Or.inl ((range_strip hb zs).2 (OnePoint.coe_injective ey ▸ hy)))
        · exact zn (Or.inr ((range_strip hc zs).2 (OnePoint.coe_injective ey ▸ hy)))
      have : pt '' W ⊆ connectedComponentIn S v := i.subset_connectedComponentIn ⟨w, hw, ew⟩ s
      rw [hD] at hv ⊢
      rwa [← connectedComponentIn_eq hv] at this
    · intro z hz
      have h := sub hz
      rw [hS] at h
      obtain ⟨⟨w, hw, ew⟩, hn⟩ := h
      have zs : z.re ∈ Ioo 0 m := OnePoint.coe_injective ew ▸ hw
      exact ⟨fun r => hn (Or.inl (mem_image_of_mem _ ((range_strip hb zs).1 r))),
        fun r => hn (Or.inr (mem_image_of_mem _ ((range_strip hc zs).1 r)))⟩
    · intro z zm hz
      have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
      have zc : z ∈ closure (upSet (extPath a0) ∩ downSet (extPath a1)) := by
        rw [emb.isEmbedding.closure_eq_preimage_closure_image]
        exact closure_mono gap hz
      obtain ⟨-, hD0, dis0, -⟩ := L0.line.sides
      obtain ⟨hU1, -, dis1, -⟩ := L1.line.sides
      constructor
      · by_contra hn
        have lo : z ∈ downSet (extPath a0) := by
          refine L0.line.mem_downSet_of_ray fun t ht r => ?_
          have re : (z - (t : ℂ) * Complex.I).re = m := by simp [zm]
          have := (L0.far _ re.ge).1 r
          simp at this
          exact hn (by linarith)
        have : Disjoint (downSet (extPath a0)) (closure (upSet (extPath a0))) :=
          (dis0.symm).closure_right hD0
        exact this.le_bot ⟨lo, closure_mono inter_subset_left zc⟩
      · by_contra hn
        have hi : z ∈ upSet (extPath a1) := by
          refine L1.line.mem_upSet_of_ray fun t ht r => ?_
          have re : (z + (t : ℂ) * Complex.I).re = m := by simp [zm]
          have := (L1.far _ re.ge).1 r
          simp at this
          exact hn (by linarith)
        have : Disjoint (upSet (extPath a1)) (closure (downSet (extPath a1))) :=
          dis1.closure_right hU1
        exact this.le_bot ⟨hi, closure_mono inter_subset_right zc⟩
    · obtain ⟨v, hv, z, hz, rfl⟩ := meets
      exact ⟨z, hz, hv⟩
  obtain ⟨P, he⟩ := key D e l f comp gap ch meets
  obtain ⟨P', he'⟩ := key D' e' l' f' comp' gap' ch' meets'
  have DD : D = D' := Pocket.unique P P' hm h01 B C
  refine ⟨DD, ?_⟩
  rw [← DD] at he'
  have pos : ∀ v : Sph, v ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1) →
      ∃ s t : ℝ, extPath b s = extPath c t ∧ v = pt (extPath b s) := by
    rintro v ⟨⟨z, ⟨s, hs, rfl⟩, rfl⟩, ⟨w, ⟨t, ht, rfl⟩, ew⟩⟩
    refine ⟨s, t, ?_, ?_⟩
    · rw [extPath_mid b hs, extPath_mid c ht]
      exact (OnePoint.coe_injective ew).symm
    · rw [extPath_mid b hs]
  obtain ⟨s, t, est, ev⟩ := pos e ent
  obtain ⟨s', t', est', ev'⟩ := pos e' ent'
  rcases lt_trichotomy s s' with h | h | h
  · exact (P.no_later hm h01 B C le est est' h (ev ▸ he)).elim
  · rw [ev, ev', h]
  · exact (P.no_later hm h01 B C le est' est h (ev' ▸ he')).elim

/-! ### Boundary arcs which start with a segment of the left edge -/

/-- The segment from `iH` to `iy`, then the path `w`. -/
def legPath (H y : ℝ) (w : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then (((1 - 2 * s) * H + 2 * s * y : ℝ) : ℂ) * Complex.I else w (2 * s - 1)

theorem leg_image (H y : ℝ) (w : ℝ → ℂ) (w0 : w 0 = (y : ℂ) * Complex.I) :
    legPath H y w '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc H y ∪ w '' Icc 0 1 := by
  have seg : uIcc H y = (fun s : ℝ => (1 - 2 * s) * H + 2 * s * y) '' Icc (0 : ℝ) (1 / 2) := by
    rw [← segment_eq_uIcc, segment_eq_image]
    ext v
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨θ / 2, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      simp; ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ≤ 1 / 2
    · refine Or.inl ⟨(1 - 2 * s) * H + 2 * s * y, ?_, (if_pos h).symm⟩
      rw [seg]
      exact ⟨s, ⟨hs.1, h⟩, rfl⟩
    · refine Or.inr ⟨2 * s - 1, ⟨by linarith [not_le.1 h], by linarith [hs.2]⟩, ?_⟩
      exact (if_neg h).symm
  · rintro z (⟨v, hv, rfl⟩ | ⟨t, ht, rfl⟩)
    · rw [seg] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      exact ⟨s, ⟨hs.1, hs.2.trans (by norm_num)⟩, if_pos hs.2⟩
    · rcases eq_or_lt_of_le ht.1 with h | h
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [legPath, if_pos le_rfl, ← h, w0]
        norm_num
      · refine ⟨(t + 1) / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [legPath, if_neg (by linarith)]
        congr 1; ring

/-- The segment followed by a tail is a path. -/
theorem leg_path {m H y h : ℝ} (hm : 0 < m) (ne : H ≠ y) {w : ℝ → ℂ} (wc : ContinuousOn w (Icc 0 1))
    (wi : InjOn w (Icc 0 1)) (w0 : w 0 = (y : ℂ) * Complex.I)
    (wre : ∀ t ∈ Icc (0 : ℝ) 1, (w t).re ∈ Icc 0 m) (w1 : (w 1).re = m)
    (far : ∀ t ∈ Icc (0 : ℝ) 1, (w t).re = m → t = 1) (top : (w 1).im = h)
    (off : ∀ t ∈ Icc (0 : ℝ) 1, (w t).re = 0 → (w t).im ∈ uIcc H y → t = 0) :
    Path m H h (legPath H y w) := by
  have a : ∀ s : ℝ, s ≤ 1 / 2 → legPath H y w s = (((1 - 2 * s) * H + 2 * s * y : ℝ) : ℂ) * Complex.I :=
    fun s hs => if_pos hs
  have b : ∀ s : ℝ, 1 / 2 < s → legPath H y w s = w (2 * s - 1) := fun s hs => if_neg (not_le.2 hs)
  have tm : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 < s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  have e1 : legPath H y w 1 = w 1 := by rw [b 1 (by norm_num)]; norm_num
  have cross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 1 / 2 < t →
      legPath H y w s ≠ legPath H y w t := by
    intro s hs t ht h1 h2 e
    rw [a s h1, b t h2] at e
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    simp at re im
    have mem : (w (2 * t - 1)).im ∈ uIcc H y := by
      rw [← im, ← segment_eq_uIcc]
      exact ⟨1 - 2 * s, 2 * s, by linarith, by linarith [hs.1], by ring, by simp⟩
    have := off _ (tm t ht h2) re.symm mem
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have c1 : ContinuousOn (legPath H y w) (Icc 0 (1 / 2)) := by
      refine ContinuousOn.congr (f := fun s : ℝ => (((1 - 2 * s) * H + 2 * s * y : ℝ) : ℂ) * Complex.I)
        (by fun_prop) fun s hs => a s hs.2
    have c2 : ContinuousOn (legPath H y w) (Icc (1 / 2) 1) := by
      have : ContinuousOn (fun s => w (2 * s - 1)) (Icc (1 / 2) 1) :=
        wc.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine this.congr fun s hs => ?_
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, a _ le_rfl]
        norm_num [w0]
      · exact b s h
    rw [← Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)]
    exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  · intro s hs t ht e
    rcases le_or_gt s (1 / 2) with h1 | h1 <;> rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [a s h1, a t h2] at e
      have := congrArg Complex.im e
      simp at this
      have : (s - t) * (y - H) = 0 := by linear_combination this / 2
      rcases mul_eq_zero.1 this with z | z
      · exact sub_eq_zero.1 z
      · exact absurd (sub_eq_zero.1 z).symm ne
    · exact absurd e (cross s hs t ht h1 h2)
    · exact absurd e.symm (cross t ht s hs h2 h1)
    · rw [b s h1, b t h2] at e
      have := wi (tm s hs h1) (tm t ht h2) e
      linarith
  · rw [a 0 (by norm_num)]; simp
  · intro s hs
    rcases le_or_gt s (1 / 2) with h1 | h1
    · rw [a s h1]; simp [hm.le]
    · rw [b s h1]; exact wre _ (tm s hs h1)
  · rw [e1]; exact w1
  · intro s hs e
    rcases le_or_gt s (1 / 2) with h1 | h1
    · rw [a s h1] at e
      simp at e
      linarith
    · rw [b s h1] at e
      have := far _ (tm s hs h1) e
      linarith
  · rw [e1]; exact top

theorem fin_ofFun {G : ℝ → Sph} (hG : ContinuousOn G unitInterval) :
    (Curve.ofFun G).finish = G 1 := by
  rw [N1_1.ofFun_eq_rawOf hG, N4_3Rep.finish_ofRaw]
  rfl

/-- The trace of a segment of the left edge followed by an arc which starts at its end. -/
theorem trace_leg (H y : ℝ) (Q : Curve) (hQ : Q.start = pt ((y : ℂ) * Complex.I)) :
    (((linePiece H y).map (atInfinity (fun z => z * Complex.I))).join Q).trace =
      pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc H y) ∪ Q.trace := by
  set g : ℝ → Sph := fun t => realPt (H + t * (y - H)) with hg
  have gc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have hrot : Continuous (atInfinity (fun z => z * Complex.I)) :=
    (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
  have e : linePiece H y = Curve.ofFun g := rfl
  have fin : ((linePiece H y).map (atInfinity (fun z => z * Complex.I))).finish = Q.start := by
    rw [hQ, e]
    have me : (Curve.ofFun g).map (atInfinity (fun z => z * Complex.I)) =
        Curve.ofFun (atInfinity (fun z => z * Complex.I) ∘ (Curve.ofFun g).run) := rfl
    have r1 : (Curve.ofFun g).run 1 = g 1 := fin_ofFun gc.continuousOn
    rw [me, fin_ofFun (hrot.comp_continuousOn (N1_2.continuousOn_run _)), Function.comp_apply, r1]
    show atInfinity _ (pt (((H + 1 * (y - H) : ℝ) : ℂ))) = _
    have : H + 1 * (y - H) = y := by ring
    rw [this]; rfl
  rw [← N1_1J.joinC_eq_join fin, N27_1.PrefixState.trace_joinC fin, N30_2Trace.trace_map _ hrot, e,
    N30_2Trace.trace_ofFun gc.continuousOn]
  congr 1
  rw [← segment_eq_uIcc, segment_eq_image']
  simp only [image_image]
  rfl

end IGBlueprint.Lib.N78_LastChamber
