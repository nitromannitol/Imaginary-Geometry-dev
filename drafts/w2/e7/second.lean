
namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set Filter Topology Metric
open IGBlueprint.Lib
open IGBlueprint.Lib.N78_LastChamber
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N77_4 (Cross extPath uc)
open scoped Real

theorem between_sub (c : Curve) (x y : Sph) : (c.between x y).trace ⊆ c.trace := by
  have ha : c.firstTime {x} ∈ Icc (0:ℝ) 1 :=
    ⟨IGBlueprint.Lib.N2_9.firstTime_nonneg _ _, IGBlueprint.Lib.N2_9.firstTime_le_one _ _⟩
  have hb : c.firstTime {y} ∈ Icc (0:ℝ) 1 :=
    ⟨IGBlueprint.Lib.N2_9.firstTime_nonneg _ _, IGBlueprint.Lib.N2_9.firstTime_le_one _ _⟩
  unfold Curve.between Curve.part
  set a := c.firstTime {x}
  set b := c.firstTime {y}
  have m : MapsTo (fun s : ℝ => a + (b - a) * s) unitInterval unitInterval := fun s hs =>
    (convex_Icc (0:ℝ) 1).add_smul_sub_mem ha hb hs |> fun h => by
      simpa [smul_eq_mul, mul_comm] using h
  have cont : ContinuousOn (fun s => c.run (a + (b - a) * s)) unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).comp (by fun_prop) m
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun cont]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, m hs, rfl⟩

theorem side_up {f : ℝ → ℂ} (hf : ProperLine f) {W : Set ℂ} (hW : IsPreconnected W)
    (hd : Disjoint W (range f)) {z : ℂ} (hz : z ∈ W) (hu : z ∈ upSet f) : W ⊆ upSet f := by
  obtain ⟨hU, hD, dis, hcov, -⟩ := hf.sides
  refine hW.subset_left_of_subset_union hU hD dis ?_ ⟨z, hz, hu⟩
  rw [hcov]
  exact subset_compl_iff_disjoint_right.2 hd

theorem side_down {f : ℝ → ℂ} (hf : ProperLine f) {W : Set ℂ} (hW : IsPreconnected W)
    (hd : Disjoint W (range f)) {z : ℂ} (hz : z ∈ W) (hu : z ∈ downSet f) : W ⊆ downSet f := by
  obtain ⟨hU, hD, dis, hcov, -⟩ := hf.sides
  refine hW.subset_left_of_subset_union hD hU dis.symm ?_ ⟨z, hz, hu⟩
  rw [union_comm, hcov]
  exact subset_compl_iff_disjoint_right.2 hd

/-- One pocket: the chamber between the two pieces, from the entrance to the far edge. -/
theorem pocket_common {m F h0 H0 H1 : ℝ} (hm : 0 < m) {x b c a0 a1 : ℝ → ℂ} (hx : Cross m F x)
    (hb : IGBlueprint.Lib.N78_LastChamber.Path m F h0 b)
    (hc : IGBlueprint.Lib.N78_LastChamber.Path m F (h0 + 2 * π) c)
    (ha0 : IGBlueprint.Lib.N78_LastChamber.Path m H0 h0 a0)
    (ha1 : IGBlueprint.Lib.N78_LastChamber.Path m H1 (h0 + 2 * π) a1)
    (hbx : range (extPath b) ⊆ closure (downSet (extPath x)))
    (hxc : range (extPath c) ⊆ closure (upSet (extPath x)))
    (S : Set Sph)
    (hS : S = pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)))
    {D : Set Sph} {e l : Sph} {f : SphereMap} (comp : ∃ z ∈ S, D = connectedComponentIn S z)
    (gap : D ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1))) (ch : StripChart f D e l)
    (meets : (closure D ∩ pt '' {z : ℂ | z.re = m}).Nonempty)
    (ent : e ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1)) :
    IGBlueprint.Lib.N78_LastChamber.Pocket m h0 (h0 + 2 * π) (extPath b) (extPath c) D ∧ e ∈ closure D ∧
      (pt ((F : ℂ) * Complex.I) ∈ closure D → e = pt ((F : ℂ) * Complex.I)) ∧
      (∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((m : ℂ) + y * Complex.I) ∈ closure D ∧
        ∃ r > 0, ∀ z ∈ ball ((m : ℂ) + y * Complex.I) r, z.re < m → pt z ∈ D) ∧
      D ⊆ pt '' (upSet (extPath b) ∩ downSet (extPath c)) := by
  have h01 : h0 < h0 + 2 * π := by linarith [Real.pi_pos]
  have B := hb.bank hm
  have C := hc.bank hm
  have X := hx.properLine hm
  have L0 := ha0.bank hm
  have L1 := ha1.bank hm
  have le : Below (extPath b) (extPath c) := by
    refine ⟨?_, ?_⟩
    · exact (N29_11Fin.down_sub_of_down B.line X hbx).trans
        (N29_11Fin.down_sub_of_up X C.line hxc)
    · exact (N29_11Fin.up_sub X C.line (N29_11Fin.down_sub_of_up X C.line hxc)).trans
        (N29_11Fin.up_sub_of_down B.line X hbx)
  obtain ⟨p, hpS, hD⟩ := comp
  have sub : D ⊆ S := hD ▸ connectedComponentIn_subset _ _
  obtain ⟨model, hent⟩ := disk_model ch
  have P : IGBlueprint.Lib.N78_LastChamber.Pocket m h0 (h0 + 2 * π) (extPath b) (extPath c) D := by
    refine ⟨?_, ?_, ?_, model, ?_, ?_⟩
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
  have far : ∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((m : ℂ) + y * Complex.I) ∈ closure D ∧
      ∃ r > 0, ∀ z ∈ ball ((m : ℂ) + y * Complex.I) r, z.re < m → pt z ∈ D := by
    intro y hy
    have h := all_heights P hm h01 B C y hy
    exact ⟨h, half_disk P hm B C (by simp) (by simpa using hy) h⟩
  have start : extPath b 0 = (F : ℂ) * Complex.I ∧ extPath c 0 = (F : ℂ) * Complex.I := by
    refine ⟨?_, ?_⟩
    · rw [IGBlueprint.Lib.N77_4.extPath_mid b (left_mem_Icc.2 zero_le_one)]
      exact hb.zero
    · rw [IGBlueprint.Lib.N77_4.extPath_mid c (left_mem_Icc.2 zero_le_one)]
      exact hc.zero
  have only : pt ((F : ℂ) * Complex.I) ∈ closure D → e = pt ((F : ℂ) * Complex.I) := by
    intro hF
    obtain ⟨⟨z, ⟨s, hs, rfl⟩, rfl⟩, ⟨w, ⟨t, ht, rfl⟩, ew⟩⟩ := ent
    have est : extPath b s = extPath c t := by
      rw [IGBlueprint.Lib.N77_4.extPath_mid b hs, IGBlueprint.Lib.N77_4.extPath_mid c ht]
      exact (OnePoint.coe_injective ew).symm
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]
      exact congrArg pt hb.zero
    · refine (P.no_later hm h01 B C le (start.1.trans start.2.symm) est h ?_).elim
      rw [start.1]
      exact hF
  refine ⟨P, hent, only, far, ?_⟩
  have hy : h0 + π ∈ Ioo h0 (h0 + 2 * π) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set w0 : ℂ := (m : ℂ) + ((h0 + π : ℝ) : ℂ) * Complex.I with hw0
  have w0re : w0.re = m := by simp [hw0]
  have w0im : w0.im = h0 + π := by simp [hw0]
  have up : w0 ∈ upSet (extPath b) := by
    refine B.line.mem_upSet_of_ray fun t ht r => ?_
    have re : (w0 + (t : ℂ) * Complex.I).re = m := by simp [w0re]
    have := (B.far _ re.ge).1 r
    simp [w0im] at this
    linarith [Real.pi_pos]
  have dn : w0 ∈ downSet (extPath c) := by
    refine C.line.mem_downSet_of_ray fun t ht r => ?_
    have re : (w0 - (t : ℂ) * Complex.I).re = m := by simp [w0re]
    have := (C.far _ re.ge).1 r
    simp [w0im] at this
    linarith [Real.pi_pos]
  set W : Set ℂ := pt ⁻¹' D with hW
  have DW : D = pt '' W := by
    refine (image_preimage_eq_of_subset fun v hv => ?_).symm
    obtain ⟨z, -, rfl⟩ := P.strip hv
    exact mem_range_self z
  have Wc : IsPreconnected W := by
    have h : IsPreconnected (pt '' W) := by
      rw [← DW, hD]
      exact isPreconnected_connectedComponentIn
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h
  obtain ⟨z, ⟨zU, zD⟩, zc⟩ : ∃ z, z ∈ upSet (extPath b) ∩ downSet (extPath c) ∧ pt z ∈ D := by
    have o : IsOpen (upSet (extPath b) ∩ downSet (extPath c)) :=
      B.line.sides.1.inter C.line.sides.2.1
    have c0 : w0 ∈ closure W := by
      have h : pt w0 ∈ closure (pt '' W) := by
        rw [← DW]
        exact (far _ hy).1
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact h
    obtain ⟨z, hz, hzW⟩ := mem_closure_iff.1 c0 _ o ⟨up, dn⟩
    exact ⟨z, hz, hzW⟩
  have db : Disjoint W (range (extPath b)) :=
    disjoint_left.2 fun v hv => (P.free v hv).1
  have dc : Disjoint W (range (extPath c)) :=
    disjoint_left.2 fun v hv => (P.free v hv).2
  have h1 := side_up B.line Wc db (z := z) zc zU
  have h2 := side_down C.line Wc dc (z := z) zc zD
  rw [DW]
  exact image_mono fun v hv => ⟨h1 hv, h2 hv⟩

/-- A path from the edge at height `F` has left of the edge only the ray at height `F`. -/
theorem left_ray {m F h : ℝ} (hm : 0 < m) {c : ℝ → ℂ} (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h c)
    {z : ℂ} (hz : z ∈ range (extPath c)) (hr : z.re < 0) : z.im = F := by
  rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at hz
  rcases hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [hc.zero]
    simp
  · exact absurd (hc.re t ht).1 (not_le.2 hr)
  · have h1 := hc.one
    simp [h1] at hr hs
    linarith

theorem edge_above {m F h : ℝ} (hm : 0 < m) {c : ℝ → ℂ} (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h c)
    {y : ℝ} (hy : F < y) (hn : (y : ℂ) * Complex.I ∉ range (extPath c)) :
    (y : ℂ) * Complex.I ∈ upSet (extPath c) := by
  have L := (hc.bank hm).line
  set W : Set ℂ := (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) '' Icc (-1) 0 with hW
  have Wc : IsPreconnected W := isPreconnected_Icc.image _ (by fun_prop)
  have dis : Disjoint W (range (extPath c)) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ r
    rcases eq_or_lt_of_le hs.2 with h0 | h0
    · apply hn
      simpa [h0] using r
    · have := left_ray hm hc r (by simpa using h0)
      simp at this
      exact hy.ne' this
  have z1 : ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ upSet (extPath c) := by
    refine L.mem_upSet_of_ray fun t ht r => ?_
    have := left_ray hm hc r (by simp)
    simp at this
    linarith
  have h := side_up L Wc dis (z := ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ z1
  exact h ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩

theorem edge_below {m F h : ℝ} (hm : 0 < m) {c : ℝ → ℂ} (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h c)
    {y : ℝ} (hy : y < F) (hn : (y : ℂ) * Complex.I ∉ range (extPath c)) :
    (y : ℂ) * Complex.I ∈ downSet (extPath c) := by
  have L := (hc.bank hm).line
  set W : Set ℂ := (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) '' Icc (-1) 0 with hW
  have Wc : IsPreconnected W := isPreconnected_Icc.image _ (by fun_prop)
  have dis : Disjoint W (range (extPath c)) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ r
    rcases eq_or_lt_of_le hs.2 with h0 | h0
    · apply hn
      simpa [h0] using r
    · have := left_ray hm hc r (by simpa using h0)
      simp at this
      exact hy.ne this
  have z1 : ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ downSet (extPath c) := by
    refine L.mem_downSet_of_ray fun t ht r => ?_
    have := left_ray hm hc r (by simp)
    simp at this
    linarith
  have h := side_down L Wc dis (z := ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ z1
  exact h ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩

theorem pocket_open {m F h0 h1 : ℝ} {b c : ℝ → ℂ} (hb : IGBlueprint.Lib.N78_LastChamber.Path m F h0 b)
    (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h1 c) {D : Set Sph}
    (P : IGBlueprint.Lib.N78_LastChamber.Pocket m h0 h1 (extPath b) (extPath c) D) (T : Set Sph)
    (hbc : ∀ z ∈ b '' Icc 0 1 ∪ c '' Icc 0 1, z.re ∈ Ioo 0 m → pt z ∈ T) (W : Set ℂ)
    (hW : IsPreconnected W) (hs : W ⊆ {z : ℂ | z.re ∈ Ioo 0 m}) (hd : ∀ z ∈ W, pt z ∉ T)
    (hne : (pt '' W ∩ D).Nonempty) : pt '' W ⊆ D := by
  refine P.comp W hW (fun z hz => ⟨hs hz, ?_⟩) hne
  rintro (r | r)
  · exact hd z hz (hbc z (Or.inl ((range_strip hb (hs hz)).1 r)) (hs hz))
  · exact hd z hz (hbc z (Or.inr ((range_strip hc (hs hz)).1 r)) (hs hz))

/-- The chamber which reaches the far edge, seen from the held path `A`; `X` is any crossing partner. -/
theorem chamber_pocket (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ h0 : ℝ, h0 = (if s then (uc A 1).im else (uc A 1).im - 2 * π) ∧
      D.U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus} ∧
      (∀ W : Set ℂ, IsPreconnected W → W ⊆ {z : ℂ | z.re ∈ Ioo 0 I.modulus} →
        (∀ z ∈ W, ∀ k : ℤ, pt z ∉ (A.map (atInfinity (deck k))).trace) →
        (pt '' W ∩ D.U).Nonempty → pt '' W ⊆ D.U) ∧
      (∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U ∧
        ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + y * Complex.I) r, z.re < I.modulus → pt z ∈ D.U) ∧
      D.enter ∈ closure D.U ∧
      (pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I) ∈ closure D.U →
        D.enter = pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I)) ∧
      (s = false →
        I.nearestBase A .right < I.driver ∧ I.driver < I.nearestBase A .left ∧
        pt ((I.nearestBase A .right : ℂ) * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace ∧
        pt ((I.nearestBase A .left : ℂ) * Complex.I) ∈ A.trace ∧
        (pt ((I.driver : ℂ) * Complex.I) ∈ closure D.U →
          ∀ y ∈ Icc (I.nearestBase A .right) (I.nearestBase A .left), pt ((y : ℂ) * Complex.I) ∈ closure D.U) ∧
        (∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ closure D.U →
          (∀ k : ℤ, pt ((y : ℂ) * Complex.I) ∉ (A.map (atInfinity (deck k))).trace) →
          y ∈ Ioo (I.nearestBase A .right) (I.nearestBase A .left))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have turn : fullTurn = 2 * π := rfl
  have key : ∀ C : Chamber, C ∈ I.disks A s →
      IsComp (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) C.U ∧ C.marked ∧
        C.U ⊆ pt '' I.gap A s ∧ C.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace :=
    fun C h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨comp, ⟨f, ch⟩, gap, ent⟩ := key D hD
  have pos : ∀ (Y : Curve) (k : ℤ),
      ((I.extendedLine Y).translate k).pos = extPath (lifted Y k) := by
    intro Y k
    have e : (I.extendedLine Y).pos = extPath (uc Y) :=
      IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck k ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Lib.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  have held : ∀ (Y : Curve) (e : Bool), I.ordered (if s then (A, X) else (X, A)) →
      (Y = if e then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) →
      pole ∉ Y.trace → Held I.modulus (if e then I.force else I.driver) Y := by
    intro Y e o hY hp
    have q := o.1 e
    rw [← hY] at q
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := q
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace := by
    have o := h.1
    exact IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  cases s
  · have o : I.ordered (X, A) := h.1
    have hX : Held I.modulus I.driver X := held X false h.1 rfl poles.1
    have hA : Held I.modulus I.force A := held A true h.1 rfl poles.2
    have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 0 false
      have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
        show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
        simp [deck]
      rwa [e] at q
    have off1 : pt (((I.driver + 2 * π : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 1 false
      have e : pt (deck 1 (value (I.start false))) =
          pt (((I.driver + 2 * π : ℝ) : ℂ) * Complex.I) := by
        show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
        congr 1
        simp only [deck, fullTurn]
        push_cast
        ring
      rwa [e] at q
    have low : range (extPath (lifted A (-1))) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 (-1)).2.1.2.2.1
      change range ((I.extendedLine A).translate (-1)).pos ⊆
        closure (downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
      rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
      exact q
    have high : range (extPath (uc A)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.2
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    set u := I.nearestBase A .right with hu
    set v := I.nearestBase A .left with hv
    obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_first hm sep hX hA off0 off1 low high
    have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    have closed : ∀ d : Curve, IsClosed d.trace := fun d =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run d)).isClosed
    have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver |
        pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
      refine IsClosed.csSup_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.2⟩
      refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [sep.2]⟩, ?_⟩
      have st := hA.shift_start (-1)
      have e : I.force - fullTurn = I.force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
        rw [turn]; push_cast; ring
      rw [e, ← st]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have vmem : v ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
      refine IsClosed.csInf_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.1⟩
      refine ⟨I.force, ⟨by linarith [sep.1], le_rfl⟩, ?_⟩
      rw [← hA.start]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have usup : ∀ y ∈ Icc (I.force - fullTurn) I.driver,
        pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace → y ≤ u := fun y hy hp =>
      le_csSup ⟨I.driver, fun z hz => hz.1.2⟩ ⟨hy, hp⟩
    have vinf : ∀ y ∈ Icc I.driver I.force, pt (y * Complex.I) ∈ A.trace → v ≤ y := fun y hy hp =>
      csInf_le ⟨I.driver, fun z hz => hz.1.1⟩ ⟨hy, hp⟩
    have height : ∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ A.trace →
        pt ((y : ℂ) * Complex.I) ∈ A.openTrace ∨ y = I.force := by
      intro y hy
      rw [hA.trace] at hy
      obtain ⟨_, ⟨t, ht, rfl⟩, ey⟩ := hy
      have ey' : uc A t = (y : ℂ) * Complex.I := OnePoint.coe_injective ey
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · refine Or.inr ?_
        rw [← h0, (hA.cross hm).zero] at ey'
        simpa using (congrArg Complex.im ey').symm
      rcases eq_or_lt_of_le ht.2 with h1' | h1'
      · rw [h1'] at ey'
        have := (hA.cross hm).one
        rw [ey'] at this
        simp at this
        exact absurd this hm.ne
      · exact Or.inl ⟨t, ⟨h0, h1'⟩, by rw [hA.run ht, ey']⟩
    have udr : u < I.driver := by
      refine lt_of_le_of_ne umem.1.2 fun ee => ?_
      have m1 := umem.2
      rw [ee, hA.shift_trace] at m1
      obtain ⟨_, ⟨t, ht, rfl⟩, et⟩ := m1
      have et' := OnePoint.coe_injective et
      have e2 : uc A t = ((I.driver + 2 * π : ℝ) : ℂ) * Complex.I := by
        unfold lifted at et'
        push_cast at et' ⊢
        linear_combination et'
      have m2 : pt (((I.driver + 2 * π : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
        rw [hA.trace, ← e2]
        exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rcases height _ m2 with m3 | m3
      · exact off1 m3
      · have := sep.2
        rw [turn] at this
        linarith
    have dvr : I.driver < v := by
      refine lt_of_le_of_ne vmem.1.1 fun ee => ?_
      have m1 := vmem.2
      rw [← ee] at m1
      rcases height _ m1 with m3 | m3
      · exact off0 m3
      · linarith [sep.1]
    set Tu := (A.map (atInfinity (deck (-1)))).between (pt (u * Complex.I))
      (A.map (atInfinity (deck (-1)))).finish with hTu
    set Tv := A.between (pt (v * Complex.I)) A.finish with hTv
    have stu : Tu.start = pt (u * Complex.I) := by
      rw [hTu]
      unfold Curve.between
      rw [IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec umem.2).2
    have stv : Tv.start = pt (v * Complex.I) := by
      rw [hTv]
      unfold Curve.between
      rw [IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec vmem.2).2
    have Bu : pt '' (b '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver u) ∪ Tu.trace := by
      rw [← tB]
      exact trace_leg _ _ _ stu
    have Cv : pt '' (c '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver v) ∪ Tv.trace := by
      rw [← tC]
      exact trace_leg _ _ _ stv
    have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
    rw [eB, eC] at comp ent
    have g : D.U ⊆ pt '' (upSet (extPath (lifted A (-1))) ∩ downSet (extPath (uc A))) := by
      have eg : I.gap A false =
          upSet ((I.extendedLine A).translate (-1)).pos ∩
            downSet ((I.extendedLine A).translate 0).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [eg, pos, pos, lifted_zero] at gap
    have e1 : h1 = h1 - 2 * π + 2 * π := by ring
    have Pc' : IGBlueprint.Lib.N78_LastChamber.Path I.modulus I.driver (h1 - 2 * π + 2 * π) c := by
      rwa [← e1]
    have P1' : IGBlueprint.Lib.N78_LastChamber.Path I.modulus I.force (h1 - 2 * π + 2 * π) (uc A) := by
      rwa [← e1]
    obtain ⟨P, hent, only, far, hside⟩ :=
      pocket_common hm (hX.cross hm) Pb Pc' P0 P1' hb hc _ rfl comp g ch e ent
    have lifts : ∀ z ∈ b '' Icc 0 1 ∪ c '' Icc 0 1, z.re ∈ Ioo 0 I.modulus →
        pt z ∈ {w : Sph | ∃ k : ℤ, w ∈ (A.map (atInfinity (deck k))).trace} := by
      have ax : ∀ (z : ℂ) (S : Set ℝ), z.re ∈ Ioo 0 I.modulus →
          pt z ∉ pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' S) := by
        rintro z S zr ⟨_, ⟨t, -, rfl⟩, ee⟩
        rw [← OnePoint.coe_injective ee] at zr
        simp at zr
      rintro z (hz | hz) zr
      · have m1 : pt z ∈ pt '' (b '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Bu] at m1
        exact ⟨-1, between_sub _ _ _ (m1.resolve_left (ax z _ zr))⟩
      · have m1 : pt z ∈ pt '' (c '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Cv] at m1
        refine ⟨0, ?_⟩
        rw [zero_shift]
        exact between_sub _ _ _ (m1.resolve_left (ax z _ zr))
    have xoff : ∀ y ∈ Icc (I.force - fullTurn) I.force, y ≠ I.driver →
        (y : ℂ) * Complex.I ∉ range (extPath (uc X)) := by
      intro y hy ne r
      rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at r
      have Xc := hX.cross hm
      rcases r with ⟨t, ht, et⟩ | ⟨t, ht, et⟩ | ⟨t, ht, et⟩
      · rw [Xc.zero] at et
        have := congrArg Complex.im et
        simp at this
        exact ne this.symm
      · have m1 : pt ((y : ℂ) * Complex.I) ∈ X.trace \ {X.start} := by
          refine ⟨?_, fun ee => ne ?_⟩
          · rw [hX.trace, ← et]
            exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          · rw [mem_singleton_iff, hX.start] at ee
            simpa using congrArg Complex.im (OnePoint.coe_injective ee)
        exact o.2.1.le_bot ⟨m1, _, ⟨y, hy, rfl⟩, rfl⟩
      · have := congrArg Complex.re et
        have h1' := Xc.one
        simp [h1'] at this
        have h2 : (0 : ℝ) ≤ t := by simpa using ht
        linarith
    have both : ∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ pt '' (b '' Icc 0 1) →
        pt ((y : ℂ) * Complex.I) ∈ pt '' (c '' Icc 0 1) → y ∈ Icc (I.force - fullTurn) I.force →
        y = I.driver := by
      rintro y ⟨z, ⟨t, ht, rfl⟩, ez⟩ ⟨z', ⟨t', ht', rfl⟩, ez'⟩ hy
      by_contra ne
      have ez := OnePoint.coe_injective ez
      have ez' := OnePoint.coe_injective ez'
      have rb : (y : ℂ) * Complex.I ∈ range (extPath b) :=
        ⟨t, by rw [IGBlueprint.Lib.N77_4.extPath_mid b ht, ez]⟩
      have rc : (y : ℂ) * Complex.I ∈ range (extPath c) :=
        ⟨t', by rw [IGBlueprint.Lib.N77_4.extPath_mid c ht', ez']⟩
      have Xl := (hX.cross hm).properLine hm
      obtain ⟨hU, hD, dis, hcov, -⟩ := Xl.sides
      have m0 : (y : ℂ) * Complex.I ∈ upSet (extPath (uc X)) ∪ downSet (extPath (uc X)) := by
        rw [hcov]
        exact xoff y hy ne
      rcases m0 with m0 | m0
      · exact (dis.closure_right hU).le_bot ⟨m0, hb rb⟩
      · exact (dis.symm.closure_right hD).le_bot ⟨m0, hc rc⟩
    have axb : ∀ y ∈ uIcc I.driver u, pt ((y : ℂ) * Complex.I) ∈ pt '' (b '' Icc 0 1) := fun y hy => by
      rw [Bu]
      exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have axc : ∀ y ∈ uIcc I.driver v, pt ((y : ℂ) * Complex.I) ∈ pt '' (c '' Icc 0 1) := fun y hy => by
      rw [Cv]
      exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have uge : I.force - fullTurn ≤ u := umem.1.1
    have vle : v ≤ I.force := vmem.1.2
    have free : ∀ y ∈ Ioo u v, pt ((y : ℂ) * Complex.I) ∉ Tu.trace ∪ Tv.trace := by
      have s2 := sep.2
      have s1 := sep.1
      intro y hy
      have yw : y ∈ Icc (I.force - fullTurn) I.force := ⟨uge.trans hy.1.le, hy.2.le.trans vle⟩
      rintro (m1 | m1)
      · rcases le_or_gt y I.driver with yd | yd
        · have := usup y ⟨yw.1, yd⟩ (between_sub _ _ _ m1)
          linarith [hy.1]
        · have e1 := both y (by rw [Bu]; exact Or.inr m1)
            (axc y (by rw [uIcc_of_le dvr.le]; exact ⟨yd.le, hy.2.le⟩)) yw
          linarith
      · rcases le_or_gt I.driver y with yd | yd
        · have := vinf y ⟨yd, yw.2⟩ (between_sub _ _ _ m1)
          linarith [hy.2]
        · have e1 := both y (axb y (by rw [uIcc_of_ge udr.le]; exact ⟨hy.1.le, yd.le⟩))
            (by rw [Cv]; exact Or.inr m1) yw
          linarith
    refine ⟨h1 - 2 * π, ?_, P.strip, ?_, far, hent, only, fun _ => ⟨udr, dvr, umem.2, vmem.2, ?_, ?_⟩⟩
    · have := P1.top
      simp only [Bool.false_eq_true, if_false]
      linarith
    · intro W hW hWs hd hne
      exact pocket_open Pb Pc' P _ lifts W hW hWs (fun z hz ⟨k, hk⟩ => hd z hz k hk) hne
    · intro hdr
      set K : Set ℂ := closure ((b '' Icc 0 1 ∪ c '' Icc 0 1) ∩ {z : ℂ | 0 < z.re}) with hK
      have KT : K ⊆ pt ⁻¹' (Tu.trace ∪ Tv.trace) := by
        refine closure_minimal ?_ (((closed Tu).union (closed Tv)).preimage OnePoint.continuous_coe)
        rintro z ⟨hz | hz, zr⟩
        · have m1 : pt z ∈ pt '' (b '' Icc 0 1) := mem_image_of_mem _ hz
          rw [Bu] at m1
          refine Or.inl (m1.resolve_left ?_)
          rintro ⟨_, ⟨t, -, rfl⟩, ee⟩
          rw [← OnePoint.coe_injective ee] at zr
          simp at zr
        · have m1 : pt z ∈ pt '' (c '' Icc 0 1) := mem_image_of_mem _ hz
          rw [Cv] at m1
          refine Or.inr (m1.resolve_left ?_)
          rintro ⟨_, ⟨t, -, rfl⟩, ee⟩
          rw [← OnePoint.coe_injective ee] at zr
          simp at zr
      have SS : pt '' ({z : ℂ | z.re ∈ Ioo 0 I.modulus} \ K) ⊆
          pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)) := by
        rintro _ ⟨z, ⟨zs, zk⟩, rfl⟩
        refine ⟨⟨z, zs, rfl⟩, ?_⟩
        rintro (⟨w, hw, ew⟩ | ⟨w, hw, ew⟩)
        · rw [OnePoint.coe_injective ew] at hw
          exact zk (subset_closure ⟨Or.inl hw, zs.1⟩)
        · rw [OnePoint.coe_injective ew] at hw
          exact zk (subset_closure ⟨Or.inr hw, zs.1⟩)
      have inner : ∀ y ∈ Ioo u v, pt ((y : ℂ) * Complex.I) ∈ closure D.U := by
        intro y hy
        refine IGBlueprint.Lib.N78_2Sits.edge_segment_closure hm isClosed_closure SS diff_subset comp
          (a := I.driver) (fun t ht k => ?_) hdr
        have tm : t ∈ Ioo u v :=
          (convex_Ioo u v).ordConnected.uIcc_subset ⟨udr, dvr⟩ hy ht
        exact free t tm (KT k)
      have uv : u < v := udr.trans dvr
      intro y hy
      have sub : Icc u v ⊆ (fun y : ℝ => pt ((y : ℂ) * Complex.I)) ⁻¹' closure D.U := by
        rw [← closure_Ioo uv.ne]
        exact closure_minimal inner (isClosed_closure.preimage contI)
      exact sub hy
    · intro y hy hn
      have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
      set W : Set ℂ := pt ⁻¹' D.U with hW
      have DW : D.U = pt '' W := by
        refine (image_preimage_eq_of_subset fun v hv => ?_).symm
        obtain ⟨z, -, rfl⟩ := P.strip hv
        exact mem_range_self z
      have zc : (y : ℂ) * Complex.I ∈ closure W := by
        rw [emb.isEmbedding.closure_eq_preimage_closure_image]
        show pt ((y : ℂ) * Complex.I) ∈ closure (pt '' W)
        rw [← DW]
        exact hy
      have WS : W ⊆ upSet (extPath b) ∩ downSet (extPath c) := by
        intro w hw
        obtain ⟨w', hw', ew⟩ := hside hw
        rwa [OnePoint.coe_injective ew] at hw'
      have n0 : pt ((y : ℂ) * Complex.I) ∉ A.trace := by
        have := hn 0
        rwa [zero_shift] at this
      constructor
      · by_contra le
        rw [not_lt] at le
        have ne : y ≠ u := fun ee => hn (-1) (ee ▸ umem.2)
        have yu : y < u := lt_of_le_of_ne le ne
        have nr : (y : ℂ) * Complex.I ∉ range (extPath b) := by
          intro r
          rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at r
          rcases r with ⟨t, ht, et⟩ | ⟨t, ht, et⟩ | ⟨t, ht, et⟩
          · rw [Pb.zero] at et
            have := congrArg Complex.im et
            simp at this
            linarith
          · have m1 : pt ((y : ℂ) * Complex.I) ∈ pt '' (b '' Icc 0 1) :=
              ⟨_, ⟨t, ht, et⟩, rfl⟩
            rw [Bu] at m1
            rcases m1 with ⟨_, ⟨t', ht', rfl⟩, ee⟩ | m1
            · have := congrArg Complex.im (OnePoint.coe_injective ee)
              simp at this
              rw [this, uIcc_of_ge udr.le] at ht'
              linarith [ht'.1]
            · exact hn (-1) (between_sub _ _ _ m1)
          · have := congrArg Complex.re et
            simp [Pb.one] at this
            have h2 : (0 : ℝ) ≤ t := by simpa using ht
            linarith
        have dn := edge_below hm Pb (yu.trans udr) nr
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 zc _ (Pb.bank hm).line.sides.2.1 dn
        obtain ⟨hU, -, dis, -⟩ := (Pb.bank hm).line.sides
        exact dis.le_bot ⟨(WS hw2).1, hw1⟩
      · by_contra le
        rw [not_lt] at le
        have ne : y ≠ v := fun ee => n0 (ee ▸ vmem.2)
        have vy : v < y := lt_of_le_of_ne le ne.symm
        have nr : (y : ℂ) * Complex.I ∉ range (extPath c) := by
          intro r
          rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at r
          rcases r with ⟨t, ht, et⟩ | ⟨t, ht, et⟩ | ⟨t, ht, et⟩
          · rw [Pc.zero] at et
            have := congrArg Complex.im et
            simp at this
            linarith
          · have m1 : pt ((y : ℂ) * Complex.I) ∈ pt '' (c '' Icc 0 1) :=
              ⟨_, ⟨t, ht, et⟩, rfl⟩
            rw [Cv] at m1
            rcases m1 with ⟨_, ⟨t', ht', rfl⟩, ee⟩ | m1
            · have := congrArg Complex.im (OnePoint.coe_injective ee)
              simp at this
              rw [this, uIcc_of_le dvr.le] at ht'
              linarith [ht'.2]
            · exact n0 (between_sub _ _ _ m1)
          · have := congrArg Complex.re et
            simp [Pc.one] at this
            have h2 : (0 : ℝ) ≤ t := by simpa using ht
            linarith
        have up := edge_above hm Pc (dvr.trans vy) nr
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 zc _ (Pc.bank hm).line.sides.1 up
        obtain ⟨-, -, dis, -⟩ := (Pc.bank hm).line.sides
        exact dis.le_bot ⟨hw1, (WS hw2).2⟩
  · have o : I.ordered (A, X) := h.1
    have hA : Held I.modulus I.driver A := held A false h.1 rfl poles.1
    have hX : Held I.modulus I.force X := held X true h.1 rfl poles.2
    have low : range (extPath (uc A)) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.1
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (downSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    have high : range (extPath (lifted A 1)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).2.1.2.2.2
      change range ((I.extendedLine A).translate (0 + 1)).pos ⊆
        closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
      exact q
    obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_second hm sep hA hX o.2.1 low high
    have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
    have Bu : pt '' (b '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.force I.driver) ∪ A.trace := by
      rw [← tB]
      exact trace_leg _ _ _ hA.start
    have st1 : (A.map (atInfinity (deck 1))).start =
        pt (((I.driver + fullTurn : ℝ) : ℂ) * Complex.I) := by
      have := hA.shift_start 1
      simpa only [Int.cast_one, mul_one, turn] using this
    have Cv : pt '' (c '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.force (I.driver + fullTurn)) ∪
          (A.map (atInfinity (deck 1))).trace := by
      rw [← tC]
      exact trace_leg _ _ _ st1
    rw [eB, eC] at comp ent
    have g : D.U ⊆ pt '' (upSet (extPath (uc A)) ∩ downSet (extPath (lifted A 1))) := by
      have eg : I.gap A true =
          upSet ((I.extendedLine A).translate 0).pos ∩
            downSet ((I.extendedLine A).translate 1).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [eg, pos, pos, lifted_zero] at gap
    obtain ⟨P, hent, only, far, -⟩ :=
      pocket_common hm (hX.cross hm) Pb Pc P0 P1 hb hc _ rfl comp g ch e ent
    have lifts : ∀ z ∈ b '' Icc 0 1 ∪ c '' Icc 0 1, z.re ∈ Ioo 0 I.modulus →
        pt z ∈ {w : Sph | ∃ k : ℤ, w ∈ (A.map (atInfinity (deck k))).trace} := by
      have ax : ∀ (z : ℂ) (S : Set ℝ), z.re ∈ Ioo 0 I.modulus →
          pt z ∉ pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' S) := by
        rintro z S zr ⟨_, ⟨t, -, rfl⟩, ee⟩
        rw [← OnePoint.coe_injective ee] at zr
        simp at zr
      rintro z (hz | hz) zr
      · have m1 : pt z ∈ pt '' (b '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Bu] at m1
        refine ⟨0, ?_⟩
        rw [zero_shift]
        exact m1.resolve_left (ax z _ zr)
      · have m1 : pt z ∈ pt '' (c '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Cv] at m1
        exact ⟨1, m1.resolve_left (ax z _ zr)⟩
    refine ⟨h0, ?_, P.strip, ?_, far, hent, only, fun hf => absurd hf (by simp)⟩
    · have := P0.top
      simp only [if_true]
      exact this.symm
    · intro W hW hWs hd hne
      exact pocket_open Pb Pc P _ lifts W hW hWs (fun z hz ⟨k, hk⟩ => hd z hz k hk) hne

theorem edge_facts (I : AnnularCut) (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle ∧
      (∀ (y : ℝ) (n : ℤ), I.edgeAngle (y + n * (2 * π)) = I.edgeAngle y + n * (2 * π)) ∧
      ∀ y ∈ Ioo (0:ℝ) (2 * π), I.edgeAngle y ∈ Ioo (0:ℝ) (2 * π) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcont := AnnularCut.edgeAngle_continuous I hI
  have hmono := AnnularCut.edgeAngle_mono I hI
  have hper : ∀ w, I.diskLog (w + (2 * π : ℝ) * Complex.I) = I.diskLog w := by
    intro w
    have h : Complex.exp (w + (2 * π : ℝ) * Complex.I - I.modulus) = Complex.exp (w - I.modulus) := by
      rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I - I.modulus = w - I.modulus + 2 * π * Complex.I by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    unfold AnnularCut.diskLog AnnularCut.logPoint
    rw [h]
  have hz : pt 0 ∈ I.fill := by
    obtain ⟨e, he, hstub, _⟩ := hI.2.2.2.2.2.2.2.1
    show pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
    rw [hstub]
    exact IGBlueprint.Lib.N79_2.pt_zero_mem_fill he _
  have h0 : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [hI.1.2.2.1]
    exact fun h => h.2 hz
  have hpole : pole ∉ I.outer.region := IGBlueprint.Lib.N79_2.pole_not_mem_region hI.1.1 _
  have hfits := hI.2.2.2.2.2.2.2.2
  have key := IGBlueprint.Lib.N79_2.stripDisk_edge (m := I.modulus) hM (F := I.map)
    (D := I.outer.diskChart) (U := I.region) (W := I.outer.region) hI.2.2.2.2.1 hI.1.2.2.2.1
    diff_subset h0 hpole hfits.1 hfits.2.2 _ rfl
  obtain ⟨-, -, e0, er, elim⟩ := key.2 I.edgeAngle rfl
  exact ⟨hcont, hmono, IGBlueprint.Lib.N78_2Sits.edge_period hM hper hcont hmono e0 er elim, er⟩

/-- The receiver of the moving path lies in one turn above (or below) the landing height of the held path. -/
theorem receive_window (I : AnnularCut) (p : PairParameters) (hI : I.marked) (hm : I.outer.matched p)
    (s : Bool) {yA y : ℝ} (hA : pt ((I.modulus : ℂ) + yA * Complex.I) ∈ I.receive (!s))
    (hy : pt ((I.modulus : ℂ) + y * Complex.I) ∈ I.receive s) :
    y ∈ Ioo (if s then yA else yA - 2 * π) ((if s then yA else yA - 2 * π) + 2 * π) := by
  obtain ⟨-, mono, per, -⟩ := edge_facts I hI
  have val : ∀ y : ℝ, (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
    intro y
    show ((I.modulus : ℂ) + y * Complex.I).im = y
    simp
  have win : ∀ a b : ℝ, I.edgeAngle b - I.edgeAngle a ∈ Ioo 0 fullTurn → a < b ∧ b < a + 2 * π := by
    intro a b h
    have turn : fullTurn = 2 * π := rfl
    refine ⟨?_, ?_⟩
    · by_contra hn
      have := mono.monotone (not_lt.1 hn)
      linarith [h.1]
    · by_contra hn
      have := mono.monotone (not_lt.1 hn)
      have e1 := per a 1
      push_cast at e1
      rw [one_mul] at e1
      rw [e1] at this
      linarith [h.2]
  have e1 := hA.2
  have e2 := hy.2
  rw [val] at e1 e2
  cases s
  · have h := hm.1 _ e2 _ e1
    simp only [Bool.not_false, Bool.not_true, sub_add_cancel] at h
    obtain ⟨h1, h2⟩ := win _ _ h
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by linarith, by linarith⟩
  · have h := hm.1 _ e1 _ e2
    simp only [Bool.not_false, Bool.not_true, sub_add_cancel] at h
    obtain ⟨h1, h2⟩ := win _ _ h
    simp only [if_true]
    exact ⟨h1, h2⟩

/-- A half disk of the ribbon at a point of its left flank, or at its entrance on the left edge. -/
theorem flank_half (I : AnnularCut) (Y : Ribbon) (hv : Y.valid) (hr : ribbonFull Y (I.base ∪ I.oneEdge))
    (hsub : Y.outer ⊆ I.strip) (z0 : ℂ) (hq : pt z0 ∈ Y.endFlanks ∨ pt z0 = Y.entry) :
    ∃ r > 0, ∀ z ∈ ball z0 r, z.re ∈ Ioo 0 I.modulus → pt z ∈ Y.outer := by
  obtain ⟨⟨⟨hu, hcont⟩, f0, f1⟩, hio, -, hef, -, hms, -, hmo⟩ := hv
  obtain ⟨-, hVo, fbij, -, -⟩ := hu
  rcases hq with hq | hq
  · have fr := hef hq
    have im : pt z0 ∈ Y.chart '' closure half := by
      have cl : IsClosed (Y.chart '' closure half) :=
        (isClosed_closure.isCompact.image_of_continuousOn hcont).isClosed
      refine closure_minimal (fun w hw => ?_) cl fr.1
      obtain ⟨x, hx, e⟩ := fbij.surjOn hw
      exact ⟨x, subset_closure hx, e⟩
    obtain ⟨u, hu', eu⟩ := im
    have un : u ∉ half := by
      intro h
      have : Y.chart u ∈ Y.outer := fbij.mapsTo h
      rw [eu] at this
      exact fr.2 (hVo.1.interior_eq.symm ▸ this)
    obtain ⟨δ, hδ, hc⟩ := hr.2.2 u ⟨hu', un⟩ (eu ▸ hq)
    have ne := IGBlueprint.Lib.N78_2Host.nhdsWithin_half_neBot hu'
    have ht : Tendsto Y.chart (𝓝[half] u) (𝓝 (pt z0)) :=
      eu ▸ (hcont u hu').mono_left (nhdsWithin_mono _ subset_closure)
    rw [eu] at hc
    refine IGBlueprint.Lib.N78_2Host.halfDisk hδ ht ?_ hc
    filter_upwards [self_mem_nhdsWithin] with x hx using hsub (fbij.mapsTo hx)
  · obtain ⟨ε, hε, h1, -⟩ := hr.2.1.2.2
    have ht : Tendsto Y.model.run (𝓝[>] (0:ℝ)) (𝓝 (pt z0)) := by
      have c := (IGBlueprint.Lib.N1_2.continuousOn_run Y.model) 0 ⟨le_rfl, zero_le_one⟩
      have e : Y.model.run 0 = pt z0 := by
        rw [hq, ← hms]
        rfl
      rw [← e]
      exact c.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    have mo : ∀ᶠ t in 𝓝[>] (0:ℝ), Y.model.run t ∈ Y.inner := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hmo ⟨t, ht, rfl⟩
    rw [← hq] at h1
    obtain ⟨r, hr0, h⟩ := IGBlueprint.Lib.N78_2Host.halfDisk (M := I.modulus) (T := Y.inner) hε ht
      (mo.mono fun t h => hsub (hio h)) h1
    exact ⟨r, hr0, fun z hz hr' => hio (h z hz hr')⟩

theorem curve_points (A : Curve) {q : Sph} (hq : q ∈ A.trace) :
    q = A.start ∨ q = A.finish ∨ q ∈ A.openTrace := by
  obtain ⟨t, ht, rfl⟩ := hq
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact Or.inl (by rw [← h]; rfl)
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · exact Or.inr (Or.inl (by rw [h']; rfl))
  · exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)

theorem deck_pt (k : ℤ) (w : ℂ) : atInfinity (deck k) (pt w) = pt (w + 2 * π * k * Complex.I) := by
  show pt (deck k w) = _
  congr 1
  simp only [deck, fullTurn]
  push_cast
  ring

theorem deck_back (k : ℤ) (x : Sph) : atInfinity (deck k) (atInfinity (deck (-k)) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show atInfinity (deck k) (atInfinity (deck (-k)) (pt w)) = pt w
    rw [deck_pt, deck_pt]
    congr 1
    push_cast
    ring

theorem pair_disjoint (I : AnnularCut) (s : Bool) (Z Y : Ribbon)
    (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) (k : ℤ) :
    Disjoint Z.outer (atInfinity (deck k) '' Y.outer) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hpair
  cases s
  · exact h k
  · have h1 := h (-k)
    simp only [if_true] at h1
    rw [disjoint_left]
    rintro _ hz ⟨y, hy, rfl⟩
    refine disjoint_left.1 h1 hy ⟨_, hz, ?_⟩
    have := deck_back (-k) y
    rwa [neg_neg] at this

/-- The outer set of the moving ribbon meets no lift of the held path. -/
theorem outer_off (I : AnnularCut) (Z Y : Ribbon) (hY : Y.valid) (hZs : Z.outer ⊆ I.strip)
    (hZo : IsOpen Z.outer) {t : Bool} {σ : ℝ} {A : Curve} (hX : Held I.modulus σ A) (hA : lands I Y t A)
    (hdis : ∀ k : ℤ, Disjoint Z.outer (atInfinity (deck k) '' Y.outer)) (z : ℂ) (hz : pt z ∈ Z.outer)
    (k : ℤ) : pt z ∉ (A.map (atInfinity (deck k))).trace := by
  intro h
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont k)] at h
  obtain ⟨q, hq, e⟩ := h
  have zs : z.re ∈ Ioo 0 I.modulus := by
    obtain ⟨w, hw, ew⟩ := hZs hz
    exact OnePoint.coe_injective ew ▸ hw
  rcases curve_points A hq with h | h | h
  · rw [h, hX.start, deck_pt] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    rw [← this] at zs
    exact lt_irrefl _ zs.1
  · obtain ⟨w, hw, ew⟩ := hX.finish
    rw [h, ← ew, deck_pt] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    rw [← this, hw] at zs
    exact lt_irrefl _ zs.2
  · have cl : q ∈ closure Y.outer := by
      rcases hA.2.1 h with h | h
      · exact subset_closure (hY.2.1 h)
      · exact (hY.2.2.2.1 h).1
    have : pt z ∈ closure (atInfinity (deck k) '' Y.outer) :=
      e ▸ image_closure_subset_closure_image (deck_cont k) ⟨q, cl, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 this _ hZo hz
    exact (hdis k).le_bot ⟨hw1, hw2⟩

/-- The moving ribbon lies in the chamber and starts where the chamber is entered. -/
theorem moving_inside (I : AnnularCut) (p : PairParameters) (hI : I.marked) (hm : I.outer.matched p)
    (s : Bool) (Z Y : Ribbon) (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) (A : Curve)
    (hA : lands I Y (!s) A) {σ : ℝ} (hX : Held I.modulus σ A) (D : Chamber) (h0 : ℝ)
    (hh0 : h0 = (if s then (uc A 1).im else (uc A 1).im - 2 * π))
    (comp : ∀ W : Set ℂ, IsPreconnected W → W ⊆ {z : ℂ | z.re ∈ Ioo 0 I.modulus} →
        (∀ z ∈ W, ∀ k : ℤ, pt z ∉ (A.map (atInfinity (deck k))).trace) →
        (pt '' W ∩ D.U).Nonempty → pt '' W ⊆ D.U)
    (far : ∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U ∧
        ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + y * Complex.I) r, z.re < I.modulus → pt z ∈ D.U)
    (only : pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I) ∈ closure D.U →
        D.enter = pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I)) :
    I.receive s ⊆ closure D.U ∧ Z.outer ⊆ D.U ∧ Z.entry = I.start s ∧ D.enter = Z.entry ∧
      Z.entry ∈ closure D.U ∧
      ∃ yZ ∈ Ioo h0 (h0 + 2 * π), Z.exit = pt ((I.modulus : ℂ) + yZ * Complex.I) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hmp := hpair
  obtain ⟨hBv, hCv, hBr, hCr, hstrip, -, -, hcross⟩ := hmp
  have hZv : Z.valid := by cases s <;> assumption
  have hYv : Y.valid := by cases s <;> assumption
  have hZs : Z.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inl hz)
    · exact fun z hz => hstrip (Or.inr hz)
  have hZv' := hZv
  obtain ⟨⟨⟨hu, hcont⟩, f0, f1⟩, hio, -, -, -, hms, hmf, hmo⟩ := hZv'
  obtain ⟨-, hVo, fbij, -, -⟩ := hu
  have hstart : Z.model.start = I.start s := by
    have h := (hcross.1.1 s).2.1
    cases s <;> exact h
  have hfin : Z.model.finish ∈ I.receive s := by
    cases s
    · exact hcross.2.1
    · exact hcross.2.2
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Afin : A.finish = pt ((I.modulus : ℂ) + (uc A 1).im * Complex.I) := by
    show A.run 1 = _
    rw [hX.run one]
    congr 1
    have h1 := (hX.cross hM).one
    rw [← h1]
    exact (Complex.re_add_im _).symm
  have Arec : pt ((I.modulus : ℂ) + (uc A 1).im * Complex.I) ∈ I.receive (!s) := Afin ▸ hA.2.2.1
  have onedge : ∀ w ∈ I.receive s, ∃ y ∈ Ioo h0 (h0 + 2 * π), w = pt ((I.modulus : ℂ) + y * Complex.I) := by
    intro w hw
    obtain ⟨v, hv, ev⟩ := hw.1
    have e : (I.modulus : ℂ) + v.im * Complex.I = v := by
      rw [← (hv : v.re = I.modulus)]
      exact Complex.re_add_im v
    refine ⟨v.im, ?_, by rw [e, ev]⟩
    rw [hh0]
    exact receive_window I p hI hm s Arec (by rw [e, ev]; exact hw)
  have recD : I.receive s ⊆ closure D.U := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := onedge w hw
    exact (far y hy).1
  obtain ⟨yZ, hyZ, eZ⟩ := onedge _ hfin
  have Zopen : Z.outer ⊆ D.U := by
    obtain ⟨r, hr, disk⟩ := (far yZ hyZ).2
    have ht : Tendsto Z.model.run (𝓝[<] (1:ℝ)) (𝓝 (pt ((I.modulus : ℂ) + yZ * Complex.I))) := by
      have c := (IGBlueprint.Lib.N1_2.continuousOn_run Z.model) 1 one
      have e : Z.model.run 1 = pt ((I.modulus : ℂ) + yZ * Complex.I) := eZ
      rw [← e]
      exact c.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    have nb : pt '' ball ((I.modulus : ℂ) + yZ * Complex.I) r ∈
        𝓝 (pt ((I.modulus : ℂ) + yZ * Complex.I)) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hr, rfl⟩
    have ev : ∀ᶠ t in 𝓝[<] (1:ℝ), Z.model.run t ∈ Z.outer ∩ D.U := by
      filter_upwards [ht nb, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t h1 h2
      have zo : Z.model.run t ∈ Z.outer := hio (hmo ⟨t, h2, rfl⟩)
      obtain ⟨z, hz, ez⟩ := h1
      refine ⟨zo, ?_⟩
      have zs : z.re ∈ Ioo 0 I.modulus := by
        obtain ⟨w, hw, ew⟩ := hZs (ez ▸ zo)
        exact OnePoint.coe_injective ew ▸ hw
      rw [← ez]
      exact disk z hz zs.2
    obtain ⟨t, ht1, ht2⟩ := ev.exists
    set W : Set ℂ := pt ⁻¹' Z.outer with hW
    have ZW : Z.outer = pt '' W := by
      refine (image_preimage_eq_of_subset fun v hv => ?_).symm
      obtain ⟨z, -, rfl⟩ := hZs hv
      exact mem_range_self z
    have Zc : IsPreconnected Z.outer := hVo.2.isPreconnected
    have Wc : IsPreconnected W := by
      have h : IsPreconnected (pt '' W) := ZW ▸ Zc
      exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h
    have Ws : W ⊆ {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      intro z hz
      obtain ⟨w, hw, ew⟩ := hZs hz
      exact OnePoint.coe_injective ew ▸ hw
    have off := outer_off I Z Y hYv hZs hVo.1 hX hA (pair_disjoint I s Z Y hpair)
    have := comp W Wc Ws (fun z hz k => off z hz k) ⟨_, ZW ▸ ht1, ht2⟩
    rwa [← ZW] at this
  have entry : Z.entry = I.start s := hms ▸ hstart
  have ecl : Z.entry ∈ closure D.U := by
    refine closure_mono Zopen ?_
    rw [← fbij.image_eq, ← f0]
    exact ((hcont _ IGBlueprint.Lib.N78_2Host.pt_zero_mem_closure_half).mono
      subset_closure).mem_closure_image IGBlueprint.Lib.N78_2Host.pt_zero_mem_closure_half
  have enter : D.enter = Z.entry := by
    rw [entry]
    exact only (by
      have := ecl
      rwa [entry] at this)
  exact ⟨recD, Zopen, entry, enter, ecl, yZ, hyZ, hmf ▸ eZ⟩

/-- A point of the left flank of the moving ribbon lies on no lift of the held path. -/
theorem base_off (I : AnnularCut) (hI : I.marked) (s : Bool) (Z Y : Ribbon)
    (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) {t : Bool} {σ : ℝ} {A : Curve}
    (hX : Held I.modulus σ A) (hA : lands I Y t A) (y : ℝ) (hy : pt ((y : ℂ) * Complex.I) ∈ Z.endFlanks)
    (k : ℤ) : pt ((y : ℂ) * Complex.I) ∉ (A.map (atInfinity (deck k))).trace := by
  intro h
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hdis := pair_disjoint I s Z Y hpair k
  obtain ⟨hBv, hCv, hBr, hCr, hstrip, -, -, -⟩ := hpair
  have hZv : Z.valid := by cases s <;> assumption
  have hYv : Y.valid := by cases s <;> assumption
  have hZr : ribbonFull Z (I.base ∪ I.oneEdge) := by cases s <;> assumption
  have hYr : ribbonFull Y (I.base ∪ I.oneEdge) := by cases s <;> assumption
  have hZs : Z.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inl hz)
    · exact fun z hz => hstrip (Or.inr hz)
  have hYs : Y.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inr hz)
    · exact fun z hz => hstrip (Or.inl hz)
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont k)] at h
  obtain ⟨q, hq, e⟩ := h
  set z1 : ℂ := (y : ℂ) * Complex.I - 2 * π * k * Complex.I with hz1
  have qe : q = pt z1 := by
    have h := deck_back (-k) q
    rw [neg_neg] at h
    rw [← h, e, deck_pt]
    congr 1
    rw [hz1]
    push_cast
    ring
  have z1re : z1.re = 0 := by simp [hz1]
  have mem : pt z1 ∈ Y.endFlanks ∨ pt z1 = Y.entry := by
    rcases curve_points A hq with h | h | h
    · right
      rw [← qe, h, hA.1]
    · obtain ⟨w, hw, ew⟩ := hX.finish
      rw [h, ← ew] at qe
      have := congrArg Complex.re (OnePoint.coe_injective qe)
      rw [z1re, hw] at this
      exact absurd this hM.ne'
    · left
      rcases hA.2.1 h with h | h
      · obtain ⟨w, hw, ew⟩ := hYs (hYv.2.1 h)
        rw [qe] at ew
        have := OnePoint.coe_injective ew ▸ hw
        have h1 : (0:ℝ) < z1.re := this.1
        rw [z1re] at h1
        exact absurd h1 (lt_irrefl _)
      · exact qe ▸ h
  obtain ⟨r1, hr1, d1⟩ := flank_half I Y hYv hYr hYs z1 mem
  obtain ⟨r2, hr2, d2⟩ := flank_half I Z hZv hZr hZs ((y : ℂ) * Complex.I) (Or.inl hy)
  set a : ℝ := min (min r1 r2) I.modulus / 2 with ha
  have a0 : 0 < a := by
    have := lt_min (lt_min hr1 hr2) hM
    positivity
  have al : a < r1 ∧ a < r2 ∧ a < I.modulus := by
    have h0 := lt_min (lt_min hr1 hr2) hM
    have h1 : a < min (min r1 r2) I.modulus := half_lt_self h0
    exact ⟨h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h1.trans_le (min_le_right _ _)⟩
  have near : ∀ c : ℂ, dist (c + a) c = a := by
    intro c
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg a0.le]
  have re1 : ∀ c : ℂ, c.re = 0 → (c + a).re ∈ Ioo 0 I.modulus := by
    intro c hc
    have : (c + (a:ℂ)).re = a := by simp [hc]
    rw [this]
    exact ⟨a0, al.2.2⟩
  have m1 := d1 (z1 + a) (by rw [mem_ball, near]; exact al.1) (re1 _ z1re)
  have m2 := d2 ((y : ℂ) * Complex.I + a) (by rw [mem_ball, near]; exact al.2.1) (re1 _ (by simp))
  refine hdis.le_bot ⟨m2, _, m1, ?_⟩
  rw [deck_pt]
  congr 1
  rw [hz1]
  ring

end IGBlueprint.Root782
