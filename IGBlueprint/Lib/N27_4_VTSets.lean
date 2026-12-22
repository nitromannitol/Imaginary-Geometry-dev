import IGBlueprint.Lib.N27_4_VTData

/-! The four measurable tests on the model data: injectivity and position of the cap, its shores, the
paths near the landing and the finish on the unit circle (Node 27.4, cards 131-134). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 131, the chart -/

def vtChart (d : VTData) : Prop :=
  InjOn (vtF d) (closure (halfDisk 2)) ∧
  MapsTo (vtF d) (closure (halfDisk 2)) H ∧
  vtF d 0 = vtA d (vtS d) ∧ vtF d 0 = vtB d (vtT d)

theorem measurableSet_vtInj :
    MeasurableSet {d : VTData | InjOn (vtF d) (closure (halfDisk 2))} := by
  have hK : IsCompact (closure (halfDisk 2)) := isCompact_vtCap two_pos
  have hK3 : closure (halfDisk 2) ⊆ closure (halfDisk 3) := vtCap_subset two_pos (by norm_num)
  have hF : ∀ n : ℕ, IsClosed {d : VTData | ∃ p ∈ closure (halfDisk 2) ×ˢ closure (halfDisk 2),
      vtF d p.1 = vtF d p.2 ∧ 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2} := fun n => by
    refine vt_proj (P := fun d (p : ℂ × ℂ) =>
      vtF d p.1 = vtF d p.2 ∧ 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2) (hK.prod hK) ?_
    have h2 : Continuous fun q : VTData × ↥(closure (halfDisk 2) ×ˢ closure (halfDisk 2)) =>
        (q.2 : ℂ × ℂ) := continuous_subtype_val.comp continuous_snd
    exact (isClosed_eq (vt_cont continuous_fst h2.fst fun q => hK3 q.2.2.1)
      (vt_cont continuous_fst h2.snd fun q => hK3 q.2.2.2)).inter
      (isClosed_le continuous_const (h2.fst.dist h2.snd))
  have e : {d : VTData | InjOn (vtF d) (closure (halfDisk 2))} =
      (⋃ n : ℕ, {d : VTData | ∃ p ∈ closure (halfDisk 2) ×ˢ closure (halfDisk 2),
        vtF d p.1 = vtF d p.2 ∧ 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2})ᶜ := by
    ext d
    rw [mem_setOf_eq, mem_compl_iff]
    constructor
    · intro h hmem
      obtain ⟨n, p, hp, h1, h2⟩ := mem_iUnion.1 hmem
      rw [h hp.1 hp.2 h1, dist_self] at h2
      exact absurd h2 (not_le.2 (vt_gap_pos n))
    · intro h z hz w hw he
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h (mem_iUnion.2 ⟨n, (z, w), ⟨hz, hw⟩, he, hn.le⟩)
  rw [e]
  exact (MeasurableSet.iUnion fun n => (hF n).measurableSet).compl

theorem measurableSet_vtChart : MeasurableSet {d | vtChart d} := by
  have hK3 : closure (halfDisk 2) ⊆ closure (halfDisk 3) := vtCap_subset two_pos (by norm_num)
  have h2 : MeasurableSet {d : VTData | MapsTo (vtF d) (closure (halfDisk 2)) H} := by
    have hF : IsClosed {d : VTData | ∃ z ∈ closure (halfDisk 2), (vtF d z).im ≤ 0} :=
      vt_proj (P := fun d z => (vtF d z).im ≤ 0) (isCompact_vtCap two_pos)
        (isClosed_le (Complex.continuous_im.comp (vt_cont continuous_fst
          (continuous_subtype_val.comp continuous_snd) fun q => hK3 q.2.2)) continuous_const)
    have e : {d : VTData | MapsTo (vtF d) (closure (halfDisk 2)) H} =
        {d : VTData | ∃ z ∈ closure (halfDisk 2), (vtF d z).im ≤ 0}ᶜ := by
      ext d
      rw [mem_setOf_eq, mem_compl_iff]
      constructor
      · rintro h ⟨z, hz, hz'⟩
        have h1 : 0 < (vtF d z).im := h hz
        exact absurd h1 (not_lt.2 hz')
      · intro h z hz
        change 0 < (vtF d z).im
        by_contra hcon
        exact h ⟨z, hz, not_lt.1 hcon⟩
    rw [e]
    exact hF.measurableSet.compl
  have h0 : Continuous fun d : VTData => vtF d 0 :=
    vt_cont continuous_id continuous_const fun _ => vt_zero_mem three_pos
  have h3 : IsClosed {d : VTData | vtF d 0 = vtA d (vtS d)} :=
    isClosed_eq h0 (vt_contA.comp (continuous_id.prodMk vt_contS))
  have h4 : IsClosed {d : VTData | vtF d 0 = vtB d (vtT d)} :=
    isClosed_eq h0 (vt_contB.comp (continuous_id.prodMk vt_contT))
  exact measurableSet_vtInj.inter (h2.inter (h3.measurableSet.inter h4.measurableSet))

/-! ### 132, the shores -/

def vtShore (e : Side) (d : VTData) : Prop :=
  Disjoint (vtF d '' halfDisk 2)
    (vtA d '' Icc 0 (vtU d) ∪ vtB d '' Icc 0 (vtT d)) ∧
  vtF d '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆
    vtA d '' (Icc (vtS d) (vtU d) ∩ Icc 0 1) ∧
  vtF d '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆
    vtB d '' (Icc 0 (vtT d) ∩ Icc 0 1)

theorem measurableSet_vtDisj {G : VTData → ℝ → ℂ} {T : VTData → ℝ}
    (hG : Continuous fun p : VTData × ℝ => G p.1 p.2) (hT : Continuous T) :
    MeasurableSet {d : VTData | Disjoint (vtF d '' halfDisk 2) (G d '' Icc 0 (T d))} := by
  have hKc : ∀ n : ℕ, IsCompact {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im ∧
      ‖z‖ ≤ 2 - 1 / ((n : ℝ) + 1)} := fun n =>
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz =>
      mem_closedBall_zero_iff.2 (by linarith [hz.2, vt_gap_pos n])
  have hK3 : ∀ n : ℕ, ∀ z ∈ {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ 2 - 1 / ((n : ℝ) + 1)},
      z ∈ closure (halfDisk 3) := fun n z hz =>
    vt_mem_closure three_pos ((vt_gap_pos n).le.trans hz.1) (by linarith [hz.2, vt_gap_pos n])
  have hF : ∀ n m : ℕ, IsClosed {d : VTData |
      ∃ p ∈ {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ 2 - 1 / ((n : ℝ) + 1)} ×ˢ Icc (0 : ℝ) m,
        p.2 ≤ T d ∧ vtF d p.1 = G d p.2} := fun n m => by
    refine vt_proj (P := fun d (p : ℂ × ℝ) => p.2 ≤ T d ∧ vtF d p.1 = G d p.2)
      ((hKc n).prod isCompact_Icc) ?_
    have h2 : Continuous fun q : VTData × ↥({z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im ∧
        ‖z‖ ≤ 2 - 1 / ((n : ℝ) + 1)} ×ˢ Icc (0 : ℝ) m) => (q.2 : ℂ × ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_le h2.snd (hT.comp continuous_fst)).inter
      (isClosed_eq (vt_cont continuous_fst h2.fst fun q => hK3 n _ q.2.2.1)
        (hG.comp (continuous_fst.prodMk h2.snd)))
  have e : {d : VTData | Disjoint (vtF d '' halfDisk 2) (G d '' Icc 0 (T d))} =
      (⋃ n : ℕ, ⋃ m : ℕ, {d : VTData |
        ∃ p ∈ {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ 2 - 1 / ((n : ℝ) + 1)} ×ˢ Icc (0 : ℝ) m,
          p.2 ≤ T d ∧ vtF d p.1 = G d p.2})ᶜ := by
    ext d
    rw [mem_setOf_eq, mem_compl_iff]
    constructor
    · intro h hmem
      obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
      obtain ⟨m, p, hp, h1, h2⟩ := mem_iUnion.1 hn
      have hp1 : 1 / ((n : ℝ) + 1) ≤ p.1.im ∧ ‖p.1‖ ≤ 2 - 1 / ((n : ℝ) + 1) := hp.1
      have hz : p.1 ∈ halfDisk 2 := ⟨lt_of_lt_of_le (vt_gap_pos n) hp1.1,
        mem_ball_zero_iff.2 (by linarith [hp1.2, vt_gap_pos n])⟩
      exact Set.disjoint_left.1 h ⟨p.1, hz, rfl⟩ ⟨p.2, ⟨hp.2.1, h1⟩, h2.symm⟩
    · intro h
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨r, hr, he⟩
      have hz1 : 0 < z.im := hz.1
      have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz.2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hz1 (sub_pos.2 hz2))
      obtain ⟨m, hm⟩ := exists_nat_ge r
      have h1 := hn.trans_le (min_le_left _ _)
      have h2 := hn.trans_le (min_le_right _ _)
      exact h (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, (z, r), ⟨⟨h1.le, by linarith⟩, hr.1, hm⟩, hr.2,
        he.symm⟩⟩)
  rw [e]
  exact (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => (hF n m).measurableSet).compl

theorem isClosed_vtIncl {G : VTData → ℝ → ℂ} {S T : VTData → ℝ}
    (hG : Continuous fun p : VTData × ℝ => G p.1 p.2) (hS : Continuous S) (hT : Continuous T)
    {J : Set ℝ} (hJ : J ⊆ Icc (-2) 2) :
    IsClosed {d : VTData |
      vtF d '' (Complex.ofReal '' J) ⊆ G d '' (Icc (S d) (T d) ∩ Icc 0 1)} := by
  have e : {d : VTData | vtF d '' (Complex.ofReal '' J) ⊆ G d '' (Icc (S d) (T d) ∩ Icc 0 1)} =
      ⋂ x ∈ J, {d : VTData | ∃ r ∈ Icc (0 : ℝ) 1, S d ≤ r ∧ r ≤ T d ∧ G d r = vtF d (x : ℂ)} := by
    ext d
    rw [mem_setOf_eq, mem_iInter₂]
    constructor
    · intro h x hx
      obtain ⟨r, hr, he⟩ := h ⟨(x : ℂ), ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr.2, hr.1.1, hr.1.2, he⟩
    · rintro h _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨r, hr, h1, h2, h3⟩ := h x hx
      exact ⟨r, ⟨⟨h1, h2⟩, hr⟩, h3⟩
  rw [e]
  refine isClosed_biInter fun x hx => ?_
  refine vt_proj (P := fun d (r : ℝ) => S d ≤ r ∧ r ≤ T d ∧ G d r = vtF d (x : ℂ))
    isCompact_Icc ?_
  have h2 : Continuous fun q : VTData × ↥(Icc (0 : ℝ) 1) => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hx3 : (x : ℂ) ∈ closure (halfDisk 3) :=
    vt_real_mem three_pos ((abs_le.2 (hJ hx)).trans (by norm_num))
  exact (isClosed_le (hS.comp continuous_fst) h2).inter
    ((isClosed_le h2 (hT.comp continuous_fst)).inter
      (isClosed_eq (hG.comp (continuous_fst.prodMk h2))
        (vt_cont continuous_fst continuous_const fun _ => hx3)))

theorem measurableSet_vtShore (e : Side) : MeasurableSet {d | vtShore e d} := by
  have h : {d | vtShore e d} =
      ({d : VTData | Disjoint (vtF d '' halfDisk 2) (vtA d '' Icc 0 (vtU d))} ∩
        {d : VTData | Disjoint (vtF d '' halfDisk 2) (vtB d '' Icc 0 (vtT d))}) ∩
      ({d : VTData | vtF d '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆
          vtA d '' (Icc (vtS d) (vtU d) ∩ Icc 0 1)} ∩
        {d : VTData | vtF d '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆
          vtB d '' (Icc 0 (vtT d) ∩ Icc 0 1)}) := by
    ext d
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := Set.disjoint_union_right.1 h1
      exact ⟨⟨h4.1, h4.2⟩, h2, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨Set.disjoint_union_right.2 ⟨h1, h2⟩, h3, h4⟩
  rw [h]
  exact ((measurableSet_vtDisj vt_contA vt_contU).inter
    (measurableSet_vtDisj vt_contB vt_contT)).inter
    ((isClosed_vtIncl vt_contA vt_contS vt_contU inter_subset_right).measurableSet.inter
      (isClosed_vtIncl (S := fun _ => 0) vt_contB continuous_const vt_contT
        inter_subset_right).measurableSet)

/-! ### 133, the paths near the landing -/

def vtRay (e : Side) : Set ℂ :=
  Complex.ofReal '' {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ e.sign * x}

def vtNear (e : Side) (d : VTData) : Prop :=
  (∀ᶠ v in 𝓝[>] (vtS d), vtA d v ∈ vtF d '' vtRay e.opp) ∧
  (∀ᶠ v in 𝓝[<] (vtT d), vtB d v ∈ vtF d '' vtRay e)

theorem isCompact_vtRay (e : Side) : IsCompact (vtRay e) := by
  have h1 : IsCompact {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ e.sign * x} :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_id))
  exact h1.image Complex.continuous_ofReal

theorem vtRay_subset (e : Side) {s : ℝ} (hs : 1 ≤ s) : vtRay e ⊆ closure (halfDisk s) := by
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  exact vt_real_mem (one_pos.trans_le hs) ((abs_le.2 hx).trans hs)

/-- At a fixed time the position on the image of a compact part of the cap is a closed condition. -/
theorem isClosed_vtMem {G : VTData → ℝ → ℂ} (hG : Continuous fun p : VTData × ℝ => G p.1 p.2)
    {K : Set ℂ} (hK : IsCompact K) (hK3 : K ⊆ closure (halfDisk 3)) (v : ℝ) :
    IsClosed {d : VTData | G d v ∈ vtF d '' K} :=
  vt_proj (P := fun d z => vtF d z = G d v) hK
    (isClosed_eq (vt_cont continuous_fst (continuous_subtype_val.comp continuous_snd)
      fun q => hK3 q.2.2) (hG.comp (continuous_fst.prodMk continuous_const)))

theorem isClosed_vtOn {G : VTData → ℝ → ℂ} (hG : Continuous fun p : VTData × ℝ => G p.1 p.2)
    {S T : VTData → ℝ} (hS : Continuous S) (hT : Continuous T)
    {K : Set ℂ} (hK : IsCompact K) (hK3 : K ⊆ closure (halfDisk 3)) :
    IsClosed {d : VTData | ∀ v : ℝ, v ∈ Ioo (S d) (T d) → G d v ∈ vtF d '' K} := by
  have e : {d : VTData | ∀ v : ℝ, v ∈ Ioo (S d) (T d) → G d v ∈ vtF d '' K} =
      ⋂ v : ℝ, {d : VTData | v ∈ Ioo (S d) (T d) → G d v ∈ vtF d '' K} :=
    Set.ext fun d => ⟨fun h => mem_iInter.2 h, fun h => mem_iInter.1 h⟩
  rw [e]
  refine isClosed_iInter fun v => isClosed_imp ?_ (isClosed_vtMem hG hK hK3 v)
  exact (isOpen_lt hS continuous_const).inter (isOpen_lt continuous_const hT)

theorem measurableSet_vtNear (e : Side) : MeasurableSet {d | vtNear e d} := by
  have h1 : MeasurableSet
      {d : VTData | ∀ᶠ v in 𝓝[>] (vtS d), vtA d v ∈ vtF d '' vtRay e.opp} := by
    have h : {d : VTData | ∀ᶠ v in 𝓝[>] (vtS d), vtA d v ∈ vtF d '' vtRay e.opp} =
        ⋃ n : ℕ, {d : VTData | ∀ v : ℝ, v ∈ Ioo (vtS d) (vtS d + 1 / ((n : ℝ) + 1)) →
          vtA d v ∈ vtF d '' vtRay e.opp} := by
      ext d
      rw [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Ioi.1 hu))
        exact ⟨n, fun v hv => hsub ⟨hv.1, by linarith [hv.2]⟩⟩
      · rintro ⟨n, hn⟩
        exact mem_of_superset (Ioo_mem_nhdsGT (by linarith [vt_gap_pos n])) hn
    rw [h]
    exact MeasurableSet.iUnion fun n => (isClosed_vtOn vt_contA vt_contS
      (vt_contS.add continuous_const) (isCompact_vtRay _)
      (vtRay_subset _ (by norm_num))).measurableSet
  have h2 : MeasurableSet
      {d : VTData | ∀ᶠ v in 𝓝[<] (vtT d), vtB d v ∈ vtF d '' vtRay e} := by
    have h : {d : VTData | ∀ᶠ v in 𝓝[<] (vtT d), vtB d v ∈ vtF d '' vtRay e} =
        ⋃ n : ℕ, {d : VTData | ∀ v : ℝ, v ∈ Ioo (vtT d - 1 / ((n : ℝ) + 1)) (vtT d) →
          vtB d v ∈ vtF d '' vtRay e} := by
      ext d
      rw [mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hu))
        exact ⟨n, fun v hv => hsub ⟨by linarith [hv.1], hv.2⟩⟩
      · rintro ⟨n, hn⟩
        exact mem_of_superset (Ioo_mem_nhdsLT (by linarith [vt_gap_pos n])) hn
    rw [h]
    exact MeasurableSet.iUnion fun n => (isClosed_vtOn vt_contB
      (vt_contT.sub continuous_const) vt_contT (isCompact_vtRay _)
      (vtRay_subset _ (by norm_num))).measurableSet
  exact h1.inter h2

/-! ### 134, the finish -/

def vtStop (d : VTData) : Prop :=
  (∀ v ∈ Ioo (vtT d) (vtL d), vtB d v ∈ vtF d '' (closure H ∩ closedBall 0 1)) ∧
  (∀ v ∈ Ioo (vtT d) (vtL d), vtB d v ∉ vtF d '' (closure H ∩ circle)) ∧
  vtB d (vtL d) ∈ vtF d '' (closure H ∩ circle)

theorem vt_im_nonneg {z : ℂ} (hz : z ∈ closure H) : 0 ≤ z.im := by
  have h1 : closure H = QuantumZipper.Hbar := InteractingSLE.closure_H
  rw [h1] at hz
  exact hz

theorem vt_ball_subset {s : ℝ} (hs : 1 ≤ s) : closure H ∩ closedBall 0 1 ⊆ closure (halfDisk s) :=
  fun _ hz => vt_mem_closure (one_pos.trans_le hs) (vt_im_nonneg hz.1)
    ((mem_closedBall_zero_iff.1 hz.2).trans hs)

theorem vt_circle_subset : closure H ∩ circle ⊆ closure H ∩ closedBall (0 : ℂ) 1 := fun _ hz =>
  ⟨hz.1, sphere_subset_closedBall hz.2⟩

theorem isCompact_vtDisk : IsCompact (closure H ∩ closedBall (0 : ℂ) 1) :=
  (isCompact_closedBall _ _).inter_left isClosed_closure

theorem isCompact_vtCircle : IsCompact (closure H ∩ circle) :=
  IsCompact.inter_left (isCompact_sphere (0 : ℂ) 1) isClosed_closure

theorem measurableSet_vtStop : MeasurableSet {d | vtStop d} := by
  have hC3 : closure H ∩ circle ⊆ closure (halfDisk 3) :=
    vt_circle_subset.trans (vt_ball_subset (by norm_num))
  have h1 : IsClosed {d : VTData | ∀ v ∈ Ioo (vtT d) (vtL d),
      vtB d v ∈ vtF d '' (closure H ∩ closedBall 0 1)} :=
    isClosed_vtOn vt_contB vt_contT vt_contL isCompact_vtDisk (vt_ball_subset (by norm_num))
  have h3 : IsClosed {d : VTData | vtB d (vtL d) ∈ vtF d '' (closure H ∩ circle)} :=
    vt_proj (P := fun d z => vtF d z = vtB d (vtL d)) isCompact_vtCircle
      (isClosed_eq (vt_cont continuous_fst (continuous_subtype_val.comp continuous_snd)
        fun q => hC3 q.2.2) (vt_contB.comp (continuous_fst.prodMk (vt_contL.comp continuous_fst))))
  have h2 : MeasurableSet {d : VTData | ∀ v ∈ Ioo (vtT d) (vtL d),
      vtB d v ∉ vtF d '' (closure H ∩ circle)} := by
    have hF : ∀ n m : ℕ, IsClosed {d : VTData |
        ∃ p ∈ Icc (-(m : ℝ)) m ×ˢ (closure H ∩ circle), vtT d + 1 / ((n : ℝ) + 1) ≤ p.1 ∧
          p.1 + 1 / ((n : ℝ) + 1) ≤ vtL d ∧ vtF d p.2 = vtB d p.1} := fun n m => by
      refine vt_proj (P := fun d (p : ℝ × ℂ) => vtT d + 1 / ((n : ℝ) + 1) ≤ p.1 ∧
        p.1 + 1 / ((n : ℝ) + 1) ≤ vtL d ∧ vtF d p.2 = vtB d p.1)
        (isCompact_Icc.prod isCompact_vtCircle) ?_
      have hq : Continuous fun q : VTData × ↥(Icc (-(m : ℝ)) m ×ˢ (closure H ∩ circle)) =>
          (q.2 : ℝ × ℂ) := continuous_subtype_val.comp continuous_snd
      exact (isClosed_le ((vt_contT.comp continuous_fst).add continuous_const) hq.fst).inter
        ((isClosed_le (hq.fst.add continuous_const) (vt_contL.comp continuous_fst)).inter
          (isClosed_eq (vt_cont continuous_fst hq.snd fun q => hC3 q.2.2.2)
            (vt_contB.comp (continuous_fst.prodMk hq.fst))))
    have e : {d : VTData | ∀ v ∈ Ioo (vtT d) (vtL d), vtB d v ∉ vtF d '' (closure H ∩ circle)} =
        (⋃ n : ℕ, ⋃ m : ℕ, {d : VTData |
          ∃ p ∈ Icc (-(m : ℝ)) m ×ˢ (closure H ∩ circle), vtT d + 1 / ((n : ℝ) + 1) ≤ p.1 ∧
            p.1 + 1 / ((n : ℝ) + 1) ≤ vtL d ∧ vtF d p.2 = vtB d p.1})ᶜ := by
      ext d
      rw [mem_setOf_eq, mem_compl_iff]
      constructor
      · intro h hmem
        obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
        obtain ⟨m, p, hp, h1, h2, h3⟩ := mem_iUnion.1 hn
        exact h p.1 ⟨by linarith [vt_gap_pos n], by linarith [vt_gap_pos n]⟩ ⟨p.2, hp.2, h3⟩
      · rintro h v hv ⟨z, hz, he⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hv.1) (sub_pos.2 hv.2))
        obtain ⟨m, hm⟩ := exists_nat_ge |v|
        have g1 := hn.trans_le (min_le_left _ _)
        have g2 := hn.trans_le (min_le_right _ _)
        exact h (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, (v, z), ⟨abs_le.1 hm, hz⟩, by linarith,
          by linarith, he⟩⟩)
    rw [e]
    exact (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => (hF n m).measurableSet).compl
  exact h1.measurableSet.inter (h2.inter h3.measurableSet)

end IGBlueprint.Lib.N27_4
