import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N27_3Cuts
import IGBlueprint.Lib.N27_3ReportChart

/-!
The reports of an actual pair of regular rays cut at rational times inside the two fresh
intervals: the pasts are the closed earlier parts of the two passages, and the report satisfies
the conditions of the launch chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
  IGBlueprint.Lib.N27_1.Q025.Items.Transfer

variable {U V : Window} {z : Fin 2 → ℂ} {c : CutCode} {y : Fin 2 → Ray} {M : Fld U}

/-- The record of the two cuts together with a field. -/
def cutReport (U : Window) (z : Fin 2 → ℂ) (c : CutCode) (y : Fin 2 → Ray) (M : Fld U) :
    Store U :=
  (Schedule.record U z y (cuts U z c y) .all, M)

theorem reported_cutReport (i : Fin 2) :
    ∃ j : ℤ, reported i (cutReport U z c y M) =
      (i, RayCut.cut (min ((c i).1 : ℝ) (Ray.endTime (around U (z i)) (y i) (c i).2)), true,
        Ray.addIndex ((RayCut.cut (min ((c i).1 : ℝ)
          (Ray.endTime (around U (z i)) (y i) (c i).2))).sample (y i)) j) := by
  refine ⟨-(Request.origin U z y (List.ofFn (cuts U z c y))), ?_⟩
  unfold reported cutReport Schedule.record Request.report
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
  simp only [i.isLt, dif_pos, Fin.eta, Option.map_some, Option.getD_some]
  rfl

variable (hreg : ∀ i, Transfer.regular U (z i) (y i))
  (hn : ∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around U (z i)) (y i) (c i).2)
include hn

/-- The reported path of arm `i`, at all real times. -/
theorem pastRun_cutReport (i : Fin 2) (q : ℝ) :
    pastRun z c i (cutReport U z c y M) q =
      (y i (c i).2).η (min ((c i).1 : ℝ) q) + z i := by
  obtain ⟨j, hj⟩ := reported_cutReport (U := U) (z := z) (c := c) (y := y) (M := M) i
  unfold pastRun
  rw [hj]
  show (y i (c i).2).η (min (min ((c i).1 : ℝ) _) q) + z i = _
  rw [min_eq_left (hn i)]

theorem reported_eta (i : Fin 2) :
    ((reported i (cutReport U z c y M)).2.2.2 (c i).2).η =
      (y i (c i).2).η ∘ min ((c i).1 : ℝ) := by
  obtain ⟨j, hj⟩ := reported_cutReport (U := U) (z := z) (c := c) (y := y) (M := M) i
  rw [hj]
  show (y i (c i).2).η ∘ min (min ((c i).1 : ℝ) _) = _
  rw [min_eq_left (hn i)]

theorem reported_drive (i : Fin 2) : ∃ t : ℝ,
    ((reported i (cutReport U z c y M)).2.2.2 (c i).2).U =
      fun s => (y i (c i).2).U (min ((c i).1 : ℝ) s) + t := by
  obtain ⟨j, hj⟩ := reported_cutReport (U := U) (z := z) (c := c) (y := y) (M := M) i
  refine ⟨j * fullTurn, ?_⟩
  rw [hj]
  show (fun s => (y i (c i).2).U (min (min ((c i).1 : ℝ) _) s) + j * fullTurn) = _
  rw [min_eq_left (hn i)]

include hreg

theorem time_mem (i : Fin 2) (k θ : ℝ) {t : ℝ} (ht : t ≤ ((c i).1 : ℝ)) :
    t ∈ (Passage.ray U (z i) (y i) k θ).I :=
  ⟨(c i).2, ht.trans (hn i)⟩

theorem pos_eq_eta (i : Fin 2) (k θ : ℝ) {t : ℝ} (ht : t ≤ ((c i).1 : ℝ)) :
    (Passage.ray U (z i) (y i) k θ).pos t = (y i (c i).2).η t + z i := by
  rw [passage_pos (hreg i) (time_mem hreg hn i k θ ht)]
  exact atPoint_stage (hreg i) (ht.trans (hn i))

theorem eta_regular (i : Fin 2) :
    (Continuous (y i (c i).2).U ∧ Continuous (y i (c i).2).η) ∧
      Tendsto (y i (c i).2).η atBot (𝓝 0) := by
  have h := (hreg i).2.2.1 (c i).2
  exact ⟨h.1.1, h.2⟩

theorem past_cutReport (i : Fin 2) (k θ : ℝ) :
    past z c i (cutReport U z c y M) =
      (Passage.ray U (z i) (y i) k θ).earlier ((c i).1 : ℝ) := by
  set u : ℝ := ((c i).1 : ℝ) with hu
  set g : ℝ → ℂ := fun t => (y i (c i).2).η t + z i with hg
  have hgc : Continuous g := (eta_regular hreg hn i).1.2.add continuous_const
  have hfc : Continuous (g ∘ min u) := hgc.comp (continuous_const.min continuous_id)
  have h1 : past z c i (cutReport U z c y M) = closure (range (g ∘ min u)) := by
    have he : (fun q : ℚ => pastRun z c i (cutReport U z c y M) q) =
        fun q : ℚ => (g ∘ min u) q := by
      funext q
      exact pastRun_cutReport hn i q
    unfold past
    rw [he]
    refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    · exact (hfc.range_subset_closure_image_dense Rat.denseRange_cast).trans
        (by rw [← range_comp]; rfl)
  have h2 : range (g ∘ min u) = g '' Iic u := by
    rw [range_comp]
    congr 1
    refine Subset.antisymm ?_ fun t ht => ⟨t, min_eq_right ht⟩
    rintro _ ⟨t, rfl⟩
    exact mem_Iic.2 (min_le_left _ _)
  have h3 : (Passage.ray U (z i) (y i) k θ).I ∩ Iic u = Iic u :=
    inter_eq_right.2 fun t ht => time_mem hreg hn i k θ ht
  rw [h1, h2]
  unfold Passage.earlier
  rw [h3]
  exact congrArg closure (image_congr fun t ht => (pos_eq_eta hreg hn i k θ ht).symm)

theorem anchor_mem_earlier (i : Fin 2) (k θ : ℝ) {s : ℝ} (hs : s ≤ ((c i).1 : ℝ)) :
    z i ∈ (Passage.ray U (z i) (y i) k θ).earlier s := by
  have hlim : Tendsto (fun t => (y i (c i).2).η t + z i) atBot (𝓝 (z i)) := by
    simpa only [zero_add] using (eta_regular hreg hn i).2.add_const (z i)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Iic_mem_atBot s] with t ht
  have htu : t ≤ ((c i).1 : ℝ) := le_trans ht hs
  rw [← pos_eq_eta hreg hn i k θ htu]
  exact mem_image_of_mem _ ⟨time_mem hreg hn i k θ htu, ht⟩

theorem goodRun_cutReport (i : Fin 2) (k θ : ℝ)
    (hout : ∃ w ≤ ((c i).1 : ℝ), (Passage.ray U (z i) (y i) k θ).pos w ∉ points V) :
    GoodRun z c V i (cutReport U z c y M) := by
  set u : ℝ := ((c i).1 : ℝ) with hu
  have heta := eta_regular hreg hn i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [reported_eta hn i]
    exact heta.1.2.comp (continuous_const.min continuous_id)
  · obtain ⟨t, ht⟩ := reported_drive (U := U) (M := M) hn i
    rw [ht]
    exact (heta.1.1.comp (continuous_const.min continuous_id)).add continuous_const
  · refine ⟨⌈u⌉₊, fun q => ?_⟩
    rw [pastRun_cutReport hn i, pastRun_cutReport hn i, ← hu, ← min_assoc,
      min_right_comm, min_eq_left (Nat.le_ceil u)]
  · intro m
    have h0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨A, hA⟩ := mem_atBot_sets.1 ((Metric.tendsto_nhds.1 heta.2) _ h0)
    refine ⟨⌈-A⌉₊, fun q hq => ?_⟩
    rw [reported_eta hn i, Function.comp_apply, ← dist_zero_right]
    refine (hA _ ((min_le_right _ _).trans (hq.trans ?_))).le
    linarith [Nat.le_ceil (-A)]
  · rintro ⟨m, hm⟩
    obtain ⟨w, hw, hwV⟩ := hout
    rw [pos_eq_eta hreg hn i k θ hw] at hwV
    set f : ℝ → ℝ := fun q => infDist ((y i (c i).2).η (min u q) + z i) (points V)ᶜ with hf
    have hfc : Continuous f := (continuous_infDist_pt _).comp
      ((heta.1.2.comp (continuous_const.min continuous_id)).add continuous_const)
    have hle : ∀ q : ℝ, 1 / ((m : ℝ) + 1) ≤ f q := by
      have hcl : IsClosed {q : ℝ | 1 / ((m : ℝ) + 1) ≤ f q} := isClosed_le continuous_const hfc
      have hsub : range (fun q : ℚ => (q : ℝ)) ⊆ {q : ℝ | 1 / ((m : ℝ) + 1) ≤ f q} := by
        rintro _ ⟨q, rfl⟩
        have h := hm q
        rwa [pastRun_cutReport hn i] at h
      intro q
      exact closure_minimal hsub hcl (Rat.denseRange_cast q)
    have h := hle w
    have h0 : f w = 0 := by
      simp only [hf]
      rw [min_eq_right hw]
      exact infDist_zero_of_mem hwV
    rw [h0] at h
    exact absurd h (not_le.2 (by positivity))

theorem tip_cutReport (i : Fin 2) (k θ : ℝ) :
    tip z c i (cutReport U z c y M) =
      (Passage.ray U (z i) (y i) k θ).pos ((c i).1 : ℝ) := by
  set u : ℝ := ((c i).1 : ℝ) with hu
  have hN : ∀ q : ℚ, pastRun z c i (cutReport U z c y M) q =
      pastRun z c i (cutReport U z c y M) (min (q : ℝ) ⌈u⌉₊) := by
    intro q
    rw [pastRun_cutReport hn i, pastRun_cutReport hn i, ← hu, ← min_assoc,
      min_right_comm, min_eq_left (Nat.le_ceil u)]
  rw [tip_eq z c hN, pastRun_cutReport hn i, ← hu, min_eq_left (Nat.le_ceil u),
    pos_eq_eta hreg hn i k θ le_rfl]

/-- At rational cuts inside the two fresh intervals, with each closed cut arm off the other
closed past, the actual report satisfies the conditions of the launch chart. -/
theorem tipReports_cutReport {k : ℝ} {θ : Fin 2 → ℝ} {l r : Fin 2 → ℝ} {anchor : ℂ}
    (harm : ∀ i, ClearArm V (Passage.ray U (z i) (y i) k (θ i)) (l i) (r i))
    (hc : ∀ i, ((c i).1 : ℝ) ∈ Ioo (l i) (r i))
    (hdis : ∀ i, Disjoint
      ((Passage.ray U (z i) (y i) k (θ i)).pos '' Icc ((c i).1 : ℝ) (r i))
      ((Passage.ray U (z (1 - i)) (y (1 - i)) k (θ (1 - i))).earlier ((c (1 - i)).1 : ℝ)))
    (hanchor : ∀ i, anchor ∉ (Passage.ray U (z i) (y i) k (θ i)).earlier ((c i).1 : ℝ))
    (hclos : ∀ i, (Passage.ray U (z i) (y i) k (θ i)).pos ((c i).1 : ℝ) ∈
      closure (connectedComponentIn (points V \
        ((Passage.ray U (z 0) (y 0) k (θ 0)).earlier ((c 0).1 : ℝ) ∪
          (Passage.ray U (z 1) (y 1) k (θ 1)).earlier ((c 1).1 : ℝ))) anchor)) :
    cutReport U z c y M ∈ TipReports z c V anchor := by
  have hout : ∀ i, ∃ w ≤ ((c i).1 : ℝ),
      (Passage.ray U (z i) (y i) k (θ i)).pos w ∉ points V := by
    intro i
    obtain ⟨w, -, hwl, hw⟩ := (harm i).2.2
    exact ⟨w, hwl.le.trans (hc i).1.le, hw⟩
  have hpast : ∀ i, past z c i (cutReport U z c y M) =
      (Passage.ray U (z i) (y i) k (θ i)).earlier ((c i).1 : ℝ) :=
    fun i => past_cutReport hreg hn i k (θ i)
  have htip : ∀ i, tip z c i (cutReport U z c y M) =
      (Passage.ray U (z i) (y i) k (θ i)).pos ((c i).1 : ℝ) :=
    fun i => tip_cutReport hreg hn i k (θ i)
  have hgood : ∀ i, GoodRun z c V i (cutReport U z c y M) :=
    fun i => goodRun_cutReport hreg hn i k (θ i) (hout i)
  refine ⟨⟨hgood 0, hgood 1, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hpast]; exact hanchor 0
  · rw [hpast]; exact hanchor 1
  · rw [htip]
    exact (harm i).2.1 ⟨(hc i).1.le, (hc i).2.le⟩
  · rw [htip, hpast]
    exact disjoint_left.1 (hdis i) (mem_image_of_mem _ ⟨le_rfl, (hc i).2.le⟩)
  · rw [htip, hpast]
    set a := Passage.ray U (z i) (y i) k (θ i) with ha
    set u : ℝ := ((c i).1 : ℝ) with hu
    have hI : ∀ t ≤ u, t ∈ a.I := fun t ht => time_mem hreg hn i k (θ i) ht
    have hfresh : ∀ t < u, a.pos u ∉ a.earlier t := by
      intro t ht
      have h1 := max_lt (hc i).1 ht
      exact fun h => fresh_notMem_earlier (harm i).1 ⟨(hc i).1.le, (hc i).2.le⟩ h1
        (closure_mono (image_mono (inter_subset_inter_right _
          (Iic_subset_Iic.2 (le_max_right _ _)))) h)
    have hne : ∀ t < u, a.pos t ≠ a.pos u := by
      intro t ht h
      exact hfresh t ht (h ▸ subset_closure (mem_image_of_mem _ ⟨hI t ht.le, self_mem_Iic⟩))
    have hzne : z i ≠ a.pos u := by
      intro h
      have h1 : z i ∈ a.earlier (u - 1) := by
        exact anchor_mem_earlier hreg hn i k (θ i) (by linarith)
      exact hfresh (u - 1) (by linarith) (h ▸ h1)
    have hcont : ContinuousOn a.pos (Iio u) := by
      have he : EqOn a.pos (fun t => (y i (c i).2).η t + z i) (Iio u) :=
        fun t ht => pos_eq_eta hreg hn i k (θ i) (le_of_lt ht)
      exact ((eta_regular hreg hn i).1.2.add continuous_const).continuousOn.congr he
    have hP : IsPreconnected (a.pos '' Iio u) := isPreconnected_Iio.image _ hcont
    have hzcl : z i ∈ closure (a.pos '' Iio u) := by
      have h := anchor_mem_earlier hreg hn i k (θ i) (s := u - 1) (by linarith)
      exact closure_mono (image_mono fun t ht => lt_of_le_of_lt (mem_Iic.1 ht.2) (sub_one_lt u)) h
    have hsub : a.earlier u \ {a.pos u} ⊆ closure (a.pos '' Iio u) := by
      rintro w ⟨hw, -⟩
      have he : a.I ∩ Iic u = Iic u := inter_eq_right.2 hI
      unfold Passage.earlier at hw
      rw [he] at hw
      refine closure_minimal ?_ isClosed_closure hw
      rintro _ ⟨t, ht, rfl⟩
      rcases (mem_Iic.1 ht).lt_or_eq with h | h
      · exact subset_closure (mem_image_of_mem _ h)
      · have hc' : ContinuousWithinAt (fun t => (y i (c i).2).η t + z i) (Iio u) u :=
          ((eta_regular hreg hn i).1.2.add continuous_const).continuousWithinAt
        have hm := hc'.mem_closure_image (s := Iio u) (by rw [closure_Iio]; exact self_mem_Iic)
        rw [h, pos_eq_eta hreg hn i k (θ i) le_rfl]
        refine closure_mono ?_ hm
        rintro _ ⟨t', ht', rfl⟩
        exact ⟨t', ht', pos_eq_eta hreg hn i k (θ i) (le_of_lt ht')⟩
    have hQ : IsPreconnected (insert (z i) (a.pos '' Iio u)) :=
      hP.subset_closure (subset_insert _ _) (insert_subset hzcl subset_closure)
    refine hQ.subset_closure (insert_subset ⟨?_, hzne⟩ ?_)
      (hsub.trans (closure_mono (subset_insert _ _)))
    · exact anchor_mem_earlier hreg hn i k (θ i) le_rfl
    · rintro _ ⟨t, ht, rfl⟩
      have htu : t ≤ u := le_of_lt (show t < u from ht)
      exact ⟨subset_closure (mem_image_of_mem _ ⟨hI t htu, mem_Iic.2 htu⟩), hne t ht⟩
  · rw [htip, hpast, hpast]
    exact hclos i

omit hn hreg

/-- The countable choices behind one report: two rational cuts with their stages, an anchor
from a dense sequence and a radius. -/
theorem exists_cuts_tipReports (hreg : ∀ i, Transfer.regular U (z i) (y i)) {k : ℝ}
    {θ : Fin 2 → ℝ} {l r m n T s t d' : ℝ}
    (hp : ClearPair V (Passage.ray U (z 0) (y 0) k (θ 0))
      (Passage.ray U (z 1) (y 1) k (θ 1)) l r m n)
    (hs : s ∈ Ioo l T) (hT : T < r) (ht : t ∈ Ioo m n)
    (he : (Passage.ray U (z 0) (y 0) k (θ 0)).pos s =
      (Passage.ray U (z 1) (y 1) k (θ 1)).pos t)
    (hd : d' ∈ Ioo l s) :
    ∃ (c : CutCode) (q e : ℕ), ((c 0).1 : ℝ) ∈ Ioo l d' ∧ ((c 1).1 : ℝ) ∈ Ioo m t ∧
      (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around U (z i)) (y i) (c i).2) ∧
      ball (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)) ⊆ points V ∧
      Disjoint ((Passage.ray U (z 0) (y 0) k (θ 0)).pos '' Icc ((c 0).1 : ℝ) r)
        ((Passage.ray U (z 1) (y 1) k (θ 1)).earlier ((c 1).1 : ℝ)) ∧
      Disjoint ((Passage.ray U (z 1) (y 1) k (θ 1)).pos '' Icc ((c 1).1 : ℝ) n)
        ((Passage.ray U (z 0) (y 0) k (θ 0)).earlier ((c 0).1 : ℝ)) ∧
      (Passage.ray U (z 0) (y 0) k (θ 0)).pos s ∈ connectedComponentIn (points V \
        ((Passage.ray U (z 0) (y 0) k (θ 0)).earlier ((c 0).1 : ℝ) ∪
          (Passage.ray U (z 1) (y 1) k (θ 1)).earlier ((c 1).1 : ℝ)))
        (TopologicalSpace.denseSeq ℂ q) ∧
      ∀ M : Fld U, cutReport U z c y M ∈ TipReports z c V (TopologicalSpace.denseSeq ℂ q) := by
  set a := Passage.ray U (z 0) (y 0) k (θ 0) with ha
  set b := Passage.ray U (z 1) (y 1) k (θ 1) with hb
  obtain ⟨u, v, hu, hv, hab, hba⟩ := rational_cuts hp hs hT ht hd
  have hpa := hp.1
  have hpb := hp.2.1
  have hsr : s < r := lt_trans hs.2 hT
  have huI : (u : ℝ) ∈ a.I := hpa.1.2.1 ⟨hu.1.le, (hu.2.trans (hd.2.trans hsr)).le⟩
  have hvI : (v : ℝ) ∈ b.I := hpb.1.2.1 ⟨hv.1.le, (hv.2.trans ht.2).le⟩
  obtain ⟨n₀, hn₀⟩ := huI
  obtain ⟨n₁, hn₁⟩ := hvI
  set c : CutCode := Fin.cons (u, n₀) (Fin.cons (v, n₁) Fin.elim0) with hc
  have hc0 : c 0 = (u, n₀) := rfl
  have hc1 : c 1 = (v, n₁) := rfl
  have hn : ∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around U (z i)) (y i) (c i).2 := by
    intro i
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h | h <;> subst h
    · exact hn₀
    · exact hn₁
  have hau : Icc (u : ℝ) r ⊆ Icc l r := Icc_subset_Icc hu.1.le le_rfl
  have hbv : Icc (v : ℝ) n ⊆ Icc m n := Icc_subset_Icc hv.1.le le_rfl
  obtain ⟨hScon, hSsub⟩ := cut_pieces_connected (U := V) hpa hpb
    (show (u : ℝ) ∈ Ioo l s from ⟨hu.1, hu.2.trans hd.2⟩) hsr hv ht.2 he hab hba
    ((image_mono hau).trans hpa.2.1.image_subset)
    ((image_mono hbv).trans hpb.2.1.image_subset)
  set S := a.pos '' Ioc (u : ℝ) r ∪ b.pos '' Ioc (v : ℝ) n with hS
  set O := points V \ (a.earlier (u : ℝ) ∪ b.earlier (v : ℝ)) with hO
  have hOopen : IsOpen O := by
    refine IsOpen.sdiff (isOpen_points V) ?_
    exact isClosed_closure.union isClosed_closure
  have hsS : a.pos s ∈ S := Or.inl (mem_image_of_mem _ ⟨hu.2.trans hd.2, hsr.le⟩)
  have hCopen : IsOpen (connectedComponentIn O (a.pos s)) := hOopen.connectedComponentIn
  have hsC : a.pos s ∈ connectedComponentIn O (a.pos s) := mem_connectedComponentIn (hSsub hsS)
  obtain ⟨q, hq⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hCopen ⟨_, hsC⟩
  set anc := TopologicalSpace.denseSeq ℂ q with hanc
  have hancO : anc ∈ O := connectedComponentIn_subset _ _ hq
  have hcomp : connectedComponentIn O (a.pos s) = connectedComponentIn O anc :=
    connectedComponentIn_eq hq
  have hSC : S ⊆ connectedComponentIn O anc := by
    rw [← hcomp]
    exact hScon.isPreconnected.subset_connectedComponentIn hsS hSsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_points V) anc hancO.1
  obtain ⟨e, he'⟩ := exists_nat_one_div_lt hρ
  refine ⟨c, q, e, hu, hv, hn, (ball_subset_ball he'.le).trans hball, hab, hba, hSC hsS,
    fun M => ?_⟩
  have htipcl : ∀ (w : Passage) (x y' : ℝ), x < y' → ContinuousOn w.pos (Icc x y') →
      w.pos '' Ioc x y' ⊆ S → w.pos x ∈ closure (connectedComponentIn O anc) := by
    intro w x y' hxy hw hsub
    have h1 : ContinuousWithinAt w.pos (Ioc x y') x :=
      (hw x (left_mem_Icc.2 hxy.le)).mono Ioc_subset_Icc_self
    have h2 := h1.mem_closure_image (by
      rw [closure_Ioc hxy.ne]
      exact left_mem_Icc.2 hxy.le)
    exact closure_mono (hsub.trans hSC) h2
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => Fin.exists_fin_two.1 ⟨i, rfl⟩
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  refine tipReports_cutReport hreg hn (k := k) (θ := θ)
    (l := Fin.cons l (Fin.cons m Fin.elim0)) (r := Fin.cons r (Fin.cons n Fin.elim0))
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rcases h01 i with h | h <;> subst h
    · exact hpa
    · exact hpb
  · rcases h01 i with h | h <;> subst h
    · exact ⟨hu.1, hu.2.trans (hd.2.trans hsr)⟩
    · exact ⟨hv.1, hv.2.trans ht.2⟩
  · rcases h01 i with h | h <;> subst h
    · exact hab
    · exact hba
  · rcases h01 i with h | h <;> subst h
    · exact fun h => hancO.2 (Or.inl h)
    · exact fun h => hancO.2 (Or.inr h)
  · rcases h01 i with h | h <;> subst h
    · exact htipcl a u r (hu.2.trans (hd.2.trans hsr))
        ((freshInterval_continuousOn hpa.1).mono hau) subset_union_left
    · exact htipcl b v n (hv.2.trans ht.2)
        ((freshInterval_continuousOn hpb.1).mono hbv) subset_union_right

end IGBlueprint.Lib.N27_3
