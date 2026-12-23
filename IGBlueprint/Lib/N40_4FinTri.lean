import IGBlueprint.Lib.N40_4FinWal
import IGBlueprint.Lib.N29_8FinKn
import IGBlueprint.Lib.N40_2RepGrm

/-!
# Node 40.4: the schedule of the two walls and of the past of the switched ray

`tri q`: the schedule which discloses two rays and cuts a third one at the time `q`. `Tri`: three rays with a common index;
`Tri.rep`: its record; `Tri.adapted`: it is adapted; `Tri.out`: its complement; `Tri.dec`: what the record tells.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode rayDecode_rayCode good_absolute Starts starts_of SamePast Leaves exhausts_mono)
open IGBlueprint.Lib.N30_2Rec (Entry entry measurable_entry)

/-! ### Rays of plans -/

/-- What is used of the ray of a plan. -/
structure Thr (c : PlaneRay) : Prop where
  gen : c.generated
  st : c ∈ Starts
  lv : ∀ W : Window, (0 : ℂ) ∈ points W → IsCompact (closure (points W)) → Leaves W c
  rg : N25_1Fin.Rg default ⊤ c.sequence

theorem thr_of_fl {c : PlaneRay} (h : N40_2RepGrm.Fl c) : Thr c := by
  have hp := N40_2RepGrm.pas_of_nice h.gen h.nice
  have hc := N20_0.continuous_of_generated h.gen
  exact ⟨h.gen, starts_of ⟨hc.1, hc.2, hp.2⟩ h.tendsto, fun W h0 hW => h.lv h0 hW, h.rg⟩

variable {c : PlaneRay}

theorem thr_of_nice (h : N28_4Fin.Nice c) : Thr c :=
  ⟨fun T => (h.full.can.2 T).1, h.full.st, h.full.lv, by
    have := N25_1Fin.rg_plane (p := default) h.full 0
    rwa [N26_1Fin.addIndex_zero] at this⟩

theorem full_leaves (h : Thr c) (n : ℕ) : Leaves (exhauster ⊤ n) c :=
  h.lv _ (N29_1.exhauster_top.1 n).1.1 (N29_1.exhauster_top.1 n).1.2.2.1

theorem full_unbounded (h : Thr c) (t : ℝ) : ∃ n, ∀ m, n ≤ m → t < c.exitTime (exhauster ⊤ m) := by
  have hK : IsCompact (c.trace t) := N26_3Fin.compact_trace h.st t
  obtain ⟨n, hn⟩ := N26_3Fin.exists_cover N29_1.exhauster_top hK (subset_univ _)
  refine ⟨n, fun m hm => ?_⟩
  have hsub : c.trace t ⊆ points (exhauster ⊤ m) := hn.trans (exhausts_mono N29_1.exhauster_top hm)
  by_contra hcon
  exact (full_leaves h m).1 (hsub (mem_insert_of_mem _ ⟨_, not_lt.1 hcon, rfl⟩))

theorem full_endTime (h : Thr c) (j : ℤ) (n : ℕ) :
    Ray.endTime ⊤ (c.addIndex j).sequence n = c.exitTime (exhauster ⊤ n) :=
  N22_1Fin.exitTime_congr (a := c.addIndex j) (b := (c.addIndex j).exitRay (exhauster ⊤ n))
    (T := c.exitTime (exhauster ⊤ n)) (SamePast.absolute (c.addIndex j) _) (full_leaves h n) le_rfl

theorem full_live (h : Thr c) (j : ℤ) (t : ℝ) : Ray.live ⊤ (c.addIndex j).sequence t := by
  obtain ⟨n, hn⟩ := full_unbounded h t
  refine ⟨n, ?_⟩
  rw [full_endTime h]
  exact (hn n le_rfl).le

theorem front_full (ha : Thr c) (i : ℤ) (t : ℝ) :
    (Ray.front ⊤ 0 (c.addIndex i).sequence t).finiteTrace = c.trace t := by
  set g := (c.addIndex i).sequence with hg
  have hA : around ⊤ (0 : ℂ) = ⊤ := N25_1Fin.around_top rfl 0
  have hgd : ∀ k, g k ∈ N22_1Fin.Good := fun k => good_absolute (N26_1Fin.good_addIndex ha.st.1 _) _
  have hr : N25_1Fin.Rg default ⊤ g := ha.rg.addIndex i
  rw [N30_2Cpl.front_finiteTrace (hgd _).2.1 (hr.adm _).tendsto, hA]
  have hne : {n | t ≤ Ray.endTime ⊤ g n}.Nonempty := by
    obtain ⟨n, hn⟩ := full_unbounded ha t
    exact ⟨n, (hn n le_rfl).le.trans_eq (full_endTime ha i n).symm⟩
  have h1 : t ≤ c.exitTime (exhauster ⊤ (N30_2Cpl.clockLevel ⊤ g t)) := by
    rw [← full_endTime ha i]; exact Nat.sInf_mem hne
  have h2 : (g (N30_2Cpl.clockLevel ⊤ g t)).η '' Iic t = c.η '' Iic t :=
    image_congr fun s hs => congrArg c.η (min_eq_right (le_trans hs h1))
  rw [h2]
  simp [PlaneRay.trace]

/-! ### The schedule -/

/-- The full second ray in the record. -/
def sec0 (a b : PlaneRay) : Ray := (b.addIndex (-(i0 a))).sequence

/-- The schedule. -/
def tri (q : ℝ) : Schedule 3 3 := ![⟨0, .full, true⟩, ⟨1, .full, true⟩, ⟨2, .cut q, true⟩]

/-- The entries of the record. -/
def e₀ (a : PlaneRay) : Entry 3 := (0, .full, true, fst0 a)
def e₁ (a b : PlaneRay) : Entry 3 := (1, .full, true, sec0 a b)
def e₂ (a c : PlaneRay) (q : ℝ) : Entry 3 := (2, .cut q, true, snd0 a c q)

theorem org_full3 (g : Fin 3 → Ray) (b : Bool) (l : RequestList 3) :
    Request.origin ⊤ (fun _ => 0) g (⟨0, .full, b⟩ :: l) = (g 0 0).index (Ray.endTime ⊤ (g 0) 0) := by
  have h1 : ((⟨0, .full, b⟩ : Request 3) :: l).find? (fun r => r.atCut != .seed) = some ⟨0, .full, b⟩ :=
    List.find?_cons_of_pos (by simp)
  unfold Request.origin
  rw [ite_eq_left rfl, h1]
  show ((g 0 0).index (Ray.endTime (around ⊤ 0) (g 0) 0)) = _
  rw [N25_1Fin.around_top rfl]

theorem seq_down (a b : PlaneRay) (i : ℤ) {g : Ray} (hg : g = (b.addIndex i).sequence) :
    Ray.addIndex g (-(i0 a + i)) = sec0 a b := by
  rw [hg, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  unfold sec0
  congr 2; ring

theorem cut_down (a c : PlaneRay) (i : ℤ) (s : ℝ) {g : Ray} (hg : g = (c.addIndex i).sequence) :
    Ray.addIndex (fun n => (g n).absolute s) (-(i0 a + i)) = snd0 a c s := by
  funext n
  have h1 : (g n).addIndex (-(i0 a + i)) = Ray.addIndex g (-(i0 a + i)) n := rfl
  show ((g n).addIndex (-(i0 a + i))).absolute s = _
  rw [h1, seq_down a c i hg]; rfl

/-- The record for all shorter lists. -/
theorem rep_tri {a b c : PlaneRay} (ha : N28_4Fin.Nice a) (i : ℤ) (g : Fin 3 → Ray) (h0 : g 0 = (a.addIndex i).sequence)
    (h1 : g 1 = (b.addIndex i).sequence) (h2 : g 2 = (c.addIndex i).sequence) (s : ℝ) :
    Request.report ⊤ (fun _ => 0) g [⟨0, .full, true⟩] .all = [e₀ a] ∧
    Request.report ⊤ (fun _ => 0) g [⟨0, .full, true⟩, ⟨1, .full, true⟩] .all = [e₀ a, e₁ a b] ∧
    Request.report ⊤ (fun _ => 0) g [⟨0, .full, true⟩, ⟨1, .full, true⟩, ⟨2, .cut s, true⟩] .all = [e₀ a, e₁ a b, e₂ a c s] := by
  have k0 : Ray.addIndex (g 0) (-(i0 a + i)) = fst0 a := seq_down a a i h0
  have k1 := seq_down a b i h1
  have k2 := cut_down a c i s h2
  refine ⟨?_, ?_, ?_⟩ <;> unfold Request.report <;> simp only [org_full3, org_seq ha i h0, List.map_cons, List.map_nil]
  · exact congrArg (fun r : Ray => [((0 : Fin 3), RayCut.full, true, r)]) k0
  · exact congrArg₂ (fun r r' : Ray => [((0 : Fin 3), RayCut.full, true, r), (1, RayCut.full, true, r')]) k0 k1
  · unfold e₀ e₁ e₂
    rw [← k0, ← k1, ← k2]; rfl

/-! ### The sample -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {γ : Ω → Fin 3 → Ray} {a b c : Ω → PlaneRay} {i : Ω → ℤ}

/-- Two origin rays and a third ray, with a common index. -/
structure Tri (P : Measure Ω) (p : Seed) (γ : Ω → Fin 3 → Ray) (a b c : Ω → PlaneRay) (i : Ω → ℤ) : Prop where
  good : p.good
  lt : p.q < 4
  law : P.map a = p.rayLaw
  ma : AEMeasurable a P
  mb : AEMeasurable b P
  mc : AEMeasurable c P
  na : ∀ᵐ x ∂P, N28_4Fin.Nice (a x) ∧ N29_7Fin.Fine (a x)
  nb : ∀ᵐ x ∂P, ∃ d m, b x = PlaneRay.addIndex d m ∧ N28_4Fin.Nice d ∧ N29_7Fin.Fine d
  fc : ∀ᵐ x ∂P, Thr (c x)
  seq : ∀ᵐ x ∂P, γ x 0 = ((a x).addIndex (i x)).sequence ∧ γ x 1 = ((b x).addIndex (i x)).sequence ∧
    γ x 2 = ((c x).addIndex (i x)).sequence

variable (T : Tri P p γ a b c i)
include T

theorem Tri.ga : ∀ᵐ x ∂P, a x ∈ N22_1Fin.Good := T.na.mono fun _ h => nice_good h.1
theorem Tri.gb : ∀ᵐ x ∂P, b x ∈ N22_1Fin.Good := T.nb.mono fun _ ⟨_, _, h, h', _⟩ => h ▸ N26_1Fin.good_addIndex (nice_good h') _
theorem Tri.gc : ∀ᵐ x ∂P, c x ∈ N22_1Fin.Good := T.fc.mono fun _ h => h.st.1

theorem Tri.recs : ∀ᵐ x ∂P, Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩] .all = [e₀ (a x)] ∧
    Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩, ⟨1, .full, true⟩] .all = [e₀ (a x), e₁ (a x) (b x)] ∧
    ∀ s, Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩, ⟨1, .full, true⟩, ⟨2, .cut s, true⟩] .all =
      [e₀ (a x), e₁ (a x) (b x), e₂ (a x) (c x) s] := by
  filter_upwards [T.na, T.seq] with x h1 h2
  have h := fun s => rep_tri h1.1 (i x) (γ x) h2.1 h2.2.1 h2.2.2 s
  exact ⟨(h 0).1, (h 0).2.1, fun s => (h s).2.2⟩

theorem Tri.aem_i0 : AEMeasurable (fun x => i0 (a x)) P :=
  (N29_8Fin.aem_i0 ((ae_map_iff T.ma N22_1Fin.measurableSet_good).2 T.ga)).comp_aemeasurable T.ma

theorem Tri.aem_sec {d : Ω → PlaneRay} (hd : AEMeasurable d P) (hg : ∀ᵐ x ∂P, d x ∈ N22_1Fin.Good) :
    AEMeasurable (fun x => sec0 (a x) (d x)) P :=
  aem_seqs (aem_add hd T.aem_i0.neg) (hg.mono fun _ h => N26_1Fin.good_addIndex h _)

theorem Tri.aem_cut (s : ℝ) : AEMeasurable (fun x => snd0 (a x) (c x) s) P := by
  refine aemeasurable_pi_iff.2 fun n => N27_3K1.aemeas_absolute ((measurable_pi_apply n).comp_aemeasurable
    (T.aem_sec T.mc T.gc)) ?_ aemeasurable_const
  exact T.gc.mono fun x h => N22_1Fin.good_absolute (N26_1Fin.good_addIndex h _) _

theorem Tri.aem₀ : AEMeasurable (fun x => e₀ (a x)) P :=
  aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk (T.aem_sec T.ma T.ga)))
theorem Tri.aem₁ : AEMeasurable (fun x => e₁ (a x) (b x)) P :=
  aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk (T.aem_sec T.mb T.gb)))
theorem Tri.aem₂ (s : ℝ) : AEMeasurable (fun x => e₂ (a x) (c x) s) P :=
  aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk (T.aem_cut s)))

omit T mΩ in
theorem meas_sing : Measurable fun r : Entry 3 => [r] := by
  have : (fun r : Entry 3 => [r]) = fun r => List.ofFn fun _ : Fin 1 => r := rfl
  rw [this]; exact N30_2Rec.measurable_ofFn fun _ => measurable_id

omit T mΩ in
theorem meas_doub : Measurable fun r : Entry 3 × Entry 3 => [r.1, r.2] :=
  N25_1Fin.measurable_append (meas_sing.comp measurable_fst) measurable_snd

omit T mΩ in
theorem meas_trip : Measurable fun r : (Entry 3 × Entry 3) × Entry 3 => [r.1.1, r.1.2, r.2] :=
  N25_1Fin.measurable_append (meas_doub.comp measurable_fst) measurable_snd

/-- **The schedule is adapted.** -/
theorem Tri.adapted (q : ℝ) : Schedule.adapted ⊤ (fun _ => 0) P γ (fun _ => tri q) .all := by
  have hA : around ⊤ (0 : ℂ) = ⊤ := N25_1Fin.around_top rfl 0
  have m1 : AEMeasurable (fun x => Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩] .all) P :=
    (meas_sing.comp_aemeasurable T.aem₀).congr (T.recs.mono fun x h => h.1.symm)
  have m2 : AEMeasurable (fun x => Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩, ⟨1, .full, true⟩] .all) P :=
    (meas_doub.comp_aemeasurable (T.aem₀.prodMk T.aem₁)).congr (T.recs.mono fun x h => h.2.1.symm)
  have m3 : AEMeasurable (fun x => Request.report ⊤ (fun _ => 0) (γ x)
      [⟨0, .full, true⟩, ⟨1, .full, true⟩, ⟨2, .cut q, true⟩] .all) P :=
    (meas_trip.comp_aemeasurable ((T.aem₀.prodMk T.aem₁).prodMk (T.aem₂ q))).congr (T.recs.mono fun x h => (h.2.2 q).symm)
  have live : ∀ k t, ∀ᵐ x ∂P, Ray.live ⊤ (γ x k) t := fun k t => by
    filter_upwards [T.na, T.nb, T.fc, T.seq] with x h1 h2 h3 h4
    fin_cases k
    · show Ray.live ⊤ (γ x 0) t
      rw [h4.1]; exact full_live (thr_of_nice h1.1) _ t
    · show Ray.live ⊤ (γ x 1) t
      obtain ⟨d, m, k1, k2, -⟩ := h2
      rw [h4.2.1, k1, PlaneTurn.addIndex_addIndex]; exact full_live (thr_of_nice k2) _ t
    · show Ray.live ⊤ (γ x 2) t
      rw [h4.2.2]; exact full_live h3 _ t
  refine ⟨aemeasurable_const, fun k => ?_⟩
  fin_cases k
  · refine ⟨ae_of_all _ fun x => trivial, ⟨aemeasurable_const, fun _ => (0, false), measurable_const,
      ae_of_all _ fun x => ?_⟩, ⟨m1, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun s => ?_⟩
    · simp [tri]
    · refine known_const (q := False) ((live 0 s).mono fun x hx => iff_false_intro ?_)
      show ¬ ¬ Ray.live (around ⊤ 0) (γ x 0) s
      rw [hA]; exact not_not_intro hx
  · refine ⟨ae_of_all _ fun x => trivial, ⟨m1, fun _ => (1, false), measurable_const,
      ae_of_all _ fun x => ?_⟩, ⟨m2, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun s => ?_⟩
    · simp [tri]
    · refine known_const (q := False) ((live 1 s).mono fun x hx => iff_false_intro ?_)
      show ¬ ¬ Ray.live (around ⊤ 0) (γ x 1) s
      rw [hA]; exact not_not_intro hx
  · refine ⟨(live 2 q).mono fun x hx => ?_, ⟨m2, fun _ => (2, false), measurable_const,
      ae_of_all _ fun x => ?_⟩, ⟨m3, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun s => ?_⟩
    · show Ray.live (around ⊤ 0) (γ x 2) q
      rw [hA]; exact hx
    · simp [tri]
    · exact known_const (q := q ≤ s) (ae_of_all _ fun x => Iff.rfl)

/-! ### The complement and the record -/

/-- The complement of two rays and of the past of a third one. -/
def off3 (a b c : PlaneRay) (q : ℝ) : Set ℂ := (insert 0 (range a.η) ∪ insert 0 (range b.η) ∪ c.trace q)ᶜ

theorem Tri.out (q : ℝ) : ∀ᵐ x ∂P,
    points (Schedule.outside ⊤ (fun _ => 0) (γ x) (tri q)) = off3 (a x) (b x) (c x) q := by
  filter_upwards [T.na, T.nb, T.fc, T.seq] with x h1 h2 h3 h4
  obtain ⟨d, m, hd, hd1, hd2⟩ := h2
  rw [N25_1Fin.points_outside]
  have k0 : (tri q 0).seen ⊤ (fun _ => 0) (γ x) = insert 0 (range (a x).η) := by
    show Ray.rangeAt ⊤ 0 (γ x 0) = _
    rw [h4.1, range_seq h1.1]
  have k1 : (tri q 1).seen ⊤ (fun _ => 0) (γ x) = insert 0 (range (b x).η) := by
    show Ray.rangeAt ⊤ 0 (γ x 1) = _
    rw [h4.2.1, hd, PlaneTurn.addIndex_addIndex, range_seq hd1]; rfl
  have k2 : (tri q 2).seen ⊤ (fun _ => 0) (γ x) = (c x).trace q := by
    show (Ray.front ⊤ 0 (γ x 2) q).finiteTrace = _
    rw [h4.2.2, front_full h3]
  have e2 : (⋃ i, (tri q i).seen ⊤ (fun _ => 0) (γ x)) =
      insert 0 (range (a x).η) ∪ insert 0 (range (b x).η) ∪ (c x).trace q := by
    refine subset_antisymm (iUnion_subset fun k => ?_) (union_subset (union_subset ?_ ?_) ?_)
    · fin_cases k
      · exact k0.subset.trans (subset_union_left.trans subset_union_left)
      · exact k1.subset.trans (subset_union_right.trans subset_union_left)
      · exact k2.subset.trans subset_union_right
    · exact k0.symm.subset.trans (subset_iUnion (fun i => (tri q i).seen ⊤ (fun _ => 0) (γ x)) 0)
    · exact k1.symm.subset.trans (subset_iUnion (fun i => (tri q i).seen ⊤ (fun _ => 0) (γ x)) 1)
    · exact k2.symm.subset.trans (subset_iUnion (fun i => (tri q i).seen ⊤ (fun _ => 0) (γ x)) 2)
  have hc := ((slit_compl_closed h1.1 h1.2).union (show IsClosed (insert 0 (range (b x).η)) by
      have k := slit_compl_closed hd1 hd2
      rw [hd]; exact k)).union
    ((N24_3Fin.hull_trace (h3.gen q) (le_refl q)).comp.isClosed)
  rw [e2, hc.closure_eq, N29_1.points_top]
  unfold off3
  ext w; simp only [Set.mem_sdiff, mem_univ, true_and, mem_compl_iff]

/-- The two rays and the code of the past of the third one. -/
def trc (a b c : Ω → PlaneRay) (q : ℝ) (x : Ω) : Walls × RayPath :=
  (((a x).sequence, (b x).sequence), rayCode ((c x).absolute q))

theorem Tri.aem_trc (q : ℝ) : AEMeasurable (trc a b c q) P :=
  ((aem_seqs T.ma T.ga).prodMk (aem_seqs T.mb T.gb)).prodMk
    (measurable_rayCode.comp_aemeasurable (N27_3K1.aemeas_absolute T.mc T.gc aemeasurable_const))

omit T mΩ in
theorem absolute_late {d : PlaneRay} {T t : ℝ} (h : t ≤ T) : (d.absolute T).absolute t = d.absolute t := by
  have h1 : ∀ s, min T (min t s) = min t s := fun s => min_eq_right ((min_le_left _ _).trans h)
  unfold PlaneRay.absolute
  simp only [PlaneRay.mk.injEq]
  exact ⟨funext fun s => congrArg _ (h1 s), funext fun s => congrArg _ (h1 s), funext fun s => congrArg _ (h1 s)⟩

/-- **What the record tells.** -/
theorem Tri.dec (q : ℝ) : ∃ G : Reports 3 → Walls × RayPath, Measurable G ∧
    ∀ᵐ x ∂P, G [e₀ (a x), e₁ (a x) (b x), e₂ (a x) (c x) q] = trc a b c q x := by
  obtain ⟨g, hgm, hg⟩ := exists_dec0 T.good T.lt
  have hi := N29_8Fin.aem_i0 (ray_good T.good T.lt)
  rw [← T.law] at hg hi
  set I := hi.mk _ with hI
  have hr : ∀ k, Measurable fun L : Reports 3 => (entry (α := Entry 3) L k).2.2.2 := fun k =>
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry (α := Entry 3) k)))
  have hJ : Measurable fun L : Reports 3 => I (g (entry (α := Entry 3) L 0).2.2.2) :=
    hi.measurable_mk.comp (hgm.comp (hr 0))
  have hsh : ∀ k (n : ℕ), Measurable fun L : Reports 3 =>
      ((entry (α := Entry 3) L k).2.2.2 n).addIndex (I (g (entry (α := Entry 3) L 0).2.2.2)) := fun k n =>
    N22_1Fin.measurable_addIndexP.comp (hJ.prodMk ((measurable_pi_apply n).comp (hr k)))
  refine ⟨fun L => ((fun n => ((entry (α := Entry 3) L 0).2.2.2 n).addIndex (I (g (entry (α := Entry 3) L 0).2.2.2)),
      fun n => ((entry (α := Entry 3) L 1).2.2.2 n).addIndex (I (g (entry (α := Entry 3) L 0).2.2.2))),
      limUnder atTop fun n => rayCode (((entry (α := Entry 3) L 2).2.2.2 n).addIndex (I (g (entry (α := Entry 3) L 0).2.2.2)))),
    ((measurable_pi_iff.2 (hsh 0)).prodMk (measurable_pi_iff.2 (hsh 1))).prodMk
      (StronglyMeasurable.limUnder fun n => (measurable_rayCode.comp (hsh 2 n)).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [ae_of_ae_map T.ma hg, ae_of_ae_map T.ma hi.ae_eq_mk, T.fc] with x h1 h2 h3
  have hj : I (g (fst0 (a x))) = i0 (a x) := by rw [h1]; exact h2.symm
  have hback : ∀ d : PlaneRay, Ray.addIndex (sec0 (a x) d) (i0 (a x)) = d.sequence := fun d => by
    unfold sec0
    rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex, neg_add_cancel, N26_1Fin.addIndex_zero]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show Ray.addIndex (fst0 (a x)) (I (g (fst0 (a x)))) = _
    rw [hj]; exact hback (a x)
  · show Ray.addIndex (sec0 (a x) (b x)) (I (g (fst0 (a x)))) = _
    rw [hj]; exact hback (b x)
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  obtain ⟨N, hN⟩ := full_unbounded h3 q
  filter_upwards [eventually_ge_atTop N] with n hn
  show rayCode _ = rayCode ((snd0 (a x) (c x) q n).addIndex (I (g (fst0 (a x)))))
  rw [hj]
  congr 1
  show _ = ((Ray.addIndex (sec0 (a x) (c x)) (i0 (a x)) n)).absolute q
  rw [hback (c x)]
  exact (absolute_late (hN n hn).le).symm

end IGBlueprint.Lib.N40_4Fin
