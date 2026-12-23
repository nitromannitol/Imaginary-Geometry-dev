import IGBlueprint.Lib.N40_2RepOpen
import IGBlueprint.Lib.N40_2RepPol
import IGBlueprint.Lib.N40_2RepAcc
import IGBlueprint.Lib.N27_1FinTps
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N28_2P3ChaTip

/-!
# Node 40.2, repaired form: the ray of a run does not return to its source

`hitN`: the pairs whose old ray has not returned to `0`, but whose continuation returns to `0`. `nul_hit`: this set is null.
At most one point of the circle is mapped to `0` (`accessPart`), it is not the start of the path, and the path does not hit
it (`polarPart`). `run_ne`: so the ray of every run is never at `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N20_0 (exteriorTipM)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}
  {c : HeldRay} {x : St × DiskField} {y : St} {e : PlaneRay} {d : Radial}

/-! ### A path which is away from the source on an interval -/

/-- The path is away from `0` at the rational times of `[s, b]`. -/
def avo (s b : ℝ) (η : ℝ → ℂ) : Prop := ∃ n : ℕ, ∀ q : ℚ, s ≤ q → (q : ℝ) ≤ b → ((n : ℝ) + 1)⁻¹ ≤ ‖η q‖

theorem measurableSet_avo {α : Type} [MeasurableSpace α] {s b : α → ℝ} {η : α → ℝ → ℂ} (hs : Measurable s)
    (hb : Measurable b) (hη : Measurable η) : MeasurableSet {x | avo (s x) (b x) (η x)} := by
  refine measurableSet_setOfPred.2 (Measurable.exists fun n => Measurable.forall fun q => Measurable.imp
    (measurableSet_setOfPred.1 (measurableSet_le hs measurable_const)) (Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const hb)) (measurableSet_setOfPred.1 ?_)))
  exact measurableSet_le measurable_const ((measurable_pi_apply (q : ℝ)).comp hη).norm

theorem avo_iff {η : ℝ → ℂ} (hc : Continuous η) {s b : ℝ} (h : s < b) : avo s b η ↔ ∀ t ∈ Icc s b, η t ≠ 0 := by
  constructor
  · rintro ⟨n, hn⟩ t ht h0
    have h1 : Icc s b ⊆ {t | ((n : ℝ) + 1)⁻¹ ≤ ‖η t‖} := by
      have h3 : closure (Ioo s b ∩ range ((↑) : ℚ → ℝ)) ⊆ {t | ((n : ℝ) + 1)⁻¹ ≤ ‖η t‖} := by
        refine closure_minimal ?_ (isClosed_le continuous_const hc.norm)
        rintro _ ⟨hq, q, rfl⟩; exact hn q hq.1.le hq.2.le
      rw [← closure_Ioo h.ne]
      exact (closure_minimal (Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Ioo)
        isClosed_closure).trans h3
    have h2 := h1 ht
    rw [mem_ofPred_eq, h0, norm_zero] at h2
    exact absurd h2 (not_le.2 (by positivity))
  · intro hne
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.le) hc.norm.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (hne t ht))
    exact ⟨n, fun q h1 h2 => by rw [one_div] at hn; exact hn.le.trans (hm ⟨h1, h2⟩)⟩

theorem avo_congr {η η' : ℝ → ℂ} {s b : ℝ} (h : ∀ t ≤ b, η t = η' t) : avo s b η ↔ avo s b η' := by
  refine exists_congr fun n => forall_congr' fun q => ?_
  refine imp_congr_right fun _ => ⟨fun h1 h2 => by rw [← h q h2]; exact h1 h2, fun h1 h2 => by rw [h q h2]; exact h1 h2⟩

/-! ### The null set -/

/-- The old ray has not returned to `0`, and its continuation returns to `0`. -/
def hitN (F : CircleWord → DiskField → Radial) (j : ℕ) : Set (St × DiskField) :=
  {x | (∀ M : ℕ, avo (x.1.2.2.1 - (M + 1)) x.1.2.2.1 (exteriorTipM x.1.1)) ∧
    ¬ ∀ M : ℕ, avo x.1.2.2.1 (x.1.2.2.1 + (M + 1)) (extC j x.1 (pth F x)).2.2}

theorem measurableSet_hitN (hF : Choice p F) : MeasurableSet (hitN F j) := by
  have hs : Measurable fun x : St × DiskField => x.1.2.2.1 := measurable_fst.snd.snd.fst
  refine MeasurableSet.inter ?_ (MeasurableSet.compl ?_)
  · exact measurableSet_setOfPred.2 (Measurable.forall fun M => measurableSet_setOfPred.1
      (measurableSet_avo (hs.sub_const _) hs (measurable_tipOf measurable_fst.fst)))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun M => measurableSet_setOfPred.1
      (measurableSet_avo hs (hs.add_const _) (measurable_extC (y := Prod.fst)
        (d := fun x : St × DiskField => F x.1.2.2.2.2 x.2) j measurable_fst (measurable_rawF hF)).snd.snd))

/-- The path avoids the points of the circle which are mapped to the source. -/
theorem hit_polar (hp : p.sector K) (hs : Stage p S j θ) (hy : Held S j y e) (hne : ∀ t ≤ y.2.2.1, e.η t ≠ 0) :
    ∀ᵐ d ∂rlaw p y.2.2.2.2, ∀ c : ℂ, ‖c‖ = 1 → e.inv y.2.2.1 (pt c) = pt 0 → ∀ t, d.tip t ≠ c := by
  by_cases h : ∃ c : ℂ, ‖c‖ = 1 ∧ e.inv y.2.2.1 (pt c) = pt 0
  swap
  · exact ae_of_all _ fun d c h1 h2 => absurd ⟨c, h1, h2⟩ h
  obtain ⟨c₀, h1, h2⟩ := h
  have hc : cis c₀.arg = c₀ := by
    have := Complex.norm_mul_exp_arg_mul_I c₀
    rwa [h1, Complex.ofReal_one, one_mul] at this
  have hne' : cis c₀.arg ≠ cis y.2.2.2.2.w := by
    intro h3
    have h4 := N73_1Fin.chart_tip hy.gen y.2.2.1 0
    have h5 : (e.inward y.2.2.1).tip 0 = cis (-e.U y.2.2.1) := by
      obtain ⟨-, -, -, k⟩ := (hy.gen y.2.2.1).2.2.2 y.2.2.1 le_rfl
      have h6 := N23_1.radialTip_at_zero (k 0 (by simp)).1
      have h7 := N24_3Fin.cis_inward e y.2.2.1 0
      rw [NNReal.coe_zero, add_zero] at h7
      exact h6.trans h7
    rw [h5, ← hy.w, ← h3, hc, h2, NNReal.coe_zero, add_zero] at h4
    exact hne _ le_rfl (OnePoint.coe_injective h4).symm
  filter_upwards [polarPart K p S j θ _ c₀.arg hp hs hy.shp hy.ord hne'] with d hd c h3 h4 t
  rw [accessPart e y.2.2.1 c c₀ hy.gen hne h3 h1 h4 h2, ← hc]
  exact hd t

/-- The continued ray does not return to the source, if the path avoids these points. -/
theorem glued_ne (hy : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) (hne : ∀ t ≤ y.2.2.1, e.η t ≠ 0)
    (h : ∀ c : ℂ, ‖c‖ = 1 → e.inv y.2.2.1 (pt c) = pt 0 → ∀ t, d.tip t ≠ c) : ∀ t, (glued j e y.2.2.1 d).η t ≠ 0 := by
  intro t h0
  have hg := hy.glued_gen hd
  have hpa := glued_past hy hj hd
  rcases le_or_gt t y.2.2.1 with ht | ht
  · exact hne t ht ((hpa.η (mem_Iic.2 ht)).symm.trans h0)
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, t = y.2.2.1 + u := ⟨(t - y.2.2.1).toNNReal, by
      rw [Real.coe_toNNReal _ (by linarith)]; ring⟩
    have h1 := N73_1Fin.chart_tip hg y.2.2.1 u
    have h2 : (d.tip : ℝ≥0 → ℂ) = ((glued j e y.2.2.1 d).inward y.2.2.1).tip :=
      (N20_0.radial_geometry_of_cis (cis_inward (y := y) (e := glued j e y.2.2.1 d) (d := d) fun u => cont_U_add u)).2.2.2
    rw [h0, hpa.inv le_rfl, ← congrFun h2 u] at h1
    have h3 : ‖d.tip u‖ ≤ 1 := by
      rw [congrFun h2 u]; exact (N27_1Fin.inward_tip_spec (hg (y.2.2.1 + u)) le_rfl).1
    have h4 : ¬ ‖d.tip u‖ < 1 := fun h4 => N73_1Fin.late_notMem_trace hg (s := y.2.2.1) (u := u)
      (by rw [← congrFun h2 u]; exact mem_ball_zero_iff.2 h4) (by rw [h0]; exact mem_insert _ _)
    exact h _ (le_antisymm h3 (not_lt.1 h4)) h1 u rfl

theorem not_hit_iff (hy : Held S j x.1 e) (hj : j < S.length) (hd : From S j x.1.2.2.2.2 (rd F x)) (hx : x ∉ hitN F j)
    (hne : ∀ t ≤ x.1.2.2.1, e.η t ≠ 0) : ∀ t, (glued j e x.1.2.2.1 (rd F x)).η t ≠ 0 := by
  have hc := N20_0.continuous_of_generated hy.gen
  have hc' := N20_0.continuous_of_generated (hy.glued_gen hd)
  have h1 : ∀ M : ℕ, avo (x.1.2.2.1 - (M + 1)) x.1.2.2.1 (exteriorTipM x.1.1) := fun M => by
    rw [avo_congr fun t ht => hy.tip_eq ht, avo_iff hc.2 (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])]
    exact fun t ht => hne t ht.2
  have h2 : ∀ M : ℕ, avo x.1.2.2.1 (x.1.2.2.1 + (M + 1)) (extC j x.1 (pth F x)).2.2 := by
    by_contra h; exact hx ⟨h1, h⟩
  have hp : pth F x = rd F x := radC_of_mem hd.reg.cont
  intro t
  rcases le_or_gt t x.1.2.2.1 with ht | ht
  · rw [(glued_past hy hj hd).η (mem_Iic.2 ht)]; exact hne t ht
  · obtain ⟨M, hM⟩ := exists_nat_ge (t - x.1.2.2.1)
    have h3 := h2 M
    rw [hp, hy.extC_eq hd] at h3
    exact (avo_iff hc'.2 (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])).1 h3 t ⟨ht.le, by linarith⟩

/-- **The rays which return to the source are a null set.** -/
theorem nul_hit (hp : p.sector K) (hF : Choice p F) (hs : Stage p S j θ) : Nul p S j (hitN F j) := by
  refine ⟨measurableSet_hitN hF, fun y ⟨e, hy⟩ => ?_⟩
  have hq : 0 < p.q := hp.2.2.1.1
  have hc := N20_0.continuous_of_generated hy.gen
  by_cases hne : ∀ t ≤ y.2.2.1, e.η t ≠ 0
  swap
  · refine ae_of_all _ fun b hb => hne fun t ht => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (y.2.2.1 - t)
    have h1 := hb.1 M
    rw [show ((y, b) : St × DiskField).1 = y from rfl, avo_congr fun t ht => hy.tip_eq ht,
      avo_iff hc.2 (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at h1
    exact h1 t ⟨by linarith, ht⟩
  have hl := (hs.strict hp hy.shp hy.ord).legal
  have h1 := ae_read (q := fun x => ∀ c : ℂ, ‖c‖ = 1 → e.inv y.2.2.1 (pt c) = pt 0 → ∀ t, x.1.tip t ≠ c) hF hq hy.ord hl
    (ae_dlaw_fst hq hy.ord (hit_polar hp hs hy hne))
  filter_upwards [h1, (nul_from hs hp hF).2 y ⟨e, hy⟩] with b h2 h3 h4
  have hd : From S j y.2.2.2.2 (F y.2.2.2.2 b) := from_of_not_bad hy h3
  have h5 := glued_ne hy hs.shp.lt hd hne h2
  refine h4.2 fun M => ?_
  have hpt : pth F (y, b) = F y.2.2.2.2 b := radC_of_mem hd.reg.cont
  rw [hpt, show ((y, b) : St × DiskField).1 = y from rfl, hy.extC_eq hd]
  exact (avo_iff (N20_0.continuous_of_generated (hy.glued_gen hd)).2 (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])).2
    fun t _ => h5 t

/-! ### A property of the held ray along a run -/

/-- **Induction along a run.** -/
theorem run_ind (M : HeldRay → Prop) (hM0 : ∀ c, M c → M {c with done := true})
    {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)} (hB : ∀ S j, badF F S j ∪ fillN p ⊆ B S j)
    (hM : ∀ S j θ c x (i : Chg) t x', Stage p S j θ → Inv F p g S j θ c x → M c → x.1.2.2.1 < t → x'.1.2.2.1 = t →
      x' ∉ B (turnS S (dlt p θ i.1.2)) (j + 1) →
      Held (turnS S (dlt p θ i.1.2)) (j + 1) x'.1 c.e →
      Inv F p g (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (changeF F c p g t i.1.2) x' → M (changeF F c p g t i.1.2))
    (L : List Chg) :
    ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (c : HeldRay) (x : St × DiskField), Stage p S j θ → Inv F p g S j θ c x →
      M c → c.done = false → Trk F p B L S j θ x → (∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → x.1.2.2.1 < t) →
      M (runL F p g L c) := by
  induction L with
  | nil => exact fun S j θ c x hs h hm _ _ _ => hm
  | cons i L ih =>
    intro S j θ c x hs h hm hd ht hlt
    rw [runL_cons]
    rcases e : i.1.1 c.stages c.e with _ | t
    · rw [step_none i hd e, runL_done L rfl]
      exact hM0 _ hm
    · rw [step_some i hd e]
      have h1 := hlt i rfl t e
      obtain ⟨n, hn⟩ := exists_nat_ge (t - x.1.2.2.1)
      obtain ⟨v, hv, e1, -, h2⟩ := h.change hs i e h1 (n := n) (by linarith) hB (ht.2 n).here
      have hsv : (nxP F p S j θ i n x).1.2.2.1 = t := by rw [e1]; exact hv
      refine ih _ _ _ _ _ (hs.next i.2.2) h2 (hM _ _ _ _ _ i _ _ hs h hm h1 hsv (ht.2 n).here (h.held_next hs e1) h2)
        rfl (ht.2 n) fun k _ s hks => ?_
      refine k.2.1.2.1 _ _ _ hks (θ, (nxP F p S j θ i n x).1.2.2.1) ?_
      rw [h2.stages, e1]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- The origin ray does not return to its source. -/
theorem origin_ne (hp : p.sector K) (θ : ℝ) : ∀ᵐ x ∂wpField p.r, ∀ t, (originRay p θ x.rep).η t ≠ 0 := by
  have hg := hp.2.2.1
  have hr := N21_2.seed_r_pos hg
  have hV := planeVersion_spec hg (sector_q_lt hp)
  have h1 := N23_1.ae_nonzero_rayLaw hg
  rw [← N24_5.Closed.map_fst_entrance hg] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  rw [N29_2Closed.entrance_eq_map hg hV] at h2
  have h3 := ae_of_ae_map (hV.1.prodMk measurable_id).aemeasurable h2
  rw [← N29_1.wpField_map_raise hg (θ * p.σ)] at h3
  exact ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h3

/-- **The ray of a run does not return to its source.** -/
theorem run_ne (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, ∀ t, (runF F u p x.rep).e.η t ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_changes hu
  have hB : ∀ S j θ, Stage p S j θ → Nul p S j ((badF F S j ∪ fillN p) ∪ hitN F j) := fun S j θ hs =>
    (nul_ok hp hF S j θ hs).union (nul_hit hp hF hs)
  filter_upwards [start_inv hp hu.1 hF, start_trk hp hu.1 hF hB L, origin_ne hp u.first] with x h1 h2 h3
  obtain ⟨n, -, hn⟩ := exists_early L (HeldRay.start p x.rep u.first) 0
  rw [runF_eq hL]
  refine run_ind (M := fun c => ∀ t, c.e.η t ≠ 0) (fun c h => h) (fun _ _ => subset_union_left)
    (fun S j θ c z i t x' hs h hm hlt hsv hx' hy h' => ?_) L _ _ _ _ _ (stage_one hu.1) (h1 n) h3 rfl (h2 n) hn
  have h4 : ∀ r ≤ x'.1.2.2.1, (changeF F c p _ t i.1.2).e.η r ≠ 0 := fun r hr => by
    rw [hsv] at hr
    have k1 : EqOn (changeF F c p x.rep t i.1.2).e.η c.e.η (Iio t) := fun r hr => ite_eq_left hr
    have k2 := k1.closure (N20_0.continuous_of_generated h'.held.gen).2 (N20_0.continuous_of_generated h.held.gen).2
    rw [closure_Iio] at k2
    rw [k2 (mem_Iic.2 hr)]; exact hm r
  rw [← h'.ext]
  exact not_hit_iff h'.held (hs.next i.2.2).shp.lt h'.ok.frm (fun h => hx' (Or.inr h)) h4

end IGBlueprint.Lib.N40_2Rep
