import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N24_3FinMean
import IGBlueprint.Lib.N28_1FinClean
import IGBlueprint.Lib.N28_2P4Dir

/-!
# Node 28.2, piece P4: the loops of a path up to one time

`Stage Y E`: what node 28.1 says about the loops of a path `Y` before the time `E`, in terms of the
path alone. It holds at every time for almost every whole-plane ray (`stage_of_plane`), and it only
reads the path up to `E` (`Stage.congr`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_2P4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_2FinPer (outer)

/-- The past of a path from the origin. -/
def past (Y : ℝ → ℂ) (t : ℝ) : Set ℂ := insert 0 (Y '' Iic t)

/-- Consecutive loops of a path up to the time `T`. -/
structure Chain (Y : ℝ → ℂ) (w T : ℝ) (n : ℕ) (u c : ℕ → ℝ) : Prop where
  first : w < u 0
  fresh : ∀ s ∈ Ioo w (c 0), ∃ r < s, InjOn Y (Icc r s) ∧ Y s ∉ past Y r
  lt : ∀ i ≤ n, u i < c i
  base : ∀ i ≤ n, Y (u i) = Y (c i)
  inj : ∀ i ≤ n, InjOn Y (Ico (u i) (c i))
  after : ∀ i < n, c i < u (i + 1)
  next : ∀ i < n, InjOn Y (Ico (c i) (c (i + 1)))
  last : InjOn Y (Icc (c n) T)
  le : c n ≤ T

/-- The loops of a path up to the time `E`. -/
structure Stage (Y : ℝ → ℂ) (E : ℝ) : Prop where
  loop : ∀ u t, u < t → t ≤ E → Y u = Y t → Disjoint (past Y t) (outer (Y '' Icc u t)) ∧
    ∀ s, t ≤ s → s ≤ E → Y s ∈ closure (outer (Y '' Icc u t))
  order : ∀ u t s, u < t → s ≤ E → Y u = Y t → InjOn Y (Ico u t) → InjOn Y (Icc t s) →
    ∀ r ∈ Ioc t s, ∀ r' ∈ Ioc t s, ∀ y ∈ Icc u t, ∀ y' ∈ Icc u t, Y r = Y y → Y r' = Y y' →
      u < y ∧ y < t ∧ (r < r' → y < y')
  off : ∀ r r', r < r' → r' ≤ E → ∃ v ∈ Ioo r r', Y v ∉ past Y r
  chain : ∀ r T, r ≤ T → T ≤ E → ∃ (w : ℝ) (n : ℕ) (u c : ℕ → ℝ), c 0 < r ∧ Chain Y w T n u c

/-! ### Only the path up to the time matters -/

variable {Y Y' : ℝ → ℂ} {E : ℝ}

theorem past_congr (h : ∀ t ≤ E, Y' t = Y t) {t : ℝ} (ht : t ≤ E) : past Y' t = past Y t := by
  unfold past
  congr 1
  exact image_congr fun s hs => h s (le_trans hs ht)

theorem image_Icc_congr (h : ∀ t ≤ E, Y' t = Y t) {u t : ℝ} (ht : t ≤ E) : Y' '' Icc u t = Y '' Icc u t :=
  image_congr fun s hs => h s (hs.2.trans ht)

theorem injOn_congr (h : ∀ t ≤ E, Y' t = Y t) {S : Set ℝ} (hS : S ⊆ Iic E) : InjOn Y' S ↔ InjOn Y S :=
  EqOn.injOn_iff fun s hs => h s (hS hs)

theorem Chain.mono_time {w T : ℝ} {n : ℕ} {u c : ℕ → ℝ} (h : Chain Y w T n u c) : ∀ i ≤ n, c i ≤ T := by
  have key : ∀ j ≤ n, c (n - j) ≤ c n := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      have h1 := h.after (n - (j + 1)) (by omega)
      have h2 := h.lt (n - (j + 1) + 1) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at h1 h2
      exact (h1.trans h2).le.trans (ih (by omega))
  intro i hi
  have := key (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at this
  exact this.trans h.le

theorem Chain.congr {w T : ℝ} {n : ℕ} {u c : ℕ → ℝ} (h : Chain Y w T n u c) (hY : ∀ t ≤ T, Y' t = Y t) :
    Chain Y' w T n u c := by
  have hc := h.mono_time
  refine ⟨h.first, fun s hs => ?_, h.lt, fun i hi => ?_, fun i hi => ?_, h.after, fun i hi => ?_, ?_, h.le⟩
  · obtain ⟨r, h1, h2, h3⟩ := h.fresh s hs
    have hsT : s ≤ T := hs.2.le.trans (hc 0 (Nat.zero_le _))
    exact ⟨r, h1, (injOn_congr hY fun x hx => hx.2.trans hsT).2 h2,
      by rwa [hY s hsT, past_congr hY (h1.le.trans hsT)]⟩
  · rw [hY _ ((h.lt i hi).le.trans (hc i hi)), hY _ (hc i hi)]
    exact h.base i hi
  · exact (injOn_congr hY fun x hx => hx.2.le.trans (hc i hi)).2 (h.inj i hi)
  · exact (injOn_congr hY fun x hx => hx.2.le.trans (hc (i + 1) hi)).2 (h.next i hi)
  · exact (injOn_congr hY fun x hx => hx.2).2 h.last

theorem Stage.congr (h : Stage Y E) (hY : ∀ t ≤ E, Y' t = Y t) : Stage Y' E := by
  refine ⟨fun u t hut ht he => ?_, fun u t s hut hs he hi hi' r hr r' hr' y hy y' hy' h1 h2 => ?_,
    fun r r' hr hr' => ?_, fun r T hr hT => ?_⟩
  · rw [hY u (hut.le.trans ht), hY t ht] at he
    obtain ⟨h1, h2⟩ := h.loop u t hut ht he
    rw [past_congr hY ht, image_Icc_congr hY ht]
    exact ⟨h1, fun s hs hsE => by rw [hY s hsE]; exact h2 s hs hsE⟩
  · have ht : t ≤ E := hr.1.le.trans (hr.2.trans hs)
    rw [hY u (hut.le.trans ht), hY t ht] at he
    rw [hY r (hr.2.trans hs), hY y (hy.2.trans ht)] at h1
    rw [hY r' (hr'.2.trans hs), hY y' (hy'.2.trans ht)] at h2
    exact h.order u t s hut hs he ((injOn_congr hY fun x hx => hx.2.le.trans ht).1 hi)
      ((injOn_congr hY fun x hx => hx.2.trans hs).1 hi') r hr r' hr' y hy y' hy' h1 h2
  · obtain ⟨v, hv, h1⟩ := h.off r r' hr hr'
    exact ⟨v, hv, by rwa [hY v (hv.2.le.trans hr'), past_congr hY (hr.le.trans hr')]⟩
  · obtain ⟨w, n, u, c, h1, h2⟩ := h.chain r T hr hT
    exact ⟨w, n, u, c, h1, h2.congr fun t ht => hY t (ht.trans hT)⟩

/-! ### The whole-plane ray -/

variable {e : PlaneRay}

theorem outer_eq {K C : Set ℂ} (hK : N24_3Fin.Hull K) (h : unboundedComp K = unboundedComp C) :
    outer C = {z | pt z ∈ unboundedComp C} := by
  apply Subset.antisymm
  · rintro z ⟨U, hU, hc, hz, hb⟩
    have h1 : pole ∈ closure (pt '' U) := by
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → pt x ∈ N := by
        have h2 : pt ⁻¹' N ∈ cocompact ℂ := by
          rw [← coclosedCompact_eq_cocompact]
          exact OnePoint.tendsto_coe_infty hN
        rw [← Metric.cobounded_eq_cocompact] at h2
        obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 h2
        exact ⟨R, fun x hx => hR (by simpa using hx)⟩
      by_contra hn
      refine hb (isBounded_iff_forall_norm_le.2 ⟨R, fun x hx => ?_⟩)
      by_contra! hx'
      exact hn ⟨pt x, hR x hx', x, hx, rfl⟩
    have h2 : IsPreconnected (insert pole (pt '' U)) :=
      (hc.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset h1 subset_closure)
    refine h2.subset_connectedComponentIn (mem_insert _ _) ?_ (mem_insert_of_mem _ ⟨z, hz, rfl⟩)
    rintro x (rfl | ⟨y, hy, rfl⟩) ⟨x', hx', hxe⟩
    · exact OnePoint.coe_ne_infty x' hxe
    · exact hU hy (OnePoint.coe_injective hxe ▸ hx')
  · have h0 : N24_3Fin.ext K = {z | pt z ∈ unboundedComp C} := by rw [← h]; rfl
    intro z hz
    refine ⟨N24_3Fin.ext K, fun x hx hxC => ?_, hK.isPreconnected_ext, h0 ▸ hz, fun hb => ?_⟩
    · rw [h0] at hx
      exact connectedComponentIn_subset _ _ hx ⟨x, hxC, rfl⟩
    · have h3 : N24_3Fin.ext K ∈ cocompact ℂ := hK.ext_cocompact
      rw [← Metric.cobounded_eq_cocompact] at h3
      have h4 : (N24_3Fin.ext K)ᶜ ∈ Bornology.cobounded ℂ := hb
      have h5 := inter_mem h3 h4
      rw [inter_compl_self, Filter.empty_mem_iff_bot] at h5
      exact (NeBot.ne inferInstance) h5

theorem eta_mem_closure_domain (hg : e.generated) {t s : ℝ} (hts : t ≤ s) :
    pt (e.η s) ∈ closure (e.domain t) := by
  have hf := (N24_5Ray.atTip_of_generated hg t).1.1
  have h1 : e.inv t (pt (radialTip (e.inward t).W ⟨s - t, sub_nonneg.2 hts⟩)) = pt (e.η (t + (s - t))) :=
    (step_at hg t ⟨s - t, sub_nonneg.2 hts⟩).2.1
  rw [add_sub_cancel] at h1
  rw [← h1]
  have h2 : pt (radialTip (e.inward t).W ⟨s - t, sub_nonneg.2 hts⟩) ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, tip_closure hg t _, rfl⟩
  exact closure_mono hf.1.2.2.1.mapsTo.image_subset (hf.2.image_closure ⟨_, h2, rfl⟩)

theorem loop_of_plane (h : GoodPlane e) {u t : ℝ} (hut : u < t) (he : e.η u = e.η t) :
    Disjoint (past e.η t) (outer (e.η '' Icc u t)) ∧
      ∀ s, t ≤ s → e.η s ∈ closure (outer (e.η '' Icc u t)) := by
  have hd := (domain_of_repeat h hut he).2.2
  have hK := N24_3Fin.hull_trace (h.gen t) le_rfl
  have ho := outer_eq hK hd
  rw [ho, ← hd]
  refine ⟨disjoint_left.2 fun z hz hz' => ?_, fun s hs => ?_⟩
  · exact connectedComponentIn_subset _ _ hz' ⟨z, hz, rfl⟩
  · have h1 := eta_mem_closure_domain h.gen hs
    have h2 := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe (e.domain t)
    exact h2.subset h1

theorem off_of_plane (h : GoodPlane e) {r r' : ℝ} (hr : r < r') : ∃ v ∈ Ioo r r', e.η v ∉ past e.η r := by
  by_contra! hn
  have h1 := (N23_1.noCross_of_geometricTo (h.gen r') r r' hr le_rfl).1
  rw [N23_1.portion_finiteTrace_of_geometricTo (h.gen r') hr.le le_rfl] at h1
  apply h1
  have hc := N24_5.continuous_η_of_generated h.gen
  have h2 : Ioo r r' ⊆ e.η ⁻¹' e.trace r := fun v hv => hn v hv
  have h3 := closure_minimal h2 ((isCompact_trace h.gen r).isClosed.preimage hc)
  rw [closure_Ioo hr.ne] at h3
  exact image_subset_iff.2 h3

/-- Chains of loops from a clean closing time whose future is covered by loops. -/
theorem chain_of_plane (h : GoodPlane e) {τ T : ℝ} (hc : e.clean τ) (hf : e.coversFuture τ) (hT : τ < T) :
    ∃ (w : ℝ) (n : ℕ) (u c : ℕ → ℝ), c 0 = τ ∧ Chain e.η w T n u c := by
  obtain ⟨n, c, h0, hn, hnext, -, hlast⟩ := hf T hT
  obtain ⟨s, u₀, hsu, hcl, hd1, hi1, hd2⟩ := hc
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hmem : e.η u₀ ∈ (e.trace s)ᶜ := disjoint_left.1 hd1 ⟨u₀, ⟨le_rfl, hcl.1.le⟩, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((isCompact_trace h.gen s).isClosed.isOpen_compl.preimage hηc) u₀ hmem
  have hex : ∀ i, ∃ v, i < n → v ∈ Ioo (c i) (c (i + 1)) ∧ e.closes v (c (i + 1)) := fun i => by
    by_cases hi : i < n
    · obtain ⟨-, v, hv⟩ := hnext i hi
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose v hv using hex
  let u : ℕ → ℝ := fun i => i.casesOn u₀ v
  have hloop : ∀ i ≤ n, e.closes (u i) (c i) := fun i hi => by
    cases i with
    | zero => rw [h0]; exact hcl
    | succ i => exact (hv i hi).2
  refine ⟨max s (u₀ - ε / 2), n, u, c, h0, max_lt hsu (by show u₀ - _ < u₀; linarith), fun σ hσ => ?_,
    fun i hi => (hloop i hi).1, fun i hi => (hloop i hi).2.1, fun i hi => (hloop i hi).2.2.1,
    fun i hi => (hv i hi).1.1, fun i hi => (hnext i hi).1, hlast, hn⟩
  rw [h0] at hσ
  have hsσ : s < σ := (le_max_left _ _).trans_lt hσ.1
  refine ⟨s, hsσ, ?_, ?_⟩
  · rcases le_or_gt σ u₀ with h1 | h1
    · exact hi1.mono (Icc_subset_Icc_right h1)
    · have key : ∀ x ∈ Icc s σ, ∀ y ∈ Icc s σ, x ≤ u₀ → u₀ < y → e.η x ≠ e.η y := fun x hx y hy h2 h3 h4 =>
        disjoint_left.1 hd2 ⟨y, ⟨h3, hy.2.trans_lt hσ.2⟩, rfl⟩ (mem_insert_of_mem _ ⟨x, h2, h4⟩)
      intro x hx y hy hxy
      rcases le_or_gt x u₀ with h2 | h2 <;> rcases le_or_gt y u₀ with h3 | h3
      · exact hi1 ⟨hx.1, h2⟩ ⟨hy.1, h3⟩ hxy
      · exact absurd hxy (key x hx y hy h2 h3)
      · exact absurd hxy.symm (key y hy x hx h3 h2)
      · exact hcl.2.2.1 ⟨h2.le, hx.2.trans_lt hσ.2⟩ ⟨h3.le, hy.2.trans_lt hσ.2⟩ hxy
  · rcases le_or_gt σ u₀ with h1 | h1
    · refine hb ?_
      have := (le_max_right _ _).trans_lt hσ.1
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · exact disjoint_left.1 hd1 ⟨σ, ⟨h1.le, hσ.2.le⟩, rfl⟩

/-- **Every stage of a whole-plane ray.** -/
theorem stage_of_plane (h : GoodPlane e) {Z : ℕ → ℝ} (hZ : Tendsto Z atTop atBot) (hc : ∀ n, e.clean (Z n))
    (hf : ∀ n, e.coversFuture (Z n)) (E : ℝ) : Stage e.η E := by
  refine ⟨fun u t hut _ he => ⟨(loop_of_plane h hut he).1, fun s hs _ => (loop_of_plane h hut he).2 s hs⟩,
    fun u t s hut _ he hi hs r hr r' hr' y hy y' hy' h1 h2 =>
      contact_direction h hut he hi hs hr hr' hy hy' h1 h2,
    fun r r' hr _ => off_of_plane h hr, fun r T hr _ => ?_⟩
  obtain ⟨n, hn⟩ := (hZ.eventually (eventually_lt_atBot r)).exists
  obtain ⟨w, m, u, c, h1, h2⟩ := chain_of_plane h (hc n) (hf n) (hn.trans_le hr)
  exact ⟨w, m, u, c, h1.trans_lt hn, h2⟩

end IGBlueprint.Lib.N28_2P4
